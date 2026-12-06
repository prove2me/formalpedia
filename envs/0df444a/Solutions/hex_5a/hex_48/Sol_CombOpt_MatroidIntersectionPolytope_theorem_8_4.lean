-- Prove2me | solution 1 for CombOpt.MatroidIntersectionPolytope.theorem_8_4
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:34:44.595548+00:00
-- url     : https://prove2.me/submissions/465e9f05-d625-4bbd-b383-66215f68c93b

import Mathlib
import Definitions.hex_33.hex_34.Def_CombOpt_MatroidIntersectionPolytope_FinMatroid
import Definitions.hex_f5.hex_0f.Def_CombOpt_MatroidIntersectionPolytope_rank
import Definitions.hex_46.hex_61.Def_CombOpt_TJoin_charVec
import Definitions.hex_85.hex_63.Def_CombOpt_MatroidIntersectionPolytope_matroidLP
import Definitions.hex_d5.hex_26.Def_CombOpt_MatroidIntersectionPolytope_IsGreedyOutput
open Set CombOpt.MatroidIntersectionPolytope
open scoped Matrix

private lemma positive_levels (T : Finset ℝ) (ht : ∀ a ∈ T, 0 < a) : ∃ d : ℝ → ℝ,
    (∀ a ∈ T, 0 ≤ d a) ∧ ∀ a ∈ T, (∑ r ∈ T, if r ≤ a then d r else 0) = a := by
  classical
  induction T using Finset.induction_on_max with
  | empty => exact ⟨0,by simp,by simp⟩
  | insert a T hmax ih =>
    have ha : a ∉ T := fun h => (hmax a h).false
    obtain ⟨d,hd,he⟩ := ih (fun b hb => ht b (Finset.mem_insert_of_mem hb))
    have bound : ∑ r ∈ T, d r ≤ a := by
      rcases T.eq_empty_or_nonempty with rfl | hn
      · simpa using (ht a (Finset.mem_insert_self ..)).le
      · obtain ⟨m,hm,hh⟩ := T.exists_max_image id hn
        have eq := he m hm
        have same : (∑ r ∈ T, if r ≤ m then d r else 0) = ∑ r ∈ T, d r := Finset.sum_congr rfl fun r hr => if_pos (hh r hr)
        rw [same] at eq
        rw [eq]; exact (hmax m hm).le
    let g (r : ℝ) := if r = a then a - ∑ j ∈ T, d j else d r
    have hg (r) (hr : r ∈ T) : g r = d r := if_neg (hmax r hr).ne
    refine ⟨g,?_,?_⟩
    · intro b hb; rcases Finset.mem_insert.mp hb with rfl | hb
      · simpa [g] using sub_nonneg.mpr bound
      · rw [hg b hb]; exact hd b hb
    · intro b hb; rw [Finset.sum_insert ha]; rcases Finset.mem_insert.mp hb with rfl | hb
      · rw [if_pos le_rfl,Finset.sum_congr rfl (fun r hr => (if_pos (hmax r hr).le).trans (hg r hr))]; simp [g]
      · rw [if_neg (not_le.mpr (hmax b hb)),zero_add]; exact (Finset.sum_congr rfl fun r hr => by rw [hg r hr]).trans (he b hb)

private lemma greedy_threshold {S : Type*} [Fintype S] [DecidableEq S] (M : FinMatroid S) (c : S → ℝ) (J : Finset S) (hj : IsGreedyOutput M c J) :
    M.Indep J ∧ (∀ e ∈ J, 0 < c e) ∧ ∀ t : ℝ, 0 < t →
    let U := Finset.univ.filter (fun e => t ≤ c e)
    rank M U ≤ (U ∩ J).card := by
  classical
  obtain ⟨l,_,rfl,steps,stop⟩ := hj
  have pref (i : ℕ) (hi : i ≤ l.length) : M.Indep (l.take i).toFinset := by
    cases i with
    | zero => simpa using M.indep_empty
    | succ i =>
      have h : i < l.length := by omega
      rw [List.take_succ_eq_append_getElem h,List.toFinset_append]; change M.Indep ((l.take i).toFinset ∪ {l[i]}); rw [Finset.union_singleton]; exact (steps i h).2.2.1
  refine ⟨by simpa using pref l.length le_rfl,?_,?_⟩
  · intro e he; obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp he); exact (steps i hi).2.1
  · intro t ht U
    let good := fun i : ℕ => ∀ j, (hj : j < l.length) → j < i → t ≤ c l[j]
    let candidates := (Finset.range (l.length+1)).filter good
    have hn : candidates.Nonempty := ⟨0,by simp [candidates,good]⟩
    obtain ⟨i,hi,hmax⟩ := candidates.exists_max_image id hn
    obtain ⟨hr,hgood⟩ := Finset.mem_filter.mp hi
    have hi' : i ≤ l.length := by simpa [Nat.lt_succ_iff] using Finset.mem_range.mp hr
    let B := (l.take i).toFinset
    have hBU : B ⊆ U := by
      intro f hf; obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hf)
      have hj' : j < i ∧ j < l.length := by simpa [List.length_take,lt_min_iff] using hj
      simpa [U,List.getElem_take] using hgood j hj'.2 hj'.1
    have hBJ : B ⊆ l.toFinset := by intro f hf; exact List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hf))
    have maxB (K) (hs : B ⊆ K) (hK : K ⊆ U) (hind : M.Indep K) : K = B := by
      apply Finset.Subset.antisymm _ hs; intro f hf; by_contra hnB
      have ht' := (Finset.mem_filter.mp (hK hf)).2
      have ins := M.indep_subset _ _ (Finset.insert_subset hf hs) hind
      by_cases he : i = l.length
      · subst i; simp only [B,List.take_length] at hnB ins; exact stop f hnB (ht.trans_le ht') ins
      · have hlt : i < l.length := by omega
        have hb := (steps i hlt).2.2.2 f hnB (ht.trans_le ht') ins
        have hg : good (i+1) := by intro j hj hji; rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hji) with h | rfl; exact hgood j hj h; exact ht'.trans hb
        have hc : i+1 ∈ candidates := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hg⟩
        have bad : i+1 ≤ i := hmax _ hc; omega
    apply le_trans _ (Finset.card_le_card (Finset.subset_inter hBU hBJ))
    apply Finset.sup_le; intro K hK
    obtain ⟨hKU,hiK⟩ := Finset.mem_filter.mp hK
    let D := U.powerset.filter fun T => K ⊆ T ∧ M.Indep T
    have hD : K ∈ D := Finset.mem_filter.mpr ⟨hKU,Finset.Subset.rfl,hiK⟩
    obtain ⟨T,hDT,hcard⟩ := D.exists_max_image Finset.card ⟨K,hD⟩
    obtain ⟨hTU,hKT,hiT⟩ := Finset.mem_filter.mp hDT
    have eq := M.maximal_card_eq U T B ⟨Finset.mem_powerset.mp hTU,hiT,fun L hTL hLU hiL => Finset.eq_of_subset_of_card_le hTL (hcard L (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hLU,hKT.trans hTL,hiL⟩)) |>.symm⟩ ⟨hBU,pref _ hi',maxB⟩
    exact (Finset.card_le_card hKT).trans eq.le

theorem solution {S : Type*} [Fintype S] [DecidableEq S] (M : FinMatroid S) (c : S → ℝ)
    (J : Finset S) (hJ : IsGreedyOutput M c J) :
    CombOpt.TJoin.charVec J ∈ matroidLP M ∧
      ∀ x ∈ matroidLP M, ∑ e, c e * x e ≤ ∑ e, c e * CombOpt.TJoin.charVec J e := by
  classical
  obtain ⟨hi,pos,thresh⟩ := greedy_threshold M c J hJ
  have count (T : Finset S) : (∑ e ∈ T, CombOpt.TJoin.charVec J e) = ((T ∩ J).card : ℝ) := by simp [CombOpt.TJoin.charVec,Finset.sum_ite_mem]
  constructor
  · refine ⟨fun T => ?_, fun e => by simp [CombOpt.TJoin.charVec]; split_ifs <;> norm_num⟩
    rw [count]; apply Nat.cast_le.mpr
    apply Finset.le_sup (f := Finset.card); exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_left,M.indep_subset _ _ Finset.inter_subset_right hi⟩
  · intro x hx
    let T := (Finset.univ.image c).filter (0 < ·)
    have mem (e : S) (h : 0 < c e) : c e ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),h⟩
    obtain ⟨d,hd,levels⟩ := positive_levels T (fun a ha => (Finset.mem_filter.mp ha).2)
    let F (z : S → ℝ) := ∑ a ∈ T, d a * ∑ e ∈ Finset.univ.filter (fun e => a ≤ c e), z e
    have decomp (z : S → ℝ) : F z = ∑ e, max (c e) 0 * z e := by
      dsimp only [F]; simp only [Finset.sum_filter,Finset.mul_sum,mul_ite,mul_zero]; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro e _
      have h : (∑ a ∈ T, if a ≤ c e then d a else 0) = max (c e) 0 := by
        by_cases hp : 0 < c e
        · rw [max_eq_left hp.le]; exact levels _ (mem e hp)
        · rw [max_eq_right (le_of_not_gt hp)]; apply Finset.sum_eq_zero; intro a ha; exact if_neg (not_le.mpr ((le_of_not_gt hp).trans_lt (Finset.mem_filter.mp ha).2))
      rw [← h,Finset.sum_mul]; simp [ite_mul]
    calc ∑ e, c e * x e ≤ ∑ e, max (c e) 0 * x e := Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (le_max_left ..) (hx.2 e)
         _ = F x := (decomp _).symm
         _ ≤ F (CombOpt.TJoin.charVec J) := by
            apply Finset.sum_le_sum; intro a ha; apply mul_le_mul_of_nonneg_left _ (hd a ha); rw [count]; exact (hx.1 _).trans (Nat.cast_le.mpr (thresh a (Finset.mem_filter.mp ha).2))
         _ = _ := by rw [decomp]; apply Finset.sum_congr rfl; intro e _; by_cases he : e ∈ J <;> simp [he,CombOpt.TJoin.charVec]; exact (pos e he).le
