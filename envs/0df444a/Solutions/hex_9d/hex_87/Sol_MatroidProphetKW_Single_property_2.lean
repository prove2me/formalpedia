-- Prove2me | solution 1 for MatroidProphetKW.Single.property_2
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-19T10:10:09.338198+00:00
-- url     : https://prove2.me/submissions/9fa12203-5a5d-4533-b8f7-d1c1d657a87d

import Definitions.hex_75.hex_43.Def_MatroidProphetKW_Single_Algorithm
import Definitions.hex_b2.hex_4b.Def_MatroidProphetKW_Single_Online
set_option autoImplicit false
open MeasureTheory
namespace MatroidProphetKW.Single
variable {α : Type*} [Fintype α] [DecidableEq α]
private lemma doubleExchange (M : Matroid α) {B D : Set α}
    (hB : M.IsBase B) (hD : M.IsBase D) {e : α} (heD : e ∈ D) (heB : e ∉ B) :
    ∃ b ∈ B \ D, M.IsBase (insert e B \ {b}) ∧ M.IsBase (insert b D \ {e}) := by
  have hecl : e ∈ M.closure B := by rw [hB.closure_eq]; exact hD.subset_ground heD
  have hbcl : e ∉ M.closure (D \ {e}) := by
    intro h
    have hh : e ∈ M.closure (D \ {e}) ∩ D := ⟨h, heD⟩
    rw [hD.indep.closure_inter_eq_self_of_subset Set.sdiff_subset] at hh
    exact hh.2 (by simp)
  let C := M.fundCircuit e B
  have hC : M.IsCircuit C := hB.indep.fundCircuit_isCircuit hecl heB
  have heC : e ∈ C := M.mem_fundCircuit e B
  have hex : ∃ b ∈ C \ {e}, b ∉ M.closure (D \ {e}) := by
    by_contra! h
    exact hbcl (M.closure_subset_closure_of_subset_closure h
      (hC.mem_closure_sdiff_singleton_of_mem heC))
  obtain ⟨b, ⟨hbC, hbne⟩, hb⟩ := hex
  have hbB : b ∈ B := by
    have h := M.fundCircuit_subset_insert e B hbC
    simpa [show b ≠ e from hbne] using h
  have hbD : b ∉ D := by
    intro hd
    exact hb (M.subset_closure _ (Set.sdiff_subset.trans hD.subset_ground) ⟨hd,hbne⟩)
  refine ⟨b,⟨hbB,hbD⟩,hB.exchange_isBase_of_indep' hbB heB
    ((hB.indep.mem_fundCircuit_iff hecl heB).mp hbC), ?_⟩
  rw [← Set.insert_sdiff_singleton_comm (show b ≠ e from hbne)]
  exact hD.exchange_isBase_of_indep hbD
    (Matroid.insert_indep_iff.mpr ⟨hD.indep.sdiff _, fun _ => ⟨hB.subset_ground hbB,hb⟩⟩)

private noncomputable def completions (M : Matroid α) (A : Finset α) : Finset (Finset α) := by
  classical
  exact Finset.univ.filter fun R => Disjoint R A ∧ M.IsBase (↑(A ∪ R) : Set α)

private lemma mem_completions (M : Matroid α) (A R : Finset α) :
    R ∈ completions M A ↔ Disjoint R A ∧ M.IsBase (↑(A ∪ R) : Set α) := by
  classical
  simp [completions]

private lemma completions_ne (M : Matroid α) (A : Finset α) (hA : M.Indep (↑A : Set α)) :
    (completions M A).Nonempty := by
  classical
  obtain ⟨B,hB,hAB⟩ := hA.exists_isBase_superset
  let b := (Set.toFinite B).toFinset
  have hc : (↑b : Set α) = B := Set.Finite.coe_toFinset _
  have hab : A ⊆ b := Finset.coe_subset.mp (hc.symm ▸ hAB)
  exact ⟨b \ A, (mem_completions _ _ _).mpr
    ⟨Finset.disjoint_sdiff.symm, by rwa [Finset.union_sdiff_of_subset hab, hc]⟩⟩

private lemma maxBase_spec (M : Matroid α) (w : α → ℝ) :
    M.IsBase (↑(maxBase M w) : Set α) ∧
    ∀ K : Finset α, M.IsBase (↑K : Set α) → wt w K ≤ wt w (maxBase M w) := by
  classical
  obtain ⟨h₁,h₂⟩ := (Finset.exists_max_image (bases M) (wt w) (bases_nonempty M)).choose_spec
  exact ⟨by simpa [bases, maxBase] using h₁,
    fun K hK => h₂ K (by simpa [bases] using hK)⟩

private lemma exists_better_rem (M : Matroid α) (A : Finset α) (w : α → ℝ)
    (R : Finset α) (hR : R ∈ completions M A) :
    ∃ S ∈ remCands M A w, wt w R ≤ wt w S := by
  classical
  let B := maxBase M w
  by_cases hs : R ⊆ B
  · refine ⟨R, ?_, le_rfl⟩
    have h := (mem_completions _ _ _).mp hR
    simpa only [remCands, Finset.mem_filter, Finset.mem_powerset, Finset.subset_sdiff] using
      And.intro (And.intro hs h.1) h.2
  have h := (mem_completions _ _ _).mp hR
  obtain ⟨e, heR, heB⟩ : ∃ e ∈ R, e ∉ B := by simpa [Finset.subset_iff] using hs
  have heA : e ∉ A := fun he => Finset.disjoint_left.mp h.1 heR he
  obtain ⟨b, hb, hswapB, hswapD⟩ := doubleExchange M (maxBase_spec M w).1 h.2
    (e := e) (by simp [heR]) heB
  have hbB : b ∈ B := hb.1
  have hbA : b ∉ A := fun ha => hb.2 (by simp [ha])
  have hbR : b ∉ R := fun hr => hb.2 (by simp [hr])
  have hne : e ≠ b := fun h' => heB (h'.symm ▸ hbB)
  have hm : M.IsBase (↑(insert e (B.erase b)) : Set α) := by
    convert hswapB using 1
    ext x
    by_cases hh : x = e
    · subst x; simp [hne]
    · simp [hh, B]
  have hwle := (maxBase_spec M w).2 _ hm
  have hBsum : wt w B = w b + wt w (B.erase b) := by
    unfold wt
    conv_lhs => rw [← Finset.insert_erase hbB]
    rw [Finset.sum_insert (by simp)]
  change wt w (insert e (B.erase b)) ≤ wt w B at hwle
  rw [hBsum, wt, Finset.sum_insert (fun he => heB (Finset.mem_of_mem_erase he))] at hwle
  let T := insert b (R.erase e)
  have hTbase : M.IsBase (↑(A ∪ T) : Set α) := by
    convert hswapD using 1
    ext x
    simp [T, hne, Ne.symm hne]
    by_cases hxe : x = e
    · subst x; simp [heA, hne, Ne.symm hne]
    · tauto
  have hT : T ∈ completions M A := (mem_completions _ _ _).mpr
    ⟨Finset.disjoint_left.mpr (by
      intro x hx ha
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hbA ha
      · exact Finset.disjoint_left.mp h.1 (Finset.mem_of_mem_erase hx) ha), hTbase⟩
  have hTweight : wt w R ≤ wt w T := by
    have hRsum : wt w R = w e + wt w (R.erase e) := by
      unfold wt
      conv_lhs => rw [← Finset.insert_erase heR]
      rw [Finset.sum_insert (by simp)]
    rw [hRsum, show wt w T = w b + wt w (R.erase e) by
      exact Finset.sum_insert (fun hb => hbR (Finset.mem_of_mem_erase hb))]
    change w e + wt w (B.erase b) ≤ w b + wt w (B.erase b) at hwle
    linarith
  obtain ⟨S,hS,hTS⟩ := exists_better_rem M A w T hT
  exact ⟨S,hS,hTweight.trans hTS⟩
termination_by (R \ maxBase M w).card
decreasing_by
  have he : e ∈ R \ B := Finset.mem_sdiff.mpr ⟨heR,heB⟩
  have hEq : T \ B = (R \ B).erase e := by
    ext x
    simp [T]
    grind
  change (T \ B).card < (R \ B).card
  rw [hEq]
  exact Finset.card_erase_lt_of_mem he

private lemma rem_weight_eq (M : Matroid α) (A : Finset α)
    (hA : M.Indep (↑A : Set α)) (w : α → ℝ) :
    wt w (Rset M A w) = (completions M A).sup' (completions_ne M A hA) (wt w) := by
  classical
  have hm : (remCands M A w).Nonempty := by
    obtain ⟨R,hR⟩ := completions_ne M A hA
    obtain ⟨S,hS,_⟩ := exists_better_rem M A w R hR
    exact ⟨S,hS⟩
  rw [Rset, dif_pos hm]
  obtain ⟨hmem,hmax⟩ := (Finset.exists_max_image (remCands M A w) (wt w) hm).choose_spec
  apply le_antisymm
  · have h := Finset.mem_filter.mp hmem
    have h' := Finset.subset_sdiff.mp (Finset.mem_powerset.mp h.1)
    exact Finset.le_sup' (wt w) ((mem_completions _ _ _).mpr ⟨h'.2,h.2⟩)
  · apply Finset.sup'_le
    intro R hR
    obtain ⟨S,hS,hRS⟩ := exists_better_rem M A w R hR
    exact hRS.trans (hmax S hS)

private lemma weight_int (F : α → Measure ℝ) [∀ x, IsProbabilityMeasure (F x)]
    (hFi : ∀ x, Integrable id (F x)) (K : Finset α) :
    Integrable (fun w => wt w K) (Measure.pi F) :=
  integrable_finsetSum K fun i _ => integrable_eval (hFi i)

private lemma rem_int (M : Matroid α) (F : α → Measure ℝ)
    [∀ x, IsProbabilityMeasure (F x)] (hFi : ∀ x, Integrable id (F x))
    (A : Finset α) (hA : M.Indep (↑A : Set α)) :
    Integrable (fun w => wt w (Rset M A w)) (Measure.pi F) := by
  classical
  let s := completions M A
  let hn := completions_ne M A hA
  have eq : (fun w => wt w (Rset M A w)) = fun w => s.sup' hn (wt w) :=
    funext (rem_weight_eq M A hA)
  rw [eq]
  rw [show (fun w => s.sup' hn (wt w)) = s.sup' hn (fun K w => wt w K) by
    funext w
    rw [Finset.sup'_apply]]
  exact Finset.sup'_induction hn _ (p := fun f => Integrable f (Measure.pi F))
    (fun _ hf _ hg => hf.sup hg)
    (fun K _ => weight_int F hFi K)

private lemma run_spec (M : Matroid α) (T : Finset α → List α → (α → ℝ) → α → ℝ)
    (w : α → ℝ) (l : List α) :
    M.Indep (↑(run M T l w) : Set α) ∧ ∀ y ∈ run M T l w, y ∈ l := by
  classical
  induction l using List.reverseRecOn with
  | nil => simp [run, M.empty_indep]
  | append_singleton l a ih =>
    unfold run at *
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, step]
    split
    · rename_i h
      refine ⟨h.1, ?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · simp
      · simp [ih.2 y hy]
    · exact ⟨ih.1, fun y hy => by simp [ih.2 y hy]⟩

private lemma sum_tel (M : Matroid α) (F : α → Measure ℝ)
    [∀ x, IsProbabilityMeasure (F x)] (hFi : ∀ x, Integrable id (F x))
    (l : List α) (hl : l.Nodup) (w : α → ℝ) :
    ∑ x ∈ run M (kwThr M F) l w, thrAt M (kwThr M F) l w x =
      (1 / 2) * ((∫ v, wt v (Rset M ∅ v) ∂(Measure.pi F)) -
        ∫ v, wt v (Rset M (run M (kwThr M F) l w) v) ∂(Measure.pi F)) := by
  classical
  induction l using List.reverseRecOn with
  | nil => simp [run]
  | append_singleton l a ih =>
    let A := run M (kwThr M F) l w
    have hA := run_spec M (kwThr M F) w l
    have hnd := List.nodup_append.mp hl
    have ha : a ∉ l := fun h => hnd.2.2 _ h _ (by simp) rfl
    have haA : a ∉ A := fun h => ha (hA.2 a h)
    have hold : ∀ y ∈ A, thrAt M (kwThr M F) (l ++ [a]) w y =
        thrAt M (kwThr M F) l w y := by
      intro y hy
      have hm := hA.2 y hy
      unfold thrAt
      rw [List.idxOf_append_of_mem hm, List.take_append_of_le_length
        (List.idxOf_lt_length_of_mem hm).le]
    have hnew : thrAt M (kwThr M F) (l ++ [a]) w a = kwT M F A a := by
      unfold thrAt
      rw [List.idxOf_append_of_notMem ha]
      simp [List.take_left, kwThr, A]
    have hstep : run M (kwThr M F) (l ++ [a]) w =
        if M.Indep (↑(insert a A) : Set α) ∧ kwT M F A a ≤ w a
        then insert a A else A := by
      simp [run, List.foldl_append, step, kwThr, A]
    rw [hstep]
    split
    · rename_i haccept
      rw [Finset.sum_insert haA, hnew, Finset.sum_congr rfl hold, ih hnd.1, kwT,
        integral_sub (rem_int M F hFi A hA.1) (rem_int M F hFi _ haccept.1)]
      ring
    · rw [Finset.sum_congr rfl hold]
      exact ih hnd.1

private lemma Rset_sub_base (M : Matroid α) (A : Finset α) (w : α → ℝ) :
    Rset M A w ⊆ maxBase M w := by
  classical
  unfold Rset
  split
  · rename_i h
    have hm := (Finset.exists_max_image (remCands M A w) (wt w) h).choose_spec.1
    exact (Finset.mem_powerset.mp (Finset.mem_filter.mp hm).1).trans Finset.sdiff_subset
  · exact Finset.empty_subset _
  
private lemma rem_empty (M : Matroid α) (w : α → ℝ) :
    wt w (Rset M ∅ w) = wt w (maxBase M w) := by
  classical
  rw [rem_weight_eq M ∅ (by simpa using M.empty_indep)]
  apply le_antisymm
  · apply Finset.sup'_le
    intro K hK
    exact (maxBase_spec M w).2 K (by simpa using ((mem_completions _ _ _).mp hK).2)
  · exact Finset.le_sup' (wt w) ((mem_completions _ _ _).mpr
      ⟨by simp, by simpa using (maxBase_spec M w).1⟩)

theorem _root_.solution {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matroid α) (hE : M.E = Set.univ)
    (F : α → Measure ℝ) [∀ x, IsProbabilityMeasure (F x)]
    (hF0 : ∀ x, F x (Set.Iio 0) = 0) (hFi : ∀ x, Integrable id (F x))
    (l : List α) (hl : IsOrder l) (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∑ x ∈ run M (kwThr M F) l w, thrAt M (kwThr M F) l w x
      = (1 / 2) * ∫ v, wt v (Cset M (run M (kwThr M F) l w) v) ∂(Measure.pi F) := by
  classical
  rw [sum_tel M F hFi l hl.1 w]
  let A := run M (kwThr M F) l w
  have hA := (run_spec M (kwThr M F) w l).1
  rw [← integral_sub (rem_int M F hFi ∅ (by simpa using M.empty_indep)) (rem_int M F hFi A hA)]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with v
  rw [rem_empty]
  change wt v (maxBase M v) - wt v (Rset M A v) = wt v (maxBase M v \ Rset M A v)
  exact (Finset.sum_sdiff_eq_sub (Rset_sub_base M A v)).symm
end MatroidProphetKW.Single
