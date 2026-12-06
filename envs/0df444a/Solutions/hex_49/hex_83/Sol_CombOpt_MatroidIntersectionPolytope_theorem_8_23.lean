-- Prove2me | solution 1 for CombOpt.MatroidIntersectionPolytope.theorem_8_23
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:16:40.085851+00:00
-- url     : https://prove2.me/submissions/9393cd76-5406-462a-bb4a-4072ce535108

import Mathlib
import Definitions.hex_33.hex_34.Def_CombOpt_MatroidIntersectionPolytope_FinMatroid
import Definitions.hex_f5.hex_0f.Def_CombOpt_MatroidIntersectionPolytope_rank
import Definitions.hex_d6.hex_01.Def_CombOpt_MatroidIntersectionPolytope_polyhedron
import Definitions.hex_2c.hex_95.Def_CombOpt_MatroidIntersectionPolytope_IsTDI
import Definitions.hex_19.hex_40.Def_CombOpt_MatroidIntersectionPolytope_system87Matrix
import Definitions.hex_29.hex_d8.Def_CombOpt_MatroidIntersectionPolytope_system87Rhs
import Theorems.hex_52.hex_0c.Thm_CombOpt_MatroidPolytope_isMaxWeightIndep_iff
import Theorems.hex_9a.hex_db.Thm_CombOpt_MatroidIntersectionPolytope_corollary_8_22
open CombOpt.MatroidIntersectionPolytope
private lemma preserve_opt {S : Type*} [Fintype S] [DecidableEq S] (M : FinMatroid S) (c : S → ℝ) (J : Finset S) (opt : IsWeightOptimal M c J) (f : ℝ → ℝ) (mono : Monotone f) (zero : f 0 = 0) : IsWeightOptimal M (f ∘ c) J := by
  have hm : CombOpt.MatroidPolytope.IsMatroid M.Indep := ⟨⟨M.indep_empty,fun _ _ sub hi => M.indep_subset _ _ sub hi⟩,M.maximal_card_eq⟩
  obtain ⟨pos,ins,swap⟩ := (CombOpt.MatroidPolytope.isMaxWeightIndep_iff M.Indep hm c J opt.1).mp opt
  apply (CombOpt.MatroidPolytope.isMaxWeightIndep_iff M.Indep hm (f ∘ c) J opt.1).mpr
  exact ⟨fun e he => zero ▸ mono (pos e he),fun e h1 h2 => zero ▸ mono (ins e h1 h2),fun e g h1 h2 h3 => mono (swap e g h1 h2 h3)⟩
private lemma tdi_threshold {S : Type*} [Fintype S] [DecidableEq S] (M : FinMatroid S) (k : S → ℤ) (J : Finset S) (opt : IsWeightOptimal M (fun e => (k e : ℝ)) J) (n : ℕ) : let A := Finset.univ.filter (fun e => (n : ℤ) < k e); rank M A = (A ∩ J).card := by
  classical
  let A := Finset.univ.filter (fun e => (n : ℤ) < k e)
  let f (t : ℝ) : ℝ := if (n : ℝ) < t then 1 else 0
  have mono : Monotone f := by intro s t h; dsimp [f]; split_ifs <;> try norm_num <;> linarith
  have zero : f 0 = 0 := by simp [f]
  have hh := preserve_opt M _ J opt f mono zero
  have val (T : Finset S) : (∑ e ∈ T, (f ∘ fun i => (k i : ℝ)) e) = ((A ∩ T).card : ℝ) := by
    have eq : T.filter (fun e => (n : ℝ) < (k e : ℝ)) = A ∩ T := by ext e; simp [A,and_comm]; intro _; exact_mod_cast (Iff.rfl : ((n : ℤ) < k e) ↔ _)
    simp only [Function.comp_apply,f,Finset.sum_boole,eq]
  change rank M A = _
  apply le_antisymm
  · apply Finset.sup_le; intro T ht; obtain ⟨sub,hi⟩ := Finset.mem_filter.mp ht
    have h := hh.2 T hi; rw [val,val,Finset.inter_eq_right.mpr (Finset.mem_powerset.mp sub)] at h; exact_mod_cast h
  · exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_left,M.indep_subset _ _ Finset.inter_subset_right opt.1⟩)
private lemma tdi_nonneg {S : Type*} [Fintype S] [DecidableEq S] (M : FinMatroid S) (k : S → ℤ) (J : Finset S) (opt : IsWeightOptimal M (fun e => (k e : ℝ)) J) (e : S) (he : e ∈ J) : 0 ≤ k e := by
  have h := opt.2 (J.erase e) (M.indep_subset _ _ (Finset.erase_subset _ _) opt.1)
  have eq := Finset.sum_erase_add J (fun j => (k j : ℝ)) he
  exact_mod_cast (by linarith : (0 : ℝ) ≤ k e)

private def levelSet {S : Type*} [Fintype S] (k : S → ℤ) (n : ℕ) : Finset S := Finset.univ.filter (fun e => (n : ℤ) < k e)
private noncomputable def levelDual {S : Type*} [Fintype S] [DecidableEq S] (k : S → ℤ) (A : Finset S) : ℤ := ∑ n ∈ Finset.range (Finset.univ.sup (fun e => (k e).toNat)), if levelSet k n = A then 1 else 0
private lemma level_pos {S : Type*} [Fintype S] [DecidableEq S] (k : S → ℤ) (A : Finset S) : 0 ≤ levelDual k A := by unfold levelDual; exact Finset.sum_nonneg fun i _ => by split_ifs <;> decide
private lemma level_cover {S : Type*} [Fintype S] [DecidableEq S] (k : S → ℤ) (e : S) : (∑ A : Finset S, levelDual k A * (if e ∈ A then 1 else 0)) = (k e).toNat := by
  classical
  let L := Finset.univ.sup (fun j => (k j).toNat)
  have big : (k e).toNat ≤ L := Finset.le_sup (f := fun j => (k j).toNat) (Finset.mem_univ e)
  have filt : (Finset.range L).filter (fun n : ℕ => (n : ℤ) < k e) = Finset.range (k e).toNat := by ext n; simp; omega
  unfold levelDual; simp only [Finset.sum_mul,ite_mul,one_mul,zero_mul]; rw [Finset.sum_comm]
  have single (n : ℕ) : (∑ A : Finset S, if levelSet k n = A then (if e ∈ A then (1 : ℤ) else 0) else 0) = if (n : ℤ) < k e then 1 else 0 := by
    rw [Finset.sum_eq_single (levelSet k n) (fun A _ ne => if_neg ne.symm) (by simp)]
    simp [levelSet]
  simp_rw [single]
  change (∑ n ∈ Finset.range L, if (n : ℤ) < k e then (1 : ℤ) else 0) = _
  rw [Finset.sum_boole,filt,Finset.card_range]
private lemma level_tight {S : Type*} [Fintype S] [DecidableEq S] (M : FinMatroid S) (k : S → ℤ) (J : Finset S) (opt : IsWeightOptimal M (fun e => (k e : ℝ)) J) (A : Finset S) (h : levelDual k A ≠ 0) : rank M A = (A ∩ J).card := by
  classical
  by_contra ne; apply h; unfold levelDual; apply Finset.sum_eq_zero; intro n _; apply if_neg; rintro rfl; exact ne (tdi_threshold M k J opt n)

private abbrev TdiRow (S : Type*) := (Finset S ⊕ Finset S) ⊕ S
private def onJ {S : Type*} [DecidableEq S] (J : Finset S) (e : S) : ℝ := if e ∈ J then 1 else 0
private lemma tdi_point {S : Type*} [Fintype S] [DecidableEq S] (J : Finset S) (i : TdiRow S) : (∑ e, (system87Matrix i e : ℝ) * onJ J e) = i.elim (Sum.elim (fun T => ((T ∩ J).card : ℝ)) (fun T => ((T ∩ J).card : ℝ))) (fun e => -onJ J e) := by
  classical
  have move (P : Prop) [Decidable P] (a b : ℚ) : ((if P then a else b : ℚ) : ℝ) = if P then (a : ℝ) else (b : ℝ) := by split_ifs <;> rfl
  rcases i with (T|T)|e
  · simp [system87Matrix,onJ,move,Finset.inter_comm]
  · simp [system87Matrix,onJ,move,Finset.inter_comm]
  · simp [system87Matrix,move,ite_mul]
private noncomputable def makeDual {S : Type*} [Fintype S] [DecidableEq S] (u v : S → ℤ) : TdiRow S → ℤ := Sum.elim (Sum.elim (levelDual u) (levelDual v)) (fun e => ((-u e).toNat : ℤ) + (-v e).toNat)
private lemma tdi_coef {S : Type*} [Fintype S] [DecidableEq S] (u v : S → ℤ) (e : S) : (∑ i : TdiRow S, (makeDual u v i : ℝ) * (system87Matrix i e : ℝ)) = ((u e + v e : ℤ) : ℝ) := by
  classical
  have cover (k : S → ℤ) : (∑ A : Finset S, (levelDual k A : ℝ) * (if e ∈ A then 1 else 0)) = (k e).toNat := by exact_mod_cast level_cover k e
  simp only [Fintype.sum_sum_type,makeDual,Sum.elim_inl,Sum.elim_inr,system87Matrix]
  push_cast
  have move (P : Prop) [Decidable P] (a b : ℚ) : ((if P then a else b : ℚ) : ℝ) = if P then (a : ℝ) else (b : ℝ) := by split_ifs <;> rfl
  simp only [move,Rat.cast_neg,Rat.cast_one,Rat.cast_zero]
  rw [cover,cover]
  simp [mul_ite,Finset.sum_ite_eq]; norm_cast; omega
private lemma rank_bound69 {S : Type*} [Fintype S] [DecidableEq S] (M : FinMatroid S) (J T : Finset S) (hi : M.Indep J) : (T ∩ J).card ≤ rank M T := by
  classical
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_left,M.indep_subset _ _ Finset.inter_subset_right hi⟩)
private lemma tdi_dual {S : Type*} [Fintype S] [DecidableEq S] (M N : FinMatroid S) (J : Finset S) (u v w : S → ℤ) (opt : IsWeightOptimal M (fun e => (u e : ℝ)) J) (opt' : IsWeightOptimal N (fun e => (v e : ℝ)) J) (spl : ∀ e, u e + v e = w e) : ∃ y : TdiRow S → ℤ, 0 ≤ y ∧ (∀ j, ∑ i, (y i : ℝ) * (system87Matrix i j : ℝ) = w j) ∧ ∀ y' : TdiRow S → ℝ, 0 ≤ y' → (∀ j, ∑ i, y' i * (system87Matrix i j : ℝ) = w j) → ∑ i, (y i : ℝ) * (system87Rhs M N i : ℝ) ≤ ∑ i, y' i * (system87Rhs M N i : ℝ) := by
  classical
  let y := makeDual u v
  have cf (e : S) : ∑ i, (y i : ℝ)*(system87Matrix i e : ℝ) = w e := (tdi_coef u v e).trans (congrArg (fun k : ℤ => (k : ℝ)) (spl e))
  have pos : 0 ≤ y := by rintro ((T|T)|e); exact level_pos u _; exact level_pos v _; change 0 ≤ ((_ : ℕ) : ℤ) + ((_ : ℕ) : ℤ); positivity
  let lhs (i : TdiRow S) := ∑ e, (system87Matrix i e : ℝ)*onJ J e
  have valid (i) : lhs i ≤ (system87Rhs M N i : ℝ) := by
    dsimp only [lhs]; rw [tdi_point]; rcases i with (T|T)|e
    · simpa [system87Rhs] using (Nat.cast_le.mpr (rank_bound69 M J T opt.1) : ((T ∩ J).card : ℝ) ≤ rank M T)
    · simpa [system87Rhs] using (Nat.cast_le.mpr (rank_bound69 N J T opt'.1) : ((T ∩ J).card : ℝ) ≤ rank N T)
    · simp [system87Rhs,onJ]; split_ifs <;> norm_num
  have tight (i) : (y i : ℝ) * (system87Rhs M N i : ℝ) = (y i : ℝ)*lhs i := by
    by_cases hy : y i = 0; simp [hy]
    congr 1; dsimp only [lhs]; rw [tdi_point]; rcases i with (T|T)|e
    · simp [system87Rhs,level_tight M u J opt T hy]
    · simp [system87Rhs,level_tight N v J opt' T hy]
    · have out : e ∉ J := by intro he; apply hy; change ((-u e).toNat : ℤ) + (-v e).toNat = 0; have := tdi_nonneg M u J opt e he; have := tdi_nonneg N v J opt' e he; omega
      simp [onJ,system87Rhs,out]
  have obj (z : TdiRow S → ℝ) (hz : ∀ e, ∑ i, z i*(system87Matrix i e : ℝ) = w e) : (∑ i, z i * lhs i) = ∑ e, (w e : ℝ)*onJ J e := by
    simp only [lhs,Finset.mul_sum,← mul_assoc]; rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul,hz]
  refine ⟨y,pos,cf,fun z hp hz => ?_⟩
  simp_rw [tight]; rw [obj _ cf,← obj z hz]; exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (valid i) (hp i)

theorem solution {S : Type*} [Fintype S] [DecidableEq S] (M₁ M₂ : FinMatroid S) :
    IsTDI (system87Matrix (S := S)) (system87Rhs M₁ M₂) := by
  classical
  intro w _ _
  obtain ⟨J,c,d,_,_,split,oc,od⟩ := CombOpt.MatroidIntersectionPolytope.corollary_8_22 M₁ M₂ (fun e => (w e : ℝ))
  apply tdi_dual M₁ M₂ J (fun e => ⌊c e⌋) (fun e => ⌈d e⌉) w
  · exact preserve_opt M₁ c J oc (fun r => (⌊r⌋ : ℤ)) (fun _ _ h => Int.cast_le.mpr (Int.floor_le_floor h)) (by simp)
  · exact preserve_opt M₂ d J od (fun r => (⌈r⌉ : ℤ)) (fun _ _ h => Int.cast_le.mpr (Int.ceil_le_ceil h)) (by simp)
  · intro e
    have h : (w e : ℝ) = c e + d e := congrFun split e
    have lo := Int.floor_le (c e)
    have hi := Int.lt_floor_add_one (c e)
    have left := Int.le_ceil (d e)
    have right := Int.ceil_lt_add_one (d e)
    have h₁ : ⌊c e⌋ + ⌈d e⌉ < w e + 1 := by exact_mod_cast (by linarith : (⌊c e⌋ : ℝ) + (⌈d e⌉ : ℝ) < (w e : ℝ) + 1)
    have h₂ : w e < ⌊c e⌋ + ⌈d e⌉ + 1 := by exact_mod_cast (by linarith : (w e : ℝ) < (⌊c e⌋ : ℝ) + (⌈d e⌉ : ℝ) + 1)
    omega
