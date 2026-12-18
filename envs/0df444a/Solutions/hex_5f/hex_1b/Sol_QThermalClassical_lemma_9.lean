-- Prove2me | solution 1 for QThermalClassical.lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T02:58:30.081571+00:00
-- url     : https://prove2.me/submissions/61722ff8-321d-4f9d-8746-bcd05f5d5b54

import Mathlib
import Definitions.hex_75.hex_04.Def_QThermalClassical_ham
import Definitions.hex_bd.hex_a6.Def_QThermalClassical_IsLongRangePauli
import Definitions.hex_56.hex_5c.Def_QThermalClassical_restrictTouching
import Definitions.hex_73.hex_1b.Def_QThermalClassical_propagator
import Definitions.hex_66.hex_84.Def_QThermalClassical_IsConnectedSeq
import Definitions.hex_e1.hex_d2.Def_QThermalClassical_IsPauliProd
import Definitions.hex_9e.hex_e1.Def_QThermalClassical_Sampler

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false

open QThermalClassical
open scoped Matrix ComplexOrder MatrixOrder

namespace T35

section Generic

variable {Q : Type} [Fintype Q] [DecidableEq Q]

lemma tensorOp_mul (M N : Q → Matrix Bool Bool ℂ) :
    tensorOp M * tensorOp N = tensorOp (fun q => M q * N q) := by
  ext a b
  simp only [tensorOp, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.prod_mul_distrib]

lemma tensorOp_one : tensorOp (fun _ : Q => (1 : Matrix Bool Bool ℂ)) = 1 := by
  ext a b
  simp only [tensorOp, Matrix.of_apply, Matrix.one_apply]
  by_cases h : a = b
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨q, hq⟩ : ∃ q, a q ≠ b q := by
      by_contra hc
      exact h (funext fun q => by_contra fun hq => hc ⟨q, hq⟩)
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by rw [if_neg hq])

lemma tensorOp_smul (c : Q → ℂ) (M : Q → Matrix Bool Bool ℂ) :
    tensorOp (fun q => c q • M q) = (∏ q, c q) • tensorOp M := by
  ext a b
  simp only [tensorOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

lemma trace_tensorOp (M : Q → Matrix Bool Bool ℂ) :
    (tensorOp M).trace = ∏ q, (M q).trace := by
  simp only [Matrix.trace, Matrix.diag, tensorOp, Matrix.of_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

lemma tensorOp_conjTranspose (M : Q → Matrix Bool Bool ℂ) :
    (tensorOp M)ᴴ = tensorOp (fun q => (M q)ᴴ) := by
  ext a b
  simp only [tensorOp, Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [star_prod]

/-- The commutation sign of two single-qubit Paulis. -/
def sgn (a b : Fin 4) : ℂ := if a = 0 ∨ b = 0 ∨ a = b then 1 else -1

lemma pauli1_comm (a b : Fin 4) : pauli1 a * pauli1 b = sgn a b • (pauli1 b * pauli1 a) := by
  ext i j
  fin_cases a <;> fin_cases b <;> cases i <;> cases j <;>
    simp [pauli1, sgn, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ,
      Matrix.mul_apply, Fintype.sum_bool]

lemma pauli1_sq (a : Fin 4) : pauli1 a * pauli1 a = 1 := by
  ext i j
  fin_cases a <;> cases i <;> cases j <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ,
      Matrix.mul_apply, Fintype.sum_bool]

lemma pauli1_herm (a : Fin 4) : (pauli1 a)ᴴ = pauli1 a := by
  ext i j
  fin_cases a <;> cases i <;> cases j <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ]

lemma pauliOp_mul_comm (P P' : PauliWord Q) :
    pauliOp P * pauliOp P' = (∏ q, sgn (P q) (P' q)) • (pauliOp P' * pauliOp P) := by
  unfold pauliOp
  rw [tensorOp_mul, tensorOp_mul, ← tensorOp_smul]
  congr 1
  funext q
  exact pauli1_comm _ _

lemma pauliOp_sq (P : PauliWord Q) : pauliOp P * pauliOp P = 1 := by
  unfold pauliOp
  rw [tensorOp_mul]
  simp only [pauli1_sq]
  exact tensorOp_one

lemma pauliOp_herm (P : PauliWord Q) : (pauliOp P)ᴴ = pauliOp P := by
  unfold pauliOp
  rw [tensorOp_conjTranspose]
  simp only [pauli1_herm]

lemma pauliOp_commute (P P' : PauliWord Q) (h : ∀ q, sgn (P q) (P' q) = 1) :
    Commute (pauliOp P) (pauliOp P') := by
  unfold Commute SemiconjBy
  rw [pauliOp_mul_comm]
  simp [h]

lemma pauliOp_anticomm (P P' : PauliWord Q) (q₀ : Q) (h0 : sgn (P q₀) (P' q₀) = -1)
    (h : ∀ q, q ≠ q₀ → sgn (P q) (P' q) = 1) :
    pauliOp P * pauliOp P' = -(pauliOp P' * pauliOp P) := by
  rw [pauliOp_mul_comm, Finset.prod_eq_single q₀ (fun q _ hq => h q hq) (by simp), h0, neg_one_smul]

lemma sgn_zero_left (b : Fin 4) : sgn 0 b = 1 := by simp [sgn]
lemma sgn_zero_right (a : Fin 4) : sgn a 0 = 1 := by simp [sgn]
lemma sgn_self (a : Fin 4) : sgn a a = 1 := by simp [sgn]

end Generic
end T35

namespace T35

section MoreGeneric

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma commute_exp {A X : Matrix ι ι ℂ} (h : Commute A X) : Commute A (NormedSpace.exp X) :=
  open scoped Matrix.Norms.Operator in h.exp_right

lemma exp_mul_exp_neg (X : Matrix ι ι ℂ) : NormedSpace.exp X * NormedSpace.exp (-X) = 1 := by
  rw [← Matrix.exp_add_of_commute X (-X) ((Commute.refl X).neg_right), add_neg_cancel,
    NormedSpace.exp_zero]

end MoreGeneric

end T35

namespace L8

variable {ι : Type} [Fintype ι] [DecidableEq ι]

set_option backward.isDefEq.respectTransparency false in
lemma exp_hasSum (X : Matrix ι ι ℂ) :
    HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • X ^ n) (NormedSpace.exp X) :=
  open scoped Matrix.Norms.Operator in NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) X

lemma hasSum_scalar_prod {x y : ℕ → ℂ} {X Y : ℂ} (hx : HasSum x X) (hy : HasSum y Y) :
    HasSum (fun t : ℕ × ℕ => x t.1 * y t.2) (X * Y) :=
  hx.mul hy (summable_mul_of_summable_norm (summable_norm_iff.mpr hx.summable)
    (summable_norm_iff.mpr hy.summable))

lemma hasSum_mat_prod {a b : ℕ → Matrix ι ι ℂ} {A B : Matrix ι ι ℂ}
    (ha : HasSum a A) (hb : HasSum b B) : HasSum (fun t : ℕ × ℕ => a t.1 * b t.2) (A * B) := by
  refine Pi.hasSum.mpr fun i => Pi.hasSum.mpr fun j => ?_
  have h := hasSum_sum (s := Finset.univ) (f := fun k (t : ℕ × ℕ) => a t.1 i k * b t.2 k j)
    (a := fun k => A i k * B k j)
    (fun k _ => hasSum_scalar_prod (x := fun t => a t i k) (y := fun t => b t k j)
      (Pi.hasSum.mp (Pi.hasSum.mp ha i) k) (Pi.hasSum.mp (Pi.hasSum.mp hb k) j))
  simpa only [Matrix.mul_apply] using h

section Q
variable {Q : Type} [Fintype Q] [DecidableEq Q]

lemma fSeq_eq (H H' : Op Q) (t : ℕ) :
    fSeq H H' t = ∑ m ∈ Finset.range (t + 1),
      ((t.choose m : ℕ) : ℂ) • ((-H) ^ m * (H - H') ^ (t - m)) := by
  have hL : ∀ t, fSeq H H' t =
      ((LinearMap.mulLeft ℂ (-H) + LinearMap.mulRight ℂ (H - H')) ^ t) (1 : Op Q) := by
    intro t
    induction t with
    | zero => simp [fSeq]
    | succ t ih =>
      rw [pow_succ', Module.End.mul_apply, ← ih]
      simp only [fSeq, LinearMap.add_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
      noncomm_ring
  rw [hL, (LinearMap.commute_mulLeft_right (-H) (H - H')).add_pow, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, LinearMap.pow_mulLeft, LinearMap.pow_mulRight]
  simp only [LinearMap.mulLeft_apply, LinearMap.mulRight_apply, Module.End.natCast_apply,
    Matrix.one_mul]
  rw [← Nat.cast_smul_eq_nsmul ℂ, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]

lemma term_eq (H H' : Op Q) (β : ℝ) (t m : ℕ) (hmt : m ≤ t) :
    (β ^ t / (t.factorial : ℝ)) • (((t.choose m : ℕ) : ℂ) • ((-H) ^ m * (H - H') ^ (t - m))) =
      ((m.factorial : ℂ)⁻¹ • (((β : ℝ) : ℂ) • (-H)) ^ m) *
        (((t - m).factorial : ℂ)⁻¹ • (((β : ℝ) : ℂ) • (H - H')) ^ (t - m)) := by
  rw [smul_pow, smul_pow, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, smul_smul, smul_smul, ← Complex.coe_smul, smul_smul]
  congr 1
  have hc := Nat.choose_mul_factorial_mul_factorial hmt
  have hf1 : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hf2 : ((t - m).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (t - m)
  have hf3 : (t.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero t
  have hc' : ((t.choose m : ℕ) : ℂ) * (m.factorial : ℂ) * ((t - m).factorial : ℂ) = (t.factorial : ℂ) := by
    exact_mod_cast hc
  have hpow : ((β : ℝ) : ℂ) ^ m * ((β : ℝ) : ℂ) ^ (t - m) = ((β : ℝ) : ℂ) ^ t := by
    rw [← pow_add, Nat.add_sub_cancel' hmt]
  push_cast
  field_simp
  rw [← hc', ← hpow]
  ring

lemma part1 (H H' : Op Q) (β : ℝ) :
    HasSum (fun t : ℕ => (β ^ t / (t.factorial : ℝ)) • fSeq H H' t)
      (NormedSpace.exp (((-β : ℝ) : ℂ) • H) * NormedSpace.exp (((β : ℝ) : ℂ) • (H - H'))) := by
  have hA := exp_hasSum (((β : ℝ) : ℂ) • (-H))
  have hB := exp_hasSum (((β : ℝ) : ℂ) • (H - H'))
  set fa : ℕ → Op Q := fun n => ((n.factorial : ℂ)⁻¹) • (((β : ℝ) : ℂ) • (-H)) ^ n with hfa
  set fb : ℕ → Op Q := fun n => ((n.factorial : ℂ)⁻¹) • (((β : ℝ) : ℂ) • (H - H')) ^ n with hfb
  have hprod : HasSum (fun t : ℕ × ℕ => fa t.1 * fb t.2) _ := hasSum_mat_prod (a := fa) (b := fb) hA hB
  have hsum := summable_sum_mul_range_of_summable_mul (f := fa) (g := fb) hprod.summable
  have heq := Summable.tsum_mul_tsum_eq_tsum_sum_range (f := fa) (g := fb) hA.summable hB.summable
    hprod.summable
  rw [hA.tsum_eq, hB.tsum_eq] at heq
  have h := hsum.hasSum
  rw [← heq] at h
  have hneg : ((-β : ℝ) : ℂ) • H = ((β : ℝ) : ℂ) • (-H) := by
    rw [Complex.ofReal_neg, neg_smul, smul_neg]
  rw [hneg]
  have hfun : (fun t : ℕ => (β ^ t / (t.factorial : ℝ)) • fSeq H H' t) = fun t =>
      ∑ m ∈ Finset.range (t + 1), ((m.factorial : ℂ)⁻¹ • (((β : ℝ) : ℂ) • (-H)) ^ m) *
        (((t - m).factorial : ℂ)⁻¹ • (((β : ℝ) : ℂ) • (H - H')) ^ (t - m)) := by
    funext t
    rw [fSeq_eq, Finset.smul_sum]
    exact Finset.sum_congr rfl fun m hm =>
      term_eq H H' β t m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
  rw [hfun]
  exact h

end Q

end L8

namespace L8

section P2

variable {Q : Type} [Fintype Q] [DecidableEq Q]

open T35

lemma sgn_pm (a b : Fin 4) : sgn a b = 1 ∨ sgn a b = -1 := by
  unfold sgn; split_ifs <;> simp

lemma prod_sgn_pm (P P' : PauliWord Q) : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
    (∏ q, sgn (P q) (P' q)) = ((e : ℝ) : ℂ) ∧
    ((∀ q, P q = 0 ∨ P' q = 0) → e = 1) := by
  have h : (∏ q, sgn (P q) (P' q)) = 1 ∨ (∏ q, sgn (P q) (P' q)) = -1 := by
    apply Finset.prod_induction _ (fun x => x = 1 ∨ x = -1)
    · rintro a b (ha | ha) (hb | hb) <;> simp [ha, hb]
    · left; rfl
    · intro q _; exact sgn_pm _ _
  rcases h with h | h
  · exact ⟨1, Or.inl rfl, by rw [h]; simp, fun _ => rfl⟩
  · refine ⟨-1, Or.inr rfl, by rw [h]; simp, fun hd => ?_⟩
    have h1 : (∏ q, sgn (P q) (P' q)) = 1 := by
      refine Finset.prod_eq_one fun q _ => ?_
      rcases hd q with h0 | h0 <;> simp [sgn, h0]
    rw [h] at h1; norm_num at h1

lemma wordsSupport_cons (w : PauliWord Q) (L : List (PauliWord Q)) :
    wordsSupport (w :: L) = pauliSupport w ∪ wordsSupport L := by
  simp [wordsSupport, List.toFinset_cons, Finset.biUnion_insert]

lemma wordsSupport_append_single (L : List (PauliWord Q)) (P : PauliWord Q) :
    wordsSupport (L ++ [P]) = wordsSupport L ∪ pauliSupport P := by
  simp [wordsSupport, List.toFinset_append, Finset.biUnion_union, Finset.union_comm]

lemma wordsSupport_perm {L L' : List (PauliWord Q)} (h : L.Perm L') :
    wordsSupport L = wordsSupport L' := by
  simp [wordsSupport, List.toFinset_eq_of_perm _ _ h]

lemma listProd_sign (L : List (PauliWord Q)) (P : PauliWord Q) :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ listProd L * pauliOp P = ((e : ℝ) : ℂ) • (pauliOp P * listProd L) ∧
      ((wordsSupport L ∩ pauliSupport P) = ∅ → e = 1) := by
  induction L with
  | nil => exact ⟨1, Or.inl rfl, by simp [listProd], fun _ => rfl⟩
  | cons w L ih =>
    obtain ⟨e, he, hcomm, hdisj⟩ := ih
    obtain ⟨e', he', hsgn, hdisj'⟩ := prod_sgn_pm w P
    refine ⟨e' * e, ?_, ?_, ?_⟩
    · rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> norm_num
    · show pauliOp w * listProd L * pauliOp P =
        (((e' * e : ℝ)) : ℂ) • (pauliOp P * (pauliOp w * listProd L))
      rw [Matrix.mul_assoc, hcomm, Matrix.mul_smul, ← Matrix.mul_assoc, pauliOp_mul_comm, hsgn,
        Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
      push_cast; ring_nf
    · intro h
      rw [wordsSupport_cons, Finset.union_inter_distrib_right, Finset.union_eq_empty] at h
      have h1 := hdisj h.2
      have h2 : e' = 1 := hdisj' fun q => by
        by_contra hq
        push_neg at hq
        have : q ∈ pauliSupport w ∩ pauliSupport P := by
          simp [pauliSupport, hq.1, hq.2]
        rw [h.1] at this; simp at this
      rw [h1, h2]; norm_num

lemma conn_append (c : PauliWord Q → ℝ) (K : Finset Q) (b : List (PauliWord Q)) (P : PauliWord Q)
    (hb : IsConnectedSeq c K b) (hP : c P ≠ 0)
    (hmeet : (pauliSupport P ∩ (K ∪ wordsSupport b)).Nonempty) :
    IsConnectedSeq c K (b ++ [P]) := by
  refine ⟨fun R hR => ?_, fun j hj => ?_⟩
  · rcases List.mem_append.mp hR with hR | hR
    · exact hb.1 R hR
    · rw [List.mem_singleton.mp hR]; exact hP
  · rw [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hj'
    · rw [List.getElem_append_left hj', List.take_append_of_le_length hj'.le]
      exact hb.2 j hj'
    · subst hj'
      rw [List.getElem_append_right (le_refl _), List.take_left' rfl]
      simpa using hmeet

lemma sum_meet (s k : ℝ) (c : PauliWord Q → ℝ) (hc : IsLongRangePauli s k c) (W : Finset Q) :
    ∑ P ∈ Finset.univ.filter (fun P => c P ≠ 0 ∧ (pauliSupport P ∩ W).Nonempty), |c P| ≤
      (W.card : ℝ) * s := by
  calc ∑ P ∈ Finset.univ.filter (fun P => c P ≠ 0 ∧ (pauliSupport P ∩ W).Nonempty), |c P|
      ≤ ∑ P ∈ Finset.univ.filter (fun P => c P ≠ 0 ∧ (pauliSupport P ∩ W).Nonempty),
          ∑ x ∈ W, if x ∈ pauliSupport P then |c P| else 0 := by
        refine Finset.sum_le_sum fun P hP => ?_
        obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hP).2.2
        rw [Finset.mem_inter] at hx
        calc |c P| = if x ∈ pauliSupport P then |c P| else 0 := by rw [if_pos hx.1]
          _ ≤ ∑ x ∈ W, if x ∈ pauliSupport P then |c P| else 0 :=
            Finset.single_le_sum (f := fun x => if x ∈ pauliSupport P then |c P| else 0)
              (fun y _ => by split_ifs <;> simp) hx.2
    _ ≤ ∑ P : PauliWord Q, ∑ x ∈ W, if x ∈ pauliSupport P then |c P| else 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun P _ _ => Finset.sum_nonneg fun x _ => by split_ifs <;> simp)
    _ = ∑ x ∈ W, ∑ P ∈ Finset.univ.filter (fun P : PauliWord Q => x ∈ pauliSupport P), |c P| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_filter]
    _ ≤ ∑ _x ∈ W, s := Finset.sum_le_sum fun x _ => hc.2.2 x
    _ = (W.card : ℝ) * s := by rw [Finset.sum_const, nsmul_eq_mul]

end P2

end L8

namespace L8

section P3

variable {Q : Type} [Fintype Q] [DecidableEq Q]

open T35

/-- An expansion of `f_t` into connected sequences. -/
def RepProp (c : PauliWord Q → ℝ) (K : Finset Q) (k : ℝ) (t : ℕ) (B : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (μ : ι → ℝ) (b L : ι → List (PauliWord Q)),
    (∀ j, IsConnectedSeq c K (b j) ∧ (b j).length = t ∧ (L j).Perm (b j) ∧
      ((wordsSupport (b j)).card : ℝ) ≤ k * t) ∧
    fSeq (ham c) (ham (touching c K)) t = ∑ j, ((μ j : ℝ) : ℂ) • listProd (L j) ∧
    ∑ j, |μ j| ≤ B

lemma rep_zero (c : PauliWord Q → ℝ) (K : Finset Q) (k : ℝ) : RepProp c K k 0 1 := by
  refine ⟨Unit, inferInstance, fun _ => 1, fun _ => [], fun _ => [], fun _ => ⟨⟨by simp, by simp⟩,
    rfl, List.Perm.refl _, by simp [wordsSupport]⟩, ?_, by simp⟩
  simp [fSeq, listProd]

lemma rep_succ (s k : ℝ) (hs : 0 < s) (hk : 0 < k) (c : PauliWord Q → ℝ)
    (hc : IsLongRangePauli s k c) (K : Finset Q) (hK : (K.card : ℝ) ≤ k) (t : ℕ) (B : ℝ)
    (h : RepProp c K k t B) : RepProp c K k (t + 1) (B * (k * s + 2 * k * s * t)) := by
  classical
  obtain ⟨ι, hι, μ, b, L, hb, hf, hμ⟩ := h
  let A : ι → Finset (PauliWord Q) := fun j =>
    Finset.univ.filter (fun P => c P ≠ 0 ∧ (pauliSupport P ∩ wordsSupport (b j)).Nonempty)
  let Bs : Finset (PauliWord Q) :=
    Finset.univ.filter (fun P => c P ≠ 0 ∧ (pauliSupport P ∩ K).Nonempty)
  let e : ι → PauliWord Q → ℝ := fun j P => Classical.choose (listProd_sign (L j) P)
  have he : ∀ j P, (e j P = 1 ∨ e j P = -1) ∧
      listProd (L j) * pauliOp P = ((e j P : ℝ) : ℂ) • (pauliOp P * listProd (L j)) ∧
      ((wordsSupport (L j) ∩ pauliSupport P) = ∅ → e j P = 1) :=
    fun j P => Classical.choose_spec (listProd_sign (L j) P)
  let ι' := (Σ j : ι, {P // P ∈ A j}) ⊕ (ι × {P // P ∈ Bs})
  let μ' : ι' → ℝ := fun x => match x with
    | Sum.inl ⟨j, P⟩ => -(1 - e j P.1) * c P.1 * μ j
    | Sum.inr (j, P) => -c P.1 * μ j
  let b' : ι' → List (PauliWord Q) := fun x => match x with
    | Sum.inl ⟨j, P⟩ => b j ++ [P.1]
    | Sum.inr (j, P) => b j ++ [P.1]
  let L' : ι' → List (PauliWord Q) := fun x => match x with
    | Sum.inl ⟨j, P⟩ => P.1 :: L j
    | Sum.inr (j, P) => L j ++ [P.1]
  have hsuppP : ∀ P, c P ≠ 0 → ((pauliSupport P).card : ℝ) ≤ k := fun P hP => hc.2.1 P hP
  have hcard : ∀ j P, c P ≠ 0 → ((wordsSupport (b j ++ [P])).card : ℝ) ≤ k * ((t + 1 : ℕ) : ℝ) := by
    intro j P hP
    rw [wordsSupport_append_single]
    have h1 := Finset.card_union_le (wordsSupport (b j)) (pauliSupport P)
    have h2 := (hb j).2.2.2
    have h3 := hsuppP P hP
    have h1' : ((wordsSupport (b j) ∪ pauliSupport P).card : ℝ) ≤
        ((wordsSupport (b j)).card : ℝ) + ((pauliSupport P).card : ℝ) := by exact_mod_cast h1
    push_cast; nlinarith
  refine ⟨ι', inferInstance, μ', b', L', ?_, ?_, ?_⟩
  · -- structural conditions
    rintro (⟨j, P, hP⟩ | ⟨j, P, hP⟩)
    · have hP' := (Finset.mem_filter.mp hP).2
      refine ⟨conn_append c K (b j) P (hb j).1 hP'.1 ?_, ?_, ?_, hcard j P hP'.1⟩
      · obtain ⟨x, hx⟩ := hP'.2
        rw [Finset.mem_inter] at hx
        exact ⟨x, Finset.mem_inter.mpr ⟨hx.1, Finset.mem_union_right _ hx.2⟩⟩
      · simp [b', (hb j).2.1]
      · exact ((hb j).2.2.1.cons P).trans (List.perm_append_singleton P (b j)).symm
    · have hP' := (Finset.mem_filter.mp hP).2
      refine ⟨conn_append c K (b j) P (hb j).1 hP'.1 ?_, ?_, ?_, hcard j P hP'.1⟩
      · obtain ⟨x, hx⟩ := hP'.2
        rw [Finset.mem_inter] at hx
        exact ⟨x, Finset.mem_inter.mpr ⟨hx.1, Finset.mem_union_left _ hx.2⟩⟩
      · simp [b', (hb j).2.1]
      · exact (hb j).2.2.1.append_right [P]
  · -- the operator identity
    have hstep : fSeq (ham c) (ham (touching c K)) (t + 1) =
        ∑ j, ((μ j : ℝ) : ℂ) • (-(ham c * listProd (L j) - listProd (L j) * ham c) -
          listProd (L j) * ham (touching c K)) := by
      show -(ham c * fSeq (ham c) (ham (touching c K)) t - fSeq (ham c) (ham (touching c K)) t * ham c) -
        fSeq (ham c) (ham (touching c K)) t * ham (touching c K) = _
      rw [hf]
      simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, ← Finset.sum_sub_distrib,
        smul_sub, smul_neg, ← Finset.sum_neg_distrib]
    have hcomm : ∀ j, ham c * listProd (L j) - listProd (L j) * ham c =
        ∑ P ∈ A j, ((((1 - e j P) * c P : ℝ)) : ℂ) • listProd (P :: L j) := by
      intro j
      unfold ham
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      have hpt : ∀ P : PauliWord Q, ((c P : ℝ) : ℂ) • pauliOp P * listProd (L j) -
          listProd (L j) * (((c P : ℝ) : ℂ) • pauliOp P) =
          ((((1 - e j P) * c P : ℝ)) : ℂ) • listProd (P :: L j) := by
        intro P
        rw [Matrix.smul_mul, Matrix.mul_smul, (he j P).2.1]
        show _ = ((((1 - e j P) * c P : ℝ)) : ℂ) • (pauliOp P * listProd (L j))
        rw [smul_smul, ← sub_smul]
        congr 1
        push_cast; ring
      rw [Finset.sum_congr rfl fun P _ => hpt P]
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro P _ hP
      have hP' : ¬ (c P ≠ 0 ∧ (pauliSupport P ∩ wordsSupport (b j)).Nonempty) := by
        intro h; exact hP (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      by_cases hc0 : c P = 0
      · simp [hc0]
      · have hdis : wordsSupport (L j) ∩ pauliSupport P = ∅ := by
          rw [wordsSupport_perm (hb j).2.2.1, Finset.inter_comm]
          by_contra hne
          exact hP' ⟨hc0, Finset.nonempty_iff_ne_empty.mpr hne⟩
        rw [(he j P).2.2 hdis]
        simp
    have htouch : ∀ j, listProd (L j) * ham (touching c K) =
        ∑ P ∈ Bs, ((c P : ℝ) : ℂ) • listProd (L j ++ [P]) := by
      intro j
      unfold ham
      rw [Finset.mul_sum]
      have hpt : ∀ P : PauliWord Q, listProd (L j) * (((touching c K P : ℝ) : ℂ) • pauliOp P) =
          ((touching c K P : ℝ) : ℂ) • listProd (L j ++ [P]) := by
        intro P
        rw [Matrix.mul_smul]
        congr 1
        simp [listProd, List.map_append, List.prod_append]
      rw [Finset.sum_congr rfl fun P _ => hpt P]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ Bs)]
      · refine Finset.sum_congr rfl fun P hP => ?_
        have hP' := (Finset.mem_filter.mp hP).2
        unfold touching
        rw [if_pos hP'.2]
      · intro P _ hP
        have hP' : ¬ (c P ≠ 0 ∧ (pauliSupport P ∩ K).Nonempty) := by
          intro h; exact hP (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        unfold touching
        by_cases hc0 : c P = 0
        · simp [hc0]
        · have : ¬ (pauliSupport P ∩ K).Nonempty := fun h => hP' ⟨hc0, h⟩
          simp [this]
    rw [hstep]
    simp only [hcomm, htouch]
    rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_sub, smul_neg, Finset.smul_sum, Finset.smul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · rw [← Finset.sum_coe_sort (A j)]
      refine Finset.sum_congr rfl fun P _ => ?_
      simp only [μ', L', smul_smul]
      rw [← neg_smul]; congr 1; push_cast; ring
    · try rw [← Finset.sum_coe_sort Bs]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun P _ => ?_
      simp only [μ', L', smul_smul]
      rw [← neg_smul]; congr 1; push_cast; ring
  · -- the coefficient bound
    rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    have hbound : ∀ j, (∑ P : {P // P ∈ A j}, |μ' (Sum.inl ⟨j, P⟩)|) +
        ∑ P : {P // P ∈ Bs}, |μ' (Sum.inr (j, P))| ≤ |μ j| * (k * s + 2 * k * s * t) := by
      intro j
      have hA : ∑ P : {P // P ∈ A j}, |μ' (Sum.inl ⟨j, P⟩)| ≤ |μ j| * (2 * (k * t * s)) := by
        calc ∑ P : {P // P ∈ A j}, |μ' (Sum.inl ⟨j, P⟩)|
            ≤ ∑ P : {P // P ∈ A j}, 2 * |c P.1| * |μ j| := by
              refine Finset.sum_le_sum fun P _ => ?_
              simp only [μ', abs_mul, abs_neg]
              have : |1 - e j P.1| ≤ 2 := by
                rcases (he j P.1).1 with h1 | h1 <;> rw [h1] <;> norm_num
              have h0 : 0 ≤ |c P.1| * |μ j| := by positivity
              nlinarith [abs_nonneg (c P.1), abs_nonneg (μ j)]
          _ = |μ j| * (2 * ∑ P ∈ A j, |c P|) := by
              rw [Finset.sum_coe_sort (A j) (fun P => 2 * |c P| * |μ j|), Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun P _ => by ring
          _ ≤ |μ j| * (2 * (k * t * s)) := by
              have h1 := sum_meet s k c hc (wordsSupport (b j))
              have h2 := (hb j).2.2.2
              have h3 : ((wordsSupport (b j)).card : ℝ) * s ≤ k * t * s :=
                mul_le_mul_of_nonneg_right h2 hs.le
              have h4 : 0 ≤ |μ j| := abs_nonneg _
              nlinarith
      have hB : ∑ P : {P // P ∈ Bs}, |μ' (Sum.inr (j, P))| ≤ |μ j| * (k * s) := by
        calc ∑ P : {P // P ∈ Bs}, |μ' (Sum.inr (j, P))|
            = |μ j| * ∑ P ∈ Bs, |c P| := by
              rw [Finset.mul_sum, ← Finset.sum_coe_sort Bs]
              refine Finset.sum_congr rfl fun P _ => ?_
              simp only [μ', abs_mul, abs_neg]; ring
          _ ≤ |μ j| * (k * s) := by
              have h1 := sum_meet s k c hc K
              have h3 : (K.card : ℝ) * s ≤ k * s := mul_le_mul_of_nonneg_right hK hs.le
              have h4 : 0 ≤ |μ j| := abs_nonneg _
              nlinarith
      nlinarith
    calc ∑ j, ((∑ P : {P // P ∈ A j}, |μ' (Sum.inl ⟨j, P⟩)|) + ∑ P : {P // P ∈ Bs}, |μ' (Sum.inr (j, P))|)
        ≤ ∑ j, |μ j| * (k * s + 2 * k * s * t) := Finset.sum_le_sum fun j _ => hbound j
      _ = (∑ j, |μ j|) * (k * s + 2 * k * s * t) := by rw [Finset.sum_mul]
      _ ≤ B * (k * s + 2 * k * s * t) := by
          apply mul_le_mul_of_nonneg_right hμ
          positivity

end P3

end L8

namespace L8

section P4

variable {Q : Type} [Fintype Q] [DecidableEq Q]

lemma rep_mono (c : PauliWord Q → ℝ) (K : Finset Q) (k : ℝ) (t : ℕ) (B B' : ℝ)
    (h : RepProp c K k t B) (hB : B ≤ B') : RepProp c K k t B' := by
  obtain ⟨ι, hι, μ, b, L, hb, hf, hμ⟩ := h
  exact ⟨ι, hι, μ, b, L, hb, hf, hμ.trans hB⟩

lemma rep_all (s k : ℝ) (hs : 0 < s) (hk : 0 < k) (c : PauliWord Q → ℝ)
    (hc : IsLongRangePauli s k c) (K : Finset Q) (hK : (K.card : ℝ) ≤ k) (t : ℕ) :
    RepProp c K k t (∏ i ∈ Finset.Icc 1 t, (k * s + 2 * k * s * i)) := by
  induction t with
  | zero => simpa using rep_zero c K k
  | succ t ih =>
    have h := rep_succ s k hs hk c hc K hK t _ ih
    refine rep_mono c K k (t + 1) _ _ h ?_
    rw [Finset.prod_Icc_succ_top (by omega)]
    have hP : 0 ≤ ∏ i ∈ Finset.Icc 1 t, (k * s + 2 * k * s * (i : ℝ)) :=
      Finset.prod_nonneg fun i _ => by positivity
    apply mul_le_mul_of_nonneg_left _ hP
    push_cast
    have : 0 ≤ k * s := by positivity
    nlinarith

lemma prod_le (k s : ℝ) (hk : 0 < k) (hs : 0 < s) (t : ℕ) :
    ∏ i ∈ Finset.Icc 1 t, (k * s + 2 * k * s * i) ≤ (3 * k * s) ^ t * (t.factorial : ℝ) := by
  calc ∏ i ∈ Finset.Icc 1 t, (k * s + 2 * k * s * (i : ℝ))
      ≤ ∏ i ∈ Finset.Icc 1 t, (3 * k * s * (i : ℝ)) := by
        refine Finset.prod_le_prod (fun i _ => by positivity) (fun i hi => ?_)
        have h1 : (1 : ℝ) ≤ i := by exact_mod_cast (Finset.mem_Icc.mp hi).1
        have : 0 < k * s := by positivity
        nlinarith
    _ = (3 * k * s) ^ t * (t.factorial : ℝ) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
        congr 1
        have h := Finset.prod_Ico_id_eq_factorial t
        have e : Finset.Ico 1 (t + 1) = Finset.Icc 1 t := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
        rw [e] at h
        rw [← h]
        push_cast
        rfl

end P4

end L8


namespace L9

variable {Q : Type} [Fintype Q] [DecidableEq Q]

lemma abs_coef (β : ℝ) (hβ : 0 ≤ β) (t : ℕ) (m M B : ℝ) (hM : 0 ≤ M) (hMB : M ≤ B * (t.factorial : ℝ))
    (hB : 0 ≤ B) :
    |(β ^ t / (t.factorial : ℝ)) * 2 ^ t * (if 0 ≤ m then M else -M)| ≤ (β * 2) ^ t * B := by
  have hf : (0 : ℝ) < t.factorial := by exact_mod_cast Nat.factorial_pos t
  have h1 : |(if 0 ≤ m then M else -M)| = M := by split_ifs <;> simp [abs_of_nonneg hM]
  rw [abs_mul, abs_mul, h1, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  rw [mul_pow, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hf]
  have : β ^ t * 2 ^ t * M ≤ β ^ t * 2 ^ t * (B * t.factorial) :=
    mul_le_mul_of_nonneg_left hMB (by positivity)
  nlinarith

end L9

open QThermalClassical L8 L9 in
theorem solution {Q : Type} [Fintype Q] [DecidableEq Q] (s k : ℝ) (hs : 0 < s) (hk : 0 < k)
    (c : PauliWord Q → ℝ) (hc : IsLongRangePauli s k c) (K : Finset Q)
    (hK : (K.card : ℝ) ≤ k) (hmeet : ∃ P, c P ≠ 0 ∧ (pauliSupport P ∩ K).Nonempty)
    (β : ℝ) (hβ : 0 ≤ β) :
    HasSum (fun t : ℕ => (β ^ t / (t.factorial : ℝ)) • fSeq (ham c) (ham (touching c K)) t)
      (propagator (ham c) (ham (touching c K)) β) ∧
    ∃ σ : Sampler Q,
      (∀ t j, (σ.o t j).C.length = t ∧ 1 ≤ (σ.o t j).C.length ∧
        (∀ a ∈ (σ.o t j).C, c a ≠ 0) ∧ IsPauliProd (σ.o t j).C (σ.o t j).E ∧
        |(σ.o t j).b| ≤ (β * 6 * k * s) ^ (σ.o t j).C.length) ∧
      σ.HasExpect (fun o => 1 + ((o.b : ℝ) : ℂ) • o.E)
        (propagator (ham c) (ham (touching c K)) β) := by
  have hP1 : HasSum (fun t : ℕ => (β ^ t / (t.factorial : ℝ)) • fSeq (ham c) (ham (touching c K)) t)
      (propagator (ham c) (ham (touching c K)) β) := by
    unfold propagator; exact part1 _ _ β
  refine ⟨hP1, ?_⟩
  obtain ⟨P₀, hP₀c, hP₀K⟩ := hmeet
  have hrep : ∀ t : ℕ, ∃ (N : ℕ) (μ : Fin N → ℝ) (bb LL : Fin N → List (PauliWord Q)),
      (∀ j, IsConnectedSeq c K (bb j) ∧ (bb j).length = t ∧ (LL j).Perm (bb j)) ∧
      fSeq (ham c) (ham (touching c K)) t = ∑ j, ((μ j : ℝ) : ℂ) • listProd (LL j) ∧
      ∑ j, |μ j| ≤ (3 * k * s) ^ t * (t.factorial : ℝ) := by
    intro t
    obtain ⟨ι, hι, μ, b, L, hb, hf, hμ⟩ := rep_all s k hs hk c hc K hK t
    let eqv := Fintype.equivFin ι
    refine ⟨Fintype.card ι, fun j => μ (eqv.symm j), fun j => b (eqv.symm j),
      fun j => L (eqv.symm j), fun j => ⟨(hb _).1, (hb _).2.1, (hb _).2.2.1⟩, ?_, ?_⟩
    · rw [hf]; exact (Equiv.sum_comp eqv.symm (fun i => ((μ i : ℝ) : ℂ) • listProd (L i))).symm
    · rw [Equiv.sum_comp eqv.symm (fun i => |μ i|)]; exact hμ.trans (prod_le k s hk hs t)
  choose N μ bb LL hcond hf hμ using hrep
  let M : ℕ → ℝ := fun t => ∑ j, |μ t j|
  have hM0 : ∀ t, 0 ≤ M t := fun t => Finset.sum_nonneg fun j _ => abs_nonneg _
  let qq : (t : ℕ) → Fin (N t + 1) → ℝ := fun t j =>
    if M t = 0 then (if j = 0 then 1 else 0)
    else Fin.cases 0 (fun i => |μ t i| / M t) j
  let coef : (t : ℕ) → Fin (N t) → ℝ := fun t i =>
    (β ^ t / (t.factorial : ℝ)) * 2 ^ t * (if 0 ≤ μ t i then M t else -M t)
  let dummy : ℕ → Outcome Q := fun t =>
    ⟨0, listProd (List.replicate t P₀), List.replicate t P₀⟩
  let oo : (t : ℕ) → Fin (N t + 1) → Outcome Q := fun t j =>
    Fin.cases (dummy t) (fun i => ⟨coef t i, listProd (LL t i), bb t i⟩) j
  let N' : ℕ → ℕ := fun t => match t with
    | 0 => 0
    | t + 1 => N (t + 1) + 1
  let q' : (t : ℕ) → Fin (N' t) → ℝ := fun t => match t with
    | 0 => fun j => j.elim0
    | t + 1 => fun j => qq (t + 1) j
  let o' : (t : ℕ) → Fin (N' t) → Outcome Q := fun t => match t with
    | 0 => fun j => j.elim0
    | t + 1 => fun j => oo (t + 1) j
  let w : ℕ → ℝ := fun t => if t = 0 then 0 else (1 / 2 : ℝ) ^ t
  have hw_nonneg : ∀ t, 0 ≤ w t := fun t => by
    simp only [w]; split_ifs <;> positivity
  have hw_sum : HasSum w 1 := by
    have h := hasSum_geometric_two
    have h0 := hasSum_ite_eq (0 : ℕ) (1 : ℝ)
    have h2 := h.sub h0
    have hv : (2 : ℝ) - 1 = 1 := by norm_num
    rw [hv] at h2
    have hfun : w = fun t => ((1 : ℝ) / 2) ^ t - (if t = 0 then (1 : ℝ) else 0) := by
      funext t
      simp only [w]
      split_ifs with ht
      · subst ht; simp
      · simp
    rw [hfun]
    exact h2
  have hqq_nonneg : ∀ t j, 0 ≤ qq t j := by
    intro t j
    simp only [qq]
    split_ifs
    · norm_num
    · norm_num
    · refine Fin.cases ?_ (fun i => ?_) j
      · simp
      · simp only [Fin.cases_succ]; exact div_nonneg (abs_nonneg _) (hM0 t)
  have hqq_sum : ∀ t, ∑ j, qq t j = 1 := by
    intro t
    simp only [qq]
    by_cases hMt : M t = 0
    · simp only [if_pos hMt]
      rw [Finset.sum_ite_eq' Finset.univ (0 : Fin (N t + 1))]
      simp
    · simp only [if_neg hMt]
      rw [Fin.sum_univ_succ]
      simp only [Fin.cases_zero, Fin.cases_succ, zero_add]
      rw [← Finset.sum_div]
      exact div_self hMt
  have hq_nonneg : ∀ t j, 0 ≤ q' t j := by
    intro t j
    rcases t with _ | t
    · exact j.elim0
    · exact hqq_nonneg (t + 1) j
  have hq_sum : ∀ t, 0 < w t → ∑ j, q' t j = 1 := by
    intro t ht
    rcases t with _ | t
    · simp [w] at ht
    · exact hqq_sum (t + 1)
  have hpt : ∀ t, w t • ∑ j, q' t j • ((1 : Op Q) + (((o' t j).b : ℝ) : ℂ) • (o' t j).E) =
      w t • (1 : Op Q) + (β ^ t / (t.factorial : ℝ)) • fSeq (ham c) (ham (touching c K)) t -
        (if t = 0 then (1 : Op Q) else 0) := by
    intro t
    rcases t with _ | t
    · show w 0 • ∑ j : Fin 0, q' 0 j • ((1 : Op Q) + (((o' 0 j).b : ℝ) : ℂ) • (o' 0 j).E) = _
      simp [w, fSeq]
    · show w (t + 1) • ∑ j : Fin (N (t + 1) + 1), qq (t + 1) j •
          ((1 : Op Q) + (((oo (t + 1) j).b : ℝ) : ℂ) • (oo (t + 1) j).E) = _
      have hw1 : w (t + 1) = (1 / 2 : ℝ) ^ (t + 1) := by simp [w]
      rw [if_neg (Nat.succ_ne_zero t), sub_zero, hw1]
      simp only [smul_add, Finset.sum_add_distrib]
      rw [← Finset.sum_smul, hqq_sum, one_smul]
      congr 1
      rw [Fin.sum_univ_succ]
      simp only [oo, Fin.cases_zero, Fin.cases_succ, dummy, Complex.ofReal_zero, zero_smul, smul_zero,
        zero_add]
      rw [hf (t + 1)]
      by_cases hMt : M (t + 1) = 0
      · have hμ0 : ∀ i, μ (t + 1) i = 0 := by
          intro i
          have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg (μ (t + 1) j))).mp hMt i
            (Finset.mem_univ _)
          exact abs_eq_zero.mp this
        simp only [qq, if_pos hMt, Fin.succ_ne_zero, if_false, zero_smul, Finset.sum_const_zero,
          smul_zero, hμ0, Complex.ofReal_zero]
      · rw [Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [qq, if_neg hMt, Fin.cases_succ, coef]
        have eL : ∀ (a b : ℝ) (X : Op Q), a • (((b : ℝ) : ℂ) • X) = (((a * b : ℝ)) : ℂ) • X := by
          intro a b X; rw [← Complex.coe_smul, smul_smul, ← Complex.ofReal_mul]
        rw [smul_smul, eL, eL]
        congr 2
        have hMpos : 0 < M (t + 1) := lt_of_le_of_ne (hM0 _) (Ne.symm hMt)
        have hsgn : |μ (t + 1) i| * (if 0 ≤ μ (t + 1) i then M (t + 1) else -M (t + 1)) =
            μ (t + 1) i * M (t + 1) := by
          split_ifs with h0
          · rw [abs_of_nonneg h0]
          · rw [abs_of_neg (lt_of_not_ge h0)]; ring
        have hM' : (M (t + 1) : ℂ) ≠ 0 := by exact_mod_cast hMt
        have key : (1 / 2 : ℝ) ^ (t + 1) * (|μ (t + 1) i| / M (t + 1) *
            (β ^ (t + 1) / ((t + 1).factorial : ℝ) * 2 ^ (t + 1) *
              (if 0 ≤ μ (t + 1) i then M (t + 1) else -M (t + 1)))) =
            β ^ (t + 1) / ((t + 1).factorial : ℝ) * μ (t + 1) i := by
          have e2 : (1 / 2 : ℝ) ^ (t + 1) * 2 ^ (t + 1) = 1 := by
            rw [← mul_pow]; norm_num
          calc (1 / 2 : ℝ) ^ (t + 1) * (|μ (t + 1) i| / M (t + 1) *
                (β ^ (t + 1) / ((t + 1).factorial : ℝ) * 2 ^ (t + 1) *
                  (if 0 ≤ μ (t + 1) i then M (t + 1) else -M (t + 1))))
              = ((1 / 2 : ℝ) ^ (t + 1) * 2 ^ (t + 1)) * (β ^ (t + 1) / ((t + 1).factorial : ℝ)) *
                  ((|μ (t + 1) i| * (if 0 ≤ μ (t + 1) i then M (t + 1) else -M (t + 1))) / M (t + 1)) := by
                ring
            _ = β ^ (t + 1) / ((t + 1).factorial : ℝ) * μ (t + 1) i := by
                rw [e2, hsgn, mul_div_assoc, div_self hMt]; ring
        rw [← key]
        ring
  let σ : Sampler Q := ⟨w, N', q', o', hw_nonneg, hw_sum, hq_nonneg, hq_sum⟩
  refine ⟨σ, ?_, ?_⟩
  · intro t j
    rcases t with _ | t
    · exact j.elim0
    · show (oo (t + 1) j).C.length = t + 1 ∧ 1 ≤ (oo (t + 1) j).C.length ∧
        (∀ a ∈ (oo (t + 1) j).C, c a ≠ 0) ∧ IsPauliProd (oo (t + 1) j).C (oo (t + 1) j).E ∧
        |(oo (t + 1) j).b| ≤ (β * 6 * k * s) ^ (oo (t + 1) j).C.length
      refine Fin.cases ?_ (fun i => ?_) j
      · simp only [oo, Fin.cases_zero, dummy]
        refine ⟨by simp, by simp, fun a ha => ?_, ⟨1, _, Or.inl rfl, List.Perm.refl _, by simp⟩, ?_⟩
        · rw [List.eq_of_mem_replicate ha]; exact hP₀c
        · simp only [abs_zero]; positivity
      · simp only [oo, Fin.cases_succ]
        have hl := (hcond (t + 1) i).2.1
        refine ⟨hl, by omega, (hcond (t + 1) i).1.1, ⟨1, _, Or.inl rfl, (hcond (t + 1) i).2.2, by simp⟩, ?_⟩
        rw [hl]
        have hb := abs_coef β hβ (t + 1) (μ (t + 1) i) (M (t + 1)) ((3 * k * s) ^ (t + 1)) (hM0 _)
          (hμ (t + 1)) (by positivity)
        calc |coef (t + 1) i| ≤ (β * 2) ^ (t + 1) * (3 * k * s) ^ (t + 1) := hb
          _ = (β * 6 * k * s) ^ (t + 1) := by rw [← mul_pow]; ring_nf
  · -- expectation
    unfold Sampler.HasExpect
    have hsum := ((hw_sum.smul_const (1 : Op Q)).add hP1).sub (hasSum_ite_eq (0 : ℕ) (1 : Op Q))
    rw [one_smul, add_sub_cancel_left] at hsum
    show HasSum (fun t => w t • ∑ j, q' t j • ((1 : Op Q) + (((o' t j).b : ℝ) : ℂ) • (o' t j).E)) _
    have hfun : (fun t => w t • ∑ j, q' t j • ((1 : Op Q) + (((o' t j).b : ℝ) : ℂ) • (o' t j).E)) =
        (fun t => w t • (1 : Op Q) + (β ^ t / (t.factorial : ℝ)) • fSeq (ham c) (ham (touching c K)) t -
          (if t = 0 then (1 : Op Q) else 0)) := by
      funext t
      exact hpt t
    rw [hfun]
    exact hsum
