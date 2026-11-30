-- Prove2me | solution 1 for CommutativeRankNC.Approximation.theorem_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:32:04.518294+00:00
-- url     : https://prove2.me/submissions/0d4a6ae4-fa06-478d-a777-05cb6feaa9a8

import Definitions.hex_1a.hex_4c.Def_CommutativeRankNC_Approximation_Scaling
import Mathlib
namespace CommutativeRankNC.Approximation
open Matrix
open scoped ComplexOrder
lemma gur_frob_tr {n : ℕ} (X : CMatrix n) : frobeniusSquared X = (trace (Xᴴ * X)).re := by
  simp only [frobeniusSquared, trace, diag, mul_apply, conjTranspose_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
  rw [mul_comm]; simp [Complex.mul_conj]
lemma gur_frob_nonneg {n : ℕ} (X : CMatrix n) : 0 ≤ frobeniusSquared X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
lemma gur_tr_nonneg {n : ℕ} (X : CMatrix n) : 0 ≤ (trace (Xᴴ * X)).re := by
  rw [← gur_frob_tr]; exact gur_frob_nonneg X
lemma gur_cs {n : ℕ} (P E : CMatrix n) :
    ((trace (P * E)).re) ^ 2 ≤ frobeniusSquared P * frobeniusSquared E := by
  have h1 : (trace (P * E)).re ^ 2 ≤ ‖trace (P * E)‖ ^ 2 := by
    have := Complex.abs_re_le_norm (trace (P * E))
    have h0 : 0 ≤ |(trace (P * E)).re| := abs_nonneg _
    calc (trace (P * E)).re ^ 2 = |(trace (P * E)).re| ^ 2 := (sq_abs _).symm
      _ ≤ _ := pow_le_pow_left₀ h0 this 2
  have h2 : ‖trace (P * E)‖ ≤ ∑ p : Fin n × Fin n, ‖P p.1 p.2‖ * ‖E p.2 p.1‖ := by
    simp only [trace, diag, mul_apply]
    rw [Fintype.sum_prod_type]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans ?_)
    simp [norm_mul]
  have h3 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n))
    (fun p => ‖P p.1 p.2‖) (fun p => ‖E p.2 p.1‖)
  have hP : ∑ p : Fin n × Fin n, ‖P p.1 p.2‖ ^ 2 = frobeniusSquared P := by
    rw [Fintype.sum_prod_type]; simp [frobeniusSquared, Complex.normSq_eq_norm_sq]
  have hE : ∑ p : Fin n × Fin n, ‖E p.2 p.1‖ ^ 2 = frobeniusSquared E := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]; simp [frobeniusSquared, Complex.normSq_eq_norm_sq]
  rw [hP, hE] at h3
  have h0 : 0 ≤ ‖trace (P * E)‖ := norm_nonneg _
  calc _ ≤ ‖trace (P * E)‖ ^ 2 := h1
    _ ≤ (∑ p : Fin n × Fin n, ‖P p.1 p.2‖ * ‖E p.2 p.1‖) ^ 2 := pow_le_pow_left₀ h0 h2 2
    _ ≤ _ := h3
noncomputable def gurProj {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℂ) : CMatrix n :=
  B * (Bᴴ * B)⁻¹ * Bᴴ
section proj
variable {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℂ) (hB : IsUnit (Bᴴ * B).det)
include hB
lemma gurProj_herm : (gurProj B)ᴴ = gurProj B := by
  unfold gurProj
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_nonsing_inv,
    conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
lemma gurProj_mul_B : gurProj B * B = B := by
  unfold gurProj
  rw [Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ hB, Matrix.mul_one]
lemma gurProj_idem : gurProj B * gurProj B = gurProj B := by
  conv_lhs => rw [show gurProj B * gurProj B = (gurProj B * B) * ((Bᴴ * B)⁻¹ * Bᴴ) by
    simp only [gurProj, Matrix.mul_assoc]]
  rw [gurProj_mul_B B hB]; simp only [gurProj, Matrix.mul_assoc]
lemma gurProj_trace : (trace (gurProj B)).re = d := by
  unfold gurProj
  rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, nonsing_inv_mul _ hB]
  simp
lemma gurProj_frob : frobeniusSquared (gurProj B) = d := by
  rw [gur_frob_tr, gurProj_herm B hB, gurProj_idem B hB, gurProj_trace B hB]
end proj
lemma gur_contr {n : ℕ} (X P : CMatrix n) (hP : Pᴴ = P) (hPP : P * P = P) :
    (trace ((X * P)ᴴ * (X * P))).re ≤ (trace (Xᴴ * X)).re := by
  have hQ : (1 - P)ᴴ = 1 - P := by rw [conjTranspose_sub, conjTranspose_one, hP]
  have hQQ : (1 - P) * (1 - P) = 1 - P := by
    rw [sub_mul, mul_sub, mul_sub, hPP]; simp
  have e1 : trace ((X * P)ᴴ * (X * P)) = trace (Xᴴ * X * P) := by
    rw [conjTranspose_mul, hP]
    rw [show P * Xᴴ * (X * P) = P * (Xᴴ * X * P) by simp only [Matrix.mul_assoc], trace_mul_comm,
      Matrix.mul_assoc, Matrix.mul_assoc, hPP, Matrix.mul_assoc]
  have e2 : trace ((X * (1 - P))ᴴ * (X * (1 - P))) = trace (Xᴴ * X * (1 - P)) := by
    rw [conjTranspose_mul, hQ]
    rw [show (1 - P) * Xᴴ * (X * (1 - P)) = (1 - P) * (Xᴴ * X * (1 - P)) by
      simp only [Matrix.mul_assoc], trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, hQQ,
      Matrix.mul_assoc]
  have e3 : trace (Xᴴ * X) = trace (Xᴴ * X * P) + trace (Xᴴ * X * (1 - P)) := by
    rw [mul_sub, Matrix.mul_one, trace_sub]; ring
  have := gur_tr_nonneg (X * (1 - P))
  rw [e3, Complex.add_re, ← e1, ← e2]; linarith
lemma gur_key0 {n m : ℕ} (A : Fin m → CMatrix n) (P Q : CMatrix n) (d w : ℕ)
    (hPh : Pᴴ = P) (hPP : P * P = P) (hQh : Qᴴ = Q) (hQQ : Q * Q = Q)
    (hPt : (trace P).re = d) (hQt : (trace Q).re = w) (hPf : frobeniusSquared P = d)
    (hQf : frobeniusSquared Q = w) (hAP : ∀ i, Q * A i * P = A i * P)
    (hd : d ≤ n) (hw : w ≤ n) (hds : doublyStochasticDistance A * (2 * n) < 1) : d ≤ w := by
  have hmain : (trace (P * rightMoment A)).re ≤ (trace (Q * leftMoment A)).re := by
    simp only [rightMoment, leftMoment, Matrix.mul_sum, trace_sum, Complex.re_sum]
    apply Finset.sum_le_sum; intro i _
    have l1 : trace (P * ((A i)ᴴ * A i)) = trace ((A i * P)ᴴ * (A i * P)) := by
      rw [conjTranspose_mul, hPh,
        show P * (A i)ᴴ * (A i * P) = P * ((A i)ᴴ * A i * P) by simp only [Matrix.mul_assoc],
        trace_mul_comm (P) ((A i)ᴴ * A i * P), Matrix.mul_assoc, Matrix.mul_assoc, hPP,
        trace_mul_comm]
      simp only [Matrix.mul_assoc]
    have l2 : trace (Q * (A i * (A i)ᴴ)) = trace ((Q * A i)ᴴ * (Q * A i)) := by
      rw [conjTranspose_mul, hQh,
        show (A i)ᴴ * Q * (Q * A i) = (A i)ᴴ * (Q * A i) by
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q Q, hQQ],
        trace_mul_comm (A i)ᴴ, Matrix.mul_assoc]
    rw [l1, l2, ← hAP i]
    exact gur_contr (Q * A i) P hPh hPP
  have hsplitN : (trace (P * rightMoment A)).re = d + (trace (P * (rightMoment A - 1))).re := by
    rw [mul_sub, Matrix.mul_one, trace_sub, Complex.sub_re, hPt]; ring
  have hsplitM : (trace (Q * leftMoment A)).re = w + (trace (Q * (leftMoment A - 1))).re := by
    rw [mul_sub, Matrix.mul_one, trace_sub, Complex.sub_re, hQt]; ring
  have ha := gur_cs P (rightMoment A - 1)
  have hb := gur_cs Q (leftMoment A - 1)
  rw [hPf] at ha
  rw [hQf] at hb
  have hx := gur_frob_nonneg (rightMoment A - 1)
  have hy := gur_frob_nonneg (leftMoment A - 1)
  have hdsxy : doublyStochasticDistance A =
      frobeniusSquared (leftMoment A - 1) + frobeniusSquared (rightMoment A - 1) := rfl
  rw [hdsxy] at hds
  generalize (trace (P * (rightMoment A - 1))).re = a at *
  generalize (trace (Q * (leftMoment A - 1))).re = b at *
  generalize frobeniusSquared (rightMoment A - 1) = x at *
  generalize frobeniusSquared (leftMoment A - 1) = y at *
  have hdr : (d : ℝ) ≤ n := by exact_mod_cast hd
  have hwr : (w : ℝ) ≤ n := by exact_mod_cast hw
  by_contra hlt
  push Not at hlt
  have h1 : (w : ℝ) + 1 ≤ d := by exact_mod_cast hlt
  have hdw : (d : ℝ) - w ≤ b - a := by linarith
  have hsq : (b - a) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a + b)]
  have h2 : a ^ 2 + b ^ 2 ≤ n * (x + y) := by nlinarith
  have h3 : (1 : ℝ) ≤ (b - a) ^ 2 := by nlinarith
  nlinarith
lemma gur_key {n m d w : ℕ} (A : Fin m → CMatrix n) (B : Matrix (Fin n) (Fin d) ℂ)
    (C : Matrix (Fin n) (Fin w) ℂ) (hB : IsUnit (Bᴴ * B).det) (hC : IsUnit (Cᴴ * C).det)
    (K : Fin m → Matrix (Fin w) (Fin d) ℂ) (hK : ∀ i, A i * B = C * K i)
    (hd : d ≤ n) (hw : w ≤ n) (hds : doublyStochasticDistance A * (2 * n) < 1) : d ≤ w := by
  refine gur_key0 A (gurProj B) (gurProj C) d w (gurProj_herm B hB) (gurProj_idem B hB)
    (gurProj_herm C hC) (gurProj_idem C hC) (gurProj_trace B hB) (gurProj_trace C hC)
    (gurProj_frob B hB) (gurProj_frob C hC) ?_ hd hw hds
  intro i
  have : A i * gurProj B = C * (K i * ((Bᴴ * B)⁻¹ * Bᴴ)) := by
    simp only [gurProj, ← Matrix.mul_assoc, hK i]
  rw [Matrix.mul_assoc, this, ← Matrix.mul_assoc, gurProj_mul_B C hC]
lemma gur_gram_unit {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℂ) (hB : ∀ x, B *ᵥ x = 0 → x = 0) :
    IsUnit (Bᴴ * B).det := by
  rw [← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
  intro x y hxy
  have h0 : (Bᴴ * B) *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
  have hq : star (x - y) ⬝ᵥ ((Bᴴ * B) *ᵥ (x - y)) = star (B *ᵥ (x - y)) ⬝ᵥ (B *ᵥ (x - y)) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, star_mulVec]
  rw [h0, dotProduct_zero] at hq
  have := dotProduct_star_self_eq_zero.1 hq.symm
  exact sub_eq_zero.1 (hB _ this)
lemma gur_basis_mulVec {n d : ℕ} (U : Submodule ℂ (Fin n → ℂ)) (b : Module.Basis (Fin d) ℂ U)
    (x : Fin d → ℂ) : (Matrix.of fun a j => (b j : Fin n → ℂ) a) *ᵥ x = ((∑ j, x j • b j : U) : Fin n → ℂ) := by
  funext a
  simp [mulVec, dotProduct, Submodule.coe_sum, Finset.sum_apply, mul_comm]
lemma gur_basis_inj {n d : ℕ} (U : Submodule ℂ (Fin n → ℂ)) (b : Module.Basis (Fin d) ℂ U)
    (M : CMatrix n) (hM : IsUnit M) (x : Fin d → ℂ)
    (hx : (M * Matrix.of fun a j => (b j : Fin n → ℂ) a) *ᵥ x = 0) : x = 0 := by
  rw [← mulVec_mulVec, gur_basis_mulVec] at hx
  have h1 := (mulVec_injective_iff_isUnit.2 hM) (hx.trans (mulVec_zero M).symm)
  have h2 : (∑ j, x j • b j : U) = 0 := Subtype.ext h1
  funext j
  exact Fintype.linearIndependent_iff.1 b.linearIndependent x h2 j
theorem gur_dn_of_scalable {n m : ℕ} (D : Fin m → CMatrix n) (h : Scalable D) :
    DimensionNondecreasing D := by
  intro U
  set S := Submodule.span ℂ {v | ∃ i : Fin m, ∃ u ∈ U, (D i).mulVec u = v} with hSdef
  have hη : (0:ℝ) < 1 / (2 * n + 1) := by positivity
  obtain ⟨L, R, hLR⟩ := h _ hη
  set bU := Module.finBasis ℂ U
  set bS := Module.finBasis ℂ S
  set B0 : Matrix (Fin n) (Fin (Module.finrank ℂ U)) ℂ := Matrix.of fun a j => (bU j : Fin n → ℂ) a
  set C0 : Matrix (Fin n) (Fin (Module.finrank ℂ S)) ℂ := Matrix.of fun a k => (bS k : Fin n → ℂ) a
  have hmem : ∀ i j, D i *ᵥ (bU j : Fin n → ℂ) ∈ S :=
    fun i j => Submodule.subset_span ⟨i, _, (bU j).2, rfl⟩
  set K : Fin m → Matrix (Fin (Module.finrank ℂ S)) (Fin (Module.finrank ℂ U)) ℂ :=
    fun i => Matrix.of fun k j => bS.repr ⟨_, hmem i j⟩ k
  have hDB : ∀ i, D i * B0 = C0 * K i := by
    intro i; ext a j
    have := congrArg (fun z : S => (z : Fin n → ℂ) a) (bS.sum_repr ⟨_, hmem i j⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at this
    simp only [Matrix.mul_apply, C0, K, B0, Matrix.of_apply]
    calc _ = (D i *ᵥ (bU j : Fin n → ℂ)) a := rfl
      _ = _ := by rw [← this]; exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
  have hK : ∀ i, (fun i => (L : CMatrix n) * D i * (R : CMatrix n)) i *
      (((R⁻¹ : (CMatrix n)ˣ) : CMatrix n) * B0) = ((L : CMatrix n) * C0) * K i := by
    intro i
    simp only
    rw [show (L : CMatrix n) * D i * (R : CMatrix n) * (((R⁻¹ : (CMatrix n)ˣ) : CMatrix n) * B0) =
        (L : CMatrix n) * D i * ((R : CMatrix n) * ((R⁻¹ : (CMatrix n)ˣ) : CMatrix n)) * B0 by
      simp only [Matrix.mul_assoc], Units.mul_inv, Matrix.mul_one, Matrix.mul_assoc, hDB,
      Matrix.mul_assoc]
  have hB := gur_gram_unit _ (gur_basis_inj U bU _ (R⁻¹).isUnit)
  have hC := gur_gram_unit _ (gur_basis_inj S bS _ L.isUnit)
  have hd : Module.finrank ℂ U ≤ n := by
    have := Submodule.finrank_le U; simpa using this
  have hw : Module.finrank ℂ S ≤ n := by
    have := Submodule.finrank_le S; simpa using this
  have hds : doublyStochasticDistance (fun i => (L : CMatrix n) * D i * (R : CMatrix n)) * (2 * n) < 1 := by
    have h0 : 0 ≤ doublyStochasticDistance (fun i => (L : CMatrix n) * D i * (R : CMatrix n)) :=
      add_nonneg (gur_frob_nonneg _) (gur_frob_nonneg _)
    have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have := mul_le_mul_of_nonneg_right hLR (by positivity : (0:ℝ) ≤ 2 * n)
    have h2 : 1 / (2 * (n:ℝ) + 1) * (2 * n) < 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]; linarith
    linarith
  exact gur_key _ _ _ hB hC K hK hd hw hds
end CommutativeRankNC.Approximation
namespace CommutativeRankNC.Approximation
noncomputable def gurRk {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (T : Set V) : ℕ :=
  Module.finrank K (Submodule.span K T)
lemma gurRk_mono {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {S T : Set V} (h : S ⊆ T) : gurRk (K := K) S ≤ gurRk (K := K) T :=
  Submodule.finrank_mono (Submodule.span_mono h)
lemma gurRk_submod {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (S T : Set V) :
    gurRk (K := K) (S ∪ T) + gurRk (K := K) (S ∩ T) ≤ gurRk (K := K) S + gurRk (K := K) T := by
  unfold gurRk
  rw [Submodule.span_union]
  have h0 := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span K S) (Submodule.span K T)
  have : Module.finrank K (Submodule.span K (S ∩ T)) ≤
      Module.finrank K ↥(Submodule.span K S ⊓ Submodule.span K T) :=
    Submodule.finrank_mono (le_inf (Submodule.span_mono Set.inter_subset_left)
      (Submodule.span_mono Set.inter_subset_right))
  omega
theorem gur_rado {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [DecidableEq V] {n : ℕ} (F : Fin n → Finset V)
    (h : ∀ J : Finset (Fin n), J.card ≤ gurRk (K := K) (⋃ j ∈ J, (F j : Set V))) :
    ∃ f : Fin n → V, (∀ j, f j ∈ F j) ∧ LinearIndependent K f := by
  induction hs : ∑ j, (F j).card using Nat.strong_induction_on generalizing F with
  | _ s ih =>
  by_cases hall : ∀ j, (F j).card ≤ 1
  · have hne : ∀ j, (F j).Nonempty := by
      intro j
      by_contra hj
      rw [Finset.not_nonempty_iff_eq_empty] at hj
      have := h {j}
      simp [hj, gurRk] at this
    have hone : ∀ j, ∃ a, F j = {a} := fun j =>
      Finset.card_eq_one.1 (le_antisymm (hall j) (Finset.card_pos.2 (hne j)))
    choose f hf using hone
    refine ⟨f, fun j => by rw [hf j]; exact Finset.mem_singleton_self _, ?_⟩
    have hU := h Finset.univ
    have hset : (⋃ j ∈ (Finset.univ : Finset (Fin n)), (F j : Set V)) = Set.range f := by
      ext v; simp [hf, eq_comm]
    rw [hset] at hU
    simp only [Finset.card_univ, Fintype.card_fin] at hU
    rw [linearIndependent_iff_card_eq_finrank_span]
    have h2 := finrank_range_le_card (R := K) (b := f)
    simp only [Fintype.card_fin] at h2 ⊢
    unfold gurRk at hU
    unfold Set.finrank at h2 ⊢
    omega
  · push Not at hall
    obtain ⟨j0, hj0⟩ := hall
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 hj0
    set Fx := Function.update F j0 ((F j0).erase x)
    set Fy := Function.update F j0 ((F j0).erase y)
    have hlt : ∀ G : Finset V, G.card < (F j0).card →
        ∑ j, (Function.update F j0 G j).card < s := by
      intro G hG
      rw [← hs]
      apply Finset.sum_lt_sum
      · intro j _
        by_cases hj : j = j0
        · subst hj; simp [hG.le]
        · simp [hj]
      · exact ⟨j0, Finset.mem_univ _, by simpa using hG⟩
    have hsub : ∀ G : Finset V, G ⊆ F j0 → ∀ j, Function.update F j0 G j ⊆ F j := by
      intro G hG j
      by_cases hj : j = j0
      · subst hj; simpa using hG
      · simp [hj]
    have hcases : (∀ J : Finset (Fin n), J.card ≤ gurRk (K := K) (⋃ j ∈ J, (Fx j : Set V))) ∨
        (∀ J : Finset (Fin n), J.card ≤ gurRk (K := K) (⋃ j ∈ J, (Fy j : Set V))) := by
      by_contra hno
      push Not at hno
      obtain ⟨⟨J1, hJ1⟩, ⟨J2, hJ2⟩⟩ := hno
      have hout : ∀ (G : Finset V) (J : Finset (Fin n)), j0 ∉ J →
          (⋃ j ∈ J, (Function.update F j0 G j : Set V)) = ⋃ j ∈ J, (F j : Set V) := by
        intro G J hJ
        apply Set.iUnion₂_congr; intro j hj
        have : j ≠ j0 := fun e => hJ (e ▸ hj)
        simp [this]
      have h1 : j0 ∈ J1 := by
        by_contra hn; have := h J1; rw [hout _ _ hn] at hJ1; omega
      have h2 : j0 ∈ J2 := by
        by_contra hn; have := h J2; rw [hout _ _ hn] at hJ2; omega
      set a := ⋃ j ∈ J1, (Fx j : Set V)
      set b := ⋃ j ∈ J2, (Fy j : Set V)
      have hU : (⋃ j ∈ J1 ∪ J2, (F j : Set V)) ⊆ a ∪ b := by
        intro v hv
        simp only [Set.mem_iUnion, Finset.mem_union, Finset.mem_coe] at hv
        obtain ⟨j, hj, hv⟩ := hv
        by_cases hjj : j = j0
        · subst hjj
          by_cases hvx : v = x
          · right; simp only [b, Set.mem_iUnion, Finset.mem_coe]
            refine ⟨j, h2, ?_⟩
            simp only [Fy, Function.update_self, Finset.mem_erase]
            exact ⟨hvx ▸ hxy, hv⟩
          · left; simp only [a, Set.mem_iUnion, Finset.mem_coe]
            refine ⟨j, h1, ?_⟩
            simp only [Fx, Function.update_self, Finset.mem_erase]
            exact ⟨hvx, hv⟩
        · rcases hj with hj | hj
          · left; simp only [a, Set.mem_iUnion, Finset.mem_coe]
            exact ⟨j, hj, by simp [Fx, hjj, hv]⟩
          · right; simp only [b, Set.mem_iUnion, Finset.mem_coe]
            exact ⟨j, hj, by simp [Fy, hjj, hv]⟩
      have hI : (⋃ j ∈ (J1 ∩ J2).erase j0, (F j : Set V)) ⊆ a ∩ b := by
        intro v hv
        simp only [Set.mem_iUnion, Finset.mem_erase, Finset.mem_inter, Finset.mem_coe] at hv
        obtain ⟨j, ⟨hjj, hj1, hj2⟩, hv⟩ := hv
        refine ⟨?_, ?_⟩
        · simp only [a, Set.mem_iUnion, Finset.mem_coe]; exact ⟨j, hj1, by simp [Fx, hjj, hv]⟩
        · simp only [b, Set.mem_iUnion, Finset.mem_coe]; exact ⟨j, hj2, by simp [Fy, hjj, hv]⟩
      have e1 := (h (J1 ∪ J2)).trans (gurRk_mono (K := K) hU)
      have e2 := (h ((J1 ∩ J2).erase j0)).trans (gurRk_mono (K := K) hI)
      have e3 := gurRk_submod (K := K) a b
      have e4 := Finset.card_union_add_card_inter J1 J2
      have e5 := Finset.card_erase_of_mem (Finset.mem_inter.2 ⟨h1, h2⟩)
      have e6 : 1 ≤ (J1 ∩ J2).card := Finset.card_pos.2 ⟨j0, Finset.mem_inter.2 ⟨h1, h2⟩⟩
      omega
    rcases hcases with hc | hc
    · obtain ⟨f, hf, hli⟩ := ih _ (hlt _ (Finset.card_erase_lt_of_mem hx)) Fx hc rfl
      exact ⟨f, fun j => hsub _ (Finset.erase_subset _ _) j (hf j), hli⟩
    · obtain ⟨f, hf, hli⟩ := ih _ (hlt _ (Finset.card_erase_lt_of_mem hy)) Fy hc rfl
      exact ⟨f, fun j => hsub _ (Finset.erase_subset _ _) j (hf j), hli⟩
end CommutativeRankNC.Approximation
namespace CommutativeRankNC.Approximation
open Matrix
open scoped ComplexOrder
noncomputable def gur_cD {n : ℕ} (U : unitary (CMatrix n)) (d : Fin n → ℂ) : CMatrix n :=
  (U : CMatrix n) * diagonal d * star (U : CMatrix n)
lemma gur_cD_mul {n : ℕ} (U : unitary (CMatrix n)) (d1 d2 : Fin n → ℂ) :
    gur_cD U d1 * gur_cD U d2 = gur_cD U (fun i => d1 i * d2 i) := by
  have hU : star (U : CMatrix n) * (U : CMatrix n) = 1 := Unitary.coe_star_mul_self U
  unfold gur_cD
  calc (U : CMatrix n) * diagonal d1 * star (U : CMatrix n) * ((U : CMatrix n) * diagonal d2 * star (U : CMatrix n))
      = (U : CMatrix n) * diagonal d1 * (star (U : CMatrix n) * (U : CMatrix n)) * diagonal d2 * star (U : CMatrix n) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU, Matrix.mul_one, Matrix.mul_assoc (U : CMatrix n), diagonal_mul_diagonal]
lemma gur_cD_add {n : ℕ} (U : unitary (CMatrix n)) (d1 d2 : Fin n → ℂ) :
    gur_cD U d1 + gur_cD U d2 = gur_cD U (fun i => d1 i + d2 i) := by
  unfold gur_cD
  rw [← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]
lemma gur_cD_ct {n : ℕ} (U : unitary (CMatrix n)) (d : Fin n → ℂ) :
    (gur_cD U d)ᴴ = gur_cD U (fun i => star (d i)) := by
  unfold gur_cD
  rw [conjTranspose_mul, conjTranspose_mul, ← star_eq_conjTranspose (star (U : CMatrix n)), star_star,
    diagonal_conjTranspose, ← star_eq_conjTranspose, Matrix.mul_assoc]
  rfl
lemma gur_cD_det {n : ℕ} (U : unitary (CMatrix n)) (d : Fin n → ℂ) :
    (gur_cD U d).det = ∏ i, d i := by
  have hU : (U : CMatrix n) * star (U : CMatrix n) = 1 := Unitary.coe_mul_star_self U
  unfold gur_cD
  rw [det_mul, det_mul, det_diagonal, mul_comm (det (U : CMatrix n)), mul_assoc, ← det_mul, hU, det_one,
    mul_one]
lemma gur_cD_one {n : ℕ} (U : unitary (CMatrix n)) : gur_cD U (fun _ => 1) = 1 := by
  unfold gur_cD; rw [diagonal_one, Matrix.mul_one]; exact Unitary.coe_mul_star_self U
lemma gur_spec {n : ℕ} {P : CMatrix n} (hP : P.IsHermitian) :
    P = gur_cD hP.eigenvectorUnitary (fun i => ((hP.eigenvalues i : ℝ) : ℂ)) := by
  have hs := hP.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  exact hs
noncomputable def gur_isq {n : ℕ} {P : CMatrix n} (hP : P.IsHermitian) : CMatrix n :=
  gur_cD hP.eigenvectorUnitary (fun i => (((Real.sqrt (hP.eigenvalues i))⁻¹ : ℝ) : ℂ))
lemma gur_isq_herm {n : ℕ} {P : CMatrix n} (hP : P.IsHermitian) : (gur_isq hP)ᴴ = gur_isq hP := by
  unfold gur_isq; rw [gur_cD_ct]; congr 1; funext i; simp
lemma gur_isq_norm {n : ℕ} {P : CMatrix n} (hP : P.IsHermitian) (hpos : ∀ i, 0 < hP.eigenvalues i) :
    gur_isq hP * P * gur_isq hP = 1 := by
  rw [show gur_isq hP * P * gur_isq hP = gur_isq hP * gur_cD hP.eigenvectorUnitary
      (fun i => ((hP.eigenvalues i : ℝ) : ℂ)) * gur_isq hP from
    congrArg (fun X => gur_isq hP * X * gur_isq hP) (gur_spec hP)]
  unfold gur_isq
  rw [gur_cD_mul, gur_cD_mul, ← gur_cD_one hP.eigenvectorUnitary]
  congr 1; funext i
  have h1 := hpos i
  have hs : Real.sqrt (hP.eigenvalues i) ^ 2 = hP.eigenvalues i := Real.sq_sqrt h1.le
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_one]
  congr 1
  rw [show (Real.sqrt (hP.eigenvalues i))⁻¹ * hP.eigenvalues i * (Real.sqrt (hP.eigenvalues i))⁻¹ =
    hP.eigenvalues i / Real.sqrt (hP.eigenvalues i) ^ 2 by ring, hs, div_self h1.ne']
lemma gur_isq_unit {n : ℕ} {P : CMatrix n} (hP : P.IsHermitian) (hpos : ∀ i, 0 < hP.eigenvalues i) :
    IsUnit (gur_isq hP) := by
  rw [isUnit_iff_isUnit_det, gur_isq, gur_cD_det]
  apply IsUnit.mk0
  rw [Finset.prod_ne_zero_iff]; intro i _
  have := hpos i
  simp [(Real.sqrt_pos.2 this).ne']
lemma gur_isq_normSq_det {n : ℕ} {P : CMatrix n} (hP : P.IsHermitian) (hpos : ∀ i, 0 < hP.eigenvalues i) :
    Complex.normSq (gur_isq hP).det = (∏ i, hP.eigenvalues i)⁻¹ := by
  rw [gur_isq, gur_cD_det, map_prod, ← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl; intro i _
  rw [Complex.normSq_ofReal]
  have := hpos i
  have hs : Real.sqrt (hP.eigenvalues i) * Real.sqrt (hP.eigenvalues i) = hP.eigenvalues i :=
    Real.mul_self_sqrt this.le
  rw [← mul_inv, hs]
lemma gur_eig_re_det {n : ℕ} {P : CMatrix n} (hP : P.IsHermitian) :
    (P.det).re = ∏ i, hP.eigenvalues i := by
  rw [hP.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod (K := ℂ)]; exact RCLike.ofReal_re (K := ℂ) _
lemma gur_eig_im_det {n : ℕ} {P : CMatrix n} (hP : P.IsHermitian) : (P.det).im = 0 := by
  rw [hP.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod (K := ℂ)]
  exact RCLike.ofReal_im (K := ℂ) (∏ i, hP.eigenvalues i)
lemma gur_det_one_add {n : ℕ} (C : CMatrix n) (hC : C.PosSemidef) : 1 ≤ (det (1 + C)).re := by
  have hH := hC.isHermitian
  have e : (1 : CMatrix n) + C =
      gur_cD hH.eigenvectorUnitary (fun i => 1 + ((hH.eigenvalues i : ℝ) : ℂ)) := by
    calc (1 : CMatrix n) + C = gur_cD hH.eigenvectorUnitary (fun _ => 1) +
          gur_cD hH.eigenvectorUnitary (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) := by
          rw [gur_cD_one]; exact congrArg (fun X => (1 : CMatrix n) + X) (gur_spec hH)
      _ = _ := gur_cD_add _ _ _
  rw [e, gur_cD_det]
  have : (∏ i, (1 + ((hH.eigenvalues i : ℝ) : ℂ))) = ((∏ i, (1 + hH.eigenvalues i) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [this, Complex.ofReal_re]
  have h1 : ∏ _i : Fin n, (1 : ℝ) ≤ ∏ i, (1 + hH.eigenvalues i) :=
    Finset.prod_le_prod (fun _ _ => zero_le_one) (fun i _ => by linarith [hC.eigenvalues_nonneg i])
  simpa using h1
lemma gur_det_mono {n : ℕ} (A B : CMatrix n) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (det A).re ≤ (det (A + B)).re := by
  have hAB := hA.add hB
  have hnn : 0 ≤ (det (A + B)).re := (Complex.nonneg_iff.1 hAB.det_nonneg).1
  by_cases hd : det A = 0
  · rw [hd]; simpa using hnn
  have hPD := (hA.posDef_iff_det_ne_zero).2 hd
  have hH := hA.isHermitian
  have hpos : ∀ i, 0 < hH.eigenvalues i := hPD.eigenvalues_pos
  set S := gur_isq hH
  have hSA : S * A * S = 1 := gur_isq_norm hH hpos
  have hSh : Sᴴ = S := gur_isq_herm hH
  have hC : (S * B * S).PosSemidef := by
    have := hB.conjTranspose_mul_mul_same S; rwa [hSh] at this
  have hSAB : S * (A + B) * S = 1 + S * B * S := by
    rw [Matrix.mul_add, Matrix.add_mul, hSA]
  have d1 : det S * det A * det S = 1 := by rw [← det_mul, ← det_mul, hSA, det_one]
  have d2 : det S * det (A + B) * det S = det (1 + S * B * S) := by rw [← det_mul, ← det_mul, hSAB]
  have key : det (A + B) = det (1 + S * B * S) * det A := by
    rw [← d2]
    calc det (A + B) = det (A + B) * (det S * det A * det S) := by rw [d1, mul_one]
      _ = _ := by ring
  have hx := gur_det_one_add _ hC
  have him' : (det (1 + S * B * S)).im = 0 := by
    have := gur_eig_im_det ((isHermitian_one).add hC.isHermitian); simpa using this
  have hAre : 0 ≤ (det A).re := (Complex.nonneg_iff.1 hA.det_nonneg).1
  rw [key, Complex.mul_re, him', zero_mul, sub_zero]
  nlinarith
lemma gur_entry {n : ℕ} (W : CMatrix n) (d : Fin n → ℂ) (a b : Fin n) :
    (W * diagonal d * Wᴴ) a b = ∑ k, W a k * d k * star (W b k) := by
  rw [Matrix.mul_apply]; simp only [Matrix.mul_diagonal, conjTranspose_apply]
def gurB {n m : ℕ} (D : Fin m → CMatrix n) (σ : Fin n → Fin m) (U : CMatrix n) : CMatrix n :=
  Matrix.of fun a j => (D (σ j) * U) a j
lemma gur_lower {n m : ℕ} (D : Fin m → CMatrix n) (U : CMatrix n) (lam : Fin n → ℝ)
    (hl : ∀ j, 0 ≤ lam j) (σ : Fin n → Fin m) :
    Complex.normSq (det (gurB D σ U)) * ∏ j, lam j ≤
      (det (∑ i, D i * U * diagonal (fun j => (lam j : ℂ)) * (D i * U)ᴴ)).re := by
  set B := gurB D σ U
  set L : CMatrix n := diagonal (fun j => (lam j : ℂ))
  have hLpsd : ∀ (s : Fin n → Prop) [DecidablePred s],
      (diagonal (fun j => if s j then (0:ℂ) else (lam j : ℂ))).PosSemidef := by
    intro s _
    rw [posSemidef_diagonal_iff]; intro j
    split_ifs
    · exact le_rfl
    · exact Complex.zero_le_real.2 (hl j)
  have hsplit : ∑ i, D i * U * L * (D i * U)ᴴ = B * L * Bᴴ +
      ∑ i, D i * U * diagonal (fun j => if σ j = i then (0:ℂ) else (lam j : ℂ)) * (D i * U)ᴴ := by
    have hdiag : ∀ i, L = diagonal (fun j => if σ j = i then (lam j : ℂ) else 0) +
        diagonal (fun j => if σ j = i then (0:ℂ) else (lam j : ℂ)) := by
      intro i; rw [diagonal_add]; show diagonal _ = diagonal _; congr 1; funext j; split_ifs <;> simp
    have e1 : ∑ i, D i * U * L * (D i * U)ᴴ = ∑ i, D i * U *
        diagonal (fun j => if σ j = i then (lam j : ℂ) else 0) * (D i * U)ᴴ +
        ∑ i, D i * U * diagonal (fun j => if σ j = i then (0:ℂ) else (lam j : ℂ)) * (D i * U)ᴴ := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [hdiag i, Matrix.mul_add, Matrix.add_mul]
    rw [e1]
    congr 1
    ext a b
    rw [gur_entry, Matrix.sum_apply]
    simp_rw [gur_entry]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _
    simp only [mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      L, B, gurB, Matrix.of_apply, diagonal_apply_eq]
  rw [hsplit]
  have hBL : (B * L * Bᴴ).PosSemidef := by
    have := (hLpsd (fun _ => False)); simp only [if_false] at this
    exact this.mul_mul_conjTranspose_same B
  have hrest : (∑ i, D i * U * diagonal (fun j => if σ j = i then (0:ℂ) else (lam j : ℂ)) *
      (D i * U)ᴴ).PosSemidef :=
    posSemidef_sum _ fun i _ => (hLpsd (fun j => σ j = i)).mul_mul_conjTranspose_same _
  refine le_trans (le_of_eq ?_) (gur_det_mono _ _ hBL hrest)
  rw [det_mul, det_mul, det_conjTranspose, det_diagonal]
  have : ∏ j, (lam j : ℂ) = ((∏ j, lam j : ℝ) : ℂ) := by push_cast; rfl
  rw [this, mul_comm (det B), mul_assoc, Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul,
    Complex.ofReal_re, mul_comm]
def gurK (n : ℕ) : Set (CMatrix n) := {U | Uᴴ * U = 1}
lemma gurK_compact (n : ℕ) : IsCompact (gurK n) := by
  have hbox : IsCompact ((Set.pi Set.univ fun _ : Fin n =>
      Set.pi Set.univ fun _ : Fin n => Metric.closedBall (0:ℂ) 1 : Set (Fin n → Fin n → ℂ)) :
        Set (CMatrix n)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  refine hbox.of_isClosed_subset ?_ ?_
  · exact isClosed_eq ((continuous_id.matrix_conjTranspose).matrix_mul continuous_id) continuous_const
  · intro U0 hU a _ j _
    set U : CMatrix n := U0 with hUdef
    have hU' : Uᴴ * U = 1 := hU
    show U a j ∈ Metric.closedBall (0:ℂ) 1
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ((Uᴴ * U) j j).re = 1 := by rw [hU']; simp
    have h2 : ((Uᴴ * U) j j).re = ∑ k, Complex.normSq (U k j) := by
      simp only [mul_apply, conjTranspose_apply, Complex.re_sum]
      apply Finset.sum_congr rfl; intro k _
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    have h3 : Complex.normSq (U a j) ≤ 1 := by
      rw [← h1, h2]
      exact Finset.single_le_sum (f := fun k => Complex.normSq (U k j))
        (fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ a)
    rw [Complex.normSq_eq_norm_sq] at h3
    nlinarith [norm_nonneg (U a j)]
lemma gurB_cont {n m : ℕ} (D : Fin m → CMatrix n) (σ : Fin n → Fin m) :
    Continuous fun U : CMatrix n => Complex.normSq (det (gurB D σ U)) := by
  refine Complex.continuous_normSq.comp (Continuous.matrix_det ?_)
  exact continuous_matrix fun a j =>
    ((continuous_const (y := D (σ j))).matrix_mul continuous_id).matrix_elem a j
lemma gur_pos {n m : ℕ} (D : Fin m → CMatrix n) (hD : DimensionNondecreasing D) (U : CMatrix n)
    (hU : U ∈ gurK n) : ∃ σ, det (gurB D σ U) ≠ 0 := by
  classical
  have hUu : IsUnit U := by
    rw [isUnit_iff_isUnit_det]
    have : det Uᴴ * det U = 1 := by rw [← det_mul, show Uᴴ * U = 1 from hU, det_one]
    exact IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact this)
  have hli : LinearIndependent ℂ U.col := linearIndependent_cols_iff_isUnit.2 hUu
  set F : Fin n → Finset (Fin n → ℂ) := fun j => Finset.univ.image (fun i => D i *ᵥ U.col j)
  have hall : ∀ J : Finset (Fin n), J.card ≤ gurRk (K := ℂ) (⋃ j ∈ J, (F j : Set (Fin n → ℂ))) := by
    intro J
    set Uj := Submodule.span ℂ (Set.range fun j : (J : Set (Fin n)) => U.col j)
    have hdim : Module.finrank ℂ Uj = J.card := by
      have hl2 : LinearIndependent ℂ (fun j : (J : Set (Fin n)) => U.col j) :=
        hli.comp _ Subtype.val_injective
      rw [finrank_span_eq_card hl2]; simp
    have h1 := hD Uj
    rw [hdim] at h1
    refine h1.trans (Submodule.finrank_mono (Submodule.span_le.2 ?_))
    rintro v ⟨i, u, hu, rfl⟩
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨j, hj⟩, rfl⟩ := hx
      apply Submodule.subset_span
      simp only [Set.mem_iUnion, Finset.mem_coe]
      exact ⟨j, hj, Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩⟩
    | zero => rw [mulVec_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [mulVec_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [mulVec_smul]; exact Submodule.smul_mem _ _ hx
  obtain ⟨f, hf, hlf⟩ := gur_rado (K := ℂ) F hall
  have hσ : ∀ j, ∃ i, D i *ᵥ U.col j = f j := by
    intro j
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (hf j)
    exact ⟨i, hi⟩
  choose σ hσ using hσ
  refine ⟨σ, ?_⟩
  have hcol : (gurB D σ U).col = f := by
    funext j a
    rw [← hσ j]; rfl
  have := linearIndependent_cols_iff_isUnit.1 (hcol ▸ hlf)
  exact ((isUnit_iff_isUnit_det _).1 this).ne_zero
lemma gur_unif {n m : ℕ} (D : Fin m → CMatrix n) (hD : DimensionNondecreasing D) :
    ∃ c : ℝ, 0 < c ∧ ∀ U ∈ gurK n, ∃ σ, c ≤ Complex.normSq (det (gurB D σ U)) := by
  set h : CMatrix n → ℝ := fun U => ∑ σ : Fin n → Fin m, Complex.normSq (det (gurB D σ U))
  have hcont : Continuous h := continuous_finsetSum _ fun σ _ => gurB_cont D σ
  have h1 : (1 : CMatrix n) ∈ gurK n := by simp [gurK]
  obtain ⟨U0, hU0, hmin⟩ := (gurK_compact n).exists_isMinOn ⟨1, h1⟩ hcont.continuousOn
  obtain ⟨σ0, hσ0⟩ := gur_pos D hD U0 hU0
  have hne : (Finset.univ : Finset (Fin n → Fin m)).Nonempty := ⟨σ0, Finset.mem_univ _⟩
  have hc0 : 0 < h U0 := Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
    ⟨σ0, Finset.mem_univ _, Complex.normSq_pos.2 hσ0⟩
  set N := (Fintype.card (Fin n → Fin m) : ℝ)
  have hN : 0 < N := by
    simp only [N]; exact_mod_cast Fintype.card_pos_iff.2 ⟨σ0⟩
  refine ⟨h U0 / N, div_pos hc0 hN, fun U hU => ?_⟩
  by_contra hno
  push Not at hno
  have hlt : h U < ∑ _σ : Fin n → Fin m, h U0 / N :=
    Finset.sum_lt_sum_of_nonempty hne fun σ _ => hno σ
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hN.ne'] at hlt
  exact absurd (hmin hU) (not_le.2 hlt)
theorem gur_cap_of_dn {n m : ℕ} (D : Fin m → CMatrix n) (hD : DimensionNondecreasing D) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : CMatrix n, IsUnit R →
      c * Complex.normSq R.det ≤ (leftMoment (fun i => D i * R)).det.re := by
  obtain ⟨c, hc, hU⟩ := gur_unif D hD
  refine ⟨c, hc, fun R _ => ?_⟩
  have hX : (R * Rᴴ).IsHermitian := isHermitian_mul_conjTranspose_self R
  set U := hX.eigenvectorUnitary
  have hl : ∀ j, 0 ≤ hX.eigenvalues j := eigenvalues_self_mul_conjTranspose_nonneg R
  have hUK : (U : CMatrix n) ∈ gurK n := by
    show (U : CMatrix n)ᴴ * (U : CMatrix n) = 1
    rw [← star_eq_conjTranspose]; exact Unitary.coe_star_mul_self U
  obtain ⟨σ, hσ⟩ := hU _ hUK
  have hLM : leftMoment (fun i => D i * R) = ∑ i, D i * (U : CMatrix n) *
      diagonal (fun j => ((hX.eigenvalues j : ℝ) : ℂ)) * (D i * (U : CMatrix n))ᴴ := by
    unfold leftMoment
    apply Finset.sum_congr rfl; intro i _
    have hs := gur_spec hX
    unfold gur_cD at hs
    rw [conjTranspose_mul, conjTranspose_mul, ← star_eq_conjTranspose (U : CMatrix n)]
    calc D i * R * (Rᴴ * (D i)ᴴ) = D i * (R * Rᴴ) * (D i)ᴴ := by simp only [Matrix.mul_assoc]
      _ = D i * ((U : CMatrix n) * diagonal (fun j => ((hX.eigenvalues j : ℝ) : ℂ)) *
          star (U : CMatrix n)) * (D i)ᴴ := congrArg (fun X => D i * X * (D i)ᴴ) hs
      _ = _ := by simp only [Matrix.mul_assoc]
  have hprod : ∏ j, hX.eigenvalues j = Complex.normSq R.det := by
    rw [← gur_eig_re_det hX, det_mul, det_conjTranspose, Complex.star_def, Complex.mul_conj,
      Complex.ofReal_re]
  have hlow := gur_lower D (U : CMatrix n) hX.eigenvalues hl σ
  rw [hLM, ← hprod]
  have hp : 0 ≤ ∏ j, hX.eigenvalues j := Finset.prod_nonneg fun j _ => hl j
  exact (mul_le_mul_of_nonneg_right hσ hp).trans hlow
end CommutativeRankNC.Approximation
namespace CommutativeRankNC.Approximation
open Matrix
open scoped ComplexOrder
lemma gu4m_trace_sq {n : ℕ} {H : CMatrix n} (hH : H.IsHermitian) :
    (trace (H ^ 2)).re = ∑ i, (hH.eigenvalues i) ^ 2 := by
  have hs := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  set U := hH.eigenvectorUnitary
  set D : CMatrix n := diagonal (RCLike.ofReal ∘ hH.eigenvalues)
  have hU : (star (U : CMatrix n)) * (U : CMatrix n) = 1 := Unitary.coe_star_mul_self U
  have : H ^ 2 = (U : CMatrix n) * (D * D) * star (U : CMatrix n) := by
    rw [pow_two, hs]
    calc (U : CMatrix n) * D * star (U : CMatrix n) * ((U : CMatrix n) * D * star (U : CMatrix n))
        = (U : CMatrix n) * D * (star (U : CMatrix n) * (U : CMatrix n)) * D * star (U : CMatrix n) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [this, trace_mul_cycle, hU, Matrix.one_mul, diagonal_mul_diagonal, trace_diagonal, Complex.re_sum]
  apply Finset.sum_congr rfl; intro i _
  simp [Function.comp, pow_two, D]
lemma gu4m_trace_eigen {n : ℕ} {H : CMatrix n} (hH : H.IsHermitian) :
    (trace H).re = ∑ i, hH.eigenvalues i := by
  rw [hH.trace_eq_sum_eigenvalues, Complex.re_sum]; simp
lemma gu4m_frob_herm {n : ℕ} {X : CMatrix n} (hX : X.IsHermitian) :
    (trace (X ^ 2)).re = frobeniusSquared X := by
  simp only [pow_two, trace, diag, mul_apply, Complex.re_sum, frobeniusSquared]
  apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
  have : X b a = star (X a b) := by
    have := congrFun (congrFun hX b) a; rw [conjTranspose_apply] at this; exact this.symm
  rw [this]; simp [Complex.mul_conj]
lemma gu4_amgm {n : ℕ} (μ : Fin n → ℝ) (hμ : ∀ i, 0 ≤ μ i) {c : ℝ} (hc : 0 < c)
    (hs : ∑ i, μ i ≤ n * c) : ∏ i, μ i ≤ c ^ n := by
  have h1 : ∀ i, μ i ≤ c * Real.exp (μ i / c - 1) := by
    intro i
    have := Real.add_one_le_exp (μ i / c - 1)
    have h2 : μ i = c * (μ i / c - 1 + 1) := by field_simp; ring
    calc μ i = c * (μ i / c - 1 + 1) := h2
      _ ≤ _ := mul_le_mul_of_nonneg_left this hc.le
  calc ∏ i, μ i ≤ ∏ i, (c * Real.exp (μ i / c - 1)) :=
        Finset.prod_le_prod (fun i _ => hμ i) (fun i _ => h1 i)
    _ = c ^ n * Real.exp (∑ i, (μ i / c - 1)) := by
        rw [Finset.prod_mul_distrib, Real.exp_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ c ^ n * 1 := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hc.le _)
        rw [Real.exp_le_one_iff]
        rw [Finset.sum_sub_distrib, ← Finset.sum_div]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        have : (∑ i, μ i) / c ≤ n := by rw [div_le_iff₀ hc]; linarith
        linarith
    _ = c ^ n := mul_one _
lemma gu4_scalar {x N : ℝ} (hx : 0 < x) (hxN : x ≤ N) (hN : 1 ≤ N) :
    x ≤ Real.exp ((x - 1) - (x - 1) ^ 2 / (4 * N)) := by
  set r := Real.sqrt x with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hx
  have hrx : r ^ 2 = x := Real.sq_sqrt hx.le
  have hlog : Real.log x ≤ 2 * (r - 1) := by
    have : Real.log x = 2 * Real.log r := by
      rw [← hrx, Real.log_pow]; push_cast; ring
    rw [this]; linarith [Real.log_le_sub_one_of_pos hr0]
  have hrN : r ≤ N := by nlinarith
  have key : 2 * (r - 1) ≤ (x - 1) - (x - 1) ^ 2 / (4 * N) := by
    rw [← hrx]
    have h4 : 0 < 4 * N := by linarith
    have : (r ^ 2 - 1) ^ 2 / (4 * N) ≤ (r - 1) ^ 2 := by
      rw [div_le_iff₀ h4]
      have : (r ^ 2 - 1) ^ 2 = (r - 1) ^ 2 * (r + 1) ^ 2 := by ring
      rw [this]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      nlinarith
    nlinarith
  calc x = Real.exp (Real.log x) := (Real.exp_log hx).symm
    _ ≤ _ := Real.exp_le_exp.2 (hlog.trans key)
lemma gu4_det_bound {n : ℕ} (hn : 0 < n) (lam : Fin n → ℝ) (hpos : ∀ i, 0 < lam i)
    (hsum : ∑ i, lam i = n) :
    ∏ i, lam i ≤ Real.exp (-(∑ i, (lam i - 1) ^ 2) / (4 * n)) := by
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hle : ∀ i, lam i ≤ n := by
    intro i; rw [← hsum]
    exact Finset.single_le_sum (f := lam) (fun j _ => (hpos j).le) (Finset.mem_univ i)
  calc ∏ i, lam i ≤ ∏ i, Real.exp ((lam i - 1) - (lam i - 1) ^ 2 / (4 * n)) :=
        Finset.prod_le_prod (fun i _ => (hpos i).le) (fun i _ => gu4_scalar (hpos i) (hle i) hN)
    _ = Real.exp (∑ i, ((lam i - 1) - (lam i - 1) ^ 2 / (4 * n))) := (Real.exp_sum _ _).symm
    _ = _ := by
        congr 1
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsum, ← Finset.sum_div]
        simp; ring
lemma gu4_frob_eig {n : ℕ} {P : CMatrix n} (hP : P.IsHermitian) :
    frobeniusSquared (P - 1) = ∑ i, (hP.eigenvalues i - 1) ^ 2 := by
  have h1 : (P - 1).IsHermitian := by
    unfold IsHermitian; rw [conjTranspose_sub, hP.eq, conjTranspose_one]
  rw [← gu4m_frob_herm h1]
  have : (P - 1) ^ 2 = P ^ 2 - 2 • P + 1 := by
    rw [pow_two, pow_two]; simp only [sub_mul, mul_sub, Matrix.mul_one, Matrix.one_mul, two_smul]; abel
  rw [this, trace_add, trace_sub, trace_one, Complex.add_re, Complex.sub_re, gu4m_trace_sq hP,
    trace_smul, nsmul_eq_mul]
  have ht := gu4m_trace_eigen hP
  have h2 : (((2 : ℕ) : ℂ) * P.trace).re = 2 * (P.trace).re := by simp [Complex.mul_re]
  rw [h2, ht]
  simp only [Fintype.card_fin, Complex.natCast_re]
  have : ∑ i, (hP.eigenvalues i - 1) ^ 2 = ∑ i, hP.eigenvalues i ^ 2 - 2 * ∑ i, hP.eigenvalues i + n := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]; simp
  rw [this]
def gu4_sc {n m : ℕ} (L R : CMatrix n) (D : Fin m → CMatrix n) : Fin m → CMatrix n :=
  fun i => L * D i * R
lemma gu4_left_mul {n m : ℕ} (C : CMatrix n) (A : Fin m → CMatrix n) :
    leftMoment (fun i => C * A i) = C * leftMoment A * Cᴴ := by
  simp only [leftMoment, Finset.mul_sum, Finset.sum_mul, conjTranspose_mul, Matrix.mul_assoc]
lemma gu4_right_mul {n m : ℕ} (C : CMatrix n) (A : Fin m → CMatrix n) :
    rightMoment (fun i => A i * C) = Cᴴ * rightMoment A * C := by
  simp only [rightMoment, Finset.mul_sum, Finset.sum_mul, conjTranspose_mul, Matrix.mul_assoc]
lemma gu4_tr_eq {n m : ℕ} (A : Fin m → CMatrix n) :
    (trace (leftMoment A)).re = (trace (rightMoment A)).re := by
  simp only [leftMoment, rightMoment, trace_sum]
  congr 1; apply Finset.sum_congr rfl; intro i _; rw [trace_mul_comm]
lemma gu4_eig_re_det {n : ℕ} {P : CMatrix n} (hP : P.IsHermitian) :
    (P.det).re = ∏ i, hP.eigenvalues i := by
  rw [hP.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod (K := ℂ)]; exact RCLike.ofReal_re (K := ℂ) _
lemma gu4_sum_frob {n m : ℕ} (A : Fin m → CMatrix n) :
    ∑ i, frobeniusSquared (A i) = (trace (rightMoment A)).re := by
  simp only [rightMoment, trace_sum, Complex.re_sum, gur_frob_tr]
noncomputable def gu4_Phi {n : ℕ} (L R : CMatrix n) : ℝ := Complex.normSq L.det * Complex.normSq R.det
lemma gu4_ds_norm {n m : ℕ} (A : Fin m → CMatrix n) (h : leftMoment A = 1) :
    doublyStochasticDistance A = frobeniusSquared (rightMoment A - 1) := by
  unfold doublyStochasticDistance; rw [h, sub_self]; simp [frobeniusSquared]
def gurCap {n m : ℕ} (c : ℝ) (D : Fin m → CMatrix n) : Prop :=
  ∀ R : CMatrix n, IsUnit R → c * Complex.normSq R.det ≤ (leftMoment (fun i => D i * R)).det.re
lemma gu4_left_psd {n m : ℕ} (A : Fin m → CMatrix n) : (leftMoment A).PosSemidef :=
  posSemidef_sum _ fun i _ => posSemidef_self_mul_conjTranspose (A i)
lemma gu4_right_psd {n m : ℕ} (A : Fin m → CMatrix n) : (rightMoment A).PosSemidef :=
  posSemidef_sum _ fun i _ => posSemidef_conjTranspose_mul_self (A i)
lemma gu4_left_posDef {n m : ℕ} (A : Fin m → CMatrix n) {c : ℝ} (hc : 0 < c) (h : gurCap c A) :
    (leftMoment A).PosDef := by
  refine (gu4_left_psd A).posDef_iff_det_ne_zero.2 ?_
  intro h0
  have := h 1 isUnit_one
  simp only [Matrix.mul_one, det_one, map_one, mul_one] at this
  rw [h0, Complex.zero_re] at this
  linarith
lemma gu4_rc_mul {n : ℕ} (M : CMatrix n) (w v : Fin n → ℂ) :
    M * (replicateCol (Fin 1) w * replicateRow (Fin 1) v) =
      replicateCol (Fin 1) (M *ᵥ w) * replicateRow (Fin 1) v := by
  ext a b
  simp [Matrix.mul_apply, replicateCol, replicateRow, mulVec, dotProduct, Finset.sum_mul, mul_assoc]
lemma gu4_right_posDef {n m : ℕ} (A : Fin m → CMatrix n) {c : ℝ} (hc : 0 < c) (h : gurCap c A) :
    (rightMoment A).PosDef := by
  refine (gu4_right_psd A).posDef_iff_det_ne_zero.2 ?_
  intro h0
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have hq : star x ⬝ᵥ (rightMoment A *ᵥ x) = ∑ i, star (A i *ᵥ x) ⬝ᵥ (A i *ᵥ x) := by
    simp only [rightMoment, sum_mulVec, dotProduct_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [← mulVec_mulVec, dotProduct_mulVec, star_mulVec]
  rw [hx, dotProduct_zero] at hq
  have hAx : ∀ i, A i *ᵥ x = 0 := by
    intro i
    have hnn : ∀ j ∈ Finset.univ, 0 ≤ star (A j *ᵥ x) ⬝ᵥ (A j *ᵥ x) :=
      fun j _ => dotProduct_star_self_nonneg _
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hq.symm i (Finset.mem_univ _)
    exact dotProduct_star_self_eq_zero.1 this
  have hs : 0 < star x ⬝ᵥ x := dotProduct_star_self_pos_iff.2 hx0
  obtain ⟨hsr, hsi⟩ := Complex.pos_iff.1 hs
  set K := (leftMoment A).det.re
  set sr := (star x ⬝ᵥ x).re
  set t : ℝ := (K / c + 1) / sr
  have ht : 0 ≤ t := by
    have hK : 0 ≤ K := (Complex.nonneg_iff.1 (gu4_left_psd A).det_nonneg).1
    positivity
  set R : CMatrix n := 1 + replicateCol (Fin 1) ((t : ℂ) • x) * replicateRow (Fin 1) (star x)
  have hdet : R.det = ((1 + t * sr : ℝ) : ℂ) := by
    have hdl := det_one_add_replicateCol_mul_replicateRow (ι := Fin 1) ((t : ℂ) • x) (star x)
    simp only [R]
    refine hdl.trans ?_
    rw [dotProduct_smul]
    apply Complex.ext
    · simp [sr]
    · simp [← hsi]
  have hR : IsUnit R := by
    rw [isUnit_iff_isUnit_det, hdet]
    apply IsUnit.mk0
    exact_mod_cast (by positivity : (0:ℝ) < 1 + t * sr).ne'
  have hAR : (fun i => A i * R) = A := by
    funext i
    simp only [R, Matrix.mul_add, Matrix.mul_one, gu4_rc_mul, mulVec_smul, hAx, smul_zero]
    rw [show replicateCol (Fin 1) (0 : Fin n → ℂ) = 0 by ext; simp [replicateCol], Matrix.zero_mul,
      add_zero]
  have h1 := h R hR
  rw [hAR, hdet, Complex.normSq_ofReal] at h1
  have htsr : t * sr = K / c + 1 := by simp only [t]; field_simp
  have hK : 0 ≤ K := (Complex.nonneg_iff.1 (gu4_left_psd A).det_nonneg).1
  have : c * (K / c + 1) ≤ c * ((1 + t * sr) * (1 + t * sr)) := by
    apply mul_le_mul_of_nonneg_left _ hc.le
    rw [htsr]; nlinarith [div_nonneg hK hc.le]
  rw [mul_add, mul_div_cancel₀ _ hc.ne'] at this
  linarith
lemma gu4_cap_sc {n m : ℕ} (D : Fin m → CMatrix n) {c : ℝ} (h : gurCap c D) (L R : CMatrix n)
    (hR : IsUnit R) : gurCap (c * gu4_Phi L R) (gu4_sc L R D) := by
  intro R' hR'
  have e : (fun i => gu4_sc L R D i * R') = fun i => L * (D i * (R * R')) := by
    funext i; simp only [gu4_sc, Matrix.mul_assoc]
  rw [e, gu4_left_mul, det_mul, det_mul, det_conjTranspose, Complex.star_def]
  have hcj : det L * det (leftMoment fun i => D i * (R * R')) * (starRingEnd ℂ) (det L) =
      (Complex.normSq (det L) : ℂ) * det (leftMoment fun i => D i * (R * R')) := by
    rw [← Complex.mul_conj]; ring
  rw [hcj, Complex.re_ofReal_mul]
  have h1 := h (R * R') (hR.mul hR')
  rw [det_mul, map_mul] at h1
  have h2 := Complex.normSq_nonneg L.det
  unfold gu4_Phi
  nlinarith [Complex.normSq_nonneg R.det, Complex.normSq_nonneg R'.det]
lemma gu4_Phi_pos {n : ℕ} (L R : CMatrix n) (hL : IsUnit L) (hR : IsUnit R) : 0 < gu4_Phi L R := by
  unfold gu4_Phi
  exact mul_pos (Complex.normSq_pos.2 ((isUnit_iff_isUnit_det _).1 hL).ne_zero)
    (Complex.normSq_pos.2 ((isUnit_iff_isUnit_det _).1 hR).ne_zero)
lemma gu4_boundB {n m : ℕ} (D : Fin m → CMatrix n) {c : ℝ} (h : gurCap c D) (L R : CMatrix n)
    (hR : IsUnit R) (hnorm : leftMoment (gu4_sc L R D) = 1) : c * gu4_Phi L R ≤ 1 := by
  have := gu4_cap_sc D h L R hR 1 isUnit_one
  simp only [Matrix.mul_one, det_one, map_one, mul_one] at this
  have e : (fun i => gu4_sc L R D i) = gu4_sc L R D := rfl
  rw [e, hnorm, det_one, Complex.one_re] at this
  exact this
lemma gu4_step {n m : ℕ} (hn : 0 < n) (D : Fin m → CMatrix n) {c : ℝ} (hc : 0 < c) (hD : gurCap c D)
    {η : ℝ} (L R : CMatrix n) (hL : IsUnit L) (hR : IsUnit R)
    (hnorm : leftMoment (gu4_sc L R D) = 1) (hbad : η < doublyStochasticDistance (gu4_sc L R D)) :
    ∃ L' R' : CMatrix n, IsUnit L' ∧ IsUnit R' ∧ leftMoment (gu4_sc L' R' D) = 1 ∧
      gu4_Phi L R * Real.exp (η / (4 * n)) ≤ gu4_Phi L' R' := by
  set A := gu4_sc L R D
  have hN := gu4_right_posDef A (mul_pos hc (gu4_Phi_pos L R hL hR)) (gu4_cap_sc D hD L R hR)
  set N := rightMoment A
  have hNH : N.IsHermitian := hN.1
  have hlam : ∀ i, 0 < hNH.eigenvalues i := fun i => hN.eigenvalues_pos i
  set C1 := gur_isq hNH
  have hC1u := gur_isq_unit hNH hlam
  set R1 := R * C1
  have hA1 : gu4_sc L R1 D = fun i => A i * C1 := by
    funext i; simp [gu4_sc, A, R1, Matrix.mul_assoc]
  have hR1 : IsUnit R1 := hR.mul hC1u
  have hM1 := gu4_left_posDef (gu4_sc L R1 D) (mul_pos hc (gu4_Phi_pos L R1 hL hR1))
    (gu4_cap_sc D hD L R1 hR1)
  set M1 := leftMoment (gu4_sc L R1 D)
  have hM1H : M1.IsHermitian := hM1.1
  have hμ : ∀ i, 0 < hM1H.eigenvalues i := fun i => hM1.eigenvalues_pos i
  set C2 := gur_isq hM1H
  have hC2u := gur_isq_unit hM1H hμ
  set L2 := C2 * L
  have hA2 : gu4_sc L2 R1 D = fun i => C2 * gu4_sc L R1 D i := by
    funext i; simp [gu4_sc, L2, Matrix.mul_assoc]
  refine ⟨L2, R1, hC2u.mul hL, hR1, ?_, ?_⟩
  · rw [hA2, gu4_left_mul, gur_isq_herm]; exact gur_isq_norm hM1H hμ
  · have htrN : ∑ i, hNH.eigenvalues i = n := by
      rw [← gu4m_trace_eigen hNH, ← gu4_tr_eq, hnorm, trace_one]; simp
    have htrM1 : ∑ i, hM1H.eigenvalues i = n := by
      rw [← gu4m_trace_eigen hM1H, gu4_tr_eq, hA1, gu4_right_mul, gur_isq_herm,
        gur_isq_norm hNH hlam, trace_one]; simp
    have hfrob : η < ∑ i, (hNH.eigenvalues i - 1) ^ 2 := by
      rw [← gu4_frob_eig hNH, ← gu4_ds_norm A hnorm]; exact hbad
    have hPl : 0 < ∏ i, hNH.eigenvalues i := Finset.prod_pos fun i _ => hlam i
    have hPm : 0 < ∏ i, hM1H.eigenvalues i := Finset.prod_pos fun i _ => hμ i
    have hdN : ∏ i, hNH.eigenvalues i ≤ Real.exp (-η / (4 * n)) := by
      refine (gu4_det_bound hn _ hlam htrN).trans (Real.exp_le_exp.2 ?_)
      have h4 : (0:ℝ) < 4 * n := by positivity
      rw [div_le_div_iff_of_pos_right h4]; linarith
    have hdM : ∏ i, hM1H.eigenvalues i ≤ 1 := by
      have := gu4_amgm _ (fun i => (hμ i).le) one_pos (by rw [htrM1]; simp)
      simpa using this
    have hΦ : gu4_Phi L2 R1 = gu4_Phi L R * (∏ i, hNH.eigenvalues i)⁻¹ * (∏ i, hM1H.eigenvalues i)⁻¹ := by
      simp only [gu4_Phi, L2, R1, det_mul, map_mul, gur_isq_normSq_det hNH hlam, gur_isq_normSq_det hM1H hμ, C1, C2]
      ring
    rw [hΦ]
    have hΦ0 : 0 ≤ gu4_Phi L R := mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
    have e1 : Real.exp (η / (4 * n)) ≤ (∏ i, hNH.eigenvalues i)⁻¹ := by
      rw [le_inv_comm₀ (Real.exp_pos _) hPl, ← Real.exp_neg, ← neg_div]; exact hdN
    have e2 : 1 ≤ (∏ i, hM1H.eigenvalues i)⁻¹ := one_le_inv_iff₀.2 ⟨hPm, hdM⟩
    calc gu4_Phi L R * Real.exp (η / (4 * n)) ≤ gu4_Phi L R * (∏ i, hNH.eigenvalues i)⁻¹ :=
          mul_le_mul_of_nonneg_left e1 hΦ0
      _ = gu4_Phi L R * (∏ i, hNH.eigenvalues i)⁻¹ * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left e2 (mul_nonneg hΦ0 (inv_nonneg.2 hPl.le))
theorem gur_scalable_of_cap {n m : ℕ} (D : Fin m → CMatrix n) {c : ℝ} (hc : 0 < c)
    (hD : gurCap c D) : Scalable D := by
  intro η hη
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    refine ⟨1, 1, ?_⟩
    simpa [doublyStochasticDistance, frobeniusSquared] using hη.le
  by_contra hno
  push Not at hno
  have H : ∀ L R : CMatrix n, IsUnit L → IsUnit R → η < doublyStochasticDistance (gu4_sc L R D) := by
    intro L R hL hR
    exact hno hL.unit hR.unit
  have hM0 := gu4_left_posDef D hc (by simpa [gu4_sc] using hD)
  have hM0H := hM0.1
  have hpos0 : ∀ i, 0 < hM0H.eigenvalues i := fun i => hM0.eigenvalues_pos i
  set L0 := gur_isq hM0H
  have hL0 : IsUnit L0 := gur_isq_unit hM0H hpos0
  have hn0 : leftMoment (gu4_sc L0 1 D) = 1 := by
    have : gu4_sc L0 1 D = fun i => L0 * D i := by funext i; simp [gu4_sc]
    rw [this, gu4_left_mul, gur_isq_herm]; exact gur_isq_norm hM0H hpos0
  set q := Real.exp (η / (4 * n))
  have iter : ∀ t : ℕ, ∃ L R : CMatrix n, IsUnit L ∧ IsUnit R ∧ leftMoment (gu4_sc L R D) = 1 ∧
      gu4_Phi L0 1 * q ^ t ≤ gu4_Phi L R := by
    intro t
    induction t with
    | zero => exact ⟨L0, 1, hL0, isUnit_one, hn0, by simp⟩
    | succ t ih =>
      obtain ⟨L, R, hL, hR, hnorm, hΦ⟩ := ih
      obtain ⟨L', R', hL', hR', hnorm', hΦ'⟩ := gu4_step hn D hc hD L R hL hR hnorm (H L R hL hR)
      refine ⟨L', R', hL', hR', hnorm', ?_⟩
      rw [pow_succ, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hΦ (Real.exp_pos _).le).trans hΦ'
  have hΦ0 : 0 < gu4_Phi L0 1 := gu4_Phi_pos L0 1 hL0 isUnit_one
  have hq : 1 < q := by
    have : (0:ℝ) < n := by exact_mod_cast hn
    have hp : 0 < η / (4 * n) := by positivity
    have := Real.add_one_lt_exp hp.ne'
    linarith
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt (1 / (c * gu4_Phi L0 1)) hq
  obtain ⟨L, R, hL, hR, hnorm, hΦ⟩ := iter t
  have hB := gu4_boundB D hD L R hR hnorm
  rw [div_lt_iff₀ (mul_pos hc hΦ0)] at ht
  nlinarith
end CommutativeRankNC.Approximation
open CommutativeRankNC.Approximation in
theorem solution {n m : ℕ} (D : Fin m → CMatrix n) :
    Scalable D ↔ DimensionNondecreasing D := by
  refine ⟨gur_dn_of_scalable D, fun h => ?_⟩
  obtain ⟨c, hc, hcap⟩ := gur_cap_of_dn D h
  exact gur_scalable_of_cap D hc hcap
