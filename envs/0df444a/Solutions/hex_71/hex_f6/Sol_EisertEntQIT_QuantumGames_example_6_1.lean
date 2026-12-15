-- Prove2me | solution 1 for EisertEntQIT.QuantumGames.example_6_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T13:14:29.007021+00:00
-- url     : https://prove2.me/submissions/ed5849d7-55ea-4b27-ab62-9a6a861704dd

import Mathlib
import Definitions.hex_ef.hex_de.Def_EisertEntQIT_QuantumGames_TwoQubitGame

open scoped Kronecker Matrix

namespace EisertEntQIT.QuantumGames.Ex61

open EisertEntQIT.QuantumGames

lemma trace_proj_mul_proj (v w : TwoQubitVec) :
    Matrix.trace (Matrix.vecMulVec v (star v) * Matrix.vecMulVec w (star w)) =
      (star v ⬝ᵥ w) * star (star v ⬝ᵥ w) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
    Finset.sum_mul_sum, star_sum, star_mul', star_star, Pi.star_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma localAction_proj (ψ : TwoQubitVec) (U V : Op) :
    localAction (projector ψ) U V =
      Matrix.vecMulVec ((U ⊗ₖ V) *ᵥ ψ) (star ((U ⊗ₖ V) *ᵥ ψ)) := by
  rw [localAction, projector, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

lemma outcomeProb_eq (ψ : TwoQubitVec) (U V : Op) (x y : Fin 2) :
    outcomeProb ψ (localAction (projector ψ) U V) x y =
      Complex.normSq (star (outcomeVec ψ x y) ⬝ᵥ ((U ⊗ₖ V) *ᵥ ψ)) := by
  rw [outcomeProb, localAction_proj, projector, trace_proj_mul_proj, Complex.star_def,
    Complex.mul_conj, Complex.ofReal_re]


lemma sqrt2_inv_sq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by
  rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

lemma amp (a b : ℝ) (x y : Fin 2) :
    star (outcomeVec psiCC x y) ⬝ᵥ ((rot a ⊗ₖ rot b) *ᵥ psiCC) =
      ((![Real.cos (a / 2), Real.sin (a / 2)] x * ![Real.cos (b / 2), Real.sin (b / 2)] y : ℝ) :
        ℂ) := by
  fin_cases x <;> fin_cases y <;>
  simp [outcomeVec, classicalOp, opC, opD, psiCC, rot, dotProduct, Matrix.mulVec,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Pi.single_apply] <;>
  ring_nf <;> simp only [sqrt2_inv_sq, Complex.I_sq] <;> ring


lemma payoff_rot (T : Fin 2 → Fin 2 → ℝ) (a b : ℝ) :
    payoff psiCC T (rot a) (rot b) =
      ∑ x : Fin 2, ∑ y : Fin 2, T x y *
        (![Real.cos (a / 2) ^ 2, Real.sin (a / 2) ^ 2] x *
          ![Real.cos (b / 2) ^ 2, Real.sin (b / 2) ^ 2] y) := by
  simp only [payoff, expectedPayoff, outcomeProb_eq, amp, Complex.normSq_ofReal]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  congr 1
  fin_cases x <;> fin_cases y <;> simp <;> ring

/-- Alice's PD pay-off in terms of `p = cos²(θA/2)`, `q = cos²(θB/2)`. -/
lemma pdA_rot (a b : ℝ) :
    pdPayoffA (rot a) (rot b) =
      -(Real.cos (a / 2) ^ 2 * Real.cos (b / 2) ^ 2) - Real.cos (a / 2) ^ 2 +
        4 * Real.cos (b / 2) ^ 2 + 1 := by
  rw [pdPayoffA, payoff_rot]
  simp [Fin.sum_univ_two, pdTableA, Real.sin_sq]
  ring

lemma pdB_rot (a b : ℝ) :
    pdPayoffB (rot a) (rot b) =
      -(Real.cos (a / 2) ^ 2 * Real.cos (b / 2) ^ 2) - Real.cos (b / 2) ^ 2 +
        4 * Real.cos (a / 2) ^ 2 + 1 := by
  rw [pdPayoffB, payoff_rot]
  simp [Fin.sum_univ_two, pdTableB, Real.sin_sq]
  ring

lemma opC_eq : opC = rot 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [opC, rot]

lemma opD_eq : opD = rot Real.pi := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [opD, rot]

lemma cos_half_eq_zero {θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi) (h : Real.cos (θ / 2) ^ 2 = 0) :
    θ = Real.pi := by
  by_contra hne
  have hlt : θ < Real.pi := lt_of_le_of_ne hθ.2 hne
  have : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith⟩
  have := pow_pos this 2
  linarith

end EisertEntQIT.QuantumGames.Ex61

open EisertEntQIT.QuantumGames EisertEntQIT.QuantumGames.Ex61 in
theorem solution :
    opC = rot 0 ∧ opD = rot Real.pi ∧
    (∀ θA ∈ Set.Icc 0 Real.pi, ∀ θB ∈ Set.Icc 0 Real.pi,
      pdPayoffA (rot θA) (rot θB) =
          3 * |Real.cos (θA / 2) * Real.cos (θB / 2)| ^ 2 +
            5 * |Real.cos (θB / 2) * Real.sin (θA / 2)| ^ 2 +
            |Real.sin (θA / 2) * Real.sin (θB / 2)| ^ 2 ∧
      pdPayoffB (rot θA) (rot θB) =
          3 * |Real.cos (θA / 2) * Real.cos (θB / 2)| ^ 2 +
            5 * |Real.sin (θB / 2) * Real.cos (θA / 2)| ^ 2 +
            |Real.sin (θA / 2) * Real.sin (θB / 2)| ^ 2 ∧
      pdPayoffA (rot θA) (rot θB) =
          ∑ x : Fin 2, ∑ y : Fin 2, pdTableA x y *
            (![Real.cos (θA / 2) ^ 2, Real.sin (θA / 2) ^ 2] x *
              ![Real.cos (θB / 2) ^ 2, Real.sin (θB / 2) ^ 2] y) ∧
      pdPayoffB (rot θA) (rot θB) =
          ∑ x : Fin 2, ∑ y : Fin 2, pdTableB x y *
            (![Real.cos (θA / 2) ^ 2, Real.sin (θA / 2) ^ 2] x *
              ![Real.cos (θB / 2) ^ 2, Real.sin (θB / 2) ^ 2] y)) ∧
    (∀ EA ∈ S61, ∀ EB ∈ S61,
      pdPayoffA EA EB ≤ pdPayoffA opD EB ∧ pdPayoffB EA EB ≤ pdPayoffB EA opD) ∧
    IsDominantEquilibrium S61 S61 pdPayoffA pdPayoffB opD opD ∧
    IsNashEquilibrium S61 S61 pdPayoffA pdPayoffB opD opD ∧
    (∀ EA EB : Op, IsNashEquilibrium S61 S61 pdPayoffA pdPayoffB EA EB → EA = opD ∧ EB = opD) ∧
    pdPayoffA opD opD = 1 ∧ pdPayoffB opD opD = 1 ∧
    pdPayoffA opC opC = 3 ∧ pdPayoffB opC opC = 3 ∧
    ¬ IsParetoOptimal S61 S61 pdPayoffA pdPayoffB opD opD := by
  have hD : opD ∈ S61 := ⟨Real.pi, ⟨Real.pi_pos.le, le_rfl⟩, opD_eq⟩
  have hC : opC ∈ S61 := ⟨0, ⟨le_rfl, Real.pi_pos.le⟩, opC_eq⟩
  have hDA : pdPayoffA opD opD = 1 := by rw [opD_eq, pdA_rot]; simp
  have hDB : pdPayoffB opD opD = 1 := by rw [opD_eq, pdB_rot]; simp
  have hCA : pdPayoffA opC opC = 3 := by rw [opC_eq, pdA_rot]; norm_num
  have hCB : pdPayoffB opC opC = 3 := by rw [opC_eq, pdB_rot]; norm_num
  have hdom : ∀ EA ∈ S61, ∀ EB ∈ S61,
      pdPayoffA EA EB ≤ pdPayoffA opD EB ∧ pdPayoffB EA EB ≤ pdPayoffB EA opD := by
    rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩
    rw [opD_eq, pdA_rot, pdA_rot, pdB_rot, pdB_rot]
    simp only [Real.cos_pi_div_two]
    constructor <;> nlinarith [sq_nonneg (Real.cos (a / 2)), sq_nonneg (Real.cos (b / 2)),
      mul_nonneg (sq_nonneg (Real.cos (a / 2))) (sq_nonneg (Real.cos (b / 2)))]
  have hNash : IsNashEquilibrium S61 S61 pdPayoffA pdPayoffB opD opD :=
    ⟨hD, hD, fun y => (hdom y.1 y.2 opD hD).1, fun y => (hdom opD hD y.1 y.2).2⟩
  refine ⟨opC_eq, opD_eq, ?_, hdom, ⟨⟨hD, fun a ha b hb => (hdom a ha b hb).1⟩,
    ⟨hD, fun a ha b hb => (hdom a ha b hb).2⟩⟩, hNash, ?_, hDA, hDB, hCA, hCB, ?_⟩
  · intro a _ b _
    refine ⟨?_, ?_, by rw [pdPayoffA, payoff_rot], by rw [pdPayoffB, payoff_rot]⟩
    · rw [pdPayoffA, payoff_rot]
      simp only [abs_mul, mul_pow, sq_abs]
      simp [Fin.sum_univ_two, pdTableA]
      ring
    · rw [pdPayoffB, payoff_rot]
      simp only [abs_mul, mul_pow, sq_abs]
      simp [Fin.sum_univ_two, pdTableB]
      ring
  · rintro EA EB ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, hA, hB⟩
    have h1 := hA ⟨opD, hD⟩
    have h2 := hB ⟨opD, hD⟩
    simp only [opD_eq, pdA_rot, pdB_rot] at h1 h2
    simp only [Real.cos_pi_div_two] at h1 h2
    have hp : Real.cos (a / 2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (Real.cos (a / 2)), sq_nonneg (Real.cos (b / 2)),
        mul_nonneg (sq_nonneg (Real.cos (a / 2))) (sq_nonneg (Real.cos (b / 2)))]
    have hq : Real.cos (b / 2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (Real.cos (a / 2)), sq_nonneg (Real.cos (b / 2)),
        mul_nonneg (sq_nonneg (Real.cos (a / 2))) (sq_nonneg (Real.cos (b / 2)))]
    rw [cos_half_eq_zero ha hp, cos_half_eq_zero hb hq, opD_eq]
    exact ⟨rfl, rfl⟩
  · rintro ⟨-, -, hP⟩
    exact hP ⟨opC, hC, opC, hC, by rw [hDA, hCA]; norm_num, by rw [hDB, hCB]; norm_num,
      Or.inl (by rw [hDA, hCA]; norm_num)⟩
