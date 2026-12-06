-- Prove2me | solution 1 for PositivityTheory.RL.Fock.Heis.exists_fockMap
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:24:43.368631+00:00
-- url     : https://prove2.me/submissions/7ed59065-1e16-44fe-a8d6-6cd7958a2130

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_b3.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLActs
import Definitions.hex_ed.hex_23.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBoundPolyMulExp
import Definitions.hex_94.hex_1e.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFock
import Theorems.hex_13.hex_e9.Thm_PositivityTheory_RL_Fock_Heis_ccr
import Theorems.hex_b0.hex_6e.Thm_PositivityTheory_RL_Fock_Heis_exists_vac
import Theorems.hex_79.hex_80.Thm_PositivityTheory_RL_Fock_exists_fock
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped SchwartzMap LineDeriv
open MeasureTheory Complex
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.Fock
open PositivityTheory.RL.Fock.Heis
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {L : Type} [Fintype L] (H : Heis V L) [FiniteDimensional ℝ V]
variable {H}
variable (H)
theorem solution : ∃ φ : MvPolynomial L ℂ →ₗ[ℂ] 𝓢(V, ℂ), Function.Injective φ ∧ ∀ c P, H.D c (φ P) = φ (hop c P) := by
  classical
  obtain ⟨G, hG, hv, -⟩ := H.exists_vac
  set r : ℂ := ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) with hr
  have hr2 : r * r = 2 * Real.pi := by
    rw [hr, ← ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; ring
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hr0 : r ≠ 0 := fun e => by rw [e, mul_zero] at hr2; exact mul_ne_zero two_ne_zero hpi hr2.symm
  let a : L → Module.End ℂ 𝓢(V, ℂ) := fun l => H.Dl (Pi.single l 1)
  let b : L → Module.End ℂ 𝓢(V, ℂ) := fun l => H.Dl (I • Pi.single l 1)
  have hc : ∀ c c', H.Dl c * H.Dl c' = H.Dl c' * H.Dl c + (4 * Real.pi * I * (∑ l, c l * star (c' l)).im : ℂ) • 1 :=
    fun c c' => LinearMap.ext fun f => H.ccr c c' f
  have haa : ∀ l l', a l * a l' = a l' * a l := fun l l' => by
    rw [hc]; by_cases h : l = l' <;> simp [Pi.single_apply, h, @eq_comm _ l' l, a]
  have hbb : ∀ l l', b l * b l' = b l' * b l := fun l l' => by
    rw [hc]; by_cases h : l = l' <;> simp [Pi.single_apply, h, @eq_comm _ l' l, b]
  have hab : ∀ l l', a l * b l' = b l' * a l + (-4 * Real.pi * I * if l = l' then 1 else 0 : ℂ) • 1 := fun l l' => by
    rw [hc]; by_cases h : l = l' <;> simp [Pi.single_apply, h, @eq_comm _ l' l, a, b]
  have hba : ∀ l l', b l * a l' = a l' * b l + (4 * Real.pi * I * if l = l' then 1 else 0 : ℂ) • 1 := fun l l' => by
    rw [hc]; by_cases h : l = l' <;> simp [Pi.single_apply, h, @eq_comm _ l' l, a, b]
  obtain ⟨φ, h1, h2, h3⟩ := exists_fock (fun l => (2 * r)⁻¹ • (a l - I • b l)) (fun l => (2 * r)⁻¹ • (-a l - I • b l))
    (fun l l' => by
      simp only [smul_mul_smul_comm, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
      rw [haa l l', hbb l l', hab l l', hba l l']
      module)
    (fun l l' => by
      have e : (if l = l' then 1 else 0 : Module.End ℂ 𝓢(V, ℂ)) =
          ((2 * r)⁻¹ * (2 * r)⁻¹ * (-8 * Real.pi * (I * I) * if l = l' then 1 else 0)) • 1 := by
        rw [I_mul_I]
        split_ifs
        · rw [show (2 * r)⁻¹ * (2 * r)⁻¹ * (-8 * Real.pi * -1 * 1) = 1 by
            field_simp; linear_combination (-4) * hr2, one_smul]
        · simp
      rw [e]
      simp only [smul_mul_smul_comm, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, neg_mul, mul_neg]
      rw [haa l l', hbb l l', hab l l', hba l l']
      module)
    G hG (fun l => by
      have e : b l G = I • a l G := hv _
      simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.neg_apply, e, smul_smul, I_mul_I]
      simp)
  refine ⟨φ, h1, fun c P => ?_⟩
  have e : c = ∑ l, ((c l).re • (Pi.single l 1 : L → ℂ) + (c l).im • I • (Pi.single l 1 : L → ℂ)) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply, Finset.sum_add_distrib]
  have e2 : H.Dl c = ∑ l, (((c l).re : ℂ) • a l + ((c l).im : ℂ) • b l) := by
    conv_lhs => rw [e]
    simp only [map_sum, map_add, map_smul, coe_smul, a, b]
  change H.Dl c (φ P) = _
  rw [e2]
  simp only [hop, ← hr, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.add_apply, map_smul, map_sum,
    map_sub, LinearMap.mulLeft_apply, Derivation.coeFn_coe, h2, h3, Finset.smul_sum, LinearMap.neg_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  have e3 : c l = (c l).re + (c l).im * I := (re_add_im _).symm
  have e4 : star (c l) = (c l).re - (c l).im * I := by apply Complex.ext <;> simp
  have e5 : r * (2 * r)⁻¹ = 1 / 2 := by field_simp
  generalize ((c l).re : ℂ) = x, ((c l).im : ℂ) = y at e3 e4 ⊢
  rw [e4, e3]
  match_scalars
  · linear_combination (-2 * x) * e5
  · linear_combination (-2 * y) * e5 + (2 * y * r * (2 * r)⁻¹) * I_mul_I
