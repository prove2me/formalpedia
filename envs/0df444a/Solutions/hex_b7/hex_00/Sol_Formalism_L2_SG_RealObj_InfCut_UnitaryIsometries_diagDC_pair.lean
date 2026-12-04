-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries.diagDC_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:03:54.258169+00:00
-- url     : https://prove2.me/submissions/6beef6e9-c617-4d3a-b74b-581bdba8f9f2

import Mathlib
import Definitions.hex_ca.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_UnitaryIsometries
import Definitions.hex_9a.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacobianCoordinates
import Definitions.hex_74.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHDef
import Definitions.hex_00.hex_37.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_HermitianZZEqNeg
import Theorems.hex_66.hex_c0.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_hJ_zero_left
import Theorems.hex_9b.hex_8d.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_famSc_castSucc
import Theorems.hex_29.hex_d0.Thm_P2M_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_famSc_last__852af07d0f0b
import Theorems.hex_38.hex_a7.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_diagDC_core
import Theorems.hex_b4.hex_74.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_inS_of_fix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj
variable {n r : ℕ} (ε : Fin n → Bool)
namespace Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries
theorem _root_.solution (sc : ℝ) (e : Fin r → Fin n → ℂ) (z z' : Fin n → ℂ) (T T' : ℝ)
    (hee : ∀ a b, hJ ε (e a) (e b) = 0) (hez : ∀ a, hJ ε (e a) z = 0) (hez' : ∀ a, hJ ε (e a) z' = 0)
    (hzz : hJ ε z z = -(T : ℂ)) (hzz' : hJ ε z' z' = -(T' : ℂ))
    (c : Fin (r + 1) → ℂ) (hc : ∀ l, c l ≠ 0) (hG : 0 < Gv T T' (Matrix.diagonal c))
    (g g' : Formalism.REAL.UJ ε)
    (h1 : Zhat ε (famSc sc e z) (famSc sc e z') (Formalism.MainNotions.S.uMat g) = Matrix.diagonal c)
    (h2 : Zhat ε (famSc sc e z) (famSc sc e z') (Formalism.MainNotions.S.uMat g') = Matrix.diagonal c) :
    ∃ s s' : Formalism.REAL.UJ ε, InS e z (Formalism.MainNotions.S.uMat s) ∧ InS e z' (Formalism.MainNotions.S.uMat s') ∧ g' = s * g * s'⁻¹ := by
  obtain ⟨s, hse, hsz, hsg⟩ := diagDC_core ε sc e z z' T T' hee hez hez' hzz hzz' c hc hG g g' h1 h2
  have hmul : ∀ a b : Formalism.REAL.UJ ε, Formalism.MainNotions.S.uMat (a * b) = Formalism.MainNotions.S.uMat a * Formalism.MainNotions.S.uMat b :=
    fun _ _ => rfl
  have hinv : Formalism.MainNotions.S.uMat g'⁻¹ * Formalism.MainNotions.S.uMat g' = 1 := by
    rw [← hmul, inv_mul_cancel]
    rfl
  have hfix : ∀ b, Formalism.MainNotions.S.uMat (g'⁻¹ * s * g) *ᵥ famSc sc e z' b = famSc sc e z' b := by
    intro b
    rw [hmul, hmul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hsg b, Matrix.mulVec_mulVec, hinv,
      Matrix.one_mulVec]
  have he' : ∀ a, Formalism.MainNotions.S.uMat (g'⁻¹ * s * g) *ᵥ e a = e a := by
    intro a
    have hs0 : ((sc : ℂ) ^ (r - a.1))⁻¹ ≠ 0 := by
      intro h0
      have h5 := congrFun (congrFun h1 a.castSucc) a.castSucc
      rw [Matrix.diagonal_apply_eq] at h5
      have h3 : Zhat ε (famSc sc e z) (famSc sc e z') (Formalism.MainNotions.S.uMat g) a.castSucc a.castSucc = 0 := by
        show hJ ε (famSc sc e z a.castSucc) _ = 0
        rw [famSc_castSucc, h0, zero_smul, hJ_zero_left]
      exact hc _ (h5.symm.trans h3)
    have h4 := hfix a.castSucc
    rw [famSc_castSucc, Matrix.mulVec_smul] at h4
    exact smul_right_injective _ hs0 h4
  have hz' : Formalism.MainNotions.S.uMat (g'⁻¹ * s * g) *ᵥ z' = z' := by
    have h4 := hfix (Fin.last r)
    rwa [famSc_last'] at h4
  exact ⟨s, g'⁻¹ * s * g, inS_of_fix hse hsz, inS_of_fix he' hz', by group⟩
end Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries
