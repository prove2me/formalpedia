-- Prove2me | solution 1 for GlobalTheory.UCls.Model.joint_hyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:39:11.334152+00:00
-- url     : https://prove2.me/submissions/9438b26f-a086-4431-803f-d6f95f43b678

import Mathlib
import Definitions.hex_a1.hex_a7.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DefiniteBound
import Definitions.hex_00.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_OneAddZeta21PowSevenAddPowFourteenEqZero
import Definitions.hex_3b.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_SingleMemIntVec
import Definitions.hex_a7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FirstMinimumInvariantContinuousPosOnFrames
import Definitions.hex_b3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicElementLatticeFullAndCompletion
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_31.hex_9c.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_MuCardLeTwo
import Definitions.hex_39.hex_b7.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_PosOfTorusNoLe
import Theorems.hex_2e.hex_b7.Thm_GlobalTheory_UCls_Model_exists_field
import Theorems.hex_b3.hex_f4.Thm_GlobalTheory_UCls_Model_selfDual_one
import Theorems.hex_c2.hex_b5.Thm_GlobalTheory_UCls_Model_pos_one
import Theorems.hex_14.hex_96.Thm_GlobalTheory_UCls_Model_component_hyp
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UCls GlobalTheory.UCls.Model
open NumberField Matrix GlobalTheory.AdLat ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates ReciprocityTheory.ChartRestriction.G.AR.Inst
open GlobalTheory.Up.Definite
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.UCls.Model
theorem _root_.solution (hT : TorusBound) (r M : ℕ) (hr : 2 ≤ r) (hM : 3 ≤ M) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsCMField E) (h : ℕ) (X : Data E r) (x0 : Frame X.Ψ r)
      (FF : Set (V (nd X))),
      Unr E ∧ (∀ u : E, IsOfFinOrder u → u = 1 ∨ u = -1) ∧ SelfDualLat (1 : Matrix (Fin r) (Fin r) E) (intVec E r) ∧
      (∀ (τ : E →+* ℂ) (x : Fin r → E), x ≠ 0 → 0 < (τ (herm (1 : Matrix (Fin r) (Fin r) E) x x)).re) ∧
      torusNo (IsCMField.complexConj E) 1 (intVec E r : Set (Fin r → E)) M ≤ h ∧
      IsUA (IsCMField.complexConj E) (1 : Matrix (Fin r) (Fin r) E) 1 ∧ X.Gm = 1 ∧
      (X.Λ : Set (Fin r → E)) = latOf (maximalRealSubfield E) 1 (intVec E r : Set (Fin r → E)) ∧
      (∀ γ, γ ∈ X.Γ ↔ IsUStab 1 X.Λ γ ∧
        ∀ x ∈ X.Λ, ∃ y ∈ X.Λ, (γ : Matrix (Fin r) (Fin r) E) *ᵥ x - x = M • y) ∧
      IsOrth X x0 ∧ IsFundSet X x0 FF := by
  obtain ⟨E, _, _, _, hU, hm⟩ := exists_field
  obtain ⟨X, x0, FF, h⟩ := component_hyp (E := E) (r := r) hM
  exact ⟨E, inferInstance, inferInstance, inferInstance, _, X, x0, FF, hU, hm, selfDual_one, pos_one,
    hT E r M 1 _ (by omega) (by omega) hU selfDual_one, h⟩
end GlobalTheory.UCls.Model
