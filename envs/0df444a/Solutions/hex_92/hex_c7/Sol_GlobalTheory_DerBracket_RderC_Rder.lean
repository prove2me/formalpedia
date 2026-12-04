-- Prove2me | solution 1 for GlobalTheory.DerBracket.RderC_Rder
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:15:35.627489+00:00
-- url     : https://prove2.me/submissions/5457791e-8670-4bb9-9a07-cfc05157686b

import Mathlib
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_74.hex_c2.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsGrowthSobNeTopOfIsAutFunSm
import Definitions.hex_63.hex_20.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RWordRTrAdelic
import Definitions.hex_74.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsModGrowthExpLeNormInfPow
import Definitions.hex_ea.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSmoothFunctionsOfClosedRightDerivatives
import Definitions.hex_3b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCuspFunctionClosedUnderOperations
import Definitions.hex_fd.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ComplexDerivativeRightDerivativeCommutator
import Theorems.hex_dd.hex_ef.Thm_GlobalTheory_DerBracket_bracket_mem_lieAt
import Theorems.hex_7b.hex_c6.Thm_GlobalTheory_DerBracket_Rder_bracket
import Theorems.hex_14.hex_ea.Thm_GlobalTheory_DerBracket_Rder_comm
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_e6.hex_76.Thm_GlobalTheory_Mem_AutSpace_Rder_add
import Theorems.hex_06.hex_86.Thm_GlobalTheory_Mem_AutSpace_Rder_mem
import Theorems.hex_8d.hex_82.Thm_GlobalTheory_Mem_AutSpace_Rder_smul
import Theorems.hex_69.hex_5c.Thm_GlobalTheory_SmoothAutCheck_RderC_eq
import Theorems.hex_7d.hex_0a.Thm_GlobalTheory_SmoothAutCheck_parts_mem
import Theorems.hex_a3.hex_67.Thm_GlobalTheory_SmoothAutCheck_parts_sum
import Theorems.hex_56.hex_33.Thm_P2M_Formalism_L2_Indef_Examples__conjAt_6819ae325d9e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.DerBracket
open GlobalTheory.Mem.AutSpace GlobalTheory.Mem.RealTranslate
variable {D : D7} {θ : InfFam D} {V : HSp D}
private theorem commutator_add_I_smul' {n : ℕ} (A B X : Matrix (Fin n) (Fin n) ℂ) :
    (A + Complex.I • B) * X - X * (A + Complex.I • B) = (A * X - X * A) + Complex.I • (B * X - X * B) := by
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
  abel
end GlobalTheory.DerBracket
end
end

set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DerBracket
open GlobalTheory.Mem.AutSpace GlobalTheory.Mem.RealTranslate
variable {D : D7} {θ : InfFam D} {V : HSp D}
namespace GlobalTheory.DerBracket
theorem _root_.solution : ∀ (D : D7) (θ : InfFam D), IsInfFam θ → ∀ (V : HSp D) (τ τ' : D.what₂.Tau) (Z : Matrix (Fin V.rank) (Fin V.rank) ℂ), ∀ X ∈ lieAt V τ, ∀ φ ∈ GlobalTheory.Mem.AutSpace.SmFun θ V, (RderC θ V τ Z (Rder θ V τ X φ) = Rder θ V τ X (RderC θ V τ Z φ) + RderC θ V τ (Z * X - X * Z) φ) ∧ (τ' ≠ τ → RderC θ V τ' Z (Rder θ V τ X φ) = Rder θ V τ X (RderC θ V τ' Z φ)) := by
  intro D θ hθ V τ τ' Z X hX φ hφ
  constructor
  ·
    obtain ⟨hA, hB⟩ := GlobalTheory.SmoothAutCheck.parts_mem V τ Z
    have hZ := GlobalTheory.SmoothAutCheck.parts_sum V τ Z
    set A := (1 / 2 : ℂ) • (Z + conjAt V τ Z) with hAdef
    set B := (1 / (2 * Complex.I)) • (Z - conjAt V τ Z) with hBdef
    have hc := commutator_add_I_smul' A B X
    rw [hZ] at hc
    have hAX := bracket_mem_lieAt hA hX
    have hBX := bracket_mem_lieAt hB hX
    have e1 : RderC θ V τ (Z * X - X * Z) φ =
        Rder θ V τ (A * X - X * A) φ + Complex.I • Rder θ V τ (B * X - X * B) φ := by
      rw [hc, GlobalTheory.Mem.RealTranslate.RderC_add hθ hφ, GlobalTheory.Mem.RealTranslate.RderC_smul hθ hφ,
        GlobalTheory.SmoothAutCheck.RderC_eq θ V τ hAX, GlobalTheory.SmoothAutCheck.RderC_eq θ V τ hBX]
    rw [e1]
    show Rder θ V τ A (Rder θ V τ X φ) + Complex.I • Rder θ V τ B (Rder θ V τ X φ) =
      Rder θ V τ X (Rder θ V τ A φ + Complex.I • Rder θ V τ B φ) + _
    rw [Rder_bracket hθ hφ hA hX, Rder_bracket hθ hφ hB hX,
      Rder_add (Rder_mem hφ hA) ((SmFun θ V).smul_mem _ (Rder_mem hφ hB)) hX, Rder_smul]
    rw [smul_add]
    abel
  ·
    intro hne
    obtain ⟨hA, hB⟩ := GlobalTheory.SmoothAutCheck.parts_mem V τ' Z
    show Rder θ V τ' ((1 / 2 : ℂ) • (Z + conjAt V τ' Z)) (Rder θ V τ X φ) +
        Complex.I • Rder θ V τ' ((1 / (2 * Complex.I)) • (Z - conjAt V τ' Z)) (Rder θ V τ X φ) =
      Rder θ V τ X (Rder θ V τ' ((1 / 2 : ℂ) • (Z + conjAt V τ' Z)) φ +
        Complex.I • Rder θ V τ' ((1 / (2 * Complex.I)) • (Z - conjAt V τ' Z)) φ)
    rw [Rder_add (Rder_mem hφ hA) ((SmFun θ V).smul_mem _ (Rder_mem hφ hB)) hX, Rder_smul,
      Rder_comm hθ hφ hne hA hX, Rder_comm hθ hφ hne hB hX]
end GlobalTheory.DerBracket
