-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.Core.SelfDual.coe_LL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:30:42.708546+00:00
-- url     : https://prove2.me/submissions/047d9bb3-b5d9-4de9-baf7-657c8cdf8d9b

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_99.hex_2a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_StandardAdelicCharacterStatement
import Definitions.hex_01.hex_40.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicHaarMeasureLinearChangeStatement
import Definitions.hex_a4.hex_9d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesSelfDualStatement
import Definitions.hex_5b.hex_0f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AnnihilatorOfAnnihilatorLeStatement
import Definitions.hex_7c.hex_67.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_WeilRepresentationQuadraticDatum
import Theorems.hex_f0.hex_71.Thm_GlobalTheory_CompanionTheory_SW_Core_SelfDual_Bf_smul_one
import Theorems.hex_dd.hex_6a.Thm_GlobalTheory_CompanionTheory_SW_Core_SelfDual_mem_Gs_iff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Core GlobalTheory.CompanionTheory.SW.Core.SelfDual
variable {F : Type} [Field F] [NumberField F] {ι : Type}
variable [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.SW.Core.SelfDual
theorem _root_.solution {c : F} (hc : c ≠ 0) :
    (LL ι c : Set (ι → A F)) = Gs (c • (1 : Matrix ι ι F)) (Oh F) := by
  have hd : (c • (1 : Matrix ι ι F)).det ≠ 0 := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ hc
  have hi : (c • (1 : Matrix ι ι F))⁻¹ = c⁻¹ • 1 := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hc, one_smul]
  ext x
  have e : (algebraMap F (A F) c⁻¹ • (1 : Matrix ι ι (A F))) *ᵥ x =
      fun i => algebraMap F (A F) c⁻¹ * x i := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  rw [mem_Gs_iff hd, hi, Bf_smul_one, e]
  exact Iff.rfl
end GlobalTheory.CompanionTheory.SW.Core.SelfDual
