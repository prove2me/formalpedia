-- Prove2me | solution 1 for GlobalTheory.Unf.CutChar.exists_psiE_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T00:07:39.885987+00:00
-- url     : https://prove2.me/submissions/1e971c86-656e-489d-aa11-370b37fc219d

import Mathlib
import Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerBF
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_f4.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentBesselCharacterLawsStatement
import Definitions.hex_61.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixedModelCentralTermsViaGramMatricesStatement
import Definitions.hex_a0.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TransvectionIsUnitaryAdelicStatement
import Definitions.hex_ac.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TransvectionStrictUpperMemFlagUnipotentRadicalStatement
import Definitions.hex_73.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsTransvectionFixingFirstVectorsSumStatement
import Definitions.hex_68.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsTransvectionFixingIsotropicLastSumStatement
import Definitions.hex_02.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjBesselCharacterIsUnfoldingThetaFunctionOfGra
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9b.hex_c8.Thm_Formalism_L2_Col_CoefPk_finrank_pos
import Theorems.hex_15.hex_19.Thm_GlobalTheory_BesselChar_trace_incA
import Theorems.hex_3b.hex_5e.Thm_GlobalTheory_SkewPairing_trace_incA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.CutChar
namespace GlobalTheory.Unf.CutChar
theorem _root_.solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ), IsStdChar D ψ (-1) → ∃ s : AE D, psiE ψ s ≠ 1 := by
  intro D ψ hψ
  obtain ⟨x₀, hx₀⟩ := hψ.1.2.2.2
  set q : D.host.F := Algebra.trace D.host.F D.host.E 1 with hq
  have hq0 : q ≠ 0 := by
    rw [hq, ← map_one (algebraMap D.host.F D.host.E), Algebra.trace_algebraMap, nsmul_eq_mul, mul_one]
    exact_mod_cast (Module.finrank_pos (R := D.host.F) (M := D.host.E)).ne'
  refine ⟨(x₀ * algebraMap D.host.F (AF D.host.F) q⁻¹) • incA D 1, ?_⟩
  rw [psiE, map_smul, GlobalTheory.BesselChar.trace_incA, ← hq, smul_eq_mul, mul_assoc, ← map_mul,
    inv_mul_cancel₀ hq0, map_one, mul_one]
  exact hx₀
end GlobalTheory.Unf.CutChar
