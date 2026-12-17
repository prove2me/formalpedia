-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MatchLinear.charpoly_nrmL_twConj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T18:50:44.105568+00:00
-- url     : https://prove2.me/submissions/c018f458-fa33-43b5-b099-d5063a703ffb

import Mathlib
import Definitions.hex_de.hex_f0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_MatchT
import Definitions.hex_10.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyNrmLTwConj
import Definitions.hex_65.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularOrbitConjCompactModCentralizerUnitary
import Definitions.hex_76.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalSupportFacts
import Definitions.hex_ff.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueAdmissibleLocalComponentDefiniteUnit
import Definitions.hex_98.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousInvolutiveLocalTransposeInverse
import Definitions.hex_f3.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgEqZeroOfInfiniteRange
import Theorems.hex_ec.hex_8a.Thm_Formalism_FourierDecayAlt_P_B2x3_Grp_val_mul
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_54.hex_45.Thm_GlobalTheory_UnitLemma_ProdId_val_mul
import Theorems.hex_52.hex_46.Thm_GlobalTheory_UnitLemma_SgnProd_val_mul
import Theorems.hex_b4.hex_98.Thm_GlobalTheory_UnitLemma_Swap_val_mul
import Theorems.hex_e8.hex_05.Thm_GlobalTheory_UnitLemma_Unr_Dual_val_mul
import Theorems.hex_99.hex_09.Thm_P2M_GlobalTheory_CompanionTheory_TwistOrbit_nrmL_twConj__34ff7ffc2475
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial Filter
open GlobalTheory.BCT GlobalTheory.UnitaryBC PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.BcB.F.MT
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MatchLinear
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.CompanionTheory.MatchLinear
theorem _root_.solution (hU : Unr E) (n : ℕ) (w : Pl E) (x g : GLw n w) :
    (nrmL n w (g⁻¹ * x * thL n w g)).val.charpoly = (nrmL n w x).val.charpoly := by
  rw [GlobalTheory.CompanionTheory.TwistOrbit.nrmL_twConj' hU, Units.val_mul, Units.val_mul, Matrix.coe_units_inv,
    Matrix.charpoly_units_conj']
end GlobalTheory.CompanionTheory.MatchLinear
