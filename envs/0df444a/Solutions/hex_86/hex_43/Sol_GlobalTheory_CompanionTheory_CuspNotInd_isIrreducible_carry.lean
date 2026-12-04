-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CuspNotInd.isIrreducible_carry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:42:48.247039+00:00
-- url     : https://prove2.me/submissions/a63ad84b-09de-407e-a147-04e294bbec88

import Mathlib
import Definitions.hex_0a.hex_c0.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_LUnlinkedComm
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_ba.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContragredientProductIrreducibleStatement
import Definitions.hex_5c.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityPos
import Definitions.hex_97.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_JacquetModuleFiniteLength
import Definitions.hex_29.hex_75.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ParabolicInductionFiniteLength
import Definitions.hex_2f.hex_e1.Def_GroundTheory_AutomorphicForms_CuspidalSplitting
import Definitions.hex_1b.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceLocalComponentExistsUniqueClass
import Definitions.hex_1d.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalMultiplicityProductZero
import Theorems.hex_27.hex_45.Thm_GlobalTheory_CompanionTheory_BZInd_leviTo_surjective
import Theorems.hex_0d.hex_91.Thm_GlobalTheory_LocCompSplit_isIrreducible_comp_of_surjective
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Cos
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CuspNotInd
open GroundTheory.Automorphic.Parabolic (levi parabolicInd)
open GroundTheory.Automorphic.Iwasawa (blockUpper)
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.CuspNotInd
theorem _root_.solution {r : ℕ} {d : Fin r → ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (Levi k fun a => Fin (d a)) W) (h : ρ.IsIrreducible) :
    (GlobalTheory.CompanionTheory.BZInd.carry ρ).IsIrreducible :=
  isIrreducible_twist (GlobalTheory.LocCompSplit.isIrreducible_comp_of_surjective ρ _ GlobalTheory.CompanionTheory.BZInd.leviTo_surjective h) _
end GlobalTheory.CompanionTheory.CuspNotInd
