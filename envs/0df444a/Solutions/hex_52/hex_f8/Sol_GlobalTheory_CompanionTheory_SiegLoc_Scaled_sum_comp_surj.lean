-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SiegLoc.Scaled.sum_comp_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-24T13:38:51.778539+00:00
-- url     : https://prove2.me/submissions/1fc8df2c-7598-433d-9796-c20ec16a4740

import Mathlib
import Definitions.hex_00.hex_af.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_LocalDefs
import Definitions.hex_dd.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ResAlgSplitTwo
import Definitions.hex_87.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FixedNondeg
import Definitions.hex_c2.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedQuotientCardStatement
import Definitions.hex_28.hex_ad.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SumCompSurj
import Definitions.hex_83.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardRangeMulQuotientBoundedLevel
import Theorems.hex_6a.hex_7b.Thm_UpperTheory_Reformulated_B_Rd1_sum_comp_surj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.PfSWUS.Loc GlobalTheory.CompanionTheory.UnrDens GlobalTheory.CompanionTheory.SiegLoc Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegLoc GlobalTheory.CompanionTheory.SiegLoc.Scaled
namespace GlobalTheory.CompanionTheory.SiegLoc.Scaled
theorem _root_.solution {A B : Type} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B]
    (π : A →+ B) (hπ : Function.Surjective π) (G : B → ℂ) :
    (Fintype.card B : ℂ) * ∑ a, G (π a) = (Fintype.card A : ℂ) * ∑ b, G b :=
  _root_.UpperTheory.Reformulated.B.Rd1.sum_comp_surj π hπ G
end GlobalTheory.CompanionTheory.SiegLoc.Scaled
