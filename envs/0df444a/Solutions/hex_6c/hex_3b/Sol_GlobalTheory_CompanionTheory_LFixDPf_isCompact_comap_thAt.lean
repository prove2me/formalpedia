-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LFixDPf.isCompact_comap_thAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-17T22:03:18.463186+00:00
-- url     : https://prove2.me/submissions/db0796e7-9cf9-4e5b-9f5f-4e7117f2530e

import Mathlib
import Definitions.hex_c1.hex_cd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_GrowthWeightBounds_WeightExtensions_WeightExtensionExistence_WeightExD
import Definitions.hex_fb.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SurjectiveInvTranspose
import Definitions.hex_09.hex_d6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_FiniteDiscreteFamilies_LocalCompatibilityGL_GlobFix
import Definitions.hex_f8.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpehShapeIffOfDiscreteSpectrum
import Definitions.hex_1e.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsConjOfNotMem
import Theorems.hex_2a.hex_d1.Thm_GlobalTheory_CompanionTheory_LFixDPf_mem_KGL_thAt
import Theorems.hex_7b.hex_00.Thm_GlobalTheory_CompanionTheory_LFixDPf_continuous_thAt
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_6b.hex_b7.Thm_Formalism_UG_Final_SplitPts
import Theorems.hex_23.hex_d1.Thm_GlobalTheory_BcSpehCompare_isCompact_KGL
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_b4.hex_c3.Thm_GlobalTheory_HCChar_IsCartanSub_isClosed
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_4e.hex_35.Thm_GlobalTheory_SatInd_isCompact_KGL
import Theorems.hex_61.hex_04.Thm_GlobalTheory_isCompact_KGL
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf)
open scoped Classical
set_option synthInstance.maxHeartbeats 200000
open PositivityTheory.Rg.BcB.One PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.BcB.F.Eig PositivityTheory.Rg.BcB.SpectralAccumulation
open PositivityTheory.Rg.BcN.F2 PositivityTheory.Rg.Bc.ArchbcB.B
open PositivityTheory.Rg.BcB.Desc PositivityTheory.AutomorphicGaloisHodgeTate.D
open PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.FrE PositivityTheory.Rg.BcB.F.FrE.FrameLocalData
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFixDPf
attribute [local instance] borelG borelF borelA borelH GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
open GlobalTheory.SplitPts GlobalTheory.CompanionTheory.CompConjPlace GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorLiftConclusion GlobalTheory.ConjPairLoc GlobalTheory.CuspRep.ParLaws
namespace GlobalTheory.CompanionTheory.LFixDPf
theorem _root_.solution (u : Pl E) (M : Subgroup (GLw n u)) (hM : IsCompact (M : Set (GLw n u)))
    (hK : M ≤ GlobalTheory.LFun.KGL u n) :
    IsCompact ((M.comap (thAt n (conjSrc (conjE E) u) u) : Subgroup _) : Set (GLw n (conjSrc (conjE E) u))) :=
  GlobalTheory.BcSpehCompare.isCompact_KGL.of_isClosed_subset (hM.isClosed.preimage (continuous_thAt u))
    fun g hg => (mem_KGL_thAt u g).1 (hK hg)
end GlobalTheory.CompanionTheory.LFixDPf
