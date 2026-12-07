-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FmPowP.isHecke_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:54:09.495823+00:00
-- url     : https://prove2.me/submissions/3d39b259-6756-4d78-8750-dd631499a3bc

import Mathlib
import Definitions.hex_67.hex_08.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_FmTools
import Definitions.hex_75.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsumOutOfLe
import Definitions.hex_4d.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelFamInf
import Definitions.hex_c1.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLInvolutive
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_fb.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactMaximalPairPlace
import Theorems.hex_d3.hex_27.Thm_GlobalTheory_CompanionTheory_FmPowP_isCompact_maximal_pair_place
import Theorems.hex_2a.hex_bf.Thm_GlobalTheory_CompanionTheory_FmPowP_idem_left
import Theorems.hex_ff.hex_f0.Thm_GlobalTheory_CompanionTheory_FmPowP_idem_right
import Theorems.hex_d6.hex_18.Thm_GlobalTheory_UnitaryHeckeBaseChange_IsIndicator_idem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.LFun PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.CG
open PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.FA
open scoped Classical
attribute [local instance] borelG borelF borelH
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FmPowP
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
namespace GlobalTheory.CompanionTheory.FmPowP
theorem _root_.solution {w : Pl E} {U V : Subgroup (GLw a w × GLw b w)} (hU : IsOpen (U : Set (GLw a w × GLw b w)))
    (hUK : U ≤ K2 a b w) (hVU : V ≤ U) : IsHecke V (idem U) := by
  have hc : IsCompact (U : Set (GLw a w × GLw b w)) :=
    (isCompact_maximal_pair_place w).of_isClosed_subset (Subgroup.isClosed_of_isOpen _ hU) hUK
  refine ⟨HasCompactSupport.intro' hc (Subgroup.isClosed_of_isOpen _ hU) fun y hy => ?_,
    fun k hk x => ⟨idem_left U k (hVU hk) x, idem_right U k (hVU hk) x⟩⟩
  exact Set.indicator_of_notMem hy _
end GlobalTheory.CompanionTheory.FmPowP
