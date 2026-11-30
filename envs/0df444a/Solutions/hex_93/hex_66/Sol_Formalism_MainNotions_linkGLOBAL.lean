-- Prove2me | solution 1 for Formalism.MainNotions.linkGLOBAL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:55:05.990153+00:00
-- url     : https://prove2.me/submissions/41722a40-6728-44c7-8cd3-dff69143ef19

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_7d.hex_4e.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_JointDModelAppliesUnitLattice
import Definitions.hex_e4.hex_41.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SubThreeMulLogTwoLe
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Theorems.hex_c1.hex_2b.Thm_Formalism_MainNotions_Lnk_linkGLOBAL_of
import Theorems.hex_ae.hex_ab.Thm_Formalism_MainNotions_Lnk_nodesF
import Theorems.hex_da.hex_ce.Thm_Formalism_MainNotions_Lnk_latF
import Theorems.hex_80.hex_40.Thm_Formalism_MainNotions_Lnk_size_windows_of_thick_set

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.MainNotions.Lnk
namespace Formalism.MainNotions
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (Cabs CH C0 eL : ℝ) (hCabs : 0 ≤ Cabs) (hCH : 0 ≤ CH) (heL : 0 ≤ eL)
    (hCount : CountF Fm) (hSM : SlopesMF Fm)
    (hSN : LinkG Fm → LinkMu Fm → SlopesNF Fm)
    (hNF : NuFullF Fm) (hRank : J.MuRank Fm) (hRR : RRRankF Fm)
    (hFr : ChosenProviso Fm C0 → ChosenCode Fm C0 CH → LinkS Fm C0 → LinkIRR Fm → LinkDIV Fm Cabs CH → FrameF Fm CH)
    (hLoss : ∀ Cb : ℝ, 0 < Cb → ChosenTT Fm → ChosenBad Fm Cb → LinkG Fm → LossF Fm eL)
    (hChar : CharF Fm) (hCov : Fm.CoverAll) :
    LinkGLOBAL Fm Cabs CH C0 Cabs eL :=
  linkGLOBAL_of Fm Cabs CH C0 eL hCabs hCH heL hCount hSM hSN (fun lD => latF Fm lD hNF hRank hRR) (nodesF Fm) hFr hLoss hChar
    (fun cT2 => size_windows_of_thick_set Fm cT2) hCov
end Formalism.MainNotions
