-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TorNorm.norm_cV_posIdele
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:53:26.245819+00:00
-- url     : https://prove2.me/submissions/9d3305ac-0085-4192-84fe-d4e5aa79a075

import Mathlib
import Definitions.hex_10.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_ThetaBasic
import Definitions.hex_6c.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormCVPosIdele
import Theorems.hex_22.hex_dc.Thm_GlobalTheory_CompanionTheory_TorNorm_norm_cV
import Theorems.hex_fa.hex_9a.Thm_GroundTheory_Automorphic_Reduction_norm_posIdele_infinite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1 PositivityTheory.Rg.BcB.E1
open GroundTheory.Automorphic.Reduction
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorNorm
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
namespace GlobalTheory.CompanionTheory.TorNorm
theorem _root_.solution (v : InfinitePlace E) (ρ : ℝ) (hρ : 0 < ρ) :
    ‖cV v ((posIdele (K := E) ρ hρ : (Ad E)ˣ) : Ad E)‖ = ρ := by
  rw [norm_cV]; exact norm_posIdele_infinite ρ hρ v
end GlobalTheory.CompanionTheory.TorNorm
