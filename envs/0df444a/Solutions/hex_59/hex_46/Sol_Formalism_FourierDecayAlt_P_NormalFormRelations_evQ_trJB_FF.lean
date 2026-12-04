-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.evQ_trJB_FF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T17:23:08.9049+00:00
-- url     : https://prove2.me/submissions/5f193966-3e14-4e1b-9843-74f105532a7e

import Definitions.hex_71.hex_80.Def_CompanionTheory_AutomorphicTheory_NumberFieldModels_StepCpt
import Definitions.hex_5d.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_ModelLoc
import Definitions.hex_8e.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFLeibMain
import Definitions.hex_ad.hex_fb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopDomEmpty
import Definitions.hex_51.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJALocOpAdj
import Definitions.hex_51.hex_0a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CellSmoothness
import Definitions.hex_69.hex_34.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_EvQTrJBFF
import Theorems.hex_bf.hex_71.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_gauge_transition_chain_holds
import Theorems.hex_4f.hex_f6.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_raw_gauge_smoothness_holds
import Theorems.hex_f8.hex_0b.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_toSm_of_mem
import Theorems.hex_a7.hex_e5.Thm_Formalism_FourierDecayAlt_P_MAx3_G_toSm_of_mem
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.MainStatements.NFTie
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
noncomputable section
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
theorem _root_.solution (p : KB.Pl P Wp Wq) {e : M.Ty P → ℂ → (Wq →L[ℂ] Wp)} (he : IsFrameB P p.T.base e)
    {J : B.Mat P.k P.r → (Wq →L[ℂ] Wp)} (hJ : J ∈ FFKB p) (ρ : M.Ty P) (q : MA.Qp P.r P.TT) :
    MA.evQ P (trJB P p.T.base e J ρ) q = rawJ P p.T.base e J ρ q := by
  obtain ⟨h1, h2, -⟩ := gauge_transition_chain_holds Wp Wq P p.T.base p.hP p.hl.2.2 J hJ
  have h3 := raw_gauge_smoothness_holds Wp Wq P p.T.base p.hP p.hl.2.2 e he _ _ h1 ρ
  rw [← h2] at h3
  unfold trJB
  rw [toSm_of_mem P h3]
  rfl
end Formalism.FourierDecayAlt.P.NormalFormRelations
