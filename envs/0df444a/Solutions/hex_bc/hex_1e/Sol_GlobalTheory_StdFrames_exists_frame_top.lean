-- Prove2me | solution 1 for GlobalTheory.StdFrames.exists_frame_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:05:08.779478+00:00
-- url     : https://prove2.me/submissions/387c39f1-ba05-4fe9-b45c-32f4b5973e49

import Mathlib
import Definitions.hex_22.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ChainMatrices
import Definitions.hex_68.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatSelfDualOfUnimod
import Definitions.hex_94.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDecompChainSpaceDefiniteAddNormalFrame
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_0d.hex_9a.Thm_GlobalTheory_StdFrames_exists_push
import Theorems.hex_0c.hex_a2.Thm_GlobalTheory_StdFrames_isFrame_lat
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links
open scoped TensorProduct
open GlobalTheory GlobalTheory.StdFrames
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.ChainMatrices GlobalTheory.IdemSupport Formalism.IndefR.Datum Formalism.L2.NTheta GlobalTheory.NormSum.AdLattice Formalism.L2.Herm
variable {D : D7}
namespace GlobalTheory.StdFrames
theorem _root_.solution {j : ℕ} (hj : j = D.R.m) (βX : GL (Fin D.sp.X'.rank) (Ef D)) :
    ∃ β Λ, TopTie j β Λ βX := by
  subst hj
  have hr : (D.sp.Y D.R.m).rank = D.sp.X'.rank := by
    rw [D.sp.Y_rank _ le_rfl, D.sp.X'_rank]
    rfl
  obtain ⟨β, hβ⟩ := exists_push hr (ratM (frameMat (D.sp.Y D.R.m) D.sp.X' D.sp.eYm.toLinearMap))
    (ratM (frameMat D.sp.X' (D.sp.Y D.R.m) D.sp.eYm.symm.toLinearMap)) (by
      unfold ratM frameMat
      rw [← Matrix.map_mul, ← LinearMap.toMatrix_comp, LinearEquiv.comp_symm, LinearMap.toMatrix_id,
        Matrix.map_one _ (RingHom.map_zero _) (RingHom.map_one _)]) βX
  exact ⟨β, _, isFrame_lat β, _, HEq.rfl, hβ⟩
end GlobalTheory.StdFrames
