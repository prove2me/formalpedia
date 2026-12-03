-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_FSValue_proof_c302390fdf9e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T02:34:13.429571+00:00
-- url     : https://prove2.me/submissions/79407008-4f16-4622-869e-12bb1269e503

import Mathlib
import Definitions.hex_dc.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_Statements
import Definitions.hex_04.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_PFSValue

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
universe u
noncomputable section
open GroundTheory.Heights₂.Heights.SectionsLatticeFS
open ProjScheme
namespace GroundTheory.Heights₂.Heights.SectionsLatticeFS
namespace FSValue
theorem _root_.solution (h : FSCoord.Statement.{u}) : FSValue.Statement.{u} := by
  intro A _ N n ρ P hP x
  have hj := rep_chartIndex_ne_zero x.1
  have hc := h A N n ρ P hP x (CP.chartIndex x.1) hj
  have hcoord : fsFrameCoord n ρ x ((self A N).evalGlobalSection (twistN A N n) x (polySection hP)) =
      evalAt ρ x.1.rep P / x.1.rep (CP.chartIndex x.1) ^ n :=
    eq_div_of_mul_eq (pow_ne_zero _ hj) hc
  have hpos : 0 < ‖x.1.rep (CP.chartIndex x.1)‖ ^ n := pow_pos (norm_pos_iff.mpr hj) n
  rw [fsFibreNorm, hcoord, CP.fsNormPoly, MvPolynomial.eval_map, norm_div, norm_pow,
    div_mul_cancel₀ _ hpos.ne']
end FSValue
end GroundTheory.Heights₂.Heights.SectionsLatticeFS
