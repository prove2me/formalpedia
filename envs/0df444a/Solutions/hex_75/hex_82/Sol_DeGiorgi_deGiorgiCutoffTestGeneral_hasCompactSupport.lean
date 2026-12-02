-- Prove2me | solution 1 for DeGiorgi.deGiorgiCutoffTestGeneral_hasCompactSupport
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:15:44.65704+00:00
-- url     : https://prove2.me/submissions/ae629b39-ad41-4cee-83ff-96af1d4070ea

import Definitions.hex_9f.hex_67.Def_DeGiorgi_PositivePart
import Definitions.hex_ce.hex_77.Def_DeGiorgi_BallExtension
import Definitions.hex_31.hex_88.Def_DeGiorgi_WeakFormulation
import Definitions.hex_2c.hex_c7.Def_DeGiorgi_DeGiorgiIteration_CutoffAdmissibility

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {η u : E → ℝ} {k : ℝ}
    (hη_comp : HasCompactSupport η) :
    HasCompactSupport (deGiorgiCutoffTestGeneral η u k) := by
  exact hη_comp.smul_right (f' := fun x => η x * positivePartSub u k x)
end DeGiorgi
