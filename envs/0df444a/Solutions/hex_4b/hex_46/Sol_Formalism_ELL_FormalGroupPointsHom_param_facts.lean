-- Prove2me | solution 1 for Formalism.ELL.FormalGroupPointsHom.param_facts
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T18:15:50.624807+00:00
-- url     : https://prove2.me/submissions/626a88c0-3a34-4598-bcae-f440517f9509

import Definitions.hex_64.hex_d4.Def_Formalism_EllipticTorsion_FormalGroupPointsParametrisation
import Definitions.hex_95.hex_41.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_ExistsUnitFactor
import Definitions.hex_5f.hex_22.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_WPoint
import Definitions.hex_9d.hex_27.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_WSubst
import Definitions.hex_eb.hex_c2.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_WChord
import Definitions.hex_1d.hex_fc.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_NDeriv
import Definitions.hex_fb.hex_92.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_FormalGroupPointsHomDef

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
universe u
noncomputable section
open Formalism Formalism.ELL Formalism.ELL.FormalGroupPointsHom
open Formalism.ELL Formalism.G
variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
namespace Formalism.ELL.FormalGroupPointsHom
theorem _root_.solution (hPar : FormalGroupPointsParametrisation.{u}) {W : WeierstrassCurve K} {w : PowerSeries K}
    (hW : IntegralModel W) (hw : WFixed W w) {x y : K} (h : W.toAffine.Nonsingular x y)
    (hx : 1 < ‖x‖) :
    ‖-x / y‖ < 1 ∧ evalPS w (-x / y) ≠ 0 ∧ x = (-x / y) / evalPS w (-x / y) ∧
      y = -1 / evalPS w (-x / y) := by
  obtain ⟨hpos, hlt, hxe, hye⟩ := (hPar K W w hW hw).2 x y h hx
  exact ⟨hlt, ((hPar K W w hW hw).1 _ hpos hlt).1, hxe, hye⟩
end Formalism.ELL.FormalGroupPointsHom
