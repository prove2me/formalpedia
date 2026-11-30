-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.bcEx_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:53:55.864579+00:00
-- url     : https://prove2.me/submissions/77982b96-7c38-42ff-91ae-9011d11a4fc2

import Definitions.hex_e0.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_ReadProofs
import Definitions.hex_3d.hex_42.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_BcField
import Theorems.hex_5a.hex_6f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_frMap_bcPt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable (Xo c)
variable {Xo c}
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
theorem _root_.solution (hG : BcGenSt Xo c) (hL : BcLieSt Xo c) (σ : c.F →+* ℂ) : BCEx Xo c σ := by
  intro p y ψ
  letI : Field (CAt σ) := inferInstanceAs (Field ℂ)
  exact ⟨_, frMap_bcPt (T := CAt σ) hG hL p ψ y⟩
end ReciprocityTheory.ChartRestriction.G.PullbackSections
