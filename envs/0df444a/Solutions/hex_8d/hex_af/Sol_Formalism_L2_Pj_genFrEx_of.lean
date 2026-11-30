-- Prove2me | solution 1 for Formalism.L2.Pj.genFrEx_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:16:44.26822+00:00
-- url     : https://prove2.me/submissions/dd88f864-bcdf-4acd-8255-9deb73929489

import Definitions.hex_2f.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsGenFrGenFr
import Definitions.hex_54.hex_ac.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenFrPfB
import Definitions.hex_d8.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenFrPfS
import Definitions.hex_17.hex_20.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenFrPf
import Theorems.hex_71.hex_bd.Thm_Formalism_L2_Pj_gfp_xGen_over
import Theorems.hex_b2.hex_d1.Thm_Formalism_L2_Pj_gfp_tower
import Theorems.hex_df.hex_35.Thm_Formalism_L2_Pj_gfp_frPt_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Chart (JetR tvec tmap eigLat IsUnivChart)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
namespace Formalism.L2.Pj
theorem _root_.solution (hT : ReciprocityTheory.ChartRestriction.G.Out.SecTwistSt) : GenFrEx Xo c := by
  intro Z
  obtain ⟨y₀, y, h0, h1, h2⟩ := gfp_frPt_gen (L := kap Z) (L' := Om Z) hT (gfp_tower Z) (xGen Z)
    (gfp_xGen_over Z) (fun τ => genCoef Z τ) (fun τ i => by simp [genCoef])
    (fun τ i j hji => by simp [genCoef, not_lt.2 hji.le, hji.ne'])
  exact ⟨y, h1, y₀, h0, h2⟩
end Formalism.L2.Pj
