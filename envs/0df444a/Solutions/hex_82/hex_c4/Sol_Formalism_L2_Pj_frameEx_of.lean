-- Prove2me | solution 1 for Formalism.L2.Pj.frameEx_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:47:19.266218+00:00
-- url     : https://prove2.me/submissions/aed62ab1-5a7b-4d16-8193-461492b055ea

import Definitions.hex_41.hex_25.Def_Formalism_LocalToGlobal_ProjectiveLattices_FibreUniformisationLevelTwo
import Definitions.hex_28.hex_5b.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnifGen
import Definitions.hex_49.hex_54.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameEx
import Theorems.hex_0f.hex_8e.Thm_Formalism_L2_Pj_framesOK_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Semi
variable {D : D7}
namespace Formalism.L2.Pj
theorem _root_.solution {hN : N1c} {Q : Par D} {hpq : ∀ j, 1 ≤ (Q.Dw j).p + (Q.Dw j).q} {j : ℕ} {hj : InR D j}
    {σ : Q.c.F →+* ℂ} {hσ : GoodEmb Q.c σ} {hR : RelabType Q.c σ (Q.Dw j)} (hM : ModelEx hN Q hpq j hj σ hσ hR)
    (hPD : PerDom (letE (Q.Dw j)) (famJ hN Q hpq j σ hσ hR) (modelsJ hM))
    (hEU : ExpUniq (letE (Q.Dw j)) (famJ hN Q hpq j σ hσ hR))
    (hEL : ExpLin (letE (Q.Dw j)) (famJ hN Q hpq j σ hσ hR))
    (hTE : ExpTan (letE (Q.Dw j)) (famJ hN Q hpq j σ hσ hR))
    (hLE : LieEig (letE (Q.Dw j)) (famJ hN Q hpq j σ hσ hR))
    (hPB : PerBor (letE (Q.Dw j)) (famJ hN Q hpq j σ hσ hR) (modelsJ hM))
    (hPG : PerGam (letE (Q.Dw j)) (famJ hN Q hpq j σ hσ hR) (modelsJ hM))
    (hW : WtBor (letE (Q.Dw j)) (famJ hN Q hpq j σ hσ hR) (modelsJ hM))
    (hG : GenAt (letE (Q.Dw j)) (famJ hN Q hpq j σ hσ hR) (modelsJ hM) hTE hEL hLE (hPD hM.choose_spec.1 hR)) :
    FrameEx hM := by
  unfold FrameEx
  first
    | exact framesOK_of hTE hEL hLE (hPD hM.choose_spec.1 hR) hEU hPB hPG hW hG
    | exact framesOK_of _ _ _ _ hEU hPB hPG hW hG
end Formalism.L2.Pj
