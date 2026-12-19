-- Prove2me | solution 1 for UpperTheory.V.Sd.upQuad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T17:02:33.182194+00:00
-- url     : https://prove2.me/submissions/30da0cbb-d360-472c-aac0-1611480a4ee3

import Definitions.hex_3b.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ShapeFacts
import Definitions.hex_c4.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_BcPolar
import Definitions.hex_e4.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_QuadBCwOfQuadBC0
import Definitions.hex_8a.hex_7c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_UpQuad
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_62.hex_97.Thm_UpperTheory_V_Af_Bc_irrBasic
import Theorems.hex_64.hex_dd.Thm_UpperTheory_V_Af_Bc_noTwist
import Theorems.hex_0e.hex_e7.Thm_UpperTheory_V_Br_bcAtt0
import Theorems.hex_a4.hex_b6.Thm_UpperTheory_V_Br_quadBCw


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

open UpperTheory.V.Af UpperTheory.V.Af.Bc
namespace UpperTheory.V.Sd
theorem _root_.solution :
    UpperTheory.V.Af.Hypotheses₂ → UpperTheory.V.Sd.UpQuad := by
  intro hP F E Ω _ _ _ _ _ _ _ _ _ _ _ _ l _ ι hE n _ hn r hr ⟨π, hreg, hatt⟩ hirr
  obtain ⟨P, hBC⟩ := (UpperTheory.V.Br.quadBCw hP F E hE n hn π hreg).resolve_left
    fun ⟨η, hη, ht⟩ => Bc.noTwist hP F E Ω l ι hE n r π hr hatt hirr η hη ht
  have h := UpperTheory.V.Br.bcAtt0 F E Ω l ι n r π P hBC.toIsBC0
  exact ⟨P, h.1 hreg, h.2 hatt ((Bc.irrBasic.1 _ Unit _ n _).2.1 hirr)⟩
end UpperTheory.V.Sd
