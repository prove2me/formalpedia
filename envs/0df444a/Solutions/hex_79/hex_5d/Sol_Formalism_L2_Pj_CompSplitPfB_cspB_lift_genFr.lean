-- Prove2me | solution 1 for Formalism.L2.Pj.CompSplitPfB.cspB_lift_genFr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:47:34.99231+00:00
-- url     : https://prove2.me/submissions/27c67c6f-8273-4d5a-8cd8-019b5916695f

import Definitions.hex_2f.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsGenFrGenFr
import Definitions.hex_09.hex_c4.Def_Formalism_LocalToGlobal_ProjectiveLattices_PetersonNormSubspace
import Definitions.hex_84.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompFin
import Definitions.hex_ec.hex_1c.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompSplitPfA
import Definitions.hex_31.hex_45.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompSplitPfB
import Theorems.hex_82.hex_4f.Thm_Formalism_L2_Pj_CompSplitPfB_cspB_lift_fst
import Theorems.hex_9b.hex_da.Thm_Formalism_L2_Pj_CompSplitPfB_cspB_lift_snd
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_13.hex_ad.Thm_Formalism_L2_Pj_isGenFr_genFr
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.CompSplitPfB
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable (C : Set (Xo.XF c)) (hC : IsClopen C)
namespace Formalism.L2.Pj.CompSplitPfB
theorem _root_.solution (hG : GenFrEx Xo c) (Z : Comp Xo c) (q : PrimeSpectrum (Om Z)) :
    cspB_lift (genFr hG Z).x (genFr hG Z).x_over q = genPt Z := by
  have e0 : Spec.map (CommRingCat.ofHom (algebraMap c.F (kap Z))) = genSp Z ≫ strK := by
    show Spec.map (CommRingCat.ofHom (Spec.preimage (genSp Z ≫ strK)).hom) = _
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  have e : cspB_lift (genFr hG Z).x (genFr hG Z).x_over = spMap (algebraMap (kap Z) (Om Z)) ≫ genSp Z := by
    apply pullback.hom_ext
    · rw [cspB_lift_fst, (isGenFr_genFr hG Z).1, Category.assoc]
      rfl
    · rw [cspB_lift_snd, Category.assoc]
      show _ = spMap (algebraMap (kap Z) (Om Z)) ≫ (genSp Z ≫ strK)
      rw [← e0]
      show Spec.map _ = Spec.map _ ≫ Spec.map _
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rw [e]
  exact (Scheme.Hom.comp_apply (spMap (algebraMap (kap Z) (Om Z))) (genSp Z) q).trans
    (Scheme.fromSpecResidueField_apply (genPt Z) _)
end Formalism.L2.Pj.CompSplitPfB
