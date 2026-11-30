-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.bijective_pullbackUnitApp_comp_left_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:36:49.3227+00:00
-- url     : https://prove2.me/submissions/51d7d1f5-8393-4046-918a-02e737ec4b32

import Mathlib
import Definitions.hex_6d.hex_b2.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_Support
import Definitions.hex_b6.hex_79.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ImmersionPush
import Definitions.hex_43.hex_97.Def_GroundTheory_ArithmeticGeometry_EtaleCompletion_PullbackAffine
import Definitions.hex_d5.hex_88.Def_GroundTheory_ArithmeticGeometry_EtaleCompletion_QcohZariski
import Definitions.hex_f1.hex_cc.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_PullbackUnit
import Theorems.hex_06.hex_4f.Thm_GroundTheory_Arith_Etale_pullbackUnitApp_bijective
import Theorems.hex_bb.hex_85.Thm_GroundTheory_Arith_Etale_pullbackUnitApp_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {V T U : Scheme.{u}}
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (f : V ⟶ T) [IsOpenImmersion f] (g : T ⟶ U)
    (N : U.Modules) (O : U.Opens) (hO : g ⁻¹ᵁ O ≤ f.opensRange) :
    Function.Bijective (Etale.pullbackUnitApp (f ≫ g) N O) ↔
      Function.Bijective (Etale.pullbackUnitApp g N O) := by
  have hc := ConcreteCategory.bijective_of_isIso
    (((Scheme.Modules.pullbackComp f g).inv.app N).app ((f ≫ g) ⁻¹ᵁ O))
  have hf := Etale.pullbackUnitApp_bijective f ((Scheme.Modules.pullback g).obj N) hO
  have e : ⇑(ConcreteCategory.hom
      (((Scheme.Modules.pullbackComp f g).inv.app N).app ((f ≫ g) ⁻¹ᵁ O))) ∘
        ⇑(Etale.pullbackUnitApp (f ≫ g) N O) =
      ⇑(Etale.pullbackUnitApp f _ (g ⁻¹ᵁ O)) ∘ ⇑(Etale.pullbackUnitApp g N O) :=
    funext (Etale.pullbackUnitApp_comp f g N O)
  rw [← Function.Bijective.of_comp_iff' hc, e]
  exact Function.Bijective.of_comp_iff' hf _
end GroundTheory.Arith.SchemeCoh
