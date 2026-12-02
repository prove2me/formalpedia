-- Prove2me | solution 1 for GlobalTheory.EtC.SmallEtaleCech.hyp_coAug
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T16:48:32.127693+00:00
-- url     : https://prove2.me/submissions/48a9897c-6ff7-4d02-bd4c-5a9733146a3f

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_98.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechConerveChainsQuasiIsoOfLocallySurjectiveStatement
import Definitions.hex_df.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallySurjectiveEtaleSectionBaseChange
import Definitions.hex_9d.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallEtaleCechNerveResolutionOfSurjective
import Theorems.hex_9e.hex_74.Thm_GlobalTheory_EtC_SmallEtaleCech_bc_preserves
import Theorems.hex_a0.hex_14.Thm_GlobalTheory_EtC_SmallEtaleCech_bc_isPullback
import Theorems.hex_be.hex_96.Thm_GlobalTheory_EtC_isLocallySurjective_of_isPullback
import Theorems.hex_79.hex_6f.Thm_GlobalTheory_EtC_yoneda_map_isLocallySurjective_of_etale_surjective
import Theorems.hex_57.hex_af.Thm_GlobalTheory_T_cechConerve_chains_quasiIso_of_locallySurjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.SmallEtaleCech
namespace GlobalTheory.EtC.SmallEtaleCech
theorem _root_.solution : ∀ (R : Type) [CommRing R] (S : Scheme.{0}) (E : Spc) (p : E ⟶ sch.obj S) [HasFiniteWidePushouts (S.Etale)ᵒᵖ] (U V : (S.Etale)ᵒᵖ) (g : U ⟶ V), Surjective g.unop.left → Hyp R ((Scheme.Etale.forget S ⋙ bc p).op) (coAug g) := by
  intro R _ S E p _ U V g hg k
  refine GlobalTheory.T.cechConerve_chains_quasiIso_of_locallySurjective R _ _ (fun n => ?_) U V g ?_
  · have h1 := bc_preserves p (WidePullbackShape (Fin (n + 1)))
    have h2 : PreservesLimitsOfShape (WidePullbackShape (Fin (n + 1)))
        ((Scheme.Etale.forget S ⋙ bc p) ⋙ (evaluation _ PSh).obj k) := inferInstance
    have h3 := preservesLimitsOfShape_of_equiv (widePushoutShapeOpEquiv (Fin (n + 1))).symm
        ((Scheme.Etale.forget S ⋙ bc p) ⋙ (evaluation _ PSh).obj k)
    exact preservesColimitsOfShape_op _ ((Scheme.Etale.forget S ⋙ bc p) ⋙ (evaluation _ PSh).obj k)
  · have he : Etale g.unop.left := by
      have h1 : Etale V.unop.hom := V.unop.prop
      have h2 : Etale U.unop.hom := U.unop.prop
      have h3 : Etale (g.unop.left ≫ U.unop.hom) := by
        rw [MorphismProperty.Over.w g.unop]; exact h1
      exact Etale.of_comp _ U.unop.hom
    exact isLocallySurjective_of_isPullback _ _ _ _
      ((bc_isPullback p ((Scheme.Etale.forget S).map g.unop)).map ((evaluation _ PSh).obj k))
      (yoneda_map_isLocallySurjective_of_etale_surjective _ _ g.unop.left he hg)
end GlobalTheory.EtC.SmallEtaleCech
