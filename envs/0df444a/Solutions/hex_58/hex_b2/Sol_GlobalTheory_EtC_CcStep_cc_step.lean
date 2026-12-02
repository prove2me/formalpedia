-- Prove2me | solution 1 for GlobalTheory.EtC.CcStep.cc_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T16:45:32.737707+00:00
-- url     : https://prove2.me/submissions/68dd49c6-04f4-43b7-b499-4a38c2a7053c

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_8b.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullbackLv
import Definitions.hex_4f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfEtaleCohomologyEquivalenceDiagram
import Definitions.hex_a9.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCohomologyContinuousOnConeOfLevelwiseStatement
import Definitions.hex_0a.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyEquivalenceBasicProperties
import Definitions.hex_63.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CohomologyContinuousBaseChangeOfLevels
import Theorems.hex_d1.hex_a6.Thm_GlobalTheory_EtC_BcLevel_bc_level
import Theorems.hex_74.hex_e5.Thm_GlobalTheory_EtC_ContCone_iff_of_eqv
import Theorems.hex_00.hex_15.Thm_GlobalTheory_EtC_eqv_basic
import Theorems.hex_85.hex_e3.Thm_GlobalTheory_T_isCohomologyContinuousOnCone_of_levelwise


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.CcStep
namespace GlobalTheory.EtC.CcStep
theorem _root_.solution : ∀ (R : Type) [CommRing R] (F : Shv R) (S : Scheme.{0}) (E : Spc) (p : E ⟶ sch.obj S) (I : Type) [SmallCategory I] [IsCofiltered I] (G : I ⥤ Over S) (c : Cone G), (∀ k : SimplexCategoryᵒᵖ, ∃ (X : Scheme.{0}) (r : X ⟶ S) (e : yoneda.obj X ≅ E.obj k), e.hom ≫ p.app k = yoneda.map r ∧ ContCone R F ((bc (sch.map r)).mapCone c)) → ContCone R F ((bc p).mapCone c) := by
  intro R _ F S E p I _ _ G c h
  apply GlobalTheory.T.isCohomologyContinuousOnCone_of_levelwise R F I (G ⋙ bc p) ((bc p).mapCone c)
  intro k
  obtain ⟨X, r, e, he, hc⟩ := h k
  obtain ⟨φ⟩ := GlobalTheory.EtC.BcLevel.bc_level S E p k X r e he
  have hiso := (GlobalTheory.EtC.eqv_basic R F).1
  refine (GlobalTheory.EtC.ContCone.iff_of_eqv R F I (G ⋙ bc (sch.map r)) ((G ⋙ bc p) ⋙ (evaluation _ PSh).obj k ⋙ disc)
    ((bc (sch.map r)).mapCone c) (((evaluation _ PSh).obj k ⋙ disc).mapCone ((bc p).mapCone c))
    (Functor.whiskerLeft G φ.hom) (φ.hom.app c.pt) ?_ ?_ ?_).1 hc
  · intro i
    exact φ.hom.naturality (c.π.app i)
  · intro i
    exact hiso _ _ _ inferInstance
  · exact hiso _ _ _ inferInstance
end GlobalTheory.EtC.CcStep
