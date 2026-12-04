-- Prove2me | solution 1 for GlobalTheory.contCone_bc_of_compact_separated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:06:35.015181+00:00
-- url     : https://prove2.me/submissions/bd9b955d-d6a3-47f8-9f43-066a4dcfa9c8

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_28.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineEtaleSurjective
import Definitions.hex_81.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuityBaseChangeAffineCofilteredLimitStatement
import Definitions.hex_ac.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousConeDescendsEtaleSurjectiveStatement
import Definitions.hex_4d.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CohomologyContinuousBaseChangeQcqs
import Theorems.hex_5e.hex_ba.Thm_GlobalTheory_T_continuity_baseChange_affine_cofiltered_limit
import Theorems.hex_b0.hex_c3.Thm_GlobalTheory_T_continuousCone_descends_etale_surjective
import Theorems.hex_28.hex_23.Thm_GlobalTheory_exists_affine_etale_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (R : Type) [CommRing R] (F : Shv R) (hF : Finitary F)
    (S : Scheme.{0}) (I : Type) [SmallCategory I] [IsCofiltered I] (G : I ⥤ Over S) (c : Cone G)
    (hc : IsLimit c) (hG : ∀ i, IsAffineHom (G.obj i).hom) (W : Scheme.{0}) (r : W ⟶ S)
    [CompactSpace W] [W.IsSeparated] : ContCone R F ((bc (sch.map r)).mapCone c) := by
  obtain ⟨V, f, hV, hfe, hfs⟩ := GlobalTheory.exists_affine_etale_surjective W
  have hfa : IsAffineHom f := by
    have : IsAffineHom (f ≫ terminal.from W) := isAffineHom_of_isAffine _
    exact IsAffineHom.of_comp f (terminal.from W)
  refine GlobalTheory.T.continuousCone_descends_etale_surjective R F S I G c W V r f hfe hfs @IsAffineHom hfa ?_
  intro Z π hπ
  have : IsAffine Z := isAffine_of_isAffineHom π
  exact GlobalTheory.T.continuity_baseChange_affine_cofiltered_limit R F hF S I G c hc hG Z (π ≫ f ≫ r) inferInstance
end GlobalTheory
