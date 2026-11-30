-- Prove2me | solution 1 for GlobalTheory.EtC.cpull_bijective_of_quasiIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T21:59:38.07759+00:00
-- url     : https://prove2.me/submissions/e7ecc444-5bde-4f69-b5d3-fded61125c18

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_e0.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeSeqExact
import Definitions.hex_d7.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafComplexMappingConeAcyclicOfQuasiIso
import Definitions.hex_ad.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyPullbackBijectiveOfQuasiIso
import Theorems.hex_96.hex_35.Thm_GlobalTheory_EtC_KInjPull_cls_eq_zero_of_acyclic
import Theorems.hex_be.hex_e6.Thm_GlobalTheory_EtC_coneSeq_exact
import Theorems.hex_46.hex_7a.Thm_GlobalTheory_EtC_mappingCone_acyclic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
namespace GlobalTheory.EtC
theorem _root_.solution : ∀ (R : Type) [CommRing R] {K L : Cx R} (f : K ⟶ L) [QuasiIso f] (I : Cx R) [I.IsKInjective] (n : ℤ), Function.Bijective (cpull f I n) := by
  intro R _ K L f _ I _ n
  have hA := GlobalTheory.EtC.mappingCone_acyclic R f
  have hz : ∀ m (x : CohomologyClass (mappingCone f) I m), x = 0 := by
    intro m x
    obtain ⟨z, rfl⟩ := x.mk_surjective
    exact KInjPull.cls_eq_zero_of_acyclic hA z
  obtain ⟨e1, e2, -⟩ := GlobalTheory.EtC.coneSeq_exact R f I n
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨w, rfl⟩ := (e1 x).1 hx
    rw [hz n w, map_zero]
  · exact (e2 y).1 (hz (n + 1) _)
end GlobalTheory.EtC
