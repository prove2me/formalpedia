-- Prove2me | solution 1 for GlobalTheory.EtC.LaurentFinite.laurentProd_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:32:06.384976+00:00
-- url     : https://prove2.me/submissions/208fa5f8-0920-418e-8cb3-fafe9ec30686

import Mathlib
import Definitions.hex_39.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentVarUnit
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentMapIsIntegral
import Definitions.hex_c5.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyProdRingProjectionsBijective
import Definitions.hex_bd.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAlgebraStrictlyHenselianInductionStatement
import Definitions.hex_55.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCohomologyLaurentVanishingFiniteAlgebra
import Theorems.hex_e8.hex_e7.Thm_GlobalTheory_EtC_LaurentFinite_laurentProd_C_mul_T
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial GlobalTheory.EtC GlobalTheory.EtC.GmStep
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.LaurentFinite
namespace GlobalTheory.EtC.LaurentFinite
theorem _root_.solution (T₁ T₂ : Type) [CommRing T₁] [CommRing T₂] :
    Function.Surjective (laurentProd T₁ T₂) := by
  have hl : ∀ f : LaurentPolynomial T₁, (f, 0) ∈ (laurentProd T₁ T₂).range := by
    intro f
    induction f using LaurentPolynomial.induction_on' with
    | add p q hp hq => simpa using add_mem hp hq
    | C_mul_T n a =>
      refine ⟨LaurentPolynomial.C (a, 0) * LaurentPolynomial.T n, ?_⟩
      rw [laurentProd_C_mul_T]; simp
  have hr : ∀ g : LaurentPolynomial T₂, (0, g) ∈ (laurentProd T₁ T₂).range := by
    intro g
    induction g using LaurentPolynomial.induction_on' with
    | add p q hp hq => simpa using add_mem hp hq
    | C_mul_T n a =>
      refine ⟨LaurentPolynomial.C (0, a) * LaurentPolynomial.T n, ?_⟩
      rw [laurentProd_C_mul_T]; simp
  rintro ⟨f, g⟩
  have := add_mem (hl f) (hr g)
  simpa using this
end GlobalTheory.EtC.LaurentFinite
