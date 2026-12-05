-- Prove2me | solution 1 for GlobalTheory.TwoFacCore.surj_of_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T22:54:01.215224+00:00
-- url     : https://prove2.me/submissions/bde5e6f5-7522-407f-ace7-e31020f34912

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_9c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBlocksMem
import Definitions.hex_3b.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledVacuumStabilizerGaussDecompositionBigCell
import Definitions.hex_41.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInversePreservingAdelicLatticeAtPlaceStatement
import Definitions.hex_37.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowIdempotentAdelicLatticeModPrimeStatement
import Definitions.hex_8f.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTraceZeroAdeleUnitLatticeAtInertPlaceStatement
import Definitions.hex_a9.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSkewCayleyInertPlaceStabilizer
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.TwoFacCore
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {d : ℕ} {S : Type*} [CommRing S] (φ : S →+* Matrix (Fin d) (Fin d) (AE F E))
  (Λ : AddSubgroup (Fin d → AE F E)) (p : ℕ)
namespace GlobalTheory.TwoFacCore
theorem _root_.solution {x : keepT φ Λ} (hx : IsUnit (Ideal.Quotient.mk (congI φ Λ p) x)) :
    ∀ z ∈ Λ, ∃ y ∈ Λ, ∃ y' ∈ Λ, z = φ (x : S) *ᵥ y + p • y' := by
  obtain ⟨u, hu⟩ := hx
  obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (I := congI φ Λ p) (↑u⁻¹)
  have h1 : Ideal.Quotient.mk (congI φ Λ p) (x * t) = Ideal.Quotient.mk (congI φ Λ p) 1 := by
    rw [map_mul, ← hu, ht, Units.mul_inv, map_one]
  have h2 := Ideal.Quotient.eq.mp h1
  intro z hz
  obtain ⟨a, ha, e⟩ := h2 z hz
  refine ⟨φ (t : S) *ᵥ z, t.2 z hz, -a, neg_mem ha, ?_⟩
  rw [AddSubgroupClass.coe_sub, MulMemClass.coe_mul, OneMemClass.coe_one, map_sub, map_mul, map_one, Matrix.sub_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add] at e
  rw [smul_neg, e]; abel
end GlobalTheory.TwoFacCore
