-- Prove2me | solution 1 for GlobalTheory.RefCharValues.exists_finset_of_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:30:47.250924+00:00
-- url     : https://prove2.me/submissions/22fc749a-83e9-4790-9487-5a23dd7a3a42

import Mathlib
import Definitions.hex_92.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JEvExists
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_9b.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_HasDataCondition
import Definitions.hex_19.hex_17.Def_Formalism_LocalToGlobal_ProjectiveLattices_RecCond
import Definitions.hex_22.hex_b1.Def_Formalism_LocalToGlobal_ProjectiveLattices_ParCanon
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_bf.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousCharacterFiniteOrderIntegralUnits
import Definitions.hex_a3.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsOpenCongruenceIdelesAndRealFiniteParts
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_d4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBaseChangeFiniteAdeleRingEquiv
import Definitions.hex_b8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinitePlaceIdempotentBaseChangeAdeles
import Definitions.hex_dd.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TendstoInfMulProd
import Definitions.hex_b8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinsetOfKer
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.Pj Formalism.IndefR.FWT ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.RealGeo
open scoped TensorProduct nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RefCharValues
namespace GlobalTheory.RefCharValues
theorem _root_.solution {G C : Type} [CommGroup G] [Group C] [Finite C] (f : G →* ℂ) (cl : G →* C)
    (S₀ : Finset ℂ) (h₀ : ∀ z ∈ S₀, IsAlgebraic ℚ z)
    (hk : ∀ F : Subfield ℂ, (∀ z ∈ S₀, z ∈ F) → ∀ x, cl x = 1 → f x ∈ F) :
    ∃ S : Finset ℂ, (∀ z ∈ S, IsAlgebraic ℚ z) ∧ ∀ F : Subfield ℂ, (∀ z ∈ S, z ∈ F) → ∀ x, f x ∈ F := by
  classical
  haveI := Fintype.ofFinite C
  let r : C → G := Function.invFun cl
  refine ⟨S₀ ∪ Finset.univ.image fun c => f (r c), fun z hz => ?_, fun F hF x => ?_⟩
  · rcases Finset.mem_union.1 hz with h | h
    · exact h₀ z h
    · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 h
      have h1 := hk (algebraicClosure ℚ ℂ).toSubfield (fun z hz => mem_algebraicClosure_iff.2 (h₀ z hz))
        (r c ^ Nat.card C) (by rw [map_pow, pow_card_eq_one'])
      rw [map_pow] at h1
      exact IsAlgebraic.of_pow Nat.card_pos (mem_algebraicClosure_iff.1 h1)
  · have h1 : cl (r (cl x)) = cl x := Function.invFun_eq ⟨x, rfl⟩
    have h2 := hk F (fun z hz => hF z (Finset.mem_union_left _ hz)) (x * (r (cl x))⁻¹)
      (by rw [map_mul, map_inv, h1, mul_inv_cancel])
    have h3 : f (r (cl x)) ∈ F :=
      hF _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩))
    have h4 := mul_mem h2 h3
    rwa [← map_mul, inv_mul_cancel_right] at h4
end GlobalTheory.RefCharValues
