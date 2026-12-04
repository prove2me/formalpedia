-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.AmbEx.exists_dgen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:58:08.645917+00:00
-- url     : https://prove2.me/submissions/2a421f98-6f88-4961-a023-b5d11aa51ef3

import Mathlib
import Definitions.hex_79.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsIntegralHalf
import Definitions.hex_a6.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyIsoKGStatement
import Definitions.hex_eb.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsComplexLinearExtensionOfTraceIsometryStatement
import Definitions.hex_bf.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMatrixBasisLatticeUpToDenominatorNotMemStatement
import Definitions.hex_b3.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryMulIntegralAtSplitPrimeStatement
import Definitions.hex_6b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SelfDualLatticeStandardAtRationalPrimeStatement
import Definitions.hex_0f.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeOverSplitNotMemConjStatement
import Definitions.hex_77.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ComapSingleSpanAlgebraMapNumberFieldStatement
import Definitions.hex_db.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteExtensionCapitulationComplexStatement
import Definitions.hex_c5.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCurveLatticeStatement
import Definitions.hex_aa.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntMulMemInvHalfDifferent
import Theorems.hex_61.hex_ec.Thm_GlobalTheory_Mem_Col2_AmbEx_ellE_fg
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_6e.hex_57.Thm_GlobalTheory_T_comap_single_span_algebraMap_numberField
import Theorems.hex_96.hex_34.Thm_GlobalTheory_T_exists_finite_extension_capitulation_complex
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Matrix
open scoped BigOperators
open GlobalTheory.Mem.Col2.AmbEx
variable {R : Ranks} (H : Host R)
namespace GlobalTheory.Mem.Col2.AmbEx
theorem _root_.solution : ∃ cD, Th.IsDgen H (embT H) cD := by
  obtain ⟨M, hM, hφ, hs⟩ := GlobalTheory.T.exists_finite_extension_capitulation_complex H.E H.φ₀ (Tau R) (ellE H) (ellE_fg H)
  choose s hs using hs
  haveI : NumberField M := ⟨⟩
  letI : Algebra H.E M := (H.φ₀.codRestrict M hφ).toAlgebra
  have hal : ∀ x : H.E, ((algebraMap H.E M x : M) : ℂ) = H.φ₀ x := fun _ => rfl
  refine ⟨fun τ => s τ, M, inferInstance, fun τ x => hφ _, fun τ => ⟨s τ, rfl, ?_⟩⟩
  have hl : ∀ x : H.E, TaylorLogMetric.liftM M (H.φ₀ x) = algebraMap H.E M x := fun x => dif_pos (hφ x)
  have h1 : Th.mmM H (embT H) M =
      Submodule.span (𝓞 M) ((fun (v : Tau R → H.E) (i : Tau R) => algebraMap H.E M (v i)) '' conjVec H) := by
    unfold Th.mmM
    congr 1
    ext v
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨_, ⟨a, ha, rfl⟩, funext fun τ => (hl _).symm⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨a, ha, funext fun τ => (hl _).symm⟩
  have h2 := @GlobalTheory.T.comap_single_span_algebraMap_numberField H.E M _ _ _ _ _ (Tau R) _ (fun a b => Classical.propDecidable (a = b)) (conjVec H) τ
  rw [← hs τ]
  unfold Th.ellT
  rw [h1]
  refine h2.trans ?_
  congr 1
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, e⟩
    exact ⟨x, hx, Subtype.ext e.symm⟩
end GlobalTheory.Mem.Col2.AmbEx
