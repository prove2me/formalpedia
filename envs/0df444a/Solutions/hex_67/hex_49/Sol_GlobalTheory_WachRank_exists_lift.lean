-- Prove2me | solution 1 for GlobalTheory.WachRank.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:48:12.057911+00:00
-- url     : https://prove2.me/submissions/4f700ad4-6c0e-4b3e-82ff-36a6f9e8c786

import Mathlib
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
import Definitions.hex_4a.hex_9e.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HeckeLFunctionIdealEulerProduct
import Definitions.hex_f8.hex_36.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormLeOneOfMemOL
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
import Definitions.hex_4a.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankReducedLetterMatrixEqRankModMaximal
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_fc.hex_8e.Thm_GlobalTheory_AdeleBaseChange_map_surjective
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_e6.hex_57.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_mul
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.CohomologicalDescent Formalism.CohomologicalDescent.HeightDescentMinors Formalism.CohomologicalDescent.FrobeniusPeriodChange IsLocalRing GlobalTheory.WachPlace
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WachRank
namespace GlobalTheory.WachRank
theorem _root_.solution {O κ : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CommRing κ] [Nontrivial κ]
    (θ : O⟦X⟧ →+* κ) (h0 : ∀ c ∈ maximalIdeal O, θ (C c) = 0) (hX : IsUnit (θ X)) :
    ∃ θ' : (ResidueField O)⟦X⟧ →+* κ, Function.Injective θ' ∧ ∀ f, θ' (PowerSeries.map (residue O) f) = θ f := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hmax : maximalIdeal O = Ideal.span {ϖ} := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ
  have hker : RingHom.ker (PowerSeries.map (residue O)) ≤ RingHom.ker θ := by
    intro f hf
    have h1 : ∀ k, ∃ d, d * ϖ = coeff k f := fun k => by
      have := congrArg (coeff k) (RingHom.mem_ker.1 hf)
      rw [coeff_map, map_zero, residue_eq_zero_iff, hmax] at this
      exact Ideal.mem_span_singleton'.1 this
    choose d hd using h1
    have h2 : f = C ϖ * PowerSeries.mk d := by
      ext k
      rw [coeff_C_mul, coeff_mk, ← hd, mul_comm]
    rw [RingHom.mem_ker, h2, map_mul, h0 ϖ (hmax ▸ Ideal.mem_span_singleton_self ϖ), zero_mul]
  have hsurj : Function.Surjective (PowerSeries.map (residue O)) :=
    PowerSeries.map_surjective _ residue_surjective
  have hc : ∀ f, RingHom.liftOfSurjective _ hsurj ⟨θ, hker⟩ (PowerSeries.map (residue O) f) = θ f := fun f =>
    RingHom.liftOfRightInverse_comp_apply _ _ _ _ f
  refine ⟨_, (injective_iff_map_eq_zero _).2 fun f hf => ?_, hc⟩
  by_contra hf0
  obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hf0 PowerSeries.X_irreducible
  have h3 := hc X
  rw [map_X] at h3
  rw [map_mul, map_pow, h3] at hf
  exact ((u.isUnit.map _).mul (hX.pow k)).ne_zero hf
end GlobalTheory.WachRank
