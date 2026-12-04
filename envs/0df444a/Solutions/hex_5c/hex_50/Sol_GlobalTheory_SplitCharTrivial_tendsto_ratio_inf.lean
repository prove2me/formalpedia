-- Prove2me | solution 1 for GlobalTheory.SplitCharTrivial.tendsto_ratio_inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:28:34.001486+00:00
-- url     : https://prove2.me/submissions/9bc44d22-4c88-4517-adf6-7f68f122178f

import Mathlib
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_25.hex_37.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRepSuppSplit
import Definitions.hex_96.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemClosureUnitary
import Definitions.hex_e1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TendstoSmulZeroOfCompact
import Definitions.hex_bf.hex_21.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUnitaryAdelicDecompositionSplitSupport
import Definitions.hex_b2.hex_40.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryMatrixEqProdQuasiReflections
import Definitions.hex_10.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_NormOneApproximationAtLevelPrimes
import Definitions.hex_a4.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryQuasiReflectionLaws
import Definitions.hex_fd.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicCharacterTrivialRatAndSplit
import Theorems.hex_81.hex_21.Thm_GlobalTheory_SplitCharTrivial_tendsto_inv_inf
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_94.hex_8f.Thm_Formalism_IndefR_FWT_IsModelBaseFrameFamily_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_77.hex_4f.Thm_GlobalTheory_RealApprox_units_of_free
import Theorems.hex_9e.hex_5e.Thm_GlobalTheory_UnRep_FullReps_Bd_mul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SplitCharTrivial
open Filter Topology
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice GlobalTheory.UnRep GlobalTheory.UnRep.NormOne GlobalTheory.UnRep.SplitRep
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.SplitCharTrivial
theorem _root_.solution {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hN0 : ∀ k, N k ≠ 0) (α β : E) (hβ : β ≠ 0)
    (hw : ∀ k, 1 + N k * β ≠ 0) :
    Tendsto (fun k => inclR (F := F) (E := E) (Ainf F) ((1 + N k * α) / (1 + N k * β))) atTop
      (𝓝 (inclR (F := F) (Ainf F) (α / β))) := by
  classical
  have : IsModuleTopology (Ainf F) (Ainf F ⊗[F] E) := ⟨rfl⟩
  have : Module.Finite F E := Module.Finite.of_restrictScalars_finite ℚ F E
  have : IsTopologicalRing (Ainf F ⊗[F] E) := IsModuleTopology.isTopologicalRing (Ainf F) _
  have a1 : IsOpen {x : (∀ v : InfinitePlace F, v.Completion) | IsUnit x} := Units.isOpen
  have a2 : ∀ x : (∀ v : InfinitePlace F, v.Completion), IsUnit x → ContinuousAt Ring.inverse x := by
    rintro _ ⟨x, rfl⟩
    exact NormedRing.inverse_continuousAt x
  have b1 : IsOpen {x : Ainf F | IsUnit x} := a1
  have b2 : ∀ x : Ainf F, IsUnit x → ContinuousAt Ring.inverse x := a2
  obtain ⟨-, h2⟩ := GlobalTheory.RealApprox.units_of_free (A := Ainf F) (R := Ainf F ⊗[F] E)
    (Algebra.TensorProduct.basis (Ainf F) (Module.finBasis F E)) b1 b2
  set ι := inclR (F := F) (E := E) (Ainf F)
  have hi : ∀ x : E, x ≠ 0 → Ring.inverse (ι x) = ι x⁻¹ := fun x hx => by
    have : ι x * ι x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx, map_one]
    rw [← mul_one (Ring.inverse _), ← this, ← mul_assoc, Ring.inverse_mul_cancel _ (hx.isUnit.map ι), one_mul]
  have t := tendsto_inv_inf (F := F) (E := E) hN
  have t1 := t.add_const (ι α)
  have t2 := t.add_const (ι β)
  rw [zero_add] at t1 t2
  have t3 := t1.mul ((h2 _ (hβ.isUnit.map ι)).tendsto.comp t2)
  rw [hi β hβ, ← map_mul, ← div_eq_mul_inv] at t3
  refine t3.congr fun k => ?_
  have hk : (N k : E) ≠ 0 := Nat.cast_ne_zero.2 (hN0 k)
  have e : (N k : E)⁻¹ + β = (N k : E)⁻¹ * (1 + N k * β) := by field_simp
  have hk' := hw k
  rw [Function.comp_apply, ← map_add, ← map_add, hi _ (by rw [e]; exact mul_ne_zero (inv_ne_zero hk) hk'), ← map_mul, e]
  congr 1
  field_simp
end GlobalTheory.SplitCharTrivial
