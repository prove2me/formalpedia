-- Prove2me | solution 1 for GlobalTheory.DensityProductClosed.eulerProductOfDensities
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:30:08.566027+00:00
-- url     : https://prove2.me/submissions/b7eca7c1-91f2-40e4-9dfd-ea45ec7622d4

import Mathlib
import Definitions.hex_be.hex_21.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LocalDensityEuler
import Definitions.hex_93.hex_28.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MultipliableEulerFac
import Definitions.hex_6f.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CmLocalDensitiesProductFormulaStatement
import Definitions.hex_9c.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EulerProductOfDensities
import Theorems.hex_0c.hex_1f.Thm_GlobalTheory_DensityProductCompare_densityProduct_iff
import Theorems.hex_c6.hex_44.Thm_GlobalTheory_LocalDensityProduct_absInf_mul_finprod
import Theorems.hex_d5.hex_e9.Thm_GlobalTheory_LocalDensityProduct_dual_scaled
import Theorems.hex_8d.hex_72.Thm_GlobalTheory_LocalDensityProduct_eq_of_isScalingInf
import Theorems.hex_b5.hex_5c.Thm_GlobalTheory_LocalDensityProduct_finite_norm_ne_one
import Theorems.hex_76.hex_30.Thm_GlobalTheory_LocalDensityProduct_summable_eulerInv
import Theorems.hex_eb.hex_32.Thm_GlobalTheory_T_dual_lattice_different_index
import Theorems.hex_f0.hex_c3.Thm_GlobalTheory_T_existsUnique_isStandardAdeleChar_unramifiedCM_base
import Theorems.hex_2f.hex_07.Thm_GlobalTheory_T_exists_eq_standardAdeleChar_rational_dilate
import Theorems.hex_27.hex_79.Thm_GlobalTheory_T_finprod_localDifferentIdealNorm_eq_discr
import Theorems.hex_27.hex_bc.Thm_GlobalTheory_T_hasProd_quadExtLocalEulerFactorInv_inv
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.LocalDualIndex
noncomputable section
namespace GlobalTheory.LocalDensityProduct
variable {F : Type} [Field F] [NumberField F]
theorem density_product : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E] (σ : E →ₐ[F] E), IsCMExt F E σ → (∀ x : E, star x = σ x) → Formalism.HermitianLatticesTheory.IsCMUnram E → ∀ ψ, IsCharAF F ψ → (∀ v, (intV F v).relIndex (dualV F ψ v) ≠ 0 ∧ (dualV F ψ v).relIndex (intV F v) ≠ 0) ∧ ∀ a : F, a ≠ 0 → IsScalingInf F ψ a → ∀ M : ℕ, 2 ≤ M → Summable (fun v => |localDensity F E ψ M v - 1|) ∧ ∃ P : ℝ, 0 < P ∧ HasProd (localDensity F E ψ M) P ∧ absInf F a ^ ((M : ℝ) - 1 / 2) * P = absDiscr F ^ ((1 : ℝ) / 2 - M) / Formalism.HermitianLatticesTheory.lValEta E M := by
  intro F E _ _ _ _ _ _ σ hCM hst hU ψ hψ
  obtain ⟨ψ₀, h₀, -⟩ := GlobalTheory.T.existsUnique_isStandardAdeleChar_unramifiedCM_base F E σ hCM hst hU
  have hd := GlobalTheory.T.dual_lattice_different_index F E σ hCM hst hU ψ₀ h₀
  obtain ⟨hfin, hprod, -⟩ := GlobalTheory.T.finprod_localDifferentIdealNorm_eq_discr F E σ hCM hst hU
  refine ⟨fun v => ?_, fun a ha hs M hM => ?_⟩
  · obtain ⟨a, ha, h⟩ := GlobalTheory.T.exists_eq_standardAdeleChar_rational_dilate F E σ hCM hst hU ψ₀ h₀ ψ hψ
    exact (dual_scaled ha h v (hd v).1).1
  obtain ⟨hL, hE⟩ := GlobalTheory.T.hasProd_quadExtLocalEulerFactorInv_inv F E σ hCM hst hU M hM
  have hn : ∀ v, dualIndex F ψ v = normDifferentV F v * ‖algebraMap F (Fv F v) a‖⁻¹ := fun v =>
    (dual_scaled ha (eq_of_isScalingInf h₀ hψ ha hs) v (hd v).1).2
  have hfa := finite_norm_ne_one ha
  classical
  let S : Finset (HeightOneSpectrum (𝓞 F)) := hfin.toFinset ∪ hfa.toFinset
  have hS : ∀ v ∉ S, dualIndex F ψ v = 1 := fun v hv => by
    simp only [S, Finset.mem_union, Set.Finite.mem_toFinset, Function.mem_mulSupport, not_or,
      not_not] at hv
    rw [hn, hv.1, hv.2]; simp
  have hA : 0 < absInf F a :=
    Finset.prod_pos fun w _ => pow_pos (InfinitePlace.pos_iff.2 ha) _
  have hD : 0 < absDiscr F := abs_pos.2 (by exact_mod_cast discr_ne_zero F)
  have hSp : ∏ v ∈ S, dualIndex F ψ v = absDiscr F * absInf F a := by
    have e1 := absInf_mul_finprod ha
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := S) (by
      intro v hv; simp only [S, Finset.coe_union, Set.Finite.coe_toFinset]; exact Or.inr hv)] at e1
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := S) (by
      intro v hv; simp only [S, Finset.coe_union, Set.Finite.coe_toFinset]; exact Or.inl hv)] at hprod
    simp only [hn]
    rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, ← hprod, Nat.cast_prod,
      inv_eq_of_mul_eq_one_left e1]
  have h1 : HasProd (fun v => dualIndex F ψ v ^ ((1 : ℝ) / 2 - M))
      ((absDiscr F * absInf F a) ^ ((1 : ℝ) / 2 - M)) := by
    rw [← hSp, ← Real.finset_prod_rpow _ _ (fun v _ => by rw [hn]; positivity)]
    exact hasProd_prod_of_ne_finset_one fun v hv => by rw [hS v hv, Real.one_rpow]
  have h2 : HasProd (eulerInv F E M) (Formalism.HermitianLatticesTheory.lValEta E M)⁻¹ := by
    have := Filter.Tendsto.inv₀ hE hL.ne'
    simp only [Finset.prod_inv_distrib, inv_inv] at this
    exact this
  refine ⟨?_, _, by positivity, h1.mul h2, ?_⟩
  · refine (summable_eulerInv E M hM).congr_cofinite ?_
    filter_upwards [S.eventually_cofinite_notMem] with v hv
    rw [localDensity, hS v hv, Real.one_rpow, one_mul]
  · rw [Real.mul_rpow hD.le hA.le, div_eq_mul_inv _ (Formalism.HermitianLatticesTheory.lValEta E M), ← mul_assoc,
      mul_left_comm, ← Real.rpow_add hA]
    simp
end GlobalTheory.LocalDensityProduct
end
end
section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.LocalDualIndex
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.product_localDensities_adeleCharacter : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E] (σ : E →ₐ[F] E), IsCMExt F E σ → (∀ x : E, star x = σ x) → Formalism.HermitianLatticesTheory.IsCMUnram E → ∀ ψ, IsCharAF F ψ → (∀ v, (intV F v).relIndex (dualV F ψ v) ≠ 0 ∧ (dualV F ψ v).relIndex (intV F v) ≠ 0) ∧ ∀ a : F, a ≠ 0 → IsScalingInf F ψ a → ∀ M : ℕ, 2 ≤ M → Summable (fun v => |localDensity F E ψ M v - 1|) ∧ ∃ P : ℝ, 0 < P ∧ HasProd (localDensity F E ψ M) P ∧ absInf F a ^ ((M : ℝ) - 1 / 2) * P = absDiscr F ^ ((1 : ℝ) / 2 - M) / Formalism.HermitianLatticesTheory.lValEta E M := by
  first | exact @GlobalTheory.LocalDensityProduct.density_product | exact GlobalTheory.LocalDensityProduct.density_product | (intros; apply GlobalTheory.LocalDensityProduct.density_product <;> assumption)
end
section
namespace GlobalTheory.Proof.cm_localDensities_productFormula
theorem densityProduct : GlobalTheory.IndefiniteRowSideFullHecke.LocalDualIndex.DensityProduct :=
  fun F E _ _ _ _ _ _ σ h₁ h₂ h₃ =>
    ⟨GlobalTheory.T.existsUnique_isStandardAdeleChar_unramifiedCM_base F E σ h₁ h₂ h₃, GlobalTheory.T.dual_lattice_different_index F E σ h₁ h₂ h₃, GlobalTheory.T.finprod_localDifferentIdealNorm_eq_discr F E σ h₁ h₂ h₃,
      GlobalTheory.T.exists_eq_standardAdeleChar_rational_dilate F E σ h₁ h₂ h₃, GlobalTheory.T.hasProd_quadExtLocalEulerFactorInv_inv F E σ h₁ h₂ h₃, GlobalTheory.T.product_localDensities_adeleCharacter F E σ h₁ h₂ h₃⟩
end GlobalTheory.Proof.cm_localDensities_productFormula
end
section
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.cm_localDensities_productFormula : GlobalTheory.IndefiniteRowSideFullHecke.LocalDualIndex.DensityProduct := by
  first | exact @GlobalTheory.Proof.cm_localDensities_productFormula.densityProduct | exact GlobalTheory.Proof.cm_localDensities_productFormula.densityProduct | (intros; apply GlobalTheory.Proof.cm_localDensities_productFormula.densityProduct <;> assumption)
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DensityProductClosed
theorem solution : GlobalTheory.IndefiniteRowSideFullHecke.LocalAdditiveCharacterDual.EulerProductOfDensities := by
  exact GlobalTheory.DensityProductCompare.densityProduct_iff.1 GlobalTheory.T.cm_localDensities_productFormula
