-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SiegelArch.exists_kInf
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:21:59.305572+00:00
-- url     : https://prove2.me/submissions/c3cc8c21-f8e7-415d-be61-3ccb69896074

import Mathlib
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_8b.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsAdaptedMajorant
import Definitions.hex_68.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnitaryCommuting
import Definitions.hex_6a.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqDiagonalOfUpperTriangularOfUnitary
import Definitions.hex_51.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProjArchOfInfEmbArchPi
import Theorems.hex_cf.hex_c8.Thm_GlobalTheory_CompanionTheory_RealPlace_flag_isometry_diagonal_on_frame
import Theorems.hex_18.hex_51.Thm_GlobalTheory_CompanionTheory_SiegelArch_conjT_map
import Theorems.hex_38.hex_cd.Thm_GlobalTheory_CompanionTheory_SiegelArch_det_map_ne
import Theorems.hex_01.hex_4f.Thm_GlobalTheory_CompanionTheory_SiegelArch_good
import Theorems.hex_86.hex_bf.Thm_GlobalTheory_CompanionTheory_SiegelArch_isCompact_kInf
import Theorems.hex_07.hex_ca.Thm_GlobalTheory_CompanionTheory_SiegelArch_iwasawa
import Theorems.hex_27.hex_c5.Thm_GlobalTheory_CompanionTheory_SiegelArch_kInf_le
import Theorems.hex_c2.hex_fa.Thm_GlobalTheory_CompanionTheory_WittIwasawa_iwasawa_witt_flag
import Theorems.hex_97.hex_cf.Thm_GlobalTheory_CompanionTheory_WittMajorant_exists_adapted_majorant
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option linter.unusedSectionVars false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelArch
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {r : ℕ} {w : InfinitePlace F}
theorem solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → ∀ (r : ℕ) (X Y : Matrix (Fin n) (Fin r) E), IsWittFrame σ J X Y → ∃ K : Subgroup (GAd σ J), K ≤ infPts σ J ∧ IsCompact (K : Set (GAd σ J)) ∧ (∀ g ∈ infPts σ J, ∃ p ∈ minPar σ J X, p ∈ infPts σ J ∧ ∃ k ∈ K, g = p * k) ∧ ∀ p ∈ minPar σ J X, p ∈ K → p ∈ leviMin σ J X Y := by
  intro F E _ _ _ _ _ σ hcm n J hJ r X Y hW
  obtain ⟨τ⟩ : Nonempty (∀ w : InfinitePlace F, EmbOver E w) := ⟨fun _ => Classical.arbitrary _⟩
  have hcTJ : cT (σ : E →+* E) J = J := by
    ext i j
    exact hJ.1 i j
  have hher : ∀ w, (J.map (τ w).1).IsHermitian := fun w => by
    rw [Matrix.IsHermitian, conjT_map hcm, hcTJ]
  have hu : ∀ w, IsUnit (J.map (τ w).1).det := fun w => isUnit_iff_ne_zero.2 (det_map_ne J hJ.2 _)
  have hmap : ∀ (w : InfinitePlace F) {A B : Matrix (Fin n) (Fin r) E},
      (A.map (τ w).1)ᴴ * J.map (τ w).1 * B.map (τ w).1 = (cT (σ : E →+* E) A * J * B).map (τ w).1 := fun w {A B} => by
    rw [Matrix.map_mul, Matrix.map_mul, conjT_map hcm]
  have hxx : ∀ w, (X.map (τ w).1)ᴴ * J.map (τ w).1 * X.map (τ w).1 = 0 := fun w => by
    rw [hmap, hW.xx]; simp
  have hyy : ∀ w, (Y.map (τ w).1)ᴴ * J.map (τ w).1 * Y.map (τ w).1 = 0 := fun w => by
    rw [hmap, hW.yy]; simp
  have hxy : ∀ w, (X.map (τ w).1)ᴴ * J.map (τ w).1 * Y.map (τ w).1 = 1 := fun w => by
    rw [hmap, hW.xy, Matrix.map_one _ (map_zero _) (map_one _)]
  have hyx : ∀ w, (Y.map (τ w).1)ᴴ * J.map (τ w).1 * X.map (τ w).1 = 1 := fun w => by
    have h := congrArg conjTranspose (hxy w)
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, (hher w).eq, conjTranspose_one] at h
    rw [Matrix.mul_assoc]
    exact h
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have hQ : cT (σ : E →+* E) Y * J * X = 1 := by
    have h : (cT (σ : E →+* E) Y * J * X).map (τ w₀).1 = (1 : Matrix (Fin r) (Fin r) E).map (τ w₀).1 := by
      rw [← hmap, hyx, Matrix.map_one _ (map_zero _) (map_one _)]
    exact Matrix.map_injective (τ w₀).1.injective h
  choose P hPd hPJ hPX using fun w => GlobalTheory.CompanionTheory.WittMajorant.exists_adapted_majorant n r _ _ _ (hher w) (hu w) (hxx w) (hyy w) (hxy w)
  refine ⟨kInf σ J τ P, kInf_le J τ P, isCompact_kInf J hcm hJ.2 τ hPd, ?_, ?_⟩
  · exact iwasawa J hcm hJ.2 τ hQ fun w => GlobalTheory.CompanionTheory.WittIwasawa.iwasawa_witt_flag n r _ _ _ _ (hher w) (hu w) (hxx w) (hyy w) (hxy w) (hPd w) (hPJ w) (hPX w)
  · exact good J hcm τ hQ hW.xy fun w p h1 h2 B hB hpB =>
      GlobalTheory.CompanionTheory.RealPlace.flag_isometry_diagonal_on_frame n r _ _ p _ _ (hu w) (hxy w) (hPd w) (hPJ w) (hPX w) h1 h2 B hB hpB
