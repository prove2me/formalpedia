-- Prove2me | solution 1 for GlobalTheory.mem_span_of_saturating_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:08:34.562528+00:00
-- url     : https://prove2.me/submissions/a4d32d29-cdac-43fb-8f8a-0237e79f6d34

import Mathlib
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_1b.hex_08.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CubeComplexGradedModuleExactAtOfLargeDegreeStatement
import Definitions.hex_61.hex_52.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemSpanOfSaturatingOfLe
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ad.hex_11.Thm_GlobalTheory_T_cubeComplex_gradedModule_exactAt_of_large_degree
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_c9.hex_e6.Thm_GlobalTheory_cechHomologyZeroIso_grAug
import Theorems.hex_35.hex_ca.Thm_GlobalTheory_grAug_bijective_iff
import Theorems.hex_ce.hex_ac.Thm_GlobalTheory_grHMap_grAug
import Theorems.hex_f0.hex_1e.Thm_GlobalTheory_isGradedMap_subtype
import Theorems.hex_35.hex_18.Thm_GlobalTheory_isHomogeneous_span_gr
import Theorems.hex_f1.hex_46.Thm_GlobalTheory_isIso_grCechMap
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits DirectSum MvPolynomial TensorProduct GlobalTheory
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (ι : Type) [LinearOrder ι] [Fintype ι] (R : Type) [CommRing R] [IsNoetherianRing R] (M : Type) [AddCommGroup M] [Module R M] [Module (MvPolynomial ι R) M] [IsScalarTower R (MvPolynomial ι R) M] (ℳ : ℤ → Submodule R M) [PolyGradedSMul ι ℳ] [Decomposition ℳ] (r : ℕ) (d : Fin r → ℤ) (g : Fin r → M), (∀ l, g l ∈ ℳ (d l)) → (∀ (i : ι) (y : M), ∃ k : ℕ, (X i : MvPolynomial ι R) ^ k • y ∈ Submodule.span (MvPolynomial ι R) (Set.range g)) → (∀ y : M, (∀ i : ι, ∃ k : ℕ, (X i : MvPolynomial ι R) ^ k • y = 0) → y = 0) → ∃ n₀ : ℤ, ∀ n, n₀ ≤ n → ∀ y ∈ ℳ n, y ∈ Submodule.span (MvPolynomial ι R) (Set.range g) := by
  intro ι _ _ R _ _ M _ _ _ _ ℳ _ _ r d g hg hsat hinj
  set K := Submodule.span (MvPolynomial ι R) (Set.range g) with hK
  have hhom : K.IsHomogeneous ℳ := isHomogeneous_span_gr ℳ (by
    rintro _ ⟨l, rfl⟩
    exact ⟨d l, hg l⟩)
  letI : Decomposition (grSub ℳ K) := grSubDecomposition ℳ hhom
  have hfin : Module.Finite (MvPolynomial ι R) K :=
    Module.Finite.span_of_finite _ (Set.finite_range g)
  obtain ⟨n₀, hn₀⟩ := GlobalTheory.T.cubeComplex_gradedModule_exactAt_of_large_degree ι R K (grSub ℳ K) hfin
  refine ⟨n₀, fun n hn y hy => ?_⟩
  have hf := isGradedMap_subtype ℳ K
  have hb := (grAug_bijective_iff (ι := ι) (grSub ℳ K) n).2 ⟨hn₀ n hn 0, hn₀ n hn 1⟩
  haveI : IsIso (grCechMap hf n) := isIso_grCechMap hf
    (fun i m hm => ⟨0, by rw [(map_eq_zero_iff _ K.injective_subtype).1 hm, smul_zero]⟩)
    (fun i y => by simpa using hsat i y) n
  have hs : Function.Surjective (grHMap hf n 0).hom :=
    ((ConcreteCategory.isIso_iff_bijective (grHMap hf n 0)).1 inferInstance).2
  obtain ⟨z, hz⟩ := hs (grAug ι ℳ n ⟨y, hy⟩)
  obtain ⟨y₀, rfl⟩ := hb.2 z
  rw [grHMap_grAug] at hz
  have h0 : y - (y₀.1 : M) = 0 := hinj _ fun i => by
    have e : toHomLoc ℳ {i} n ⟨y, hy⟩ = toHomLoc ℳ {i} n (hf.piece n y₀) := by
      rw [← cechHomologyZeroIso_grAug ℳ n ⟨y, hy⟩ ⟨{i}, rfl⟩,
        ← cechHomologyZeroIso_grAug ℳ n (hf.piece n y₀) ⟨{i}, rfl⟩, hz]
    have e' : awayFrac M (xProd R {i}) 0 y = awayFrac M (xProd R {i}) 0 (y₀.1 : M) :=
      congrArg Subtype.val e
    rw [← sub_eq_zero, ← map_sub, awayFrac_eq_zero_iff] at e'
    simpa using e'
  rw [sub_eq_zero.1 h0]
  exact y₀.1.2
end GlobalTheory
