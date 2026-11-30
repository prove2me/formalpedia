-- Prove2me | solution 1 for GlobalTheory.exists_X_pow_smul_mem_span_of_dehomogenisation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:50:02.703009+00:00
-- url     : https://prove2.me/submissions/530a81aa-4f6d-4cb6-9b03-df0d0e658c3a

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_96.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsDehomogenisationTwistedChartStatement
import Definitions.hex_85.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsXPowSmulEqZeroOfEqXSubOneSmul
import Definitions.hex_e3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsSmulOfTwCoord
import Definitions.hex_61.hex_52.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemSpanOfSaturatingOfLe
import Definitions.hex_9a.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsHomogeneousFormEqHighPowerSection
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_3f.hex_dc.Thm_GlobalTheory_exists_homogeneous_add_X_sub_one_smul
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw
noncomputable section
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {ι : Type} {R : Type} [CommRing R]
    {G : Type} [AddCommGroup G] [Module R G] [Module (MvPolynomial ι R) G]
    [IsScalarTower R (MvPolynomial ι R) G] (𝒢 : ℤ → Submodule R G) [PolyGradedSMul ι 𝒢]
    [Decomposition 𝒢] (i : ι) {B N : Type} [CommRing B] [AddCommGroup N] [Module B N]
    {π : MvPolynomial ι R →+* B} (hπ : Function.Surjective π) (hi : π (MvPolynomial.X i) = 1)
    (ε : G →ₛₗ[π] N)
    (hker : ∀ n, ∀ y ∈ 𝒢 n, ε y = 0 →
      ∃ k : ℕ, (MvPolynomial.X i : MvPolynomial ι R) ^ k • y = 0)
    {g : G} (hg : g ∈ 𝒢 0) (hgen : ∀ z : N, ∃ b : B, z = b • ε g)
    (K : Submodule (MvPolynomial ι R) G) (hK : g ∈ K) (y : G) :
    ∃ k : ℕ, (MvPolynomial.X i : MvPolynomial ι R) ^ k • y ∈ K := by
  induction y using Decomposition.inductionOn 𝒢 with
  | zero => exact ⟨0, by simp⟩
  | add a b ha hb =>
    obtain ⟨p, hp⟩ := ha
    obtain ⟨q, hq⟩ := hb
    refine ⟨p + q, ?_⟩
    rw [smul_add]
    refine add_mem ?_ ?_
    · rw [add_comm, pow_add, mul_smul]
      exact K.smul_mem _ hp
    · rw [pow_add, mul_smul]
      exact K.smul_mem _ hq
  | @homogeneous n y =>
    obtain ⟨b, hb⟩ := hgen (ε y)
    obtain ⟨F, rfl⟩ := hπ b
    obtain ⟨n₀, hn₀⟩ := exists_homogeneous_add_X_sub_one_smul (polyGrading ι R) i F
    obtain ⟨F', hF', w, e⟩ := hn₀ (n + ((n₀ - n).toNat : ℕ)) (by omega)
    have hX : (MvPolynomial.X i : MvPolynomial ι R) ^ (n₀ - n).toNat ∈
        polyGrading ι R ((n₀ - n).toNat : ℕ) :=
      mem_polyGrading_natCast.2 (MvPolynomial.isHomogeneous_X_pow i _)
    have h₁ := grSMul_mem 𝒢 hX y.2
    have h₂ := grSMul_mem 𝒢 hF' hg
    rw [zero_add] at h₂
    have hFF : π F = π F' := by
      rw [e, map_add, smul_eq_mul, map_mul, map_sub, hi, map_one, sub_self, zero_mul, add_zero]
    obtain ⟨k, hk⟩ := hker _ _ (sub_mem h₁ h₂) (by
      rw [map_sub, map_smulₛₗ, map_smulₛₗ, map_pow, hi, one_pow, one_smul, hb, hFF, sub_self])
    refine ⟨k + (n₀ - n).toNat, ?_⟩
    rw [smul_sub, sub_eq_zero] at hk
    rw [pow_add, mul_smul, hk]
    exact K.smul_mem _ (K.smul_mem _ hK)
end GlobalTheory
