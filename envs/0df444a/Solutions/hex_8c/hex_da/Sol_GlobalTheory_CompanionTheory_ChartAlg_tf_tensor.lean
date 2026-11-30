-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ChartAlg.tf_tensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:36:59.395652+00:00
-- url     : https://prove2.me/submissions/560f8faf-2895-4753-9f26-da7187f9fce8

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_cb.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChartFromCoordinates
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChartAlg
variable {O R G : Type} [CommRing O] [CommRing R] [CommRing G] [Algebra O R] [Algebra O G]
namespace GlobalTheory.CompanionTheory.ChartAlg
theorem _root_.solution [Module.Flat O G] (P : Ideal R) (l : ℕ) (hl : ∀ x, (l : R) * x ∈ P → x ∈ P) (x : R ⊗[O] G)
    (hx : (l : R ⊗[O] G) * x ∈ P.map (Algebra.TensorProduct.includeLeft : R →ₐ[O] R ⊗[O] G)) :
    x ∈ P.map (Algebra.TensorProduct.includeLeft : R →ₐ[O] R ⊗[O] G) := by
  let π : R →ₐ[O] R ⧸ P := Ideal.Quotient.mkₐ O P
  have hπ : Function.Surjective π := Ideal.Quotient.mkₐ_surjective O P
  have hker := Algebra.TensorProduct.rTensor_ker (R := O) (S := O) (C := G) π hπ
  have hkerπ : RingHom.ker π = P := Ideal.Quotient.mkₐ_ker O P
  rw [hkerπ] at hker
  rw [← hker] at hx ⊢
  rw [RingHom.mem_ker] at hx ⊢
  have inj : Function.Injective (((l : O) • LinearMap.id : (R ⧸ P) →ₗ[O] (R ⧸ P)).rTensor G) := by
    refine Module.Flat.rTensor_preserves_injective_linearMap _ ?_
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hz' : Ideal.Quotient.mk P ((l : R) * z) = 0 := by
      have := hz
      rw [LinearMap.smul_apply, LinearMap.id_apply, Nat.cast_smul_eq_nsmul, nsmul_eq_mul] at this
      simpa using this
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hl z (Ideal.Quotient.eq_zero_iff_mem.1 hz'))
  refine inj ?_
  rw [map_zero, LinearMap.rTensor_smul, LinearMap.rTensor_id, LinearMap.smul_apply, LinearMap.id_apply]
  rw [map_mul, map_natCast] at hx
  rwa [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
end GlobalTheory.CompanionTheory.ChartAlg
