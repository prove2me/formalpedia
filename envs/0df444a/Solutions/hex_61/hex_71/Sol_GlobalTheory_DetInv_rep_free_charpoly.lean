-- Prove2me | solution 1 for GlobalTheory.DetInv.rep_free_charpoly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:10:28.785069+00:00
-- url     : https://prove2.me/submissions/12be1b23-46bd-48f1-8c9e-7aa395dfdb5c

import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_9c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharmatrixBlockDiagonal
import Definitions.hex_5e.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRepBasisCharpoly
import Theorems.hex_d3.hex_a0.Thm_GlobalTheory_FibreCharpoly_charpoly_lsmul_eq_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory.RepModule
namespace GlobalTheory.DetInv
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (Λ : Type) [CommRing Λ] [IsDomain Λ]
    [IsDiscreteValuationRing Λ] [Algebra ℤ_[p] Λ] [Module.Free ℤ_[p] Λ] [Module.Finite ℤ_[p] Λ]
    (h d : ℕ) (b : Module.Basis (Fin d) ℤ_[p] Λ) (ρ : Λ →ₐ[ℤ_[p]] Matrix (Fin h) (Fin h) ℤ_[p]),
    ∃ (N : ℕ) (y : Fin N → Fin h → ℤ_[p]), h = N * d ∧
      Submodule.span ℤ_[p] (Set.range fun ij : Fin N × Fin d => ρ (b ij.2) *ᵥ y ij.1) = ⊤ ∧
      ∀ a : Λ, (ρ a).charpoly = (LinearMap.mulLeft ℤ_[p] a).charpoly ^ N := by
  intro p _ Λ _ _ _ _ _ _ h d b ρ
  classical
  haveI : Module.Finite Λ (Rep ρ) := Module.Finite.of_restrictScalars_finite ℤ_[p] Λ (Rep ρ)
  haveI : NoZeroSMulDivisors Λ (Rep ρ) := by
    refine ⟨fun {a v} hav => ?_⟩
    by_contra hne
    push_neg at hne
    obtain ⟨ha, hv⟩ := hne
    have hI := Ideal.comap_ne_bot_of_integral_mem (R := ℤ_[p]) ha (Ideal.mem_span_singleton_self a)
      (Algebra.IsIntegral.isIntegral a)
    obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    rw [Ideal.mem_comap, Ideal.mem_span_singleton'] at hr
    obtain ⟨c, hc⟩ := hr
    have h1 : r • v = 0 := by
      rw [← algebraMap_smul Λ r v, ← hc, mul_smul, hav, smul_zero]
    have h2 : (r • (v : Fin h → ℤ_[p])) = 0 := h1
    exact hv (smul_eq_zero.mp h2 |>.resolve_left hr0)
  haveI : Module.Free Λ (Rep ρ) := Module.free_of_finite_type_torsion_free'
  let N := Module.finrank Λ (Rep ρ)
  let y : Module.Basis (Fin N) Λ (Rep ρ) := Module.finBasis Λ (Rep ρ)
  let c := b.smulTower y
  refine ⟨N, fun i => (y i : Fin h → ℤ_[p]), ?_, ?_, ?_⟩
  · have h1 := Module.finrank_eq_card_basis c
    have h2 : Module.finrank ℤ_[p] (Rep ρ) = h := by
      rw [(toFun ρ).finrank_eq]; simp
    rw [h2] at h1
    simp [Fintype.card_prod, Fintype.card_fin] at h1
    rw [h1, mul_comm]
  · have hs := (c.map (toFun ρ)).span_eq
    rw [← hs]
    congr 1
    ext x
    constructor
    · rintro ⟨⟨i, j⟩, rfl⟩
      exact ⟨(j, i), by rw [Module.Basis.map_apply, Module.Basis.smulTower_apply]; rfl⟩
    · rintro ⟨⟨j, i⟩, rfl⟩
      exact ⟨(i, j), by rw [Module.Basis.map_apply, Module.Basis.smulTower_apply]; rfl⟩
  · intro a
    rw [← GlobalTheory.FibreCharpoly.charpoly_lsmul_eq_pow ℤ_[p] Λ (Rep ρ) y a,
      ← LinearEquiv.charpoly_conj (toFun ρ), ← LinearMap.charpoly_toMatrix _ (Pi.basisFun ℤ_[p] (Fin h))]
    congr 1
    ext i j
    rw [LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_apply]
    symm
    change (ρ a *ᵥ (Pi.single j 1 : Fin h → ℤ_[p])) i = _
    simp [mulVec_single]
end GlobalTheory.DetInv
