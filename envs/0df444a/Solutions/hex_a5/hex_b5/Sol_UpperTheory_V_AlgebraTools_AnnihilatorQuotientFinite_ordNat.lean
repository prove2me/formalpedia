-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordNat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:25:12.065979+00:00
-- url     : https://prove2.me/submissions/1134d833-732c-4ee6-9d35-9095e7f28292

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_IsOrdProjZeroOfIsNilpotent
import Definitions.hex_31.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_OrdBasic
import Theorems.hex_9a.hex_7c.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_ordCancel
import Theorems.hex_60.hex_99.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_towerProj_towerMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.towerProj_towerMap



set_option autoImplicit false
open UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite TensorProduct
namespace UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
theorem _root_.solution :
    ∀ {A A' : Type*} [CommRing A] [CommRing A'] {M : Type*} [AddCommGroup M] [Module A M] {M' : Type*} [AddCommGroup M'] [Module A' M'] {I : Ideal A} {I' : Ideal A'} [IsHausdorff I' M'] {U e : Module.End A M} {U' e' : Module.End A' M'}, IsOrdProj I U e → IsOrdProj I' U' e' → ∀ (f : M →+ M'), (∀ x, f (U x) = U' (f x)) → (∀ k : ℕ, ∃ l : ℕ, ∀ x ∈ (I ^ l • ⊤ : Submodule A M), f x ∈ (I' ^ k • ⊤ : Submodule A' M')) → ∀ x, f (e x) = e' (f x) := by
  intro A A' _ _ M _ _ M' _ _ I I' _ U e U' e' h h' f hf hc x
  have hp : ∀ (n : ℕ) y, f ((U ^ n) y) = (U' ^ n) (f y) := by
    intro n y
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, hf, ih]
  have hz : ∀ z : M', (∀ k : ℕ, z ∈ (I' ^ k • ⊤ : Submodule A' M')) → z = 0 := fun z hz =>
    IsHausdorff.haus (I := I') inferInstance z fun k => by rw [SModEq.zero]; exact hz k
  have hc' : ∀ (n : ℕ) y, (U' ^ n) (e' y) = e' ((U' ^ n) y) := fun n y =>
    LinearMap.congr_fun (h'.comm.pow_left n).eq y
  have h1 : e' (f (x - e x)) = 0 := by
    refine hz _ fun k => ?_
    obtain ⟨l, hl⟩ := hc k
    obtain ⟨n, hn⟩ := h.nil l
    refine UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordCancel h' _ n _ (LinearMap.congr_fun h'.idem.eq _) ?_
    rw [hc', ← hp]
    exact map_mem_smul_top _ _ (hl _ (hn x))
  have h2 : f (e x) - e' (f (e x)) = 0 := by
    refine hz _ fun k => ?_
    obtain ⟨n, hn⟩ := h'.nil k
    obtain ⟨y, -, hy⟩ := (h.bij.iterate n).surjOn (show e x ∈ (LinearMap.range e : Set M) from ⟨x, rfl⟩)
    rw [← Module.End.coe_pow] at hy
    rw [← hy, hp, ← hc', ← map_sub]
    exact hn _
  rw [map_sub, map_sub] at h1
  rw [sub_eq_zero] at h1 h2
  rw [h1]; exact h2
end UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
