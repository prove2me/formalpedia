-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordPer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T17:11:04.999078+00:00
-- url     : https://prove2.me/submissions/f1ba660e-e9e5-4543-83ec-5478c5cfed23

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_IsOrdProjZeroOfIsNilpotent
import Definitions.hex_31.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_OrdBasic
import Theorems.hex_28.hex_3b.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_ordExists
import Theorems.hex_71.hex_70.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_ordFactLim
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
    ∀ {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] {I : Ideal R}, OrdAdm M I → (∀ k : ℕ, Finite (M ⧸ (I ^ k • ⊤ : Submodule R M))) → ∀ (U : Module.End R M) (x : M), x ∈ ordPart U ↔ ∀ k : ℕ, ∃ n : ℕ, (U ^ (n + 1)) x - x ∈ (I ^ k • ⊤ : Submodule R M) := by
  intro R _ M _ _ I h hf U x
  haveI := h.complete
  have h1 := (UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordFactLim h hf U _).2 rfl
  obtain ⟨a1, a2, -, -⟩ := UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordExists h U
  constructor
  · intro hx k
    obtain ⟨y, hy⟩ := a2.ge hx
    have he : ordProj I U x = x := by rw [← hy]; exact LinearMap.congr_fun a1.idem.eq y
    obtain ⟨N, hN⟩ := h1 k
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.factorial_ne_zero N)
    have := hN N le_rfl x
    rw [he, hm] at this
    exact ⟨m, this⟩
  · intro hx
    refine a2.le ⟨x, (sub_eq_zero.1 (IsHausdorff.haus (I := I) inferInstance _ fun k => ?_)).symm⟩
    obtain ⟨n, hn⟩ := hx k
    obtain ⟨N, hN⟩ := h1 k
    have h2 : ∀ j : ℕ, (U ^ ((n + 1) * j)) x - x ∈ (I ^ k • ⊤ : Submodule R M) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have := add_mem (map_mem_smul_top (U ^ ((n + 1) * j)) _ hn) ih
        rwa [map_sub, sub_add_sub_cancel, ← Module.End.mul_apply, ← pow_add, ← Nat.mul_succ] at this
    obtain ⟨c, hc⟩ : n + 1 ∣ (N + (n + 1)).factorial := Nat.dvd_factorial (by omega) (by omega)
    have := sub_mem (hN (N + (n + 1)) (by omega) x) (hc ▸ h2 c)
    rw [SModEq.zero]
    rwa [sub_sub_sub_cancel_left] at this
end UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
