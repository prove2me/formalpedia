-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordPerFin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:33:12.552427+00:00
-- url     : https://prove2.me/submissions/83c6005e-87d4-4e30-956b-5229bb7f2046

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_IsOrdProjZeroOfIsNilpotent
import Definitions.hex_31.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_OrdBasic
import Theorems.hex_d0.hex_75.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_ordRange
import Theorems.hex_ab.hex_cc.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_ordFactFin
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
    ∀ {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] [Finite M] (U : Module.End R M) (x : M), x ∈ ordPart U ↔ ∃ n : ℕ, (U ^ (n + 1)) x = x := by
  intro R _ M _ _ _ U x
  constructor
  · intro hx
    obtain ⟨N, hN⟩ := UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordFactFin U
    have h := hN N le_rfl ⊥
    obtain ⟨y, hy⟩ := (UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordRange h).1.ge hx
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.factorial_ne_zero N)
    refine ⟨m, ?_⟩
    rw [← Nat.succ_eq_add_one, ← hm, ← hy]
    exact LinearMap.congr_fun h.idem.eq y
  · rintro ⟨n, hn⟩
    have h : ∀ k : ℕ, (U ^ ((n + 1) * k)) x = x := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.mul_succ, pow_add, Module.End.mul_apply, hn, ih]
    refine mem_ordPart.2 fun k => ⟨(U ^ (n * k)) x, ?_⟩
    rw [← Module.End.mul_apply, ← pow_add, show k + n * k = (n + 1) * k by ring, h]
end UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
