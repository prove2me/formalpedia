-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.towerIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:33:21.086019+00:00
-- url     : https://prove2.me/submissions/d378ce14-fa91-49a5-b9ea-eb470cb50fdb

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_IsOrdProjZeroOfIsNilpotent
import Definitions.hex_31.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_OrdBasic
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
    ∀ {R : Type*} [CommRing R] {P : ℕ → Type*} [∀ b, AddCommGroup (P b)] [∀ b, Module R (P b)] {I : ℕ → Ideal R}, IsTowerComplete I → ∀ (t : ∀ b, P (b + 1) →ₗ[R] P b) {s : ℕ} (φ : ∀ b, (Fin s → R) →ₗ[R] P b) (h : ∀ b x, t b (φ (b + 1) x) = φ b x), (∀ b, Function.Surjective (φ b)) → (∀ b, LinearMap.ker (φ b) = I b • ⊤) → Function.Bijective (towerLift t φ h) := by
  intro R _ P _ _ I hI t s φ h hs hk
  have hmem : ∀ (J : Ideal R) (x : Fin s → R), x ∈ (J • ⊤ : Submodule R (Fin s → R)) ↔ ∀ i, x i ∈ J := by
    intro J x
    constructor
    · intro hx i
      simpa using map_mem_smul_top (LinearMap.proj (R := R) (φ := fun _ : Fin s => R) i) J hx
    · intro hx
      rw [pi_eq_sum_univ x]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (hx i) Submodule.mem_top
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    funext i
    have : x i ∈ ⨅ b, I b := Ideal.mem_iInf.2 fun b =>
      (hmem _ _).1 ((hk b).le (congrArg (towerProj t b) hx)) i
    rw [hI.sep] at this
    exact this
  · intro y
    choose a ha using fun b => hs b (y.1 b)
    have h1 : ∀ b i, a (b + 1) i - a b i ∈ I b := fun b =>
      (hmem _ (a (b + 1) - a b)).1 ((hk b).le (by rw [LinearMap.mem_ker, map_sub, ← h, ha, ha, y.2 b, sub_self]))
    choose L hL using fun i => hI.lim (fun b => a b i) (fun b => h1 b i)
    refine ⟨L, Subtype.ext (funext fun b => ?_)⟩
    have := (hk b).ge ((hmem _ (L - a b)).2 fun i => hL i b)
    rw [LinearMap.mem_ker, map_sub, ha, sub_eq_zero] at this
    exact this
end UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
