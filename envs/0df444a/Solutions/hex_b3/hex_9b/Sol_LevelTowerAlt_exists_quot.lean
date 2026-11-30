-- Prove2me | solution 1 for LevelTowerAlt.exists_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:07:31.532459+00:00
-- url     : https://prove2.me/submissions/08c403e9-d8e6-47b9-9c69-2e59e5655c64

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_3e.hex_1d.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_CommGroupMulMulEqMulInvMulMulMul
import Theorems.hex_8b.hex_2e.Thm_LevelTowerAlt_commGroup_mul_mul_eq_mul_inv_mul_mul_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.Heights₂.Heights.LowerBoundFree
noncomputable section
open LevelTowerAlt
variable {O Λ : Type} [CommRing O] [AddCommGroup Λ] [Module O Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {form : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℤ} {I : Submodule O Λ}
namespace LevelTowerAlt
theorem _root_.solution (hb : Function.Bijective form) (halt : ∀ x, form x x = 0) (hsat : IsSaturated I)
    (hiso : IsIsoSub form I) (hadj : ∀ a : O, ∃ a' : O, ∀ x y, form (a • x) y = form x (a' • y)) :
    ∃ (Λ' : Type) (_ : AddCommGroup Λ') (_ : Module O Λ') (k : ℕ) (i : Fin k → Λ) (s : Λ' →ₗ[ℤ] Λ),
      LinearIndependent ℤ i ∧ (∀ b, i b ∈ I) ∧
      (∀ x ∈ I, ∃ c : Fin k → ℤ, x = ∑ b, c b • i b) ∧ Module.Free ℤ Λ' ∧ Module.Finite ℤ Λ' ∧
      Module.finrank ℤ Λ' + 2 * k = Module.finrank ℤ Λ ∧ (∀ z, ∀ y ∈ I, form (s z) y = 0) ∧
      (∀ x, (∀ y ∈ I, form x y = 0) → ∃ z, s z - x ∈ I) ∧ (∀ (a : O) z, s (a • z) - a • s z ∈ I) ∧
      Function.Bijective (form.compl₁₂ s s) := by
  let P : Submodule O Λ :=
    { carrier := {x | ∀ y ∈ I, form x y = 0}
      add_mem' := by
        intro x z hx hz y hy
        simp only [Set.mem_setOf_eq, map_add, LinearMap.add_apply, hx y hy, hz y hy, add_zero]
      zero_mem' := by
        intro y _
        simp
      smul_mem' := by
        intro a x hx y hy
        obtain ⟨a', ha'⟩ := hadj a
        show form (a • x) y = 0
        rw [ha']
        exact hx _ (I.smul_mem a' hy) }
  obtain ⟨k, i, s, h⟩ := commGroup_mul_mul_eq_mul_inv_mul_mul_mul hb halt hsat hiso (M := P) (Λ' := P ⧸ I.comap P.subtype) P.subtype
    (Submodule.mkQ _) Subtype.val_injective (Submodule.mkQ_surjective _)
    (fun x => ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨m, hm⟩ => hm ▸ m.2⟩)
    (fun m => by rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap])
  exact ⟨P ⧸ I.comap P.subtype, inferInstance, inferInstance, k, i, s, h⟩
end LevelTowerAlt
