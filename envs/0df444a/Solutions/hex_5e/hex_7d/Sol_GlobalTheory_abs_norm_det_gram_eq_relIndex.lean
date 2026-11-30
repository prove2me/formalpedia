-- Prove2me | solution 1 for GlobalTheory.abs_norm_det_gram_eq_relIndex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T20:34:58.882648+00:00
-- url     : https://prove2.me/submissions/9f5f8b2c-bcdb-4872-9607-c053231b56d3

import Mathlib
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_5e.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormGramDetEqIndex
import Theorems.hex_ac.hex_8c.Thm_GlobalTheory_DualIndex_relIndex_dvd_of_le_right
import Theorems.hex_95.hex_eb.Thm_GlobalTheory_DualIndex_dual_anti
import Theorems.hex_fd.hex_75.Thm_P2M_GlobalTheory_DualIndex_dual_relIndex_dvd__157a9fe58fe9
import Theorems.hex_c9.hex_f7.Thm_GlobalTheory_DualIndex_relIndex_span_eq_norm
import Theorems.hex_3d.hex_84.Thm_GlobalTheory_DualIndex_mem_one_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory.DualIndex
namespace GlobalTheory
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (V : Type) [AddCommGroup V] [Module F V] [Module (𝓞 F) V] [IsScalarTower (𝓞 F) F V] (n : ℕ) (b : Module.Basis (Fin n) F V) (B : LinearMap.BilinForm F V) (L : AddSubgroup V), B.IsSymm → B.Nondegenerate → (∀ i, b i ∈ L) → (∀ (a : 𝓞 F) x, x ∈ L → a • x ∈ L) → (∀ x ∈ L, ∀ y ∈ L, IsIntegral ℤ (B x y)) → |((Algebra.norm ℚ (Matrix.of fun i j => B (b i) (b j)).det : ℚ) : ℝ)| = (L.relIndex (AddSubgroup.closure {y | ∀ x ∈ L, IsIntegral ℤ (B x y)}) : ℝ) * ((Submodule.span (𝓞 F) (Set.range b)).toAddSubgroup.relIndex L : ℝ) ^ 2 := by
  intro F _ _ V _ _ _ _ n b B L hs hB hb hL hint
  classical
  let Λ : Submodule (𝓞 F) V :=
    { L.toAddSubmonoid with smul_mem' := fun a x hx => hL a x hx }
  have hΛ : Λ.toAddSubgroup = L := rfl
  set M := Submodule.span (𝓞 F) (Set.range b) with hM
  have hcl : AddSubgroup.closure {y | ∀ x ∈ L, IsIntegral ℤ (B x y)} =
      (B.dualSubmodule Λ).toAddSubgroup := by
    rw [← AddSubgroup.closure_eq (B.dualSubmodule Λ).toAddSubgroup]
    congr 1
    ext y
    change (∀ x ∈ L, IsIntegral ℤ (B x y)) ↔ ∀ x ∈ L, B y x ∈ (1 : Submodule (𝓞 F) F)
    refine forall₂_congr fun x _ => ?_
    rw [mem_one_iff, hs.eq x y]
  have hML : M ≤ Λ := Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hb i)
  have hLL : Λ ≤ B.dualSubmodule Λ := fun x hx y hy => (mem_one_iff _).2 (hint x hx y hy)
  have hLM : B.dualSubmodule Λ ≤ B.dualSubmodule M := dual_anti B hML
  have hdual := B.dualSubmodule_span_of_basis (R := 𝓞 F) hB b
  have hdd := B.dualSubmodule_dualSubmodule_of_basis (R := 𝓞 F) hB hs b
  rw [← hM] at hdual hdd
  have hfg : (B.dualSubmodule M).FG := by
    rw [hdual]; exact Submodule.fg_span (Set.finite_range _)
  have hfgΛ : Λ.FG := Submodule.FG.of_le hfg (hLL.trans hLM)
  have d1 := dual_relIndex_dvd' B hML hfgΛ
  have d2 := dual_relIndex_dvd' B hLM hfg
  rw [hdd] at d2
  have hΛdd : Λ ≤ B.dualSubmodule (B.dualSubmodule Λ) := fun x hx y hy => by
    rw [hs.eq x y]; exact hy x hx
  have d3 := relIndex_dvd_of_le_right M.toAddSubgroup Λ.toAddSubgroup
    (B.dualSubmodule (B.dualSubmodule Λ)).toAddSubgroup (hML.trans hΛdd) hΛdd
  have hb' := Nat.dvd_antisymm d1 (d3.trans d2)
  have hle : M ≤ Submodule.span (𝓞 F) (Set.range (B.dualBasis hB b)) := by
    rw [← hdual]; exact hML.trans (hLL.trans hLM)
  have ha := relIndex_span_eq_norm b (B.dualBasis hB b) hle
  rw [← hM, ← hdual, ← AddSubgroup.relIndex_mul_relIndex M.toAddSubgroup Λ.toAddSubgroup
      (B.dualSubmodule M).toAddSubgroup hML (hLL.trans hLM),
    ← AddSubgroup.relIndex_mul_relIndex Λ.toAddSubgroup (B.dualSubmodule Λ).toAddSubgroup
      (B.dualSubmodule M).toAddSubgroup hLL hLM, hb'] at ha
  have hdet : (B.dualBasis hB b).det b = (Matrix.of fun i j => B (b i) (b j)).det := by
    rw [Module.Basis.det_apply, ← Matrix.det_transpose]
    congr 1
    ext i j
    simp [Module.Basis.toMatrix_apply, LinearMap.BilinForm.dualBasis_repr_apply]
  rw [hdet, hΛ] at ha
  rw [hcl, ← Rat.cast_abs, ← ha]
  push_cast
  ring
end GlobalTheory
