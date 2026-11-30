-- Prove2me | solution 1 for GlobalTheory.GeoFix.exists_fin_span_of_pow_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:58:10.146238+00:00
-- url     : https://prove2.me/submissions/9bdf7c1f-7c17-4bb4-880c-e2a4de24bf06

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_c2.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraMapZpInjective
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinitePadicSpanOfPowPMulMem
import Theorems.hex_e7.hex_80.Thm_GlobalTheory_GeoFix_zp_eq_algebraMap_zpAlg
import Theorems.hex_8a.hex_61.Thm_GlobalTheory_GeoFix_isAlgZp_iff
import Theorems.hex_98.hex_e3.Thm_GlobalTheory_Glue_IsNTr_add
import Theorems.hex_7d.hex_22.Thm_GlobalTheory_K5_Basic_charZero_of_isClo


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois GlobalTheory.GeoFix
noncomputable section
open GlobalTheory GlobalTheory.GeoFix
namespace GlobalTheory.GeoFix
theorem _root_.solution :
    ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (O0 p) Ω], IsClo p Ω → ∀ (d : ℕ) (E : Fin d → Ω),
      (∀ t, IsInt p (E t) ∧ IsAlgZp p (E t)) → ∀ v : ℕ, ∃ (m : ℕ) (f : Fin m → Ω),
        (∀ j, IsInt p (f j) ∧ IsAlgZp p (f j)) ∧ ∀ (l : Fin d → ℤ_[p]) (y : Ω), IsInt p y →
          (p : Ω) ^ v * y = ∑ t, zp Ω (l t) * E t → ∃ μ : Fin m → ℤ_[p], y = ∑ j, zp Ω (μ j) * f j := by
  intro p _ Ω _ _ hc d E hE v
  letI := zpAlg p Ω
  haveI : IsScalarTower ℤ_[p] (O0 p) Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : CharZero Ω := Basic.charZero_of_isClo hc
  have hsm : ∀ (m : ℤ_[p]) (x : Ω), m • x = zp Ω m * x := fun m x => by
    rw [Algebra.smul_def, zp_eq_algebraMap_zpAlg]
  have hpv : ((p : Ω) ^ v) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  set S : Submodule ℤ_[p] Ω := Submodule.span ℤ_[p] (Set.range E) with hS
  let S' : Submodule ℤ_[p] Ω :=
    { carrier := {y | IsInt p y ∧ (p : Ω) ^ v * y ∈ S}
      add_mem' := by
        rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
        exact ⟨IsIntegral.add hx1 hy1, by rw [mul_add]; exact S.add_mem hx2 hy2⟩
      zero_mem' := ⟨isIntegral_zero, by simp⟩
      smul_mem' := by
        rintro c x ⟨hx1, hx2⟩
        refine ⟨?_, ?_⟩
        · rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℤ_[p] (O0 p) Ω]
          exact IsIntegral.mul isIntegral_algebraMap hx1
        · rw [mul_smul_comm]; exact S.smul_mem c hx2 }
  have hle : S' ≤ Submodule.span ℤ_[p] (Set.range (fun t => E t / (p : Ω) ^ v)) := by
    rintro y ⟨_, hy⟩
    obtain ⟨c, hc'⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ_[p]).1 hy
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨c, ?_⟩
    have : y = ((p : Ω) ^ v * y) / (p : Ω) ^ v := by field_simp
    rw [this, ← hc', Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [smul_div_assoc]
  have hnoeth : IsNoetherian ℤ_[p] (Submodule.span ℤ_[p] (Set.range (fun t => E t / (p : Ω) ^ v))) :=
    isNoetherian_of_fg_of_noetherian _ (Submodule.fg_span (Set.finite_range _))
  have hfg : S'.FG := isNoetherian_submodule.1 hnoeth S' hle
  obtain ⟨m, f, hf⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hfg
  have hfmem : ∀ j, f j ∈ S' := fun j => hf ▸ Submodule.subset_span ⟨j, rfl⟩
  have halgS : ∀ x ∈ S, IsAlgebraic ℤ_[p] x := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨t, rfl⟩ := hx
      exact (isAlgZp_iff _).1 (hE t).2
    | zero => exact isAlgebraic_zero
    | add x y _ _ hx hy => exact hx.add hy
    | smul c x _ hx =>
      rw [Algebra.smul_def]; exact (isAlgebraic_algebraMap c).mul hx
  refine ⟨m, f, fun j => ⟨(hfmem j).1, ?_⟩, ?_⟩
  · rw [isAlgZp_iff]
    have h1 : IsAlgebraic ℤ_[p] ((p : Ω) ^ v * f j) := halgS _ (hfmem j).2
    have h2 : IsAlgebraic ℤ_[p] (((p : Ω) ^ v)⁻¹) := by
      refine IsAlgebraic.inv ?_
      have : ((p : Ω) ^ v) = algebraMap ℤ_[p] Ω ((p : ℤ_[p]) ^ v) := by simp
      rw [this]; exact isAlgebraic_algebraMap _
    have := h2.mul h1
    rwa [← mul_assoc, inv_mul_cancel₀ hpv, one_mul] at this
  · intro l y hy hyl
    have hyS : y ∈ S' := by
      refine ⟨hy, ?_⟩
      rw [hyl]
      refine S.sum_mem fun t _ => ?_
      rw [← hsm]
      exact S.smul_mem _ (Submodule.subset_span ⟨t, rfl⟩)
    rw [← hf] at hyS
    obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ_[p]).1 hyS
    exact ⟨μ, by rw [← hμ]; exact Finset.sum_congr rfl fun j _ => hsm _ _⟩
end GlobalTheory.GeoFix
