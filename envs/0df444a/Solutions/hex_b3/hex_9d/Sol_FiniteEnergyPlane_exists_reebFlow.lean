-- Prove2me | solution 1 for FiniteEnergyPlane.exists_reebFlow
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-05T10:10:15.71552+00:00
-- url     : https://prove2.me/submissions/8f1e6100-0307-48ff-861b-0111947bbb4f

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting
import Theorems.hex_18.hex_24.Thm_FlowCalculus_exists_smooth_flow_of_compact_support
import Theorems.hex_88.hex_f1.Thm_FiniteEnergyPlane_exists_compactSupport_field_eq_reeb_near
import Theorems.hex_e3.hex_b7.Thm_FiniteEnergyPlane_liouville_flow_fderiv_eq
import Theorems.hex_b6.hex_b9.Thm_FiniteEnergyPlane_reeb_spec
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp



set_option autoImplicit false

namespace FiniteEnergyPlane

open Filter Topology
open scoped ContDiff

theorem exists_reebFlow_aux {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) :
    ∃ Φ : ℝ → V n → V n, ContDiff ℝ ∞ (fun p : ℝ × V n => Φ p.1 p.2) ∧
      (∀ x, Φ 0 x = x) ∧ (∀ s t x, Φ s (Φ t x) = Φ (s + t) x) ∧
      (∀ t x, Function.Injective (fderiv ℝ (Φ t) x)) ∧ (∀ t x, H (Φ t x) = H x) ∧
      ∀ t, ∀ x ∈ energySurface H, HasDerivAt (fun s => Φ s x) (reeb H (Φ t x)) t ∧
        fderiv ℝ (Φ t) x (reeb H x) = reeb H (Φ t x) ∧
        ∀ v, fderiv ℝ H x v = 0 → liouville (Φ t x) (fderiv ℝ (Φ t) x v) = liouville x v := by
  obtain ⟨X, hX, hsupp, hdH, hnear⟩ := exists_compactSupport_field_eq_reeb_near H hH
  obtain ⟨Φ, hΦ, h0, hgrp, hflow, hinj, hpush⟩ :=
    FlowCalculus.exists_smooth_flow_of_compact_support X hX hsupp
  have hHd : Differentiable ℝ H := hH.1.differentiable (by simp)
  have hHΦ : ∀ t x, H (Φ t x) = H x := by
    intro t x
    have hd : ∀ s, HasDerivAt (fun s => H (Φ s x)) 0 s := by
      intro s
      have := HasFDerivAt.comp_hasDerivAt (x := s) (hHd (Φ s x)).hasFDerivAt (hflow s x)
      rw [hdH] at this
      exact this
    have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv)
      t 0
    simpa [h0] using this
  have hS : ∀ t, ∀ x ∈ energySurface H, Φ t x ∈ energySurface H := fun t x hx => by
    simp only [energySurface, Set.mem_setOf_eq] at hx ⊢
    rw [hHΦ, hx]
  have hXS : ∀ y ∈ energySurface H, X y = reeb H y := fun y hy => (hnear y hy).self_of_nhds.1
  refine ⟨Φ, hΦ, h0, hgrp, hinj, hHΦ, fun t x hx => ⟨?_, ?_, ?_⟩⟩
  · rw [← hXS _ (hS t x hx)]; exact hflow t x
  · rw [← hXS _ hx, ← hXS _ (hS t x hx)]; exact hpush t x
  · intro v hv
    exact liouville_flow_fderiv_eq H hHd X hX Φ hΦ h0 hflow hHΦ
      (fun y hy => (hnear y hy).mono fun z hz => hz.2)
      (fun y hy w hw => by rw [hXS y hy]; exact (reeb_spec H hH y hy).2.2.2 w hw) t x hx v hv

end FiniteEnergyPlane

open FiniteEnergyPlane

open scoped ContDiff

theorem solution {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) :
    ∃ Φ : ℝ → V n → V n, ContDiff ℝ ∞ (fun p : ℝ × V n => Φ p.1 p.2) ∧
      (∀ x, Φ 0 x = x) ∧ (∀ s t x, Φ s (Φ t x) = Φ (s + t) x) ∧
      (∀ t x, Function.Injective (fderiv ℝ (Φ t) x)) ∧ (∀ t x, H (Φ t x) = H x) ∧
      ∀ t, ∀ x ∈ energySurface H, HasDerivAt (fun s => Φ s x) (reeb H (Φ t x)) t ∧
        fderiv ℝ (Φ t) x (reeb H x) = reeb H (Φ t x) ∧
        ∀ v, fderiv ℝ H x v = 0 → liouville (Φ t x) (fderiv ℝ (Φ t) x v) = liouville x v :=
  exists_reebFlow_aux H hH
