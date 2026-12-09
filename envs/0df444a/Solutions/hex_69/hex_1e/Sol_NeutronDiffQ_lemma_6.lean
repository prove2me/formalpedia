-- Prove2me | solution 1 for NeutronDiffQ.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:40:58.140242+00:00
-- url     : https://prove2.me/submissions/2c6e82ee-2e96-4049-9830-a9a73b68c0d3

import Mathlib
import Definitions.hex_d5.hex_fe.Def_NeutronDiffQ_Data

open MeasureTheory
namespace NeutronDiffQ

lemma nd6_finite (data : NeutronData) : (data.D '' closedCube).Finite := by
  have h : data.D '' closedCube ⊆ ⋃ r, data.D '' data.region r := by
    rw [← data.region_cover, Set.image_iUnion]
  refine (Set.finite_iUnion fun r => ?_).subset h
  refine Set.Subsingleton.finite ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact data.D_const r x hx y hy

lemma nd6_nonempty (data : NeutronData) : (data.D '' closedCube).Nonempty := by
  refine ⟨data.D 0, 0, ?_, rfl⟩
  intro i; simp

end NeutronDiffQ

open NeutronDiffQ

theorem solution (data : NeutronData) :
    IsGreatest {γ : ℝ | 0 < γ ∧ ∃ k : ℝ, ∀ x ∈ closedCube, γ ≤ k * data.D x ∧ k * data.D x ≤ γ⁻¹}
      (Real.sqrt (data.Dmin / data.Dmax)) := by
  have hfin := nd6_finite data
  have hne := nd6_nonempty data
  obtain ⟨xm, hxm, hm⟩ : data.Dmin ∈ data.D '' closedCube := hne.csInf_mem hfin
  obtain ⟨xM, hxM, hM⟩ : data.Dmax ∈ data.D '' closedCube := hne.csSup_mem hfin
  have hmle : ∀ x ∈ closedCube, data.Dmin ≤ data.D x := fun x hx =>
    csInf_le hfin.bddBelow ⟨x, hx, rfl⟩
  have hMge : ∀ x ∈ closedCube, data.D x ≤ data.Dmax := fun x hx =>
    le_csSup hfin.bddAbove ⟨x, hx, rfl⟩
  have hm0 : 0 < data.Dmin := by
    rw [← hm]; exact data.D_pos xm hxm
  have hM0 : 0 < data.Dmax := by
    rw [← hM]; exact data.D_pos xM hxM
  have hmM : data.Dmin ≤ data.Dmax := (hmle xm hxm).trans (hMge xm hxm)
  set m := data.Dmin with hmdef
  set M := data.Dmax with hMdef
  have hsm : 0 < Real.sqrt m := Real.sqrt_pos.2 hm0
  have hsM : 0 < Real.sqrt M := Real.sqrt_pos.2 hM0
  have hγ : Real.sqrt (m / M) = Real.sqrt m / Real.sqrt M := Real.sqrt_div' m hM0.le
  constructor
  · refine ⟨Real.sqrt_pos.2 (div_pos hm0 hM0), (Real.sqrt m * Real.sqrt M)⁻¹, fun x hx => ?_⟩
    have h1 := hmle x hx
    have h2 := hMge x hx
    have hm2 : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm0.le
    have hM2 : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM0.le
    rw [hγ]
    have e1 : (√m * √M)⁻¹ * data.D x = data.D x / (√m * √M) := by ring
    have e2 : (√m / √M)⁻¹ = √M / √m := inv_div _ _
    rw [e1, e2, div_le_div_iff₀ hsM (by positivity), div_le_div_iff₀ (by positivity) hsm]
    constructor <;> nlinarith [mul_pos hsm hsM]
  · rintro γ ⟨hγ0, k, hk⟩
    obtain ⟨h1, -⟩ := hk xm hxm
    obtain ⟨-, h2⟩ := hk xM hxM
    rw [hm] at h1; rw [hM] at h2
    -- γ ≤ k m and k M ≤ γ⁻¹
    have hk0 : 0 < k := by
      by_contra hk; push Not at hk; nlinarith [mul_nonpos_of_nonpos_of_nonneg hk hm0.le]
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hM0]
    have hkm : γ * γ ≤ γ * (k * m) := mul_le_mul_of_nonneg_left h1 hγ0.le
    have : γ * (k * M) ≤ 1 := by
      calc γ * (k * M) ≤ γ * γ⁻¹ := mul_le_mul_of_nonneg_left h2 hγ0.le
        _ = 1 := mul_inv_cancel₀ hγ0.ne'
    -- γ² M ≤ γ k m M ≤ m
    have : γ ^ 2 * M ≤ γ * (k * m) * M := by nlinarith
    nlinarith
