-- Prove2me | solution 1 for GlobalTheory.T.isDVR_valuationSubring_comap_of_finiteDimensional
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T04:51:07.723679+00:00
-- url     : https://prove2.me/submissions/da86eea2-b5d6-4259-9944-4fa859d432ba

import Mathlib
noncomputable section
open NumberField Matrix

theorem solution : ∀ (K L : Type) [Field K] [Field L] (φ : K →+* L), (letI := φ.toAlgebra; FiniteDimensional K L) → ∀ (V : ValuationSubring L) [IsDiscreteValuationRing V], IsDiscreteValuationRing (V.comap φ) := by
  intro K L _ _ φ hfd V _
  letI := φ.toAlgebra
  set v : Valuation L (WithZero (Multiplicative ℤ)) := (IsDiscreteValuationRing.maximalIdeal V).valuation L with hv
  have hvs : ∀ x : L, v x ≤ 1 ↔ x ∈ V := by
    intro x
    have h := IsDiscreteValuationRing.map_algebraMap_eq_valuationSubring (A := V) (K := L)
    have := congrArg (fun S : Subring L => x ∈ S) h
    simp only [Subring.mem_map, Subring.mem_top, true_and] at this
    constructor
    · intro hx
      have h2 : x ∈ v.valuationSubring.toSubring := hx
      rw [← h] at h2
      obtain ⟨y, _, rfl⟩ := Subring.mem_map.mp h2
      exact y.2
    · intro hx
      have h2 : x ∈ Subring.map (algebraMap V L) ⊤ := Subring.mem_map.mpr ⟨⟨x, hx⟩, trivial, rfl⟩
      rw [h] at h2
      exact h2
  set w : Valuation K (WithZero (Multiplicative ℤ)) := v.comap φ with hw
  have hsub : V.comap φ = w.valuationSubring := by
    ext x
    simp only [ValuationSubring.mem_comap]
    rw [← hvs]
    rfl
  have hle : MonoidWithZeroHom.valueGroup (.ofClass w) ≤ MonoidWithZeroHom.valueGroup (.ofClass v) := by
    apply (Subgroup.closure_le _).mpr
    intro b hb
    obtain ⟨x, hx⟩ := hb
    exact MonoidWithZeroHom.mem_valueGroup _ ⟨φ x, hx⟩
  have hcyc : IsCyclic (MonoidWithZeroHom.valueGroup (.ofClass w)) :=
    Subgroup.isCyclic_of_le hle
  have hnt : Nontrivial (MonoidWithZeroHom.valueGroup (.ofClass w)) := by
    by_contra hcon
    rw [not_nontrivial_iff_subsingleton] at hcon
    have hall : ∀ x : K, φ x ∈ V := by
      intro x
      rw [← hvs]
      by_cases hx : w x = 0
      · have : v (φ x) = 0 := hx
        rw [this]; exact zero_le
      · have h1 : (⟨Units.mk0 (w x) hx, MonoidWithZeroHom.mem_valueGroup _ ⟨x, rfl⟩⟩ :
            MonoidWithZeroHom.valueGroup (.ofClass w)) = 1 := Subsingleton.elim _ _
        have h2 := congrArg (fun u => (u.1 : (WithZero (Multiplicative ℤ)))) h1
        simp at h2
        have : v (φ x) = 1 := h2
        rw [this]
    have hint : ∀ x : L, x ∈ V := by
      intro x
      have hI : IsIntegral K x := Algebra.IsIntegral.isIntegral x
      obtain ⟨p, hp, hpx⟩ := hI
      let φ' : K →+* V := φ.codRestrict V.toSubring hall
      have hint : IsIntegral V x := by
        refine ⟨p.map φ', hp.map _, ?_⟩
        rw [Polynomial.eval₂_map]
        have : (algebraMap V L).comp φ' = φ := by ext; rfl
        rw [this]
        exact hpx
      obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
      rw [← hy]; exact y.2
    apply IsDiscreteValuationRing.not_isField V
    refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {a} ha => ?_⟩
    have ha' : (a : L) ≠ 0 := fun h => ha (Subtype.ext h)
    refine ⟨⟨(a : L)⁻¹, hint _⟩, Subtype.ext ?_⟩
    simp [ha']
  rw [hsub]
  exact Valuation.valuationSubring_isDiscreteValuationRing w
