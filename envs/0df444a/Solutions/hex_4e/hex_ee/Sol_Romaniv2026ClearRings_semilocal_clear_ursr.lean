-- Prove2me | solution 1 for Romaniv2026ClearRings.semilocal_clear_ursr
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T04:38:19.930234+00:00
-- url     : https://prove2.me/submissions/50924fa1-defd-43a3-8568-55e85dbe7e2d

import Mathlib
import Definitions.hex_e2.hex_3d.Def_Romaniv2026ClearRings_Defs

open Romaniv2026ClearRings
open Matrix

theorem solution (R : Type) [CommRing R] [Nontrivial R] (hR : IsSemilocal R)
    (hc : IsClearRing R) : RightURSROne R := by
  classical
  intro a b x y hxy
  have unit_of : ∀ c : R, (∀ M : Ideal R, M.IsMaximal → c ∉ M) → IsUnit c := by
    intro c hc'
    by_contra hnu
    obtain ⟨M, hM, hcM⟩ := exists_max_ideal_of_mem_nonunits hnu
    exact hc' M hM hcM
  -- Chinese remainder theorem: a unit `b'` congruent to `b` modulo every maximal ideal
  -- that does not contain `b`.
  obtain ⟨b', hb'⟩ : ∃ b' : R, ∀ M : Ideal R, M.IsMaximal →
      b' - (if b ∈ M then 1 else b) ∈ M := by
    have : Finite {M : Ideal R | M.IsMaximal} := hR.to_subtype
    have hcop : Pairwise (Function.onFun IsCoprime fun M : {M : Ideal R | M.IsMaximal} => (M : Ideal R)) := by
      intro M N hMN
      have hne : (M : Ideal R) ≠ (N : Ideal R) := fun h => hMN (Subtype.ext h)
      exact Ideal.isCoprime_iff_sup_eq.2 (Ideal.IsMaximal.coprime_of_ne M.2 N.2 hne)
    obtain ⟨r, hr⟩ := Ideal.exists_forall_sub_mem_ideal hcop
      (fun M => if b ∈ (M : Ideal R) then 1 else b)
    exact ⟨r, fun M hM => hr ⟨M, hM⟩⟩
  have hb'u : IsUnit b' := by
    apply unit_of
    intro M hM hmem
    have h1 := hb' M hM
    by_cases hbM : b ∈ M
    · rw [if_pos hbM] at h1
      have : (1 : R) ∈ M := by
        have e : (1 : R) = b' - (b' - 1) := by ring
        rw [e]; exact M.sub_mem hmem h1
      exact hM.ne_top ((Ideal.eq_top_iff_one _).2 this)
    · rw [if_neg hbM] at h1
      apply hbM
      have e : b = b' - (b' - b) := by ring
      rw [e]; exact M.sub_mem hmem h1
  obtain ⟨ub, rfl⟩ := hb'u
  obtain ⟨r, u, hr, hu, hru⟩ := hc (-(a * ↑ub⁻¹))
  refine ⟨r, hr, unit_of _ ?_⟩
  intro M hM hmem
  by_cases hbM : b ∈ M
  · have ha : a ∈ M := by
      have e : a = (a + b * r) - b * r := by ring
      rw [e]; exact M.sub_mem hmem (M.mul_mem_right _ hbM)
    have : (1 : R) ∈ M := by
      rw [← hxy]; exact M.add_mem (M.mul_mem_right _ ha) (M.mul_mem_right _ hbM)
    exact hM.ne_top ((Ideal.eq_top_iff_one _).2 this)
  · have h1 := hb' M hM
    rw [if_neg hbM] at h1
    have h2 : a + ↑ub * r = -(↑ub * u) := by
      have e : a = -(↑ub * (r + u)) := by
        rw [← hru]
        have : (↑ub : R) * -(a * ↑ub⁻¹) = -(a * (↑ub * ↑ub⁻¹)) := by ring
        rw [this, ub.mul_inv, mul_one, neg_neg]
      rw [e]; ring
    have h3 : a + ↑ub * r ∈ M := by
      have e : a + ↑ub * r = (a + b * r) + (↑ub - b) * r := by ring
      rw [e]; exact M.add_mem hmem (M.mul_mem_right _ h1)
    rw [h2] at h3
    have hun : IsUnit (-(↑ub * u)) := (ub.isUnit.mul hu).neg
    exact hM.ne_top (Ideal.eq_top_of_isUnit_mem _ h3 hun)
