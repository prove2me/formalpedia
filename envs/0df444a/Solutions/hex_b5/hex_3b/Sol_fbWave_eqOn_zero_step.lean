-- Prove2me | solution 1 for fbWave_eqOn_zero_step
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:39:59.944651+00:00
-- url     : https://prove2.me/submissions/00a0ee2d-bd36-40c1-8e5f-f873bb2da47f

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_d5.hex_70.Thm_fderiv_fbWave

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {k : ℝ} (hk : k ≠ 0) {V : Set ℂ} (hV : IsOpen V) {m : ℤ}
    (hm : ∀ z ∈ V, fbWave k m z = 0) :
    (∀ z ∈ V, fbWave k (m - 1) z = 0) ∧ (∀ z ∈ V, fbWave k (m + 1) z = 0) := by
  have hd : ∀ z ∈ V, ∀ w, fderiv ℝ (fbWave k m) z w = 0 := by
    intro z hz w
    have : fbWave k m =ᶠ[𝓝 z] fun _ => 0 :=
      Filter.eventually_of_mem (hV.mem_nhds hz) hm
    rw [this.fderiv_eq]; simp
  have hk' : -(I * k / 2) ≠ 0 := by
    have : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    simp [this, I_ne_zero]
  have key : ∀ z ∈ V, fbWave k (m - 1) z = 0 ∧ fbWave k (m + 1) z = 0 := by
    intro z hz
    have h1 := hd z hz 1
    have h2 := hd z hz I
    rw [fderiv_fbWave] at h1 h2
    have e1 : fbWave k (m - 1) z + fbWave k (m + 1) z = 0 := by
      have := (mul_eq_zero.1 h1).resolve_left hk'
      simpa using this
    have e2 : fbWave k (m - 1) z - fbWave k (m + 1) z = 0 := by
      have := (mul_eq_zero.1 h2).resolve_left hk'
      simp only [Complex.conj_I] at this
      have h3 : I * (fbWave k (m - 1) z - fbWave k (m + 1) z) = 0 := by
        linear_combination this
      simpa [I_ne_zero] using h3
    exact ⟨by linear_combination (e1 + e2) / 2, by linear_combination (e1 - e2) / 2⟩
  exact ⟨fun z hz => (key z hz).1, fun z hz => (key z hz).2⟩
