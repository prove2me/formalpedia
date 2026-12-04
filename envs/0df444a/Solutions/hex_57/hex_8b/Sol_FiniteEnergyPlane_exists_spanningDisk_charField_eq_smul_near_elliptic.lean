-- Prove2me | solution 1 for FiniteEnergyPlane.exists_spanningDisk_charField_eq_smul_near_elliptic
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-04T21:34:27.36511+00:00
-- url     : https://prove2.me/submissions/87752ce1-9e91-44f3-adf1-e7006a784de8
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_b2.hex_8a.Thm_FiniteEnergyPlane_eventually_reeb_notMem_range_fderiv_of_charField_eq_zero
import Theorems.hex_e8.hex_d6.Thm_FiniteEnergyPlane_exists_embeddedDisk_charField_add_of_reeb_notMem_range
import Theorems.hex_e7.hex_2a.Thm_FiniteEnergyPlane_notMem_range_reebOrbit_of_reeb_notMem_range_fderiv
import Theorems.hex_ed.hex_d2.Thm_FiniteEnergyPlane_det_smul_charField_comp
import Theorems.hex_85.hex_86.Thm_FiniteEnergyPlane_contDiff_charField
import Theorems.hex_48.hex_65.Thm_FiniteEnergyPlane_exists_radial_chart_of_positive_source
import Theorems.hex_a0.hex_f4.Thm_FiniteEnergyPlane_leavesRadiate_of_eq_off_sublevel



/-! Sketch of the normal-form child of Hryniewicz (2014) Lemma 3.5 over seven published children. -/
namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Function
open scoped ContDiff ENNReal NNReal Real

theorem exists_spanningDisk_charField_eq_smul_near_elliptic_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (P : ReebOrbit H) (e : ℂ → V 1) (z₀ : ℂ)
    (he : IsSpecialSpanningDisk H P e z₀) (C : ℝ) (hC : diskArea e < ENNReal.ofReal C) (U : Set ℂ)
    (hU : U ∈ 𝓝 z₀) :
    ∃ e' : ℂ → V 1, IsSpecialSpanningDisk H P e' z₀ ∧ e' z₀ = e z₀ ∧ (∀ z ∉ U, e' z = e z) ∧
      diskArea e' < ENNReal.ofReal C ∧
      ∃ (φ : ℂ → ℂ) (c r : ℝ), 0 < c ∧ 0 < r ∧ ContDiff ℝ ∞ φ ∧ φ 0 = z₀ ∧
        Set.InjOn φ (ball 0 r) ∧ Set.MapsTo φ (ball 0 r) (ball 0 1) ∧
        (∀ ζ ∈ ball (0 : ℂ) r, 0 < LinearMap.det (fderiv ℝ φ ζ : ℂ →ₗ[ℝ] ℂ)) ∧
        ∀ ζ ∈ ball (0 : ℂ) r, charField (fun ζ => e' (φ ζ)) ζ = (c : ℂ) * ζ := by
  obtain ⟨⟨ρ, hρ, hne⟩, hsph, hbd, hleaves, ⟨δ, hδ, hδR⟩, horb⟩ := he
  obtain ⟨hz₀1, hzero, a, b, ha, hb, htr, hdet⟩ := hne
  have hρ1 : 1 < ρ := hρ.2.1
  set ρ' : ℝ := (1 + ρ) / 2 with hρ'def
  have hρ'1 : 1 < ρ' := by rw [hρ'def]; linarith
  have hρ'ρ : ρ' < ρ := by rw [hρ'def]; linarith
  have hz₀ρ : z₀ ∈ ball (0 : ℂ) ρ := ball_subset_ball hρ1.le hz₀1
  have hX0 : charField e z₀ = 0 := (hzero z₀ hz₀ρ).2 rfl
  have hT := eventually_reeb_notMem_range_fderiv_of_charField_eq_zero H hH e ρ hρ z₀ hz₀ρ hX0
  have hU' : U ∩ {z | reeb H (e z) ∉ Set.range (fderiv ℝ e z)} ∈ 𝓝 z₀ := inter_mem hU hT
  obtain ⟨η, hη, hηsub⟩ := Metric.mem_nhds_iff.1 hU'
  have hz₀n : ‖z₀‖ < 1 := mem_ball_zero_iff.1 hz₀1
  set r₁ : ℝ := min (η / 2) ((1 - ‖z₀‖) / 2) with hr₁def
  have hr₁ : 0 < r₁ := lt_min (by linarith) (by linarith)
  have hr₁η : r₁ < η := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hr₁b : r₁ ≤ (1 - ‖z₀‖) / 2 := min_le_right _ _
  set K : Set ℂ := closedBall z₀ r₁ with hKdef
  have hKsub : K ⊆ U ∩ {z | reeb H (e z) ∉ Set.range (fderiv ℝ e z)} :=
    (closedBall_subset_ball hr₁η).trans hηsub
  have hKnorm : ∀ z ∈ K, ‖z‖ ≤ 1 - (1 - ‖z₀‖) / 2 := by
    intro z hz
    have h1 : ‖z - z₀‖ ≤ r₁ := by rw [← dist_eq_norm]; exact hz
    have h2 : ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := by
      calc ‖z‖ = ‖(z - z₀) + z₀‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
    linarith
  have hK1 : K ⊆ ball 0 1 := fun z hz => by
    rw [mem_ball_zero_iff]; have := hKnorm z hz; linarith
  have hKρ' : K ⊆ ball 0 ρ' := hK1.trans (ball_subset_ball hρ'1.le)
  obtain ⟨ε, hε, hF⟩ := exists_embeddedDisk_charField_add_of_reeb_notMem_range H hH e ρ ρ' hρ
    hρ'1 hρ'ρ K (isCompact_closedBall _ _) hKρ' (fun z hz => (hKsub hz).2)
  have hXs : ContDiff ℝ ∞ (charField e) := contDiff_charField e hρ.1
  obtain ⟨h, Q, q, hh, hQ, hq, hNc, hNW, hsupp, hhε, hh0, hQ0, hpos, ⟨a', b', ha', hb', htr',
      hdet'⟩, φ, c, r, hc, hr, hφ, hφ0, hφi, hφm, hφd, hφY⟩ :=
    exists_radial_chart_of_positive_source (charField e) hXs z₀ hX0 a b ha hb htr hdet
      (ball z₀ r₁) (isOpen_ball.mem_nhds (mem_ball_self hr₁)) ε hε
  have hNK : {z | Q z ≤ q} ⊆ K := hNW.trans ball_subset_closedBall
  have hsuppK : tsupport h ⊆ K := hsupp.trans (fun z (hz : Q z < q) => hNK (show Q z ≤ q from le_of_lt hz))
  obtain ⟨e', he'emb, hoff, hzero', hchar, homega, hR'⟩ := hF h hh hsuppK hhε
  have hdh : ∀ z, z ∉ tsupport h → ds h z = 0 ∧ dt h z = 0 := by
    intro z hz
    have hfd : fderiv ℝ h z = 0 := by
      by_contra hne
      exact hz (support_fderiv_subset ℝ hne)
    simp [ds, dt, hfd]
  have hYfun : charField e' = fun z => charField e z + (⟨dt h z, -ds h z⟩ : ℂ) := funext hchar
  have hXY : ∀ z, q ≤ Q z → charField e z = charField e' z := by
    intro z hz
    have hz' : z ∉ tsupport h := fun hm => (not_lt.2 hz) (hsupp hm)
    rw [hchar, (hdh z hz').1, (hdh z hz').2]
    have : (⟨0, -0⟩ : ℂ) = 0 := Complex.ext (by simp) (by simp)
    rw [this, add_zero]
  have hY0 : charField e' z₀ = 0 := by
    have h1 := hφY 0 (mem_ball_self hr)
    rw [mul_zero, map_zero, hφ0, ← hchar] at h1
    have hd := hφd 0 (mem_ball_self hr)
    exact (smul_eq_zero.1 h1.symm).resolve_left hd.ne'
  have hoffK : ∀ z ∉ K, e' =ᶠ[𝓝 z] e := by
    intro z hz
    have hmem : Kᶜ ∈ 𝓝 z := isClosed_closedBall.isOpen_compl.mem_nhds hz
    filter_upwards [hmem] with w hw using hoff w hw
  have hsphK : ∀ z ∈ sphere (0 : ℂ) 1, z ∉ K := by
    intro z hz hk
    have := hK1 hk
    rw [mem_ball_zero_iff] at this
    rw [mem_sphere_zero_iff_norm] at hz
    linarith
  have hN1 : {z | Q z ≤ q} ⊆ ball 0 1 := hNK.trans hK1
  refine ⟨e', ⟨⟨ρ', he'emb, hz₀1, ?_, a', b', ha', hb', by rw [hYfun]; exact htr',
      by rw [hYfun]; exact hdet'⟩, ?_, ?_, ?_, ?_, ?_⟩, hzero' z₀ hh0,
    fun z hz => hoff z (fun hk => hz (hKsub hk).1), ?_, φ, c, r, hc, hr, hφ, hφ0, hφi,
    hφm.mono_right ((ball_subset_closedBall).trans hK1), hφd, ?_⟩
  · -- the zeros of the new characteristic field
    intro z hz
    constructor
    · intro h0
      by_contra hne
      by_cases hQz : Q z ≤ q
      · have := (hpos z hQz hne).2.2
        rw [← hchar, h0, map_zero] at this
        exact lt_irrefl _ this
      · have h2 := hXY z (le_of_lt (not_le.1 hQz))
        rw [← h2] at h0
        exact hne ((hzero z (ball_subset_ball hρ'ρ.le hz)).1 h0)
    · rintro rfl
      exact hY0
  · -- the boundary circle is unchanged
    rw [← hsph]
    exact Set.image_congr (fun z hz => hoff z (hsphK z hz))
  · intro z hz
    rw [hoff z (hsphK z hz), (hoffK z (hsphK z hz)).fderiv_eq]
    exact hbd z hz
  · -- leaves
    exact leavesRadiate_of_eq_off_sublevel (charField e) (charField e')
      ((contDiff_charField e' he'emb.1).of_le (by simp)) Q (hQ.of_le (by simp)) q hq z₀ hNc hN1
      hQ0 hY0 (fun z hz hne => by rw [hchar z]; exact hpos z hz hne) hXY hleaves
  · refine ⟨min δ ((1 - ‖z₀‖) / 2), lt_min hδ (by linarith), fun z hz1 hz2 => ?_⟩
    have hzK : z ∉ K := by
      intro hk
      have := hKnorm z hk
      have := min_le_right δ ((1 - ‖z₀‖) / 2)
      linarith
    rw [hoff z hzK, (hoffK z hzK).fderiv_eq]
    exact hδR z (lt_of_le_of_lt (by linarith [min_le_left δ ((1 - ‖z₀‖) / 2)]) hz1) hz2
  · intro Q' hQ'
    apply horb
    intro x hx
    obtain ⟨w, hw, hwx⟩ := hQ' hx
    by_cases hwK : w ∈ K
    · exfalso
      exact notMem_range_reebOrbit_of_reeb_notMem_range_fderiv H hH e' ρ' he'emb Q' hQ' w hw
        (hR' w hwK) (hwx ▸ hx)
    · exact ⟨w, hw, by rw [← hoff w hwK]; exact hwx⟩
  · have : diskArea e' = diskArea e := by simp only [diskArea, homega]
    rw [this]; exact hC
  · intro ζ hζ
    have h1 := det_smul_charField_comp e' φ ζ (he'emb.1.differentiable (by simp) _)
      (hφ.differentiable (by simp) _)
    have h2 := hφY ζ hζ
    rw [← hchar] at h2
    have hunit : IsUnit (fderiv ℝ φ ζ : ℂ →ₗ[ℝ] ℂ) :=
      (LinearMap.isUnit_iff_isUnit_det _).2 (hφd ζ hζ).ne'.isUnit
    have hinj : Injective (fderiv ℝ φ ζ : ℂ →ₗ[ℝ] ℂ) :=
      (Module.End.isUnit_iff _).1 hunit |>.1
    apply hinj
    change fderiv ℝ φ ζ _ = fderiv ℝ φ ζ _
    rw [← h1, h2]

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (P : ReebOrbit H) (e : ℂ → V 1) (z₀ : ℂ)
    (he : IsSpecialSpanningDisk H P e z₀) (C : ℝ) (hC : diskArea e < ENNReal.ofReal C) (U : Set ℂ)
    (hU : U ∈ 𝓝 z₀) :
    ∃ e' : ℂ → V 1, IsSpecialSpanningDisk H P e' z₀ ∧ e' z₀ = e z₀ ∧ (∀ z ∉ U, e' z = e z) ∧
      diskArea e' < ENNReal.ofReal C ∧
      ∃ (φ : ℂ → ℂ) (c r : ℝ), 0 < c ∧ 0 < r ∧ ContDiff ℝ ∞ φ ∧ φ 0 = z₀ ∧
        Set.InjOn φ (ball 0 r) ∧ Set.MapsTo φ (ball 0 r) (ball 0 1) ∧
        (∀ ζ ∈ ball (0 : ℂ) r, 0 < LinearMap.det (fderiv ℝ φ ζ : ℂ →ₗ[ℝ] ℂ)) ∧
        ∀ ζ ∈ ball (0 : ℂ) r, charField (fun ζ => e' (φ ζ)) ζ = (c : ℂ) * ζ :=
  exists_spanningDisk_charField_eq_smul_near_elliptic_aux H hH P e z₀ he C hC U hU
