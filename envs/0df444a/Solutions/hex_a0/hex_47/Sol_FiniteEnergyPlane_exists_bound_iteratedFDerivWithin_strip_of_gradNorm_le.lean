-- Prove2me | solution 1 for FiniteEnergyPlane.exists_bound_iteratedFDerivWithin_strip_of_gradNorm_le
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-04T13:31:46.8929+00:00
-- url     : https://prove2.me/submissions/5a67f6bb-292c-46d2-ad08-7b12b72b95d2

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_bd.hex_a4.Thm_FiniteEnergyPlane_exists_isCompact_mapsTo_strip_of_gradNorm_le
import Theorems.hex_c3.hex_f4.Thm_FiniteEnergyPlane_exists_bound_iteratedFDeriv_ball_of_norm_fderiv_le
import Theorems.hex_e2.hex_66.Thm_FiniteEnergyPlane_exists_subseq_bound_iteratedFDerivWithin_halfBall_of_norm_fderiv_le
import Theorems.hex_cd.hex_41.Thm_FiniteEnergyPlane_norm_fderiv_le_mul_gradNorm
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Theorems.hex_45.hex_9f.Thm_FiniteEnergyPlane_isJHolomorphicOn_comp_add_smul
import Theorems.hex_0b.hex_29.Thm_FiniteEnergyPlane_norm_iteratedFDerivWithin_comp_add_smul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Real.Pi.Bounds



set_option autoImplicit false

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

set_option maxHeartbeats 2000000 in
theorem bps_bns (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (v : ℕ → ℂ → V 1) (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hv : ∀ k, ContDiffOn ℝ ∞ (v k) {z | 0 ≤ z.im ∧ z.im ≤ π ∧ z.re < R k})
    (hv₀ : ∀ k, ∀ z : ℂ, 0 ≤ z.im → z.im ≤ π → z.re < R k → v k z ≠ 0)
    (hhol : ∀ k, JHolomorphic.IsJHolomorphicOn (Jtilde H J)
      {z | 0 < z.im ∧ z.im < π ∧ z.re < R k} (v k))
    (hb : ∀ k, ∀ x : ℝ, x < R k → v k x ∈ e '' K ∧ v k (x + π * Complex.I) ∈ e '' K)
    (C : ℝ) (hgrad : ∀ k, ∀ z : ℂ, 0 < z.im → z.im < π → z.re < R k → gradNorm H (v k) z ≤ C) :
    ∀ Q ⊆ {z : ℂ | 0 ≤ z.im ∧ z.im ≤ π}, IsCompact Q → ∀ m : ℕ, ∃ M : ℝ, ∀ᶠ k in atTop,
      ∀ z ∈ Q, ‖iteratedFDerivWithin ℝ m (v k) {z : ℂ | 0 ≤ z.im ∧ z.im ≤ π} z‖ ≤ M := by
  obtain ⟨-, -, haC, -, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
  set s : Set ℂ := {z : ℂ | 0 ≤ z.im ∧ z.im ≤ π} with hs_def
  set Hc : Set ℂ := {z : ℂ | 0 ≤ z.im} with hHc_def
  have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
  -- images in a compact set and a uniform bound on first derivatives
  have hS : ∀ k, ∀ x : ℝ, x < R k → v k x ∈ energySurface H := by
    intro k x hx
    obtain ⟨w, hw, hwx⟩ := (hb k x hx).1
    rw [← hwx]
    exact he.2.2.1 (hKρ hw)
  obtain ⟨K', hK'c, hK'0, hK'⟩ := exists_isCompact_mapsTo_strip_of_gradNorm_le H hH v R
    (fun k => (hv k).of_le (by simp)) hv₀ hS C hgrad
  obtain ⟨A, hA⟩ := hK'c.exists_bound_of_continuousOn (haC.continuousOn.mono hK'0)
  obtain ⟨Mg, hMg⟩ := norm_fderiv_le_mul_gradNorm H hH J hJ A
  set C₁ : ℝ := |Mg| * |C| with hC₁
  have hderv : ∀ k, ∀ z : ℂ, 0 < z.im → z.im < π → z.re < R k → ‖fderiv ℝ (v k) z‖ ≤ C₁ := by
    intro k z h1 h2 h3
    have hdiff : DifferentiableAt ℝ (v k) z := (hhol k z ⟨h1, h2, h3⟩).1
    have hK : v k z ∈ K' := hK' k ⟨h1.le, h2.le, h3⟩
    refine (hMg (v k) z hdiff (hK'0 hK) (by simpa using hA _ hK)).trans ?_
    have hgn : 0 ≤ gradNorm H (v k) z := add_nonneg (norm_nonneg _) (norm_nonneg _)
    calc Mg * gradNorm H (v k) z ≤ |Mg| * gradNorm H (v k) z :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hgn
      _ ≤ |Mg| * |C| := mul_le_mul_of_nonneg_left ((hgrad k z h1 h2 h3).trans (le_abs_self C))
          (abs_nonneg _)
  -- near a real point the strip and the closed half-plane agree
  have hloc : ∀ (f : ℂ → V 1) (m : ℕ) (x : ℝ) (z : ℂ), ‖z - x‖ < 1 →
      iteratedFDerivWithin ℝ m f s z = iteratedFDerivWithin ℝ m f Hc z := by
    intro f m x z hz
    have hzb : z ∈ ball (x : ℂ) 1 := by rw [mem_ball, dist_eq_norm]; exact hz
    have hset : s ∩ ball (x : ℂ) 1 = Hc ∩ ball (x : ℂ) 1 := by
      ext w
      simp only [hs_def, hHc_def, Set.mem_inter_iff, Set.mem_setOf_eq, mem_ball, dist_eq_norm]
      constructor
      · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        refine ⟨⟨h1, ?_⟩, h3⟩
        have := (abs_le.1 ((Complex.abs_im_le_norm (w - x)).trans h3.le)).2
        simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at this
        linarith
    rw [← iteratedFDerivWithin_inter_open isOpen_ball hzb, hset,
      iteratedFDerivWithin_inter_open isOpen_ball hzb]
  intro Q hQ hQc m
  by_contra hcon
  push_neg at hcon
  have hfr : ∀ n : ℕ, ∃ᶠ k in atTop, ∃ z ∈ Q, (n : ℝ) < ‖iteratedFDerivWithin ℝ m (v k) s z‖ := by
    intro n
    refine (hcon n).mono fun k hk => ?_
    simpa using hk
  obtain ⟨φ, hφ, hφP⟩ := Filter.extraction_forall_of_frequently hfr
  choose z hzQ hz using hφP
  obtain ⟨zs, hzsQ, ψ₁, hψ₁, hlim⟩ := hQc.tendsto_subseq hzQ
  have hφψ : StrictMono (φ ∘ ψ₁) := hφ.comp hψ₁
  have hRφ : Tendsto (fun j => R ((φ ∘ ψ₁) j)) atTop atTop := hR.comp hφψ.tendsto_atTop
  -- the final contradiction, given a bound near zs along a further subsequence
  have key : ∀ (ψ₂ : ℕ → ℕ), StrictMono ψ₂ → ∀ δ > 0, ∀ M : ℝ,
      (∀ᶠ j in atTop, ∀ w ∈ s, ‖w - zs‖ < δ →
        ‖iteratedFDerivWithin ℝ m (v (φ (ψ₁ (ψ₂ j)))) s w‖ ≤ M) → False := by
    intro ψ₂ hψ₂ δ hδ M hM
    have hlim2 : Tendsto (fun j => z (ψ₁ (ψ₂ j))) atTop (𝓝 zs) :=
      hlim.comp hψ₂.tendsto_atTop
    have hnear : ∀ᶠ j in atTop, ‖z (ψ₁ (ψ₂ j)) - zs‖ < δ := by
      have := (Metric.tendsto_nhds.1 hlim2) δ hδ
      simpa [dist_eq_norm] using this
    have hbig : ∀ᶠ j : ℕ in atTop, M < (j : ℝ) := by
      obtain ⟨N, hN⟩ := exists_nat_gt M
      filter_upwards [eventually_ge_atTop N] with j hj
      exact hN.trans_le (by exact_mod_cast hj)
    obtain ⟨j, hj1, hj2, hj3⟩ := (hM.and (hnear.and hbig)).exists
    have hle : (j : ℝ) ≤ (ψ₁ (ψ₂ j) : ℝ) := by
      exact_mod_cast (hψ₂.id_le j).trans (hψ₁.id_le _)
    have h1 := hj1 _ (hQ (hzQ _)) hj2
    have h2 := hz (ψ₁ (ψ₂ j))
    linarith
  obtain ⟨hzs0, hzsπ⟩ : 0 ≤ zs.im ∧ zs.im ≤ π := hQ hzsQ
  rcases hzs0.lt_or_eq with hpos | hzero
  · rcases hzsπ.lt_or_eq with hltπ | htop
    · ------------------------------------------------------------------
      -- interior point
      ------------------------------------------------------------------
      set r : ℝ := min zs.im (π - zs.im) with hr_def
      have hr : 0 < r := lt_min hpos (by linarith)
      have hball : ∀ w ∈ ball zs r, 0 < w.im ∧ w.im < π ∧ w.re < zs.re + r := by
        intro w hw
        rw [mem_ball, dist_eq_norm] at hw
        have him := abs_le.1 ((Complex.abs_im_le_norm (w - zs)).trans hw.le)
        have hre := abs_le.1 ((Complex.abs_re_le_norm (w - zs)).trans_lt hw).le
        have hre' := (Complex.abs_re_le_norm (w - zs)).trans_lt hw
        simp only [Complex.sub_im, Complex.sub_re] at him hre hre'
        have h1 : r ≤ zs.im := min_le_left _ _
        have h2 : r ≤ π - zs.im := min_le_right _ _
        have hlt : |w.im - zs.im| < r := (Complex.abs_im_le_norm (w - zs)).trans_lt
          (by simpa using hw)
        refine ⟨by linarith [(abs_lt.1 hlt).1], by linarith [(abs_lt.1 hlt).2],
          by linarith [(abs_lt.1 hre').2]⟩
      have hev : ∀ᶠ k in atTop, ∀ w ∈ ball zs r, 0 < w.im ∧ w.im < π ∧ w.re < R k := by
        filter_upwards [hR.eventually_gt_atTop (zs.re + r)] with k hk w hw
        obtain ⟨h1, h2, h3⟩ := hball w hw
        exact ⟨h1, h2, h3.trans hk⟩
      have hbd := exists_bound_iteratedFDeriv_ball_of_norm_fderiv_le H hH J hJ v zs r hr K' hK'c
        hK'0 C₁
        (hev.mono fun k hk => (hv k).mono fun w hw =>
          ⟨(hk w hw).1.le, (hk w hw).2.1.le, (hk w hw).2.2⟩)
        (hev.mono fun k hk w hw => hhol k w (hk w hw))
        (hev.mono fun k hk w hw => hK' k ⟨(hk w hw).1.le, (hk w hw).2.1.le, (hk w hw).2.2⟩)
        (hev.mono fun k hk w hw => hderv k w (hk w hw).1 (hk w hw).2.1 (hk w hw).2.2) m
      obtain ⟨M, hM⟩ := hbd
      refine key id strictMono_id (r / 4) (by positivity) M ?_
      filter_upwards [hφψ.tendsto_atTop.eventually hM] with j hj w _ hw
      have hwb : w ∈ ball zs (r / 4) := by rw [mem_ball, dist_eq_norm]; exact hw
      have hwb' : w ∈ ball zs r := ball_subset_ball (by linarith) hwb
      have hsub : ball zs r ⊆ s := fun y hy => ⟨(hball y hy).1.le, (hball y hy).2.1.le⟩
      have h := hj w hwb
      show ‖iteratedFDerivWithin ℝ m (v (φ (ψ₁ j))) s w‖ ≤ M
      rw [← iteratedFDerivWithin_inter_open isOpen_ball hwb', Set.inter_eq_right.2 hsub,
        iteratedFDerivWithin_of_isOpen m isOpen_ball hwb']
      exact h
    · ------------------------------------------------------------------
      -- point on the upper edge: reflect by σ ↦ πi - σ
      ------------------------------------------------------------------
      set c : ℂ := (π : ℂ) * Complex.I with hc
      set x₁ : ℝ := -zs.re with hx₁
      set u : ℕ → ℂ → V 1 := fun j σ => v ((φ ∘ ψ₁) j) (c + (-1 : ℝ) • σ) with hu
      have hcσ : ∀ σ : ℂ, c + (-1 : ℝ) • σ = c - σ := fun σ => by
        rw [neg_one_smul, ← sub_eq_add_neg]
      have hcσim : ∀ σ : ℂ, (c - σ).im = π - σ.im := fun σ => by simp [hc]
      have hcσre : ∀ σ : ℂ, (c - σ).re = -σ.re := fun σ => by simp [hc]
      -- points of the reflected half-disk land in the half-strip
      have hdom : ∀ᶠ j in atTop, ∀ σ : ℂ, 0 ≤ σ.im → ‖σ - x₁‖ < 2 →
          0 ≤ (c - σ).im ∧ (c - σ).im ≤ π ∧ (c - σ).re < R ((φ ∘ ψ₁) j) ∧
          (0 < σ.im → 0 < (c - σ).im ∧ (c - σ).im < π) := by
        filter_upwards [hRφ.eventually_gt_atTop (zs.re + 2)] with j hj σ hσ hσn
        have him := (Complex.abs_im_le_norm (σ - x₁)).trans_lt hσn
        have hre := (Complex.abs_re_le_norm (σ - x₁)).trans_lt hσn
        simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.sub_re,
          Complex.ofReal_re] at him hre
        rw [hcσim, hcσre]
        have h1 := (abs_lt.1 him).2
        have h2 := (abs_lt.1 hre).1
        refine ⟨by linarith, by linarith, by rw [hx₁] at h2; linarith, fun h => ⟨by linarith,
          by linarith⟩⟩
      have haffC : ContDiff ℝ ∞ (fun σ : ℂ => c + (-1 : ℝ) • σ) := by fun_prop
      obtain ⟨ψ₂, hψ₂, δ, hδ, hbd⟩ :=
        exists_subseq_bound_iteratedFDerivWithin_halfBall_of_norm_fderiv_le H hH J hJ e ρ he K hK
          hKρ hK₀ u x₁ K' hK'c hK'0 C₁
          (hdom.mono fun j hj => (hv _).comp haffC.contDiffOn fun σ hσ => by
            have h := hj σ hσ.1 hσ.2
            show 0 ≤ (c + (-1 : ℝ) • σ).im ∧ (c + (-1 : ℝ) • σ).im ≤ π ∧
              (c + (-1 : ℝ) • σ).re < R ((φ ∘ ψ₁) j)
            rw [hcσ]; exact ⟨h.1, h.2.1, h.2.2.1⟩)
          (hdom.mono fun j hj σ hσ => by
            have h := hj σ hσ.1.le hσ.2
            refine (isJHolomorphicOn_comp_add_smul (Jtilde H J) _ (v ((φ ∘ ψ₁) j))
              (hhol ((φ ∘ ψ₁) j)) c (-1)).1 σ ?_
            show 0 < (c + (-1 : ℝ) • σ).im ∧ (c + (-1 : ℝ) • σ).im < π ∧
              (c + (-1 : ℝ) • σ).re < R ((φ ∘ ψ₁) j)
            rw [hcσ]; exact ⟨(h.2.2.2 hσ.1).1, (h.2.2.2 hσ.1).2, h.2.2.1⟩)
          (hdom.mono fun j hj x hx => by
            have h := hj (x : ℂ) (by simp) (by
              rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hx)
            have hpt : c + (-1 : ℝ) • (x : ℂ) = ((-x : ℝ) : ℂ) + π * Complex.I := by
              rw [hcσ, hc]; push_cast; ring
            show v ((φ ∘ ψ₁) j) (c + (-1 : ℝ) • (x : ℂ)) ∈ e '' K
            rw [hpt]
            refine (hb _ (-x) ?_).2
            have := h.2.2.1
            rw [hcσre] at this
            simpa using this)
          (hdom.mono fun j hj σ hσ => by
            have h := hj σ hσ.1 hσ.2
            refine hK' _ ?_
            show 0 ≤ (c + (-1 : ℝ) • σ).im ∧ (c + (-1 : ℝ) • σ).im ≤ π ∧
              (c + (-1 : ℝ) • σ).re < R ((φ ∘ ψ₁) j)
            rw [hcσ]; exact ⟨h.1, h.2.1, h.2.2.1⟩)
          (hdom.mono fun j hj σ hσ hσn => by
            have h := hj σ hσ.le hσn
            have hmem : c + (-1 : ℝ) • σ ∈ {z : ℂ | 0 < z.im ∧ z.im < π ∧
                z.re < R ((φ ∘ ψ₁) j)} := by
              show 0 < (c + (-1 : ℝ) • σ).im ∧ (c + (-1 : ℝ) • σ).im < π ∧
                (c + (-1 : ℝ) • σ).re < R ((φ ∘ ψ₁) j)
              rw [hcσ]; exact ⟨(h.2.2.2 hσ).1, (h.2.2.2 hσ).2, h.2.2.1⟩
            have hfd := (isJHolomorphicOn_comp_add_smul (Jtilde H J) _ (v ((φ ∘ ψ₁) j))
              (hhol ((φ ∘ ψ₁) j)) c (-1)).2 σ hmem
            show ‖fderiv ℝ (fun w => v ((φ ∘ ψ₁) j) (c + (-1 : ℝ) • w)) σ‖ ≤ C₁
            rw [hfd, norm_smul]
            simp only [norm_neg, norm_one, one_mul]
            exact hderv _ _ hmem.1 hmem.2.1 hmem.2.2)
      obtain ⟨M, hM⟩ := hbd m
      refine key ψ₂ hψ₂ (min δ 1) (lt_min hδ one_pos) M ?_
      filter_upwards [hM] with j hj w hws hw
      set σ : ℂ := c - w with hσ
      have hwσ : c + (-1 : ℝ) • σ = w := by rw [hcσ, hσ]; ring
      have hσx : σ - x₁ = -(w - zs) := by
        apply Complex.ext
        · simp [hσ, hx₁, hc]; ring
        · simp [hσ, hx₁, hc, htop]
      have hσn : ‖σ - x₁‖ < min δ 1 := by rw [hσx, norm_neg]; exact hw
      have hσim : 0 ≤ σ.im := by
        have : σ.im = π - w.im := by simp [hσ, hc]
        rw [this]; linarith [hws.2]
      have h := hj σ hσim (lt_of_lt_of_le hσn (min_le_left _ _))
      rw [← hloc _ m x₁ σ (lt_of_lt_of_le hσn (min_le_right _ _))] at h
      have hset : {σ : ℂ | c + (-1 : ℝ) • σ ∈ s} = s := by
        ext y
        simp only [Set.mem_setOf_eq, hs_def, hcσ, hcσim]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
        · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
      have hsU : UniqueDiffOn ℝ s := by
        refine uniqueDiffOn_convex ((convex_halfSpace_im_ge 0).inter ?_) ?_
        · exact convex_halfSpace_im_le π
        · refine ⟨(π / 2 : ℝ) * Complex.I, mem_interior_iff_mem_nhds.2 ?_⟩
          refine Filter.mem_of_superset ((((isOpen_lt continuous_const
            Complex.continuous_im).inter (isOpen_lt Complex.continuous_im
            continuous_const))).mem_nhds ?_) fun y hy => ⟨hy.1.le, hy.2.le⟩
          simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Complex.mul_im, Complex.ofReal_re,
            Complex.I_im, Complex.ofReal_im, Complex.I_re, mul_one, mul_zero, add_zero]
          constructor <;> linarith [Real.pi_pos]
      have hws' : c + (-1 : ℝ) • σ ∈ s := by rw [hwσ]; exact hws
      have hn := norm_iteratedFDerivWithin_comp_add_smul (v (φ (ψ₁ (ψ₂ j)))) s hsU c (-1)
        (by norm_num) m σ hws'
      rw [hset] at hn
      simp only [abs_neg, abs_one, one_pow, one_mul, hwσ] at hn
      have hu' : u (ψ₂ j) = fun σ => v (φ (ψ₁ (ψ₂ j))) (c + (-1 : ℝ) • σ) := rfl
      rw [hu', hn] at h
      exact h
  · ------------------------------------------------------------------
    -- point on the lower edge
    ------------------------------------------------------------------
    set x₀ : ℝ := zs.re with hx₀
    have hzs : zs = (x₀ : ℂ) := Complex.ext (by simp [x₀]) (by simp [← hzero])
    have hdom : ∀ᶠ j in atTop, ∀ σ : ℂ, 0 ≤ σ.im → ‖σ - x₀‖ < 2 →
        0 ≤ σ.im ∧ σ.im < π ∧ σ.re < R ((φ ∘ ψ₁) j) := by
      filter_upwards [hRφ.eventually_gt_atTop (x₀ + 2)] with j hj σ hσ hσn
      have him := (Complex.abs_im_le_norm (σ - x₀)).trans_lt hσn
      have hre := (Complex.abs_re_le_norm (σ - x₀)).trans_lt hσn
      simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.sub_re,
        Complex.ofReal_re] at him hre
      exact ⟨hσ, by linarith [(abs_lt.1 him).2], by linarith [(abs_lt.1 hre).2]⟩
    obtain ⟨ψ₂, hψ₂, δ, hδ, hbd⟩ :=
      exists_subseq_bound_iteratedFDerivWithin_halfBall_of_norm_fderiv_le H hH J hJ e ρ he K hK
        hKρ hK₀ (fun j => v ((φ ∘ ψ₁) j)) x₀ K' hK'c hK'0 C₁
        (hdom.mono fun j hj => (hv _).mono fun σ hσ => by
          have h := hj σ hσ.1 hσ.2
          exact ⟨h.1, h.2.1.le, h.2.2⟩)
        (hdom.mono fun j hj σ hσ => by
          have h := hj σ hσ.1.le hσ.2
          exact hhol _ σ ⟨hσ.1, h.2.1, h.2.2⟩)
        (hdom.mono fun j hj x hx => by
          have h := hj (x : ℂ) (by simp) (by
            rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hx)
          exact (hb _ x (by simpa using h.2.2)).1)
        (hdom.mono fun j hj σ hσ => by
          have h := hj σ hσ.1 hσ.2
          exact hK' _ ⟨h.1, h.2.1.le, h.2.2⟩)
        (hdom.mono fun j hj σ hσ hσn => by
          have h := hj σ hσ.le hσn
          exact hderv _ σ hσ h.2.1 h.2.2)
    obtain ⟨M, hM⟩ := hbd m
    refine key ψ₂ hψ₂ (min δ 1) (lt_min hδ one_pos) M ?_
    filter_upwards [hM] with j hj w hws hw
    rw [hzs] at hw
    rw [hloc _ m x₀ w (lt_of_lt_of_le hw (min_le_right _ _))]
    exact hj w hws.1 (lt_of_lt_of_le hw (min_le_left _ _))

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (v : ℕ → ℂ → V 1) (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hv : ∀ k, ContDiffOn ℝ ∞ (v k) {z | 0 ≤ z.im ∧ z.im ≤ π ∧ z.re < R k})
    (hv₀ : ∀ k, ∀ z : ℂ, 0 ≤ z.im → z.im ≤ π → z.re < R k → v k z ≠ 0)
    (hhol : ∀ k, JHolomorphic.IsJHolomorphicOn (Jtilde H J)
      {z | 0 < z.im ∧ z.im < π ∧ z.re < R k} (v k))
    (hb : ∀ k, ∀ x : ℝ, x < R k → v k x ∈ e '' K ∧ v k (x + π * Complex.I) ∈ e '' K)
    (C : ℝ) (hgrad : ∀ k, ∀ z : ℂ, 0 < z.im → z.im < π → z.re < R k → gradNorm H (v k) z ≤ C) :
    ∀ Q ⊆ {z : ℂ | 0 ≤ z.im ∧ z.im ≤ π}, IsCompact Q → ∀ m : ℕ, ∃ M : ℝ, ∀ᶠ k in atTop,
      ∀ z ∈ Q, ‖iteratedFDerivWithin ℝ m (v k) {z : ℂ | 0 ≤ z.im ∧ z.im ≤ π} z‖ ≤ M :=
  bps_bns H hH J hJ e ρ he K hK hKρ hK₀ v R hR hv hv₀ hhol hb C hgrad
