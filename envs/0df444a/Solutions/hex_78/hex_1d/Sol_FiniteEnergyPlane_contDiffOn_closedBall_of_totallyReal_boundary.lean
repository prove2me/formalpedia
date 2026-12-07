-- Prove2me | solution 1 for FiniteEnergyPlane.contDiffOn_closedBall_of_totallyReal_boundary
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-06T10:26:56.297737+00:00
-- url     : https://prove2.me/submissions/570c2363-5284-431a-96e2-2cf52c87a4a5

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Theorems.hex_bf.hex_50.Thm_FiniteEnergyPlane_exists_straighteningChart_of_injective_fderiv
import Theorems.hex_b5.hex_a4.Thm_FiniteEnergyPlane_contDiffOn_halfDisk_of_isJHolomorphicOn
import Theorems.hex_bc.hex_de.Thm_FiniteEnergyPlane_isAlmostComplexOn_pullback_of_bijective_fderiv
import Theorems.hex_29.hex_32.Thm_FiniteEnergyPlane_isJHolomorphicOn_comp_of_differentiableAt
import Theorems.hex_39.hex_ee.Thm_JHolomorphic_contDiffOn_of_isJHolomorphicOn_of_contDiffOn_one
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add



/-! REG `contDiffOn_closedBall_of_totallyReal_boundary` 781deba5: glue. -/

set_option autoImplicit false

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem contDiffOn_closedBall_of_totallyReal_boundary_aux {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (J : E → E →L[ℝ] E) (O : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (f : F → E) (U : Set F) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hfinj : Set.InjOn f U)
    (hfimm : ∀ y ∈ U, Function.Injective (fderiv ℝ f y))
    (K : Set F) (hK : IsCompact K) (hKU : K ⊆ U)
    (htr : ∀ y ∈ K, IsCompl (LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E))
      ((LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E)).map (J (f y) : E →ₗ[ℝ] E)))
    (v : ℂ → E) (hv : ContDiffOn ℝ 1 v (closedBall 0 1))
    (hhol : JHolomorphic.IsJHolomorphicOn J (ball 0 1) v)
    (hmaps : Set.MapsTo v (closedBall 0 1) O) (hb : ∀ z ∈ sphere (0 : ℂ) 1, v z ∈ f '' K) :
    ContDiffOn ℝ ∞ v (closedBall 0 1) := by
  classical
  set D : Set ℂ := closedBall 0 1 with hDdef
  have h1inf : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  ------------------------------------------------------------------ interior
  have hint : ContDiffOn ℝ ∞ v (ball 0 1) :=
    JHolomorphic.contDiffOn_of_isJHolomorphicOn_of_contDiffOn_one J O hJ (ball 0 1) isOpen_ball v
      (hv.mono ball_subset_closedBall) hhol (hmaps.mono_left ball_subset_closedBall)
  ------------------------------------------------------------------ the Cayley map, generic facts
  have hnsq : ∀ w : ℂ, ‖Complex.I + w‖ ^ 2 - ‖Complex.I - w‖ ^ 2 = 4 * w.im := fun w => by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.I_re,
      Complex.I_im]
    ring
  set m0 : ℂ → ℂ := fun w => (Complex.I - w) / (Complex.I + w) with hm0
  have hden : ∀ w : ℂ, 0 ≤ w.im → Complex.I + w ≠ 0 := fun w hw h => by
    have := congrArg Complex.im h
    simp at this; linarith
  have hnI1 : ∀ w : ℂ, 0 ≤ w.im → 1 ≤ ‖Complex.I + w‖ := fun w hw => by
    have h := Complex.abs_im_le_norm (Complex.I + w)
    simp only [Complex.add_im, Complex.I_im] at h
    rw [abs_of_nonneg (by linarith)] at h
    linarith
  have hnI : ∀ w : ℂ, 0 ≤ w.im → 0 < ‖Complex.I + w‖ := fun w hw =>
    lt_of_lt_of_le one_pos (hnI1 w hw)
  have hmn : ∀ w : ℂ, ‖m0 w‖ = ‖Complex.I - w‖ / ‖Complex.I + w‖ := fun w => by
    simp only [hm0, norm_div]
  have hmle : ∀ w : ℂ, 0 ≤ w.im → ‖m0 w‖ ≤ 1 := fun w hw => by
    rw [hmn w, div_le_one (hnI w hw)]
    have h := hnsq w
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith)
  have hmlt : ∀ w : ℂ, 0 < w.im → ‖m0 w‖ < 1 := fun w hw => by
    rw [hmn w, div_lt_one (hnI w hw.le)]
    have h := hnsq w
    exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith)
  have hmeq : ∀ w : ℂ, w.im = 0 → ‖m0 w‖ = 1 := fun w hw => by
    rw [hmn w, div_eq_one_iff_eq (hnI w hw.ge).ne']
    have h := hnsq w
    rw [hw, mul_zero, sub_eq_zero] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h.symm
  have hmsub2 : ∀ w : ℂ, 0 ≤ w.im → ‖m0 w - 1‖ ≤ 2 * ‖w‖ := fun w hw => by
    have he : m0 w - 1 = -2 * w / (Complex.I + w) := by
      simp only [hm0]; field_simp [hden w hw]; ring
    rw [he, norm_div, norm_mul, norm_neg]
    rw [show ‖(2 : ℂ)‖ = 2 by norm_num]
    exact div_le_self (by positivity) (hnI1 w hw)
  set n0 : ℂ → ℂ := fun z => Complex.I * (1 - z) / (1 + z) with hn0def
  have h1z : ∀ z : ℂ, ‖z - 1‖ < 1 → 1 ≤ ‖1 + z‖ := fun z hz => by
    have h := norm_sub_norm_le (2 : ℂ) (1 - z)
    have e2 : (2 : ℂ) - (1 - z) = 1 + z := by ring
    rw [e2] at h
    have : ‖(2 : ℂ)‖ = 2 := by simp
    rw [norm_sub_rev] at hz
    linarith
  have h1z0 : ∀ z : ℂ, ‖z - 1‖ < 1 → 1 + z ≠ 0 := fun z hz h => by
    have := h1z z hz; rw [h, norm_zero] at this; linarith
  have hmn' : ∀ z : ℂ, ‖z - 1‖ < 1 → m0 (n0 z) = z := by
    intro z hz
    have hz0 := h1z0 z hz
    have hIw : Complex.I + n0 z = 2 * Complex.I / (1 + z) := by
      rw [hn0def]; field_simp; ring
    have hIw0 : Complex.I + n0 z ≠ 0 := by
      rw [hIw]; exact div_ne_zero (by simp) hz0
    simp only [hm0]
    rw [div_eq_iff hIw0, hIw, hn0def]
    field_simp
    ring
  have hn0n : ∀ z : ℂ, ‖z - 1‖ < 1 → ‖n0 z‖ ≤ ‖z - 1‖ := fun z hz => by
    rw [hn0def, norm_div, norm_mul, Complex.norm_I, one_mul, norm_sub_rev]
    exact div_le_self (norm_nonneg _) (h1z z hz)
  have hn0im : ∀ z : ℂ, ‖z - 1‖ < 1 → ‖z‖ ≤ 1 → 0 ≤ (n0 z).im := fun z hz hz1 => by
    by_contra hneg
    push_neg at hneg
    have h := hnsq (n0 z)
    have hlt : ‖Complex.I + n0 z‖ < ‖Complex.I - n0 z‖ :=
      (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith)
    have hpos : 0 < ‖Complex.I + n0 z‖ := by
      rw [norm_pos_iff]
      intro h0
      have := hmn' z hz
      simp only [hm0, h0, div_zero] at this
      rw [← this] at hz; norm_num at hz
    have hgt : 1 < ‖m0 (n0 z)‖ := by
      rw [hmn, one_lt_div hpos]; exact hlt
    rw [hmn' z hz] at hgt
    linarith
  ------------------------------------------------------------------ boundary points
  have hbdpt : ∀ z₀ ∈ sphere (0 : ℂ) 1, ContDiffWithinAt ℝ ∞ v D z₀ := by
    intro z₀ hz₀
    have hz₀n : ‖z₀‖ = 1 := mem_sphere_zero_iff_norm.1 hz₀
    have hz₀0 : z₀ ≠ 0 := by rintro rfl; simp at hz₀n
    have hz₀D : z₀ ∈ D := sphere_subset_closedBall hz₀
    ---------------------------------------------------------------- chart
    obtain ⟨y₀, hy₀K, hfy₀⟩ := hb z₀ hz₀
    have hy₀U : y₀ ∈ U := hKU hy₀K
    obtain ⟨A, Φ, Ψ, S, T, -, hSo, hTo, hy₀S, hΦs, hΨs, hΦST, hΨTS, hΨΦ, hΦΨ, hbijΦ, hAy⟩ :=
      exists_straighteningChart_of_injective_fderiv f U hU hf y₀ hy₀U (hfimm y₀ hy₀U)
    have hv1 : v z₀ = Φ (A y₀) := by rw [← hfy₀, (hAy y₀ hy₀S).2.1]
    have hv1T : v z₀ ∈ T := by rw [hv1]; exact hΦST hy₀S
    have hv1O : v z₀ ∈ O := hmaps hz₀D
    set O' : Set E := S ∩ Φ ⁻¹' O with hO'def
    have hO'o : IsOpen O' := hΦs.continuousOn.isOpen_inter_preimage hSo hJ.1
    set J' : E → E →L[ℝ] E :=
      fun p => (fderiv ℝ Φ p).inverse.comp ((J (Φ p)).comp (fderiv ℝ Φ p)) with hJ'def
    obtain ⟨hJ', hholT, hcomplT⟩ := isAlmostComplexOn_pullback_of_bijective_fderiv J O hJ Φ O'
      hO'o (hΦs.mono Set.inter_subset_left) (fun x hx => hx.2) (fun p hp => hbijΦ p hp.1)
    ---------------------------------------------------------------- neighbourhood of v z₀
    set K' : Set F := K ∩ (A ⁻¹' S)ᶜ with hK'def
    have hK'c : IsCompact K' := hK.inter_right (hSo.preimage A.continuous).isClosed_compl
    have hfK'c : IsCompact (f '' K') :=
      hK'c.image_of_continuousOn (hf.continuousOn.mono fun y hy => hKU hy.1)
    have hv1K' : v z₀ ∉ f '' K' := by
      rintro ⟨y, hy, hyv⟩
      have : y = y₀ := hfinj (hKU hy.1) hy₀U (hyv.trans hfy₀.symm)
      exact hy.2 (this ▸ hy₀S)
    have hNo : IsOpen ((f '' K')ᶜ ∩ (T ∩ O)) :=
      hfK'c.isClosed.isOpen_compl.inter (hTo.inter hJ.1)
    obtain ⟨ε, hε, hεN⟩ := Metric.isOpen_iff.1 hNo (v z₀) ⟨hv1K', hv1T, hv1O⟩
    obtain ⟨δ, hδ, hδv⟩ := Metric.continuousWithinAt_iff.1 (hv.continuousOn z₀ hz₀D) ε hε
    have hnear : ∀ z ∈ D, ‖z - z₀‖ < δ → v z ∈ (f '' K')ᶜ ∩ (T ∩ O) := fun z hz hzd =>
      hεN (hδv hz (by rwa [dist_eq_norm]))
    have hnT : ∀ z ∈ D, ‖z - z₀‖ < δ → v z ∈ T := fun z hz hzd => (hnear z hz hzd).2.1
    have hbdA : ∀ z ∈ sphere (0 : ℂ) 1, ‖z - z₀‖ < δ →
        ∃ y ∈ K, A y ∈ S ∧ v z = f y := by
      intro z hz hzd
      obtain ⟨y, hyK, hyv⟩ := hb z hz
      refine ⟨y, hyK, ?_, hyv.symm⟩
      by_contra hyS
      exact (hnear z (sphere_subset_closedBall hz) hzd).1 ⟨y, ⟨hyK, hyS⟩, hyv⟩
    ---------------------------------------------------------------- the map to the half-disk
    set ρ : ℝ := δ / 2 with hρdef
    have hρ : 0 < ρ := by positivity
    set m : ℂ → ℂ := fun w => z₀ * ((Complex.I - (ρ : ℂ) * w) / (Complex.I + (ρ : ℂ) * w))
      with hm
    have hmm0 : ∀ w, m w = z₀ * m0 ((ρ : ℂ) * w) := fun w => rfl
    have hρim : ∀ w : ℂ, ((ρ : ℂ) * w).im = ρ * w.im := fun w => Complex.im_ofReal_mul ρ w
    have hρn : ∀ w : ℂ, ‖(ρ : ℂ) * w‖ = ρ * ‖w‖ := fun w => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    set Hc : Set ℂ := {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} with hHc
    set Hp : Set ℂ := {z : ℂ | ‖z‖ < 1 ∧ 0 < z.im} with hHp
    have hHpo : IsOpen Hp :=
      (isOpen_lt continuous_norm continuous_const).inter
        (isOpen_lt continuous_const Complex.continuous_im)
    have hρim0 : ∀ w ∈ Hc, 0 ≤ ((ρ : ℂ) * w).im := fun w hw => by
      rw [hρim]; exact mul_nonneg hρ.le hw.2
    have hmρ : ∀ w ∈ Hc, m w ∈ D ∧ ‖m w - z₀‖ < δ := by
      intro w hw
      refine ⟨?_, ?_⟩
      · rw [mem_closedBall_zero_iff, hmm0, norm_mul, hz₀n, one_mul]
        exact hmle _ (hρim0 w hw)
      · have he : m w - z₀ = z₀ * (m0 ((ρ : ℂ) * w) - 1) := by rw [hmm0]; ring
        rw [he, norm_mul, hz₀n, one_mul]
        refine lt_of_le_of_lt (hmsub2 _ (hρim0 w hw)) ?_
        rw [hρn]
        have : ρ * ‖w‖ < ρ := by
          have := mul_lt_mul_of_pos_left hw.1 hρ; linarith
        linarith
    have hmdiff : ∀ w ∈ Hc, DifferentiableAt ℂ m w := fun w hw => by
      have h1 : DifferentiableAt ℂ (fun x : ℂ => Complex.I - (ρ : ℂ) * x) w :=
        (differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id)
      have h2 : DifferentiableAt ℂ (fun x : ℂ => Complex.I + (ρ : ℂ) * x) w :=
        (differentiableAt_const _).add ((differentiableAt_const _).mul differentiableAt_id)
      exact (h1.div h2 (hden _ (hρim0 w hw))).const_mul z₀
    have hmcd : ContDiffOn ℝ ∞ m Hc := by
      have h : ContDiffOn ℂ ∞ m Hc :=
        contDiffOn_const.mul ((contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_id)).div
          (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id))
          fun w hw => hden _ (hρim0 w hw))
      exact h.restrict_scalars ℝ
    set u : ℂ → E := fun w => Ψ (v (m w)) with hudef
    have hvmT : ∀ w ∈ Hc, v (m w) ∈ T := fun w hw =>
      hnT _ (hmρ w hw).1 (hmρ w hw).2
    have huS : ∀ w ∈ Hc, u w ∈ S := fun w hw => hΨTS (hvmT w hw)
    have hΦu : ∀ w ∈ Hc, Φ (u w) = v (m w) := fun w hw => hΦΨ _ (hvmT w hw)
    have huO' : Set.MapsTo u Hc O' := fun w hw => ⟨huS w hw, by
      show Φ (u w) ∈ O
      rw [hΦu w hw]; exact hmaps (hmρ w hw).1⟩
    have hu1 : ContDiffOn ℝ 1 u Hc :=
      (hΨs.of_le h1inf).comp (hv.comp (hmcd.of_le h1inf) fun w hw => (hmρ w hw).1)
        fun w hw => hvmT w hw
    have hmball : ∀ w ∈ Hp, m w ∈ ball (0 : ℂ) 1 := fun w hw => by
      rw [mem_ball_zero_iff, hmm0, norm_mul, hz₀n, one_mul]
      refine hmlt _ ?_
      rw [hρim]; exact mul_pos hρ hw.2
    have hvm_hol : JHolomorphic.IsJHolomorphicOn J Hp (fun w => v (m w)) :=
      isJHolomorphicOn_comp_of_differentiableAt J (ball 0 1) Hp v hhol
        (fun z hz => hJ.2.2 (v z) (hmaps (ball_subset_closedBall hz))) m
        (fun w hw => ⟨hmdiff w ⟨hw.1, hw.2.le⟩, hmball w hw⟩)
    have hΦu_hol : JHolomorphic.IsJHolomorphicOn J Hp (fun w => Φ (u w)) := by
      intro w hw
      have hev : (fun w => Φ (u w)) =ᶠ[𝓝 w] (fun w => v (m w)) :=
        Filter.eventually_of_mem (hHpo.mem_nhds hw) fun x hx => hΦu x ⟨hx.1, hx.2.le⟩
      obtain ⟨hd, hdb⟩ := hvm_hol w hw
      refine ⟨hd.congr_of_eventuallyEq hev, ?_⟩
      unfold JHolomorphic.dbarJ at hdb ⊢
      show fderiv ℝ (fun w => Φ (u w)) w 1 +
        J (Φ (u w)) (fderiv ℝ (fun w => Φ (u w)) w Complex.I) = 0
      rw [hev.fderiv_eq, hΦu w ⟨hw.1, hw.2.le⟩]
      exact hdb
    have hudiff : ∀ w ∈ Hp, DifferentiableAt ℝ u w := fun w hw =>
      ((hu1.mono fun x hx => (⟨hx.1, hx.2.le⟩ : x ∈ Hc)).differentiableOn (by simp) w
        hw).differentiableAt (hHpo.mem_nhds hw)
    have hhol' : JHolomorphic.IsJHolomorphicOn J' Hp u :=
      hholT Hp u (fun w hw => huO' ⟨hw.1, hw.2.le⟩) hudiff hΦu_hol
    set L : Submodule ℝ E := LinearMap.range (A : F →ₗ[ℝ] E) with hLdef
    have hreal : ∀ w ∈ Hc, w.im = 0 → ∃ y ∈ K, A y ∈ S ∧ u w = A y := by
      intro w hwH hwim
      have hsph : m w ∈ sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm, hmm0, norm_mul, hz₀n, one_mul]
        exact hmeq _ (by rw [hρim, hwim, mul_zero])
      obtain ⟨y, hyK, hyS, hyv⟩ := hbdA _ hsph (hmρ w hwH).2
      refine ⟨y, hyK, hyS, ?_⟩
      show Ψ (v (m w)) = A y
      rw [hyv, ← (hAy y hyS).2.1, hΨΦ _ hyS]
    have hbdry : ∀ w ∈ Hc, w.im = 0 → u w ∈ L := by
      intro w hw hwim
      obtain ⟨y, -, -, huy⟩ := hreal w hw hwim
      rw [huy]; exact LinearMap.mem_range_self _ _
    have hLc : ∀ w ∈ Hc, w.im = 0 → IsCompl L (L.map (J' (u w) : E →ₗ[ℝ] E)) := by
      intro w hw hwim
      obtain ⟨y, hyK, hyS, huy⟩ := hreal w hw hwim
      obtain ⟨-, hΦy, hdΦy⟩ := hAy y hyS
      have hp : A y ∈ O' := huy ▸ huO' hw
      have hmap : L.map (fderiv ℝ Φ (A y) : E →ₗ[ℝ] E) =
          LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E) := by
        rw [hLdef, ← LinearMap.range_comp, ← hdΦy]
        rfl
      have h := hcomplT (A y) hp L (by rw [hmap, hΦy]; exact htr y hyK)
      rw [huy]; exact h
    ---------------------------------------------------------------- the core
    have hur : ContDiffOn ℝ ∞ u Hc :=
      contDiffOn_halfDisk_of_isJHolomorphicOn J' O' hJ' L u hu1 hhol' huO' hbdry hLc
    ---------------------------------------------------------------- back to `v`
    set n : ℂ → ℂ := fun z => ((ρ⁻¹ : ℝ) : ℂ) * n0 (z₀⁻¹ * z) with hndef
    set δ₂ : ℝ := min ρ 1 with hδ₂def
    have hδ₂ : 0 < δ₂ := lt_min hρ one_pos
    have hδ₂ρ : δ₂ ≤ ρ := min_le_left _ _
    have hδ₂1 : δ₂ ≤ 1 := min_le_right _ _
    have hρδ : ρ < δ := by rw [hρdef]; linarith
    have hζ : ∀ z : ℂ, ‖z₀⁻¹ * z - 1‖ = ‖z - z₀‖ := fun z => by
      have : z₀⁻¹ * z - 1 = z₀⁻¹ * (z - z₀) := by field_simp
      rw [this, norm_mul, norm_inv, hz₀n, inv_one, one_mul]
    have hmn2 : ∀ z : ℂ, ‖z - z₀‖ < 1 → m (n z) = z := by
      intro z hz
      have hz' : ‖z₀⁻¹ * z - 1‖ < 1 := by rw [hζ]; exact hz
      have hρn' : (ρ : ℂ) * n z = n0 (z₀⁻¹ * z) := by
        rw [hndef]; simp only
        rw [← mul_assoc, Complex.ofReal_inv, mul_inv_cancel₀ (by exact_mod_cast hρ.ne'), one_mul]
      rw [hmm0, hρn', hmn' _ hz']
      field_simp
    have hnH : ∀ z ∈ D, ‖z - z₀‖ < δ₂ → n z ∈ Hc := by
      intro z hz hzd
      have hz1 : ‖z - z₀‖ < 1 := lt_of_lt_of_le hzd hδ₂1
      have hz' : ‖z₀⁻¹ * z - 1‖ < 1 := by rw [hζ]; exact hz1
      refine ⟨?_, ?_⟩
      · rw [hndef]; simp only
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hρ.le)]
        have h1 := hn0n _ hz'
        rw [hζ] at h1
        rw [inv_mul_lt_iff₀ hρ, mul_one]
        linarith
      · rw [hndef]; simp only
        rw [Complex.im_ofReal_mul]
        refine mul_nonneg (inv_nonneg.2 hρ.le) (hn0im _ hz' ?_)
        rw [norm_mul, norm_inv, hz₀n, inv_one, one_mul]
        exact mem_closedBall_zero_iff.1 hz
    have hn1 : n z₀ = 0 := by
      rw [hndef]; simp only
      rw [inv_mul_cancel₀ hz₀0]; simp [hn0def]
    have hncd : ContDiffAt ℝ ∞ n z₀ := by
      have h0 : (1 : ℂ) + z₀⁻¹ * z₀ ≠ 0 := by rw [inv_mul_cancel₀ hz₀0]; norm_num
      have h : ContDiffAt ℂ ∞ n z₀ :=
        contDiffAt_const.mul ((contDiffAt_const.mul (contDiffAt_const.sub
          (contDiffAt_const.mul contDiffAt_id))).div
          (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)) h0)
      exact h.restrict_scalars ℝ
    have hu0 : (0 : ℂ) ∈ Hc := ⟨by simp, le_refl _⟩
    have hu0c : ContDiffWithinAt ℝ ∞ u Hc (n z₀) := by
      rw [hn1]; exact hur 0 hu0
    have hun : ContDiffWithinAt ℝ ∞ (fun z => u (n z)) (D ∩ ball z₀ δ₂) z₀ :=
      hu0c.comp z₀ hncd.contDiffWithinAt fun z hz =>
        hnH z hz.1 (by rw [← dist_eq_norm]; exact hz.2)
    have hu0S : u 0 ∈ S := huS 0 hu0
    have hΦc : ContDiffAt ℝ ∞ Φ (u (n z₀)) := by
      rw [hn1]; exact hΦs.contDiffAt (hSo.mem_nhds hu0S)
    have hg : ContDiffWithinAt ℝ ∞ (fun z => Φ (u (n z))) D z₀ :=
      (contDiffWithinAt_inter (ball_mem_nhds z₀ hδ₂)).1 (hΦc.comp_contDiffWithinAt z₀ hun)
    have hveq : ∀ z ∈ D, ‖z - z₀‖ < δ₂ → v z = Φ (u (n z)) := by
      intro z hz hzd
      have hz1 : ‖z - z₀‖ < 1 := lt_of_lt_of_le hzd hδ₂1
      show v z = Φ (Ψ (v (m (n z))))
      rw [hmn2 z hz1, hΦΨ _ (hnT z hz (by linarith))]
    refine hg.congr_of_eventuallyEq ?_ (hveq z₀ hz₀D (by simpa using hδ₂))
    filter_upwards [inter_mem_nhdsWithin D (ball_mem_nhds z₀ hδ₂),
      self_mem_nhdsWithin] with z hz hzD
    exact hveq z hzD (by rw [← dist_eq_norm]; exact hz.2)
  ------------------------------------------------------------------ conclusion
  intro z hz
  by_cases hzb : ‖z‖ < 1
  · exact (hint.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hzb))).contDiffWithinAt
  · have hz1 : ‖z‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 hz) (not_lt.1 hzb)
    exact hbdpt z (mem_sphere_zero_iff_norm.2 hz1)

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (J : E → E →L[ℝ] E) (O : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (f : F → E) (U : Set F) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hfinj : Set.InjOn f U)
    (hfimm : ∀ y ∈ U, Function.Injective (fderiv ℝ f y))
    (K : Set F) (hK : IsCompact K) (hKU : K ⊆ U)
    (htr : ∀ y ∈ K, IsCompl (LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E))
      ((LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E)).map (J (f y) : E →ₗ[ℝ] E)))
    (v : ℂ → E) (hv : ContDiffOn ℝ 1 v (closedBall 0 1))
    (hhol : JHolomorphic.IsJHolomorphicOn J (ball 0 1) v)
    (hmaps : Set.MapsTo v (closedBall 0 1) O) (hb : ∀ z ∈ sphere (0 : ℂ) 1, v z ∈ f '' K) :
    ContDiffOn ℝ ∞ v (closedBall 0 1) :=
  contDiffOn_closedBall_of_totallyReal_boundary_aux J O hJ f U hU hf hfinj hfimm K hK hKU htr v hv hhol hmaps hb
