-- Prove2me | solution 1 for FiniteEnergyPlane.exists_subseq_bound_iteratedFDerivWithin_near_totallyReal_boundary
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-19T16:30:32.998731+00:00
-- url     : https://prove2.me/submissions/91a2e66b-e870-425b-8eeb-da1d35ce57ae

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Mathlib
import Mathlib.Analysis.Calculus.Deriv.Basic
import Theorems.hex_0b.hex_7f.Thm_FiniteEnergyPlane_exists_halfDisk_coordinate_of_mem_sphere
import Theorems.hex_d8.hex_49.Thm_FiniteEnergyPlane_exists_bound_iteratedFDerivWithin_comp
import Theorems.hex_bf.hex_50.Thm_FiniteEnergyPlane_exists_straighteningChart_of_injective_fderiv
import Theorems.hex_bc.hex_de.Thm_FiniteEnergyPlane_isAlmostComplexOn_pullback_of_bijective_fderiv
import Theorems.hex_29.hex_32.Thm_FiniteEnergyPlane_isJHolomorphicOn_comp_of_differentiableAt
import Theorems.hex_c9.hex_45.Thm_FiniteEnergyPlane_eventually_isCompl_map_of_tendstoUniformlyOn
import Theorems.hex_69.hex_81.Thm_FiniteEnergyPlane_exists_bounded_iteratedFDerivWithin_halfDisk_of_contDiffOn
import Theorems.hex_36.hex_be.Thm_FiniteEnergyPlane_tendstoCInftyLocOn_pullback_of_bijective_fderiv
import Theorems.hex_81.hex_88.Thm_DbarRegularity_exists_bound_iteratedFDerivWithin_of_isCompact



set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

theorem secR_lip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : ℂ → E) (z₀ : ℂ)
    (hz₀ : z₀ ∈ sphere (0 : ℂ) 1) (δ : ℝ) (hδ : 0 < δ) (C : ℝ)
    (hu : ContinuousOn u (closedBall 0 1 ∩ ball z₀ δ))
    (hd : ∀ z ∈ ball (0 : ℂ) 1 ∩ ball z₀ δ, DifferentiableAt ℝ u z)
    (hC : ∀ z ∈ ball (0 : ℂ) 1 ∩ ball z₀ δ, ‖fderiv ℝ u z‖ ≤ C) :
    ∀ z ∈ closedBall (0 : ℂ) 1 ∩ ball z₀ δ, ‖u z - u z₀‖ ≤ C * ‖z - z₀‖ := by
  intro z hz
  have hlim : ∀ x ∈ closedBall (0 : ℂ) 1 ∩ ball z₀ δ,
      Tendsto (fun t : ℝ => t • x) (𝓝[<] 1) (𝓝[closedBall (0 : ℂ) 1 ∩ ball z₀ δ] x) ∧
      ∀ᶠ t : ℝ in 𝓝[<] 1, t • x ∈ ball (0 : ℂ) 1 ∩ ball z₀ δ := by
    intro x hx
    have h1 : Tendsto (fun t : ℝ => t • x) (𝓝[<] 1) (𝓝 x) := by
      have h2 : ContinuousAt (fun t : ℝ => t • x) 1 := by fun_prop
      have h3 := h2.tendsto
      rw [one_smul] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    have h4 : ∀ᶠ t : ℝ in 𝓝[<] 1, t • x ∈ ball (0 : ℂ) 1 ∩ ball z₀ δ := by
      have h5 : ∀ᶠ t : ℝ in 𝓝[<] 1, t ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT one_pos
      filter_upwards [h5, h1.eventually (isOpen_ball.mem_nhds hx.2)] with t ht ht2
      refine ⟨mem_ball_zero_iff.2 ?_, ht2⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
      have := mem_closedBall_zero_iff.1 hx.1
      nlinarith [ht.1, ht.2, norm_nonneg x]
    exact ⟨tendsto_nhdsWithin_iff.2 ⟨h1, h4.mono fun t ht => ⟨ball_subset_closedBall ht.1, ht.2⟩⟩, h4⟩
  have hz₀' : z₀ ∈ closedBall (0 : ℂ) 1 ∩ ball z₀ δ := ⟨sphere_subset_closedBall hz₀, mem_ball_self hδ⟩
  obtain ⟨a1, a2⟩ := hlim z hz
  obtain ⟨b1, b2⟩ := hlim z₀ hz₀'
  have h1 : Tendsto (fun t : ℝ => ‖u (t • z) - u (t • z₀)‖) (𝓝[<] 1) (𝓝 ‖u z - u z₀‖) :=
    (((hu z hz).tendsto.comp a1).sub ((hu z₀ hz₀').tendsto.comp b1)).norm
  have h2 : Tendsto (fun t : ℝ => C * ‖t • z - t • z₀‖) (𝓝[<] 1) (𝓝 (C * ‖z - z₀‖)) :=
    (((a1.mono_right nhdsWithin_le_nhds).sub (b1.mono_right nhdsWithin_le_nhds)).norm).const_mul C
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  filter_upwards [a2, b2] with t h3 h4
  exact ((convex_ball (0 : ℂ) 1).inter (convex_ball z₀ δ)).norm_image_sub_le_of_norm_fderiv_le hd hC h4 h3

set_option maxHeartbeats 2000000 in
theorem exists_subseq_bound_iteratedFDerivWithin_near_totallyReal_boundary_aux {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (J : E → E →L[ℝ] E) (Jν : ℕ → E → E →L[ℝ] E) (O : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (hJν : ∀ ν, JHolomorphic.IsAlmostComplexOn (Jν ν) O)
    (hconv : JHolomorphic.TendstoCInftyLocOn Jν J O)
    (f : F → E) (U : Set F) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hfinj : Set.InjOn f U)
    (hfimm : ∀ y ∈ U, Function.Injective (fderiv ℝ f y))
    (K : Set F) (hK : IsCompact K) (hKU : K ⊆ U)
    (htr : ∀ y ∈ K, IsCompl (LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E))
      ((LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E)).map (J (f y) : E →ₗ[ℝ] E)))
    (hKO : f '' K ⊆ O)
    (z₀ : ℂ) (hz₀ : z₀ ∈ sphere (0 : ℂ) 1) (δ : ℝ) (hδ : 0 < δ) (u : ℕ → ℂ → E)
    (hu : ∀ ν, ContDiffOn ℝ ∞ (u ν) (closedBall 0 1 ∩ ball z₀ δ))
    (hhol : ∀ ν, JHolomorphic.IsJHolomorphicOn (Jν ν) (ball 0 1 ∩ ball z₀ δ) (u ν))
    (hbd : ∀ ν, ∀ z ∈ sphere (0 : ℂ) 1 ∩ ball z₀ δ, u ν z ∈ f '' K)
    (C : ℝ) (hC : ∀ ν, ∀ z ∈ ball (0 : ℂ) 1 ∩ ball z₀ δ, ‖fderiv ℝ (u ν) z‖ ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ r > 0, ∀ m : ℕ, ∃ M : ℝ, ∀ ν, ∀ z ∈ closedBall (0 : ℂ) 1,
      ‖z - z₀‖ < r → ‖iteratedFDerivWithin ℝ m (u (φ ν)) (closedBall 0 1) z‖ ≤ M := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have h1inf : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  have htop : ∀ a : ℕ, ((a : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun a => by
    exact_mod_cast (le_top : (a : ℕ∞) ≤ ⊤)
  have hz₀D : z₀ ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz₀
  ---------------------------------------------------------------- chart
  have hfKc : IsCompact (f '' K) := hK.image_of_continuousOn (hf.continuousOn.mono hKU)
  obtain ⟨v₀, hv₀K, φ, hφ, hφl⟩ :=
    hfKc.tendsto_subseq (fun ν => hbd ν z₀ ⟨hz₀, mem_ball_self hδ⟩)
  obtain ⟨y₀, hy₀K, hfy₀⟩ := id hv₀K
  have hy₀U : y₀ ∈ U := hKU hy₀K
  obtain ⟨A, Φ, Ψ, S, T, -, hSo, hTo, hy₀S, hΦs, hΨs, hΦST, hΨTS, hΨΦ, hΦΨ, hbijΦ, hAy⟩ :=
    exists_straighteningChart_of_injective_fderiv f U hU hf y₀ hy₀U (hfimm y₀ hy₀U)
  have hv1 : v₀ = Φ (A y₀) := by rw [← hfy₀, (hAy y₀ hy₀S).2.1]
  have hv1T : v₀ ∈ T := by rw [hv1]; exact hΦST hy₀S
  have hv1O : v₀ ∈ O := hKO hv₀K
  have hΨv : Ψ (v₀) = A y₀ := by rw [hv1, hΨΦ _ hy₀S]
  set O' : Set E := S ∩ Φ ⁻¹' O with hO'def
  have hO'o : IsOpen O' := hΦs.continuousOn.isOpen_inter_preimage hSo hJ.1
  have hy₀O' : A y₀ ∈ O' := ⟨hy₀S, by show Φ (A y₀) ∈ O; rw [← hv1]; exact hv1O⟩
  set J' : E → E →L[ℝ] E :=
    fun p => (fderiv ℝ Φ p).inverse.comp ((J (Φ p)).comp (fderiv ℝ Φ p)) with hJ'def
  obtain ⟨hJ', hholT, hcomplT⟩ := isAlmostComplexOn_pullback_of_bijective_fderiv J O hJ Φ O'
    hO'o (hΦs.mono Set.inter_subset_left) (fun x hx => hx.2) (fun p hp => hbijΦ p hp.1)
  set Jn : ℕ → E → E →L[ℝ] E :=
    fun ν p => (fderiv ℝ Φ p).inverse.comp ((Jν ν (Φ p)).comp (fderiv ℝ Φ p)) with hJndef
  have hJn := fun ν => isAlmostComplexOn_pullback_of_bijective_fderiv (Jν ν) O (hJν ν) Φ O'
    hO'o (hΦs.mono Set.inter_subset_left) (fun x hx => hx.2) (fun p hp => hbijΦ p hp.1)
  have hconv' := tendstoCInftyLocOn_pullback_of_bijective_fderiv J Jν O hJ.1 hJ.2.1
    (fun ν => (hJν ν).2.1) hconv Φ O' hO'o (hΦs.mono Set.inter_subset_left) (fun x hx => hx.2)
    (fun p hp => hbijΦ p hp.1)
  set L : Submodule ℝ E := LinearMap.range (A : F →ₗ[ℝ] E) with hLdef
  ---------------------------------------------------------------- total reality near `A y₀`
  have hL₀ : IsCompl L (L.map (J' (A y₀) : E →ₗ[ℝ] E)) := by
    obtain ⟨-, hΦy, hdΦy⟩ := hAy y₀ hy₀S
    have hmap : L.map (fderiv ℝ Φ (A y₀) : E →ₗ[ℝ] E) =
        LinearMap.range (fderiv ℝ f y₀ : F →ₗ[ℝ] E) := by
      rw [hLdef, ← LinearMap.range_comp, ← hdΦy]
      rfl
    exact hcomplT (A y₀) hy₀O' L (by rw [hmap, hΦy]; exact htr y₀ hy₀K)
  have hJ'inj : Function.Injective (J' (A y₀)) := by
    intro a b hab
    have ha := DFunLike.congr_fun (hJ'.2.2 _ hy₀O') a
    have hb := DFunLike.congr_fun (hJ'.2.2 _ hy₀O') b
    have ha' : J' (A y₀) (J' (A y₀) a) = -a := ha
    have hb' : J' (A y₀) (J' (A y₀) b) = -b := hb
    rw [hab, hb'] at ha'
    exact (neg_injective ha').symm
  have hJ'c : ContinuousAt J' (A y₀) := hJ'.2.1.continuousOn.continuousAt (hO'o.mem_nhds hy₀O')
  have hLev : ∀ᶠ x in 𝓝 (A y₀), IsCompl L (L.map (J' x : E →ₗ[ℝ] E)) := by
    by_contra hcon
    obtain ⟨xs, hxs, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.1 hcon)
    have h := eventually_isCompl_map_of_tendstoUniformlyOn (X := Unit) L Set.univ isCompact_univ
      (fun _ => J' (A y₀)) (fun n _ => J' (xs n)) continuousOn_const (fun _ _ => hJ'inj)
      (fun _ _ => hL₀) (by
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        filter_upwards [Metric.tendsto_nhds.1 (hJ'c.tendsto.comp hxs) ε hε] with n hn _ _
        rw [dist_comm]; exact hn)
    obtain ⟨n, hn⟩ := h.exists
    exact hbad n (hn () (Set.mem_univ _))
  obtain ⟨ε₀, hε₀, hε₀b⟩ := Metric.eventually_nhds_iff_ball.1
    (hLev.and (hO'o.mem_nhds hy₀O'))
  set O₂ : Set E := ball (A y₀) ε₀ with hO₂
  have hO₂O' : O₂ ⊆ O' := fun x hx => (hε₀b x hx).2
  have hJ₂ : JHolomorphic.IsAlmostComplexOn J' O₂ :=
    ⟨isOpen_ball, hJ'.2.1.mono hO₂O', fun x hx => hJ'.2.2 x (hO₂O' hx)⟩
  set K₀ : Set E := closedBall (A y₀) (ε₀ / 2) with hK₀
  have hK₀O : K₀ ⊆ O₂ := closedBall_subset_ball (by linarith)
  have hK₀c : IsCompact K₀ := isCompact_closedBall _ _
  ---------------------------------------------------------------- neighbourhood of `v₀`
  set K' : Set F := K ∩ (A ⁻¹' S)ᶜ with hK'def
  have hK'c : IsCompact K' := hK.inter_right (hSo.preimage A.continuous).isClosed_compl
  have hfK'c : IsCompact (f '' K') :=
    hK'c.image_of_continuousOn (hf.continuousOn.mono fun y hy => hKU hy.1)
  have hv1K' : v₀ ∉ f '' K' := by
    rintro ⟨y, hy, hyv⟩
    have : y = y₀ := hfinj (hKU hy.1) hy₀U (hyv.trans hfy₀.symm)
    exact hy.2 (this ▸ hy₀S)
  have hΨc : ContinuousAt Ψ (v₀) := hΨs.continuousOn.continuousAt (hTo.mem_nhds hv1T)
  have hΨ'c : ContinuousAt (fun x => ‖fderiv ℝ Ψ x‖) (v₀) :=
    ((hΨs.continuousOn_fderiv_of_isOpen hTo (by simp)).continuousAt (hTo.mem_nhds hv1T)).norm
  set B : ℝ := ‖fderiv ℝ Ψ (v₀)‖ + 1 with hBdef
  have hN : ∀ᶠ x in 𝓝 (v₀), x ∉ f '' K' ∧ x ∈ T ∧ Ψ x ∈ K₀ ∧ ‖fderiv ℝ Ψ x‖ ≤ B := by
    have h1 : ∀ᶠ x in 𝓝 (v₀), Ψ x ∈ K₀ :=
      hΨc.eventually_mem (by rw [hΨv]; exact closedBall_mem_nhds _ (by positivity))
    have h2 : ∀ᶠ x in 𝓝 (v₀), ‖fderiv ℝ Ψ x‖ < B :=
      hΨ'c.eventually_lt continuousAt_const (lt_add_one _)
    filter_upwards [hfK'c.isClosed.isOpen_compl.mem_nhds hv1K', hTo.mem_nhds hv1T, h1, h2]
      with x a b c d using ⟨a, b, c, d.le⟩
  obtain ⟨ε, hε, hεN⟩ := Metric.eventually_nhds_iff_ball.1 hN
  set δ₁ : ℝ := min δ (ε / (2 * (|C| + 1))) with hδ₁
  have hC1 : 0 < |C| + 1 := by positivity
  have hδ₁0 : 0 < δ₁ := lt_min hδ (by positivity)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hφl (ε / 2) (half_pos hε))
  have hnear : ∀ ν ≥ N₀, ∀ z ∈ closedBall (0 : ℂ) 1, ‖z - z₀‖ < δ₁ →
      u (φ ν) z ∉ f '' K' ∧ u (φ ν) z ∈ T ∧ Ψ (u (φ ν) z) ∈ K₀ ∧ ‖fderiv ℝ Ψ (u (φ ν) z)‖ ≤ B := by
    intro ν hν z hz hzd
    refine hεN _ ?_
    rw [mem_ball]
    have h1 : dist (u (φ ν) z₀) v₀ < ε / 2 := hN₀ ν hν
    have h2 := secR_lip (u (φ ν)) z₀ hz₀ δ hδ C (hu _).continuousOn (fun x hx => (hhol _ x hx).1)
      (hC _) z ⟨hz, by rw [mem_ball, dist_eq_norm]; exact hzd.trans_le (min_le_left _ _)⟩
    have h3 : C * ‖z - z₀‖ ≤ ε / 2 := by
      have h4 : ‖z - z₀‖ ≤ ε / (2 * (|C| + 1)) := (hzd.trans_le (min_le_right _ _)).le
      rw [le_div_iff₀ (by positivity)] at h4
      nlinarith [le_abs_self C, norm_nonneg (z - z₀)]
    rw [← dist_eq_norm] at h2
    calc _ ≤ _ := dist_triangle _ (u (φ ν) z₀) _
      _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt (h2.trans h3) h1
      _ = ε := add_halves ε
  ---------------------------------------------------------------- half-disk coordinate
  obtain ⟨g, h, Cg, r, hr, hgs, hg, hgi, hgb, hhs, hgh⟩ :=
    exists_halfDisk_coordinate_of_mem_sphere z₀ hz₀ δ₁ hδ₁0
  set Hc : Set ℂ := {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} with hHc
  set Hp : Set ℂ := {z : ℂ | ‖z‖ < 1 ∧ 0 < z.im} with hHp
  have hHpo : IsOpen Hp :=
    (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  set w : ℕ → ℂ → E := fun ν ζ => Ψ (u (φ (ν + N₀)) (g ζ)) with hw
  have hnr : ∀ ν, ∀ ζ ∈ Hc, u (φ (ν + N₀)) (g ζ) ∉ f '' K' ∧ u (φ (ν + N₀)) (g ζ) ∈ T ∧ w ν ζ ∈ K₀ ∧
      ‖fderiv ℝ Ψ (u (φ (ν + N₀)) (g ζ))‖ ≤ B := fun ν ζ hζ =>
    hnear _ (Nat.le_add_left _ _) _ (hg ζ hζ.1 hζ.2).2.2.1 (hg ζ hζ.1 hζ.2).2.2.2
  have hgm : ∀ ζ ∈ Hc, g ζ ∈ ball z₀ δ := fun ζ hζ => by
    rw [mem_ball, dist_eq_norm]; exact (hg ζ hζ.1 hζ.2).2.2.2.trans_le (min_le_left _ _)
  have hws : ∀ ν, ContDiffOn ℝ ∞ (w ν) Hc := fun ν =>
    hΨs.comp ((hu _).comp hgs fun ζ hζ => ⟨(hg ζ hζ.1 hζ.2).2.2.1, hgm ζ hζ⟩)
      fun ζ hζ => (hnr ν ζ hζ).2.1
  have hw1 : ∀ ν, ContDiffOn ℝ 1 (w ν) Hc := fun ν => (hws ν).of_le h1inf
  have hpc : Hp ⊆ Hc := fun ζ hζ => ⟨hζ.1, hζ.2.le⟩
  have hug : ∀ ν, JHolomorphic.IsJHolomorphicOn (Jν (φ (ν + N₀))) Hp
      (fun ζ => u (φ (ν + N₀)) (g ζ)) := fun ν =>
    isJHolomorphicOn_comp_of_differentiableAt (Jν (φ (ν + N₀))) (g '' Hp) Hp (u (φ (ν + N₀)))
      (by rintro _ ⟨ζ, hζ, rfl⟩; exact hhol _ _ ⟨hgi ζ hζ.1 hζ.2, hgm ζ (hpc hζ)⟩)
      (by
        rintro _ ⟨ζ, hζ, rfl⟩
        refine (hJν _).2.2 _ ?_
        have h1 := (hO₂O' (hK₀O (hnr ν ζ (hpc hζ)).2.2.1)).2
        have h2 : Φ (w ν ζ) ∈ O := h1
        rwa [show Φ (w ν ζ) = u (φ (ν + N₀)) (g ζ) from hΦΨ _ (hnr ν ζ (hpc hζ)).2.1] at h2) g
      (fun ζ hζ => ⟨(hg ζ hζ.1 hζ.2.le).1, Set.mem_image_of_mem _ hζ⟩)
  have hwd : ∀ ν, ∀ ζ ∈ Hp, DifferentiableAt ℝ (w ν) ζ := fun ν ζ hζ =>
    (((hw1 ν).mono hpc).differentiableOn (by simp) ζ hζ).differentiableAt (hHpo.mem_nhds hζ)
  have hwhol : ∀ ν, JHolomorphic.IsJHolomorphicOn (Jn (φ (ν + N₀))) Hp (w ν) := by
    intro ν
    refine (hJn _).2.1 Hp (w ν) (fun ζ hζ => hO₂O' (hK₀O (hnr ν ζ (hpc hζ)).2.2.1)) (hwd ν) ?_
    intro ζ hζ
    have hev : (fun ζ => Φ (w ν ζ)) =ᶠ[𝓝 ζ] (fun ζ => u (φ (ν + N₀)) (g ζ)) :=
      Filter.eventually_of_mem (hHpo.mem_nhds hζ) fun x hx => hΦΨ _ (hnr ν x (hpc hx)).2.1
    obtain ⟨hd, hdb⟩ := hug ν ζ hζ
    refine ⟨hd.congr_of_eventuallyEq hev, ?_⟩
    unfold JHolomorphic.dbarJ at hdb ⊢
    show fderiv ℝ (fun ζ => Φ (w ν ζ)) ζ 1 +
      Jν (φ (ν + N₀)) (Φ (w ν ζ)) (fderiv ℝ (fun ζ => Φ (w ν ζ)) ζ Complex.I) = 0
    rw [hev.fderiv_eq, show Φ (w ν ζ) = u (φ (ν + N₀)) (g ζ) from hΦΨ _ (hnr ν ζ (hpc hζ)).2.1]
    exact hdb
  have hwreal : ∀ ν, ∀ ζ ∈ Hc, ζ.im = 0 → w ν ζ ∈ L := by
    intro ν ζ hζ him
    obtain ⟨y, hyK, hyv⟩ := hbd (φ (ν + N₀)) (g ζ) ⟨hgb ζ hζ.1 him, hgm ζ hζ⟩
    have hyS : A y ∈ S := by
      by_contra hyS
      exact (hnr ν ζ hζ).1 ⟨y, ⟨hyK, hyS⟩, hyv⟩
    have : w ν ζ = A y := by
      show Ψ (u (φ (ν + N₀)) (g ζ)) = A y
      rw [← hyv, ← (hAy y hyS).2.1, hΨΦ _ hyS]
    rw [this]; exact LinearMap.mem_range_self _ _
  have hB0 : 0 ≤ B := by positivity
  have hwgrad : ∀ ν, ∀ ζ ∈ Hp, ‖fderiv ℝ (w ν) ζ‖ ≤ B * (|C| * |Cg|) := by
    intro ν ζ hζ
    have hgζ := hg ζ hζ.1 hζ.2.le
    have hgb' : g ζ ∈ ball (0 : ℂ) 1 ∩ ball z₀ δ := ⟨hgi ζ hζ.1 hζ.2, hgm ζ (hpc hζ)⟩
    have d1 : HasFDerivAt g (fderiv ℝ g ζ) ζ := (hgζ.1.restrictScalars ℝ).hasFDerivAt
    have d2 : HasFDerivAt (u (φ (ν + N₀))) (fderiv ℝ (u (φ (ν + N₀))) (g ζ)) (g ζ) :=
      (hhol (φ (ν + N₀)) (g ζ) hgb').1.hasFDerivAt
    have hT := (hnr ν ζ (hpc hζ)).2.1
    have d3 : HasFDerivAt Ψ (fderiv ℝ Ψ (u (φ (ν + N₀)) (g ζ))) (u (φ (ν + N₀)) (g ζ)) :=
      ((hΨs.contDiffAt (hTo.mem_nhds hT)).differentiableAt (by simp)).hasFDerivAt
    have d4 : HasFDerivAt (w ν) _ ζ := d3.comp ζ (d2.comp ζ d1)
    rw [d4.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hnr ν ζ (hpc hζ)).2.2.2 ?_ (norm_nonneg _) hB0)
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul ((hC _ _ hgb').trans (le_abs_self _)) (hgζ.2.1.trans (le_abs_self _))
        (norm_nonneg _) (abs_nonneg _))
  ---------------------------------------------------------------- bounds on the half-disk
  have hshift : Tendsto (fun ν => φ (ν + N₀)) atTop atTop :=
    hφ.tendsto_atTop.comp (tendsto_add_atTop_nat N₀)
  obtain ⟨N₁, hwM⟩ := exists_bounded_iteratedFDerivWithin_halfDisk_of_contDiffOn J'
    (fun ν => Jn (φ (ν + N₀))) O₂ K₀ hJ₂
    (fun ν => ⟨isOpen_ball, (hJn _).1.2.1.mono hO₂O', fun x hx => (hJn _).1.2.2 x (hO₂O' hx)⟩)
    (fun K hK hKc m => by
      have := hconv' K (hK.trans hO₂O') hKc m
      rw [Metric.tendstoUniformlyOn_iff] at this ⊢
      exact fun e he => hshift.eventually (this e he))
    L (fun x hx _ => (hε₀b x hx).1) hK₀c hK₀O w 0 hw1 hwhol (fun ν ζ hζ => (hnr ν ζ hζ).2.2.1) hwreal
    ⟨_, hwgrad⟩ (fun ν _ => hws ν)
  ---------------------------------------------------------------- back to the disk
  refine ⟨fun ν => φ (ν + N₁ + N₀), hφ.comp fun a b h => by show a + N₁ + N₀ < b + N₁ + N₀; omega, r, hr, fun m => ?_⟩
  set s : Set ℂ := closedBall 0 1 ∩ ball z₀ r with hs
  have hsu : UniqueDiffOn ℝ s := by
    refine (uniqueDiffOn_convex (convex_closedBall (0 : ℂ) 1) ?_).inter isOpen_ball
    rw [interior_closedBall _ one_ne_zero]; exact ⟨0, by simp⟩
  have hHcu : UniqueDiffOn ℝ Hc := by
    have h1 : Hc = {z : ℂ | 0 ≤ z.im} ∩ ball 0 1 := by
      ext z; simp [hHc, and_comm]
    rw [h1]
    refine (uniqueDiffOn_convex (convex_halfSpace_im_ge 0) ?_).inter isOpen_ball
    refine ⟨Complex.I, mem_interior.2 ⟨{z : ℂ | 0 < z.im}, 
      fun z (hz : 0 < z.im) => (show 0 ≤ z.im from hz.le),
      isOpen_lt continuous_const Complex.continuous_im, by simp⟩⟩
  have hhsub : s ⊆ ball z₀ (2 * r) := fun z hz => ball_subset_ball (by linarith) hz.2
  have hhH : Set.MapsTo h s Hc := fun z hz => by
    have := hgh z hz.1 (by rw [← dist_eq_norm]; exact hz.2)
    exact ⟨lt_of_le_of_lt this.1 (by norm_num), this.2.1⟩
  have hhs' : ContDiffOn ℝ ∞ h s := hhs.mono hhsub
  -- bounds for `h`
  obtain ⟨Mh, hMh⟩ := DbarRegularity.exists_bound_iteratedFDerivWithin_of_isCompact
    (ball z₀ (2 * r)) isOpen_ball.uniqueDiffOn m h (hhs.of_le (htop m)) (closedBall z₀ r)
    (isCompact_closedBall _ _) (closedBall_subset_ball (by linarith))
  have hMh' : ∀ z ∈ s, ∀ i ≤ m, ‖iteratedFDerivWithin ℝ i h s z‖ ≤ Mh := by
    intro z hz i hi
    have hzb := hhsub hz
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hsu
      ((hhs.contDiffAt (isOpen_ball.mem_nhds hzb)).of_le (htop i)) hz,
      ← iteratedFDerivWithin_of_isOpen i isOpen_ball hzb]
    exact hMh z (ball_subset_closedBall hz.2) i hi
  -- bounds for `w ν`
  choose Mw hMw using fun i : ℕ => hwM (1 / 2) (by norm_num) i
  set Mw' : ℝ := ∑ i ∈ Finset.range (m + 1), |Mw i| with hMw'
  have hMw2 : ∀ ν ≥ N₁, ∀ ζ ∈ Hc, ‖ζ‖ ≤ 1 / 2 → ∀ i ≤ m,
      ‖iteratedFDerivWithin ℝ i (w ν) Hc ζ‖ ≤ Mw' := fun ν hν ζ hζ hζ2 i hi =>
    (hMw i ν hν ζ hζ hζ2).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |Mw i|) (fun i _ => abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hi))))
  choose Mc hMc using fun i : ℕ => exists_bound_iteratedFDerivWithin_comp (X := ℂ) (Y := ℂ) (Z := E)
    i Mw' Mh
  set Mc' : ℝ := ∑ i ∈ Finset.range (m + 1), |Mc i| with hMc'
  have hMc2 : ∀ ν ≥ N₁, ∀ z ∈ s, ∀ i ≤ m,
      ‖iteratedFDerivWithin ℝ i (fun z => w ν (h z)) s z‖ ≤ Mc' := by
    intro ν hν z hz i hi
    have hb := hgh z hz.1 (by rw [← dist_eq_norm]; exact hz.2)
    refine (hMc i (w ν) h s Hc hsu hHcu ((hws ν).of_le (htop i)) (hhs'.of_le (htop i)) hhH z hz
      (fun j hj => hMw2 ν hν (h z) (hhH hz) hb.1 j (hj.trans hi))
      (fun j hj => hMh' z hz j (hj.trans hi))).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |Mc i|) (fun i _ => abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hi))))
  -- bounds for `Φ`
  obtain ⟨MΦ, hMΦ⟩ := DbarRegularity.exists_bound_iteratedFDerivWithin_of_isCompact
    O₂ isOpen_ball.uniqueDiffOn m Φ
    ((hΦs.mono fun x hx => (hO₂O' hx).1).of_le (htop m)) K₀ hK₀c hK₀O
  obtain ⟨M, hM⟩ := exists_bound_iteratedFDerivWithin_comp (X := ℂ) (Y := E) (Z := E) m MΦ Mc'
  refine ⟨M, fun ν z hz hzr => ?_⟩
  obtain ⟨ν', hν', hνe⟩ : ∃ ν', N₁ ≤ ν' ∧ ν + N₁ = ν' := ⟨ν + N₁, by omega, rfl⟩
  simp only [hνe]
  have hzs : z ∈ s := ⟨hz, by rw [mem_ball, dist_eq_norm]; exact hzr⟩
  have heq : Set.EqOn (u (φ (ν' + N₀))) (fun z => Φ (w ν' (h z))) s := by
    intro x hx
    have hb := hgh x hx.1 (by rw [← dist_eq_norm]; exact hx.2)
    show u (φ (ν' + N₀)) x = Φ (Ψ (u (φ (ν' + N₀)) (g (h x))))
    rw [hΦΨ _ (hnr ν' (h x) (hhH hx)).2.1, hb.2.2]
  rw [← iteratedFDerivWithin_inter (s := closedBall (0 : ℂ) 1) (u := ball z₀ r)
    (isOpen_ball.mem_nhds hzs.2), iteratedFDerivWithin_congr heq hzs]
  exact hM Φ (fun z => w ν' (h z)) s O₂ hsu isOpen_ball.uniqueDiffOn
    ((hΦs.mono fun x hx => (hO₂O' hx).1).of_le (htop m))
    (((hws ν').comp hhs' hhH).of_le (htop m))
    (fun x hx => hK₀O (hnr ν' (h x) (hhH hx)).2.2.1) z hzs
    (fun i hi => hMΦ _ (hnr ν' (h z) (hhH hzs)).2.2.1 i hi)
    (fun i hi => hMc2 ν' hν' z hzs i hi)

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Real

theorem solution {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (J : E → E →L[ℝ] E) (Jν : ℕ → E → E →L[ℝ] E) (O : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (hJν : ∀ ν, JHolomorphic.IsAlmostComplexOn (Jν ν) O)
    (hconv : JHolomorphic.TendstoCInftyLocOn Jν J O)
    (f : F → E) (U : Set F) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hfinj : Set.InjOn f U)
    (hfimm : ∀ y ∈ U, Function.Injective (fderiv ℝ f y))
    (K : Set F) (hK : IsCompact K) (hKU : K ⊆ U)
    (htr : ∀ y ∈ K, IsCompl (LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E))
      ((LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E)).map (J (f y) : E →ₗ[ℝ] E)))
    (hKO : f '' K ⊆ O)
    (z₀ : ℂ) (hz₀ : z₀ ∈ sphere (0 : ℂ) 1) (δ : ℝ) (hδ : 0 < δ) (u : ℕ → ℂ → E)
    (hu : ∀ ν, ContDiffOn ℝ ∞ (u ν) (closedBall 0 1 ∩ ball z₀ δ))
    (hhol : ∀ ν, JHolomorphic.IsJHolomorphicOn (Jν ν) (ball 0 1 ∩ ball z₀ δ) (u ν))
    (hbd : ∀ ν, ∀ z ∈ sphere (0 : ℂ) 1 ∩ ball z₀ δ, u ν z ∈ f '' K)
    (C : ℝ) (hC : ∀ ν, ∀ z ∈ ball (0 : ℂ) 1 ∩ ball z₀ δ, ‖fderiv ℝ (u ν) z‖ ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ r > 0, ∀ m : ℕ, ∃ M : ℝ, ∀ ν, ∀ z ∈ closedBall (0 : ℂ) 1,
      ‖z - z₀‖ < r → ‖iteratedFDerivWithin ℝ m (u (φ ν)) (closedBall 0 1) z‖ ≤ M :=
  exists_subseq_bound_iteratedFDerivWithin_near_totallyReal_boundary_aux J Jν O hJ hJν hconv f U hU hf hfinj hfimm K hK hKU htr hKO z₀ hz₀ δ hδ u hu hhol hbd C hC
