-- Prove2me | solution 1 for FiniteEnergyPlane.energy_ge_of_mapsTo_ball_of_boundary_mem_of_not_subset
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-04T15:21:55.486602+00:00
-- url     : https://prove2.me/submissions/2735eb55-ed41-4949-b3cf-082aef258666
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_f9.hex_2a.Thm_FiniteEnergyPlane_energy_ge_of_mapsTo_ball_of_boundary_mem_submodule
import Theorems.hex_41.hex_c5.Thm_FiniteEnergyPlane_exists_adaptedChart_of_isCompl_range_fderiv
import Theorems.hex_bc.hex_de.Thm_FiniteEnergyPlane_isAlmostComplexOn_pullback_of_bijective_fderiv
import Theorems.hex_fb.hex_92.Thm_FiniteEnergyPlane_isCompl_range_fderiv_map_jtilde
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Theorems.hex_b5.hex_a8.Thm_FiniteEnergyPlane_exists_lipschitz_near_compact



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

theorem energy_ge_of_mapsTo_ball_of_boundary_mem_of_not_subset_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ x ∈ e '' K, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ U : Set ℂ, IsOpen U → ¬ closedBall (0 : ℂ) 1 ⊆ U → ∀ u : ℂ → V 1,
        ContDiffOn ℝ ∞ u (U ∩ closedBall 0 1) →
        JHolomorphic.IsJHolomorphicOn (Jtilde H J) (U ∩ ball 0 1) u →
        (∀ z ∈ U ∩ sphere (0 : ℂ) 1, u z ∈ e '' K) →
        Set.MapsTo u (U ∩ closedBall 0 1) (ball x r) →
        (∀ L : Set (V 1), IsCompact L → L ⊆ ball x r →
          IsCompact (U ∩ closedBall 0 1 ∩ u ⁻¹' L)) →
        x ∈ u '' (U ∩ closedBall 0 1) →
        ENNReal.ofReal (c * r ^ 2) ≤ ∫⁻ z in U ∩ ball 0 1, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) := by
  obtain ⟨heC, hρ1, hemap, heinj, hedinj⟩ := he
  have hJt := (jtilde_isAlmostComplexOn H hH J hJ).1
  -- points of the energy surface are nonzero
  have hne : ∀ z ∈ K, e z ≠ 0 := by
    intro z hz h0
    have h1 : H (e z) = 1 := hemap (hKρ hz)
    rw [h0] at h1
    have := hH.2.2 0 h1
    simp at this
  obtain ⟨O, W, Φ, Ψ, L, J₀, hO, hW, hΦ, hΨ, hΦmap, hΨmap, hΦΨ, hΨΦ, hbij, heKW, hΨL, hJL,
      hJ₀L⟩ :=
    exists_adaptedChart_of_isCompl_range_fderiv (Jtilde H J) {y | y ≠ 0} hJt e heC K hK
      (fun z hz => hne z hz) (heinj.mono hKρ) (fun z hz => hedinj z (hKρ hz))
      (fun z hz => isCompl_range_fderiv_map_jtilde H hH J hJ e ρ ⟨heC, hρ1, hemap, heinj, hedinj⟩
        z (hKρ hz) (hK₀ z hz))
  -- the pulled-back structure
  set Jc : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    fun p => (fderiv ℝ Φ p).inverse.comp ((Jtilde H J (Φ p)).comp (fderiv ℝ Φ p)) with hJc
  obtain ⟨hJcO, hJchol, -⟩ := isAlmostComplexOn_pullback_of_bijective_fderiv (Jtilde H J)
    {y | y ≠ 0} hJt Φ O hO hΦ (fun p hp => (hΦmap hp).2) hbij
  have heK : IsCompact (e '' K) := hK.image heC.continuous
  set Q := Ψ '' (e '' K) with hQdef
  have hQ : IsCompact Q := heK.image_of_continuousOn (hΨ.continuousOn.mono heKW)
  have hQO : Q ⊆ O := by rintro _ ⟨y, hy, rfl⟩; exact hΨmap (heKW hy)
  have hQL : ∀ y ∈ Q, y ∈ L := by rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact hΨL z hz
  obtain ⟨r₁, hr₁, c₁, hc₁, hG⟩ := energy_ge_of_mapsTo_ball_of_boundary_mem_submodule Jc O hJcO L
    J₀ hJL hJ₀L Q hQ hQO hQL
  -- Lipschitz bound for `Φ` near `Q`, bound for `DΨ` near `e(K)`
  obtain ⟨δ₁, hδ₁, D₁, hD₁, hL₁⟩ := exists_lipschitz_near_compact hO
    (hΦ.of_le (by norm_cast)) hQ hQO
  have hDΨ : ContDiffOn ℝ 1 (fderiv ℝ Ψ) W := hΨ.fderiv_of_isOpen hW (by norm_cast)
  obtain ⟨δ₂, hδ₂, D₂, hD₂, hL₂⟩ := exists_lipschitz_near_compact hW hDΨ heK heKW
  set M := max (max D₁ D₂) 1 with hM
  have hM1 : 1 ≤ M := le_max_right _ _
  have hM0 : 0 < M := by linarith
  have hD₁M : D₁ ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hD₂M : D₂ ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨min δ₂ (M * min r₁ δ₁), lt_min hδ₂ (by positivity), c₁ / M ^ 4, by positivity, ?_⟩
  intro x hx r hr hrr U hU hD u hu hhol hbd hmaps hprop hhit
  have hrδ₂ : r ≤ δ₂ := hrr.trans (min_le_left _ _)
  have hrM : r ≤ M * min r₁ δ₁ := hrr.trans (min_le_right _ _)
  set r' := r / M with hr'
  have hr'0 : 0 < r' := by positivity
  have hr'r₁ : r' ≤ r₁ := by
    rw [hr', div_le_iff₀ hM0]; nlinarith [min_le_left r₁ δ₁]
  have hr'δ₁ : r' ≤ δ₁ := by
    rw [hr', div_le_iff₀ hM0]; nlinarith [min_le_right r₁ δ₁]
  set x' := Ψ x with hx'
  have hxW : x ∈ W := heKW hx
  have hx'Q : x' ∈ Q := ⟨x, hx, rfl⟩
  have hΦx' : Φ x' = x := hΦΨ x hxW
  obtain ⟨hballO, hL₁x⟩ := hL₁ x' hx'Q
  obtain ⟨hballW, hL₂x⟩ := hL₂ x hx
  set S := U ∩ closedBall (0 : ℂ) 1 with hS
  have huW : ∀ z ∈ S, u z ∈ W := fun z hz =>
    hballW (ball_subset_closedBall (ball_subset_ball hrδ₂ (hmaps hz)))
  set v : ℂ → EuclideanSpace ℝ (Fin 4) := fun z => Ψ (u z) with hv
  have hvC : ContDiffOn ℝ ∞ v S := hΨ.comp hu (fun z hz => huW z hz)
  obtain ⟨t, ht, hteq⟩ := continuousOn_iff'.1 hvC.continuousOn (ball x' r') isOpen_ball
  set U'' := U ∩ t with hU''
  have hU''o : IsOpen U'' := hU.inter ht
  have hS'' : ∀ z, z ∈ U'' ∩ closedBall 0 1 ↔ z ∈ S ∧ v z ∈ ball x' r' := by
    intro z
    constructor
    · rintro ⟨⟨hzU, hzt⟩, hzB⟩
      have : z ∈ t ∩ S := ⟨hzt, hzU, hzB⟩
      rw [← hteq] at this
      exact ⟨this.2, this.1⟩
    · rintro ⟨hzS, hzv⟩
      have : z ∈ v ⁻¹' ball x' r' ∩ S := ⟨hzv, hzS⟩
      rw [hteq] at this
      exact ⟨⟨hzS.1, this.1⟩, hzS.2⟩
  have hsub : U'' ∩ closedBall 0 1 ⊆ S := fun z hz => ((hS'' z).1 hz).1
  have hballsub : U'' ∩ ball 0 1 ⊆ U ∩ ball 0 1 := fun z hz => ⟨hz.1.1, hz.2⟩
  have hopen : IsOpen (U ∩ ball (0 : ℂ) 1) := hU.inter isOpen_ball
  have huAt : ∀ z ∈ U ∩ ball (0 : ℂ) 1, ContDiffAt ℝ ∞ u z := fun z hz =>
    hu.contDiffAt (mem_of_superset (hopen.mem_nhds hz)
      (inter_subset_inter_right _ ball_subset_closedBall))
  have hΨAt : ∀ y ∈ W, ContDiffAt ℝ ∞ Ψ y := fun y hy => hΨ.contDiffAt (hW.mem_nhds hy)
  -- the chart map is `J_c`-holomorphic
  have hvhol : JHolomorphic.IsJHolomorphicOn Jc (U'' ∩ ball 0 1) v := by
    refine hJchol _ v ?_ ?_ ?_
    · intro z hz
      exact hΨmap (huW z (hsub ⟨hz.1, ball_subset_closedBall hz.2⟩))
    · intro z hz
      have hz' := hballsub hz
      exact ((hΨAt _ (huW z ⟨hz'.1, ball_subset_closedBall hz'.2⟩)).comp z
        (huAt z hz')).differentiableAt (by norm_cast)
    · intro z hz
      have hz' := hballsub hz
      have heq : (fun y => Φ (v y)) =ᶠ[𝓝 z] u := by
        filter_upwards [hopen.mem_nhds hz'] with y hy
        exact hΦΨ _ (huW y ⟨hy.1, ball_subset_closedBall hy.2⟩)
      obtain ⟨hd, hdb⟩ := hhol z hz'
      refine ⟨heq.differentiableAt_iff.2 hd, ?_⟩
      unfold JHolomorphic.dbarJ at hdb ⊢
      rw [heq.fderiv_eq]
      have h2 : Φ (v z) = u z := heq.eq_of_nhds
      simp only [h2]
      exact hdb
  have hvbd : ∀ z ∈ U'' ∩ sphere (0 : ℂ) 1, v z ∈ L := by
    intro z hz
    obtain ⟨a, ha, hau⟩ := hbd z ⟨hz.1.1, hz.2⟩
    show Ψ (u z) ∈ L
    rw [← hau]; exact hΨL a ha
  have hvmaps : Set.MapsTo v (U'' ∩ closedBall 0 1) (ball x' r') := fun z hz => ((hS'' z).1 hz).2
  have hvprop : ∀ K' : Set (EuclideanSpace ℝ (Fin 4)), IsCompact K' → K' ⊆ ball x' r' →
      IsCompact (U'' ∩ closedBall 0 1 ∩ v ⁻¹' K') := by
    intro K' hK' hK'b
    have hK'O : K' ⊆ O := fun k hk =>
      hballO (closedBall_subset_closedBall hr'δ₁ (ball_subset_closedBall (hK'b hk)))
    have hΦK : IsCompact (Φ '' K') := hK'.image_of_continuousOn (hΦ.continuousOn.mono hK'O)
    have hΦKb : Φ '' K' ⊆ ball x r := by
      rintro _ ⟨k, hk, rfl⟩
      have hkb : k ∈ closedBall x' δ₁ :=
        closedBall_subset_closedBall hr'δ₁ (ball_subset_closedBall (hK'b hk))
      have h1 := (hL₁x k hkb).2 x' (mem_closedBall_self hδ₁.le)
      have h2 : ‖k - x'‖ < r' := by rw [← dist_eq_norm]; exact hK'b hk
      rw [mem_ball, dist_eq_norm, ← hΦx']
      calc ‖Φ k - Φ x'‖ ≤ D₁ * ‖k - x'‖ := h1
        _ ≤ M * ‖k - x'‖ := mul_le_mul_of_nonneg_right hD₁M (norm_nonneg _)
        _ < M * r' := mul_lt_mul_of_pos_left h2 hM0
        _ = r := by rw [hr']; field_simp
    have heqset : U'' ∩ closedBall 0 1 ∩ v ⁻¹' K' = S ∩ u ⁻¹' (Φ '' K') := by
      ext z
      constructor
      · rintro ⟨hz, hzK⟩
        have hzS := hsub hz
        exact ⟨hzS, v z, hzK, hΦΨ _ (huW z hzS)⟩
      · rintro ⟨hzS, k, hk, hku⟩
        have hvz : v z = k := by
          show Ψ (u z) = k
          rw [← hku]; exact hΨΦ k (hK'O hk)
        refine ⟨(hS'' z).2 ⟨hzS, ?_⟩, ?_⟩
        · rw [hvz]; exact hK'b hk
        · show v z ∈ K'
          rw [hvz]; exact hk
    rw [heqset]
    exact hprop _ hΦK hΦKb
  have hvhit : x' ∈ v '' (U'' ∩ closedBall 0 1) := by
    obtain ⟨z₀, hz₀, hz₀x⟩ := hhit
    have hvz : v z₀ = x' := by show Ψ (u z₀) = Ψ x; rw [hz₀x]
    refine ⟨z₀, (hS'' z₀).2 ⟨hz₀, ?_⟩, hvz⟩
    rw [hvz]; exact mem_ball_self hr'0
  have hmain := hG x' hx'Q r' hr'0 hr'r₁ U'' hU''o (fun h => hD (h.trans inter_subset_left)) v
    (hvC.mono hsub) hvhol hvbd hvmaps hvprop hvhit
  -- compare energies
  have hDv : ∀ z ∈ U'' ∩ ball 0 1, ‖fderiv ℝ v z‖ ≤ M * ‖fderiv ℝ u z‖ := by
    intro z hz
    have hz' := hballsub hz
    have huz : u z ∈ W := huW z ⟨hz'.1, ball_subset_closedBall hz'.2⟩
    have hdΨ : DifferentiableAt ℝ Ψ (u z) := (hΨAt _ huz).differentiableAt (by norm_cast)
    have hdu : DifferentiableAt ℝ u z := (huAt z hz').differentiableAt (by norm_cast)
    have hchain : fderiv ℝ v z = (fderiv ℝ Ψ (u z)).comp (fderiv ℝ u z) :=
      fderiv_comp z hdΨ hdu
    have hub : u z ∈ closedBall x δ₂ :=
      ball_subset_closedBall (ball_subset_ball hrδ₂ (hmaps ⟨hz'.1, ball_subset_closedBall hz'.2⟩))
    have hbd2 : ‖fderiv ℝ Ψ (u z)‖ ≤ M := ((hL₂x (u z) hub).1).trans hD₂M
    rw [hchain]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right hbd2 (norm_nonneg _))
  have hint : ∫⁻ z in U'' ∩ ball 0 1, ENNReal.ofReal (‖fderiv ℝ v z‖ ^ 2) ≤
      ENNReal.ofReal (M ^ 2) * ∫⁻ z in U ∩ ball 0 1, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) := by
    calc ∫⁻ z in U'' ∩ ball 0 1, ENNReal.ofReal (‖fderiv ℝ v z‖ ^ 2)
        ≤ ∫⁻ z in U'' ∩ ball 0 1, ENNReal.ofReal (M ^ 2) * ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) := by
          refine setLIntegral_mono' (hU''o.measurableSet.inter measurableSet_ball) fun z hz => ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have := hDv z hz
          have h0 := norm_nonneg (fderiv ℝ v z)
          calc ‖fderiv ℝ v z‖ ^ 2 ≤ (M * ‖fderiv ℝ u z‖) ^ 2 := pow_le_pow_left₀ h0 this 2
            _ = M ^ 2 * ‖fderiv ℝ u z‖ ^ 2 := by ring
      _ = ENNReal.ofReal (M ^ 2) * ∫⁻ z in U'' ∩ ball 0 1, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (M ^ 2) * ∫⁻ z in U ∩ ball 0 1, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) :=
          by gcongr
  have hfin := hmain.trans hint
  have hkey : ENNReal.ofReal (c₁ / M ^ 4 * r ^ 2) * ENNReal.ofReal (M ^ 2) =
      ENNReal.ofReal (c₁ * r' ^ 2) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [hr']; field_simp
  have hM2 : ENNReal.ofReal (M ^ 2) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  rw [← hkey, mul_comm] at hfin
  exact (ENNReal.mul_le_mul_iff_right hM2 ENNReal.ofReal_ne_top).1 hfin

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ x ∈ e '' K, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ U : Set ℂ, IsOpen U → ¬ closedBall (0 : ℂ) 1 ⊆ U → ∀ u : ℂ → V 1, ContDiffOn ℝ ∞ u (U ∩ closedBall 0 1) →
        JHolomorphic.IsJHolomorphicOn (Jtilde H J) (U ∩ ball 0 1) u →
        (∀ z ∈ U ∩ sphere (0 : ℂ) 1, u z ∈ e '' K) →
        Set.MapsTo u (U ∩ closedBall 0 1) (ball x r) →
        (∀ L : Set (V 1), IsCompact L → L ⊆ ball x r →
          IsCompact (U ∩ closedBall 0 1 ∩ u ⁻¹' L)) →
        x ∈ u '' (U ∩ closedBall 0 1) →
        ENNReal.ofReal (c * r ^ 2) ≤ ∫⁻ z in U ∩ ball 0 1, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) :=
  energy_ge_of_mapsTo_ball_of_boundary_mem_of_not_subset_aux H hH J hJ e ρ he K hK hKρ hK₀
