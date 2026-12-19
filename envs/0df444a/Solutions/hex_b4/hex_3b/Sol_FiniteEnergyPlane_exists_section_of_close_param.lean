-- Prove2me | solution 1 for FiniteEnergyPlane.exists_section_of_close_param
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-19T15:09:03.019067+00:00
-- url     : https://prove2.me/submissions/453a5270-df27-4518-94f2-0e479a63a5c1

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart
import Mathlib
import Theorems.hex_69.hex_b4.Thm_FiniteEnergyPlane_exists_bound_iteratedFDeriv_of_comp_eq
import Theorems.hex_e6.hex_f3.Thm_FiniteEnergyPlane_exists_contDiffOn_compl_eqOn_closedBall_diff



namespace FiniteEnergyPlane

open Metric Filter Topology Set MeasureTheory
open scoped ContDiff Real

/-- Mean value inequality on the closed unit disk with finitely many exceptional points. -/
theorem sec_lip_finite {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (Γ : Finset ℂ) (d : ℂ → E) (κ : ℝ) (hc : ContinuousOn d (closedBall 0 1))
    (hs : ContDiffOn ℝ 1 d (ball 0 1 \ (Γ : Set ℂ)))
    (hd : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ : Set ℂ), ‖fderiv ℝ d z‖ ≤ κ) :
    ∀ x ∈ closedBall (0 : ℂ) 1, ∀ y ∈ closedBall (0 : ℂ) 1, ‖d y - d x‖ ≤ κ * ‖y - x‖ := by
  have hO : IsOpen (ball (0 : ℂ) 1 \ (Γ : Set ℂ)) := isOpen_ball.sdiff Γ.finite_toSet.isClosed
  have hball : ∀ x ∈ ball (0 : ℂ) 1, ∀ y ∈ ball (0 : ℂ) 1, ‖d y - d x‖ ≤ κ * ‖y - x‖ := by
    intro x hx y hy
    rcases eq_or_ne x y with rfl | hxy
    · simp
    set γ : ℝ → ℂ := fun t => x + t • (y - x) with hγ
    have hγc : Continuous γ := by fun_prop
    have hγinj : Function.Injective γ := fun s t hst => by
      simp only [hγ, add_right_inj] at hst
      exact smul_left_injective ℝ (sub_ne_zero.2 hxy.symm) hst
    have hγm : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball (0 : ℂ) 1 := fun t ht =>
      (convex_ball (0 : ℂ) 1).add_smul_sub_mem hx hy ht
    set S : Set ℝ := γ ⁻¹' (Γ : Set ℂ) with hS
    have hSf : S.Finite := Γ.finite_toSet.preimage hγinj.injOn
    set f' : ℝ → E := fun t => fderiv ℝ d (γ t) (y - x) with hf'
    have hder : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ S → HasDerivAt (fun t => d (γ t)) (f' t) t := by
      intro t ht htS
      have h1 : HasDerivAt γ (y - x) t := by
        have h := ((hasDerivAt_id t).smul_const (y - x)).const_add x
        rw [one_smul] at h
        exact h
      have h2 : DifferentiableAt ℝ d (γ t) :=
        (hs.contDiffAt (hO.mem_nhds ⟨hγm t ht, htS⟩)).differentiableAt one_ne_zero
      exact h2.hasFDerivAt.comp_hasDerivAt t h1
    have hbd : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ S → ‖f' t‖ ≤ κ * ‖y - x‖ := fun t ht htS =>
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hd _ ⟨hγm t ht, htS⟩) (norm_nonneg _))
    have hfc : ContinuousOn f' (Icc 0 1 \ S) := by
      have h1 : ContinuousOn (fderiv ℝ d) (ball (0 : ℂ) 1 \ (Γ : Set ℂ)) :=
        hs.continuousOn_fderiv_of_isOpen hO le_rfl
      exact (h1.comp hγc.continuousOn fun t ht => ⟨hγm t ht.1, ht.2⟩).clm_apply continuousOn_const
    have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ S := hSf.countable.ae_notMem _
    have hint : IntervalIntegrable f' volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
      have hmeas : MeasurableSet (Icc (0 : ℝ) 1 \ S) := measurableSet_Icc.diff hSf.measurableSet
      have hset : (Icc (0 : ℝ) 1 \ S : Set ℝ) =ᵐ[volume] Icc (0 : ℝ) 1 :=
        diff_null_ae_eq_self (hSf.measure_zero _)
      refine IntegrableOn.congr_set_ae ?_ hset.symm
      haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1 \ S)) :=
        ⟨by rw [Measure.restrict_apply_univ]
            exact (measure_mono diff_subset).trans_lt measure_Icc_lt_top⟩
      exact Integrable.of_bound (hfc.aestronglyMeasurable hmeas) (κ * ‖y - x‖)
        ((ae_restrict_mem hmeas).mono fun t ht => hbd t ht.1 ht.2)
    have hF := integral_eq_of_hasDerivAt_off_countable_of_le (fun t => d (γ t)) f' zero_le_one
      hSf.countable ((hc.mono ball_subset_closedBall).comp hγc.continuousOn hγm)
      (fun t ht => hder t (Ioo_subset_Icc_self ht.1) ht.2) hint
    have h0 : γ 0 = x := by simp [hγ]
    have h1 : γ 1 = y := by simp [hγ]
    simp only [h0, h1] at hF
    rw [← hF]
    have := intervalIntegral.norm_integral_le_of_norm_le_const_ae (a := 0) (b := 1) (f := f')
      (C := κ * ‖y - x‖) (by
        filter_upwards [hae] with t ht ht'
        rw [uIoc_of_le zero_le_one] at ht'
        exact hbd t (Ioc_subset_Icc_self ht') ht)
    simpa using this
  intro x hx y hy
  have hlim : ∀ z ∈ closedBall (0 : ℂ) 1, Tendsto (fun s : ℝ => s • z) (𝓝[<] 1)
      (𝓝[closedBall 0 1] z) := fun z hz => by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun s : ℝ => s • z) (𝓝 1) (𝓝 ((1 : ℝ) • z)) :=
        (continuous_id.smul continuous_const).tendsto 1
      rw [one_smul] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with s hs
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs.1.le]
      exact mul_le_one₀ hs.2.le (norm_nonneg _) (mem_closedBall_zero_iff.1 hz)
  have hb : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ᶠ s : ℝ in 𝓝[<] 1, s • z ∈ ball (0 : ℂ) 1 := fun z hz => by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with s hs
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs.1.le]
    have := mem_closedBall_zero_iff.1 hz
    nlinarith [hs.1, hs.2, norm_nonneg z]
  have hx' := (hc x hx).tendsto.comp (hlim x hx)
  have hy' := (hc y hy).tendsto.comp (hlim y hy)
  refine le_of_tendsto_of_tendsto (hy'.sub hx').norm
    ((((tendsto_nhds_of_tendsto_nhdsWithin (hlim y hy)).sub
      (tendsto_nhds_of_tendsto_nhdsWithin (hlim x hx))).norm).const_mul κ) ?_
  filter_upwards [hb x hx, hb y hy] with s h1 h2 using hball _ h1 _ h2

/-- A map of the closed unit disk, Lipschitz-close to the identity and preserving the unit circle,
is a bijection of the open disk. -/
theorem sec_disk_bijOn (P : ℂ → ℂ)
    (hL : ∀ x ∈ closedBall (0 : ℂ) 1, ∀ y ∈ closedBall (0 : ℂ) 1,
      ‖(P y - y) - (P x - x)‖ ≤ 1 / 2 * ‖y - x‖)
    (h1 : ∀ z ∈ closedBall (0 : ℂ) 1, ‖P z - z‖ ≤ 1 / 2)
    (hS : ∀ z ∈ sphere (0 : ℂ) 1, P z ∈ sphere (0 : ℂ) 1) :
    BijOn P (ball 0 1) (ball 0 1) ∧ InjOn P (closedBall 0 1) ∧
      SurjOn P (sphere 0 1) (sphere 0 1) := by
  have hlow : ∀ x ∈ closedBall (0 : ℂ) 1, ∀ y ∈ closedBall (0 : ℂ) 1,
      1 / 2 * ‖y - x‖ ≤ ‖P y - P x‖ := fun x hx y hy => by
    have h := hL x hx y hy
    have h2 : y - x = (P y - P x) - ((P y - y) - (P x - x)) := by ring
    have h3 := norm_sub_le (P y - P x) ((P y - y) - (P x - x))
    rw [← h2] at h3
    linarith
  have hup : ∀ x ∈ closedBall (0 : ℂ) 1, ∀ y ∈ closedBall (0 : ℂ) 1,
      ‖P y - P x‖ ≤ 2 * ‖y - x‖ := fun x hx y hy => by
    have h := hL x hx y hy
    have h2 : P y - P x = (y - x) + ((P y - y) - (P x - x)) := by ring
    have h3 := norm_add_le (y - x) ((P y - y) - (P x - x))
    rw [← h2] at h3
    linarith [norm_nonneg (y - x)]
  have hinj : InjOn P (closedBall 0 1) := fun x hx y hy hxy => by
    have := hlow x hx y hy
    rw [hxy, sub_self, norm_zero] at this
    have h0 : ‖y - x‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
    exact (sub_eq_zero.1 (norm_eq_zero.1 h0)).symm
  have hc : ContinuousOn P (closedBall 0 1) := by
    refine LipschitzOnWith.continuousOn (K := 2) (LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_)
    rw [dist_eq_norm, dist_eq_norm]
    exact hup y hy x hx
  -- the circle
  have hcirc : SurjOn P (sphere 0 1) (sphere 0 1) := by
    intro y hy
    have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.1 hy
    set E : ℝ → ℂ := fun θ => Complex.exp (θ * Complex.I) with hE
    have hE1 : ∀ θ, ‖E θ‖ = 1 := fun θ => Complex.norm_exp_ofReal_mul_I θ
    have hEs : ∀ θ, E θ ∈ sphere (0 : ℂ) 1 := fun θ => mem_sphere_zero_iff_norm.2 (hE1 θ)
    have hEc : Continuous E := by fun_prop
    set q : ℝ → ℂ := fun θ => P (E θ) * Complex.exp (-(θ * Complex.I)) with hq
    have hqE : ∀ θ, q θ * E θ = P (E θ) := fun θ => by
      simp only [hq, hE, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    have hq1 : ∀ θ, ‖q θ‖ = 1 := fun θ => by
      have := congrArg norm (hqE θ)
      rw [norm_mul, hE1, mul_one, mem_sphere_zero_iff_norm.1 (hS _ (hEs θ))] at this
      exact this
    have hqn : ∀ θ, ‖q θ - 1‖ ≤ 1 / 2 := fun θ => by
      have h := h1 _ (sphere_subset_closedBall (hEs θ))
      have h2 : P (E θ) - E θ = (q θ - 1) * E θ := by rw [sub_mul, hqE, one_mul]
      rwa [h2, norm_mul, hE1, mul_one] at h
    have hqc : Continuous q := by
      refine (hc.comp_continuous hEc fun θ => sphere_subset_closedBall (hEs θ)).mul ?_
      fun_prop
    have hqs : ∀ θ, q θ ∈ Complex.slitPlane := fun θ => by
      left
      have h2 := (Complex.abs_re_le_norm (q θ - 1)).trans (hqn θ)
      rw [Complex.sub_re, Complex.one_re] at h2
      linarith [(abs_le.1 h2).1]
    set φ : ℝ → ℝ := fun θ => θ + (q θ).arg with hφ
    have hφc : Continuous φ := continuous_id.add
      (continuous_iff_continuousAt.2 fun θ =>
        (Complex.continuousAt_arg (hqs θ)).comp hqc.continuousAt)
    have hmem : y.arg ∈ Icc (φ (y.arg - π)) (φ (y.arg + π)) := by
      constructor
      · have := Complex.arg_le_pi (q (y.arg - π)); simp only [hφ]; linarith
      · have := Complex.neg_pi_lt_arg (q (y.arg + π)); simp only [hφ]; linarith
    obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc (by linarith [Real.pi_pos]) hφc.continuousOn hmem
    refine ⟨E θ, hEs θ, ?_⟩
    rw [← hqE θ]
    have h3 : q θ = Complex.exp ((q θ).arg * Complex.I) := by
      have := Complex.norm_mul_exp_arg_mul_I (q θ)
      rw [hq1, Complex.ofReal_one, one_mul] at this
      exact this.symm
    have h4 : y = Complex.exp (y.arg * Complex.I) := by
      have := Complex.norm_mul_exp_arg_mul_I y
      rw [hy1, Complex.ofReal_one, one_mul] at this
      exact this.symm
    rw [h3, h4, ← hθ]
    simp only [hE, hφ, ← Complex.exp_add]
    push_cast
    congr 1; ring
  have hbB : ball (0 : ℂ) 1 ⊆ closedBall 0 1 := ball_subset_closedBall
  have hnot : ∀ x ∈ ball (0 : ℂ) 1, P x ∉ sphere (0 : ℂ) 1 := fun x hx h => by
    obtain ⟨x', hx', hxx⟩ := hcirc h
    have := hinj (sphere_subset_closedBall hx') (hbB hx) hxx
    rw [this] at hx'
    exact (mem_ball_zero_iff.1 hx).ne (mem_sphere_zero_iff_norm.1 hx')
  have hpre : IsPreconnected (P '' ball 0 1) :=
    (convex_ball (0 : ℂ) 1).isPreconnected.image _ (hc.mono hbB)
  have hmaps : MapsTo P (ball 0 1) (ball 0 1) := by
    have h := hpre.subset_or_subset (u := ball 0 1) (v := (closedBall 0 1)ᶜ) isOpen_ball
      isClosed_closedBall.isOpen_compl
      (disjoint_compl_right.mono_left hbB) (by
        rintro _ ⟨x, hx, rfl⟩
        have hne : ‖P x‖ ≠ 1 := fun h => hnot x hx (mem_sphere_zero_iff_norm.2 h)
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inl (mem_ball_zero_iff.2 h)
        · exact Or.inr fun hc => absurd (mem_closedBall_zero_iff.1 hc) (not_le.2 h))
    rcases h with h | h
    · exact fun x hx => h (mem_image_of_mem _ hx)
    · exfalso
      refine h (mem_image_of_mem _ (mem_ball_self one_pos)) ?_
      have := h1 0 (mem_closedBall_self zero_le_one)
      rw [sub_zero] at this
      exact mem_closedBall_zero_iff.2 (this.trans (by norm_num))
  refine ⟨⟨hmaps, hinj.mono hbB, ?_⟩, hinj, hcirc⟩
  have happ : ApproximatesLinearOn P ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ)
      (ball 0 1) (1 / 2) := fun x hx y hy => by
    have h := hL y (hbB hy) x (hbB hx)
    have h2 : P x - P y - ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) (x - y) =
        (P x - x) - (P y - y) := by simp; ring
    rw [h2]
    simpa using h
  have hopen : IsOpen (P '' ball 0 1) := by
    refine happ.open_image (f' := ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ))
      (ContinuousLinearEquiv.refl ℝ ℂ).toNonlinearRightInverse isOpen_ball (Or.inr ?_)
    have h2 : ‖((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ)‖₊ ≤ 1 := by
      exact_mod_cast ContinuousLinearMap.norm_id_le
    have h3 : (1 : NNReal) ≤ ‖((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ)‖₊⁻¹ := by
      refine (one_le_inv₀ ?_).2 h2
      have : ‖((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ)‖ = 1 := by
        exact ContinuousLinearMap.norm_id
      exact_mod_cast this ▸ one_pos
    exact lt_of_lt_of_le (by norm_num) h3
  have hK : IsClosed (P '' closedBall 0 1) :=
    ((isCompact_closedBall _ _).image_of_continuousOn hc).isClosed
  have h := (convex_ball (0 : ℂ) 1).isPreconnected.subset_or_subset (u := P '' ball 0 1)
    (v := (P '' closedBall 0 1)ᶜ) hopen hK.isOpen_compl
    (disjoint_compl_right.mono_left (image_mono hbB)) (by
      intro y hy
      by_cases hyK : y ∈ P '' closedBall 0 1
      · obtain ⟨x, hx, rfl⟩ := hyK
        left
        rcases (mem_closedBall_zero_iff.1 hx).lt_or_eq with h | h
        · exact mem_image_of_mem _ (mem_ball_zero_iff.2 h)
        · exact absurd (mem_sphere_zero_iff_norm.1 (hS x (mem_sphere_zero_iff_norm.2 h)))
            (mem_ball_zero_iff.1 hy).ne
      · exact Or.inr hyK)
  rcases h with h | h
  · exact h
  · exact absurd (mem_image_of_mem P (hbB (mem_ball_self one_pos)))
      (h (hmaps (mem_ball_self one_pos)))

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Real

theorem sec_iter_scale {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (a : E) {l : ℝ} (hl : 0 < l) (k : ℕ)
    (q : E) : ‖iteratedFDeriv ℝ k (fun q => f (a + l • q)) q‖ =
      l ^ k * ‖iteratedFDeriv ℝ k f (a + l • q)‖ := by
  let g : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 l hl.ne')
  have hg : ∀ x, g x = l • x := fun x => rfl
  have h1 : (fun q => f (a + l • q)) = (fun y => f (a + y)) ∘ g := by ext x; simp [hg]
  have h0 := g.iteratedFDerivWithin_comp_right (fun y => f (a + y)) uniqueDiffOn_univ
    (mem_univ (g q)) k
  rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ,
    iteratedFDeriv_comp_add_left, hg] at h0
  rw [h1, h0]
  have h2 : (iteratedFDeriv ℝ k f (a + l • q)).compContinuousLinearMap
      (fun _ => (g : E →L[ℝ] E)) = (l ^ k) • iteratedFDeriv ℝ k f (a + l • q) := by
    ext m
    have : (fun i => (g : E →L[ℝ] E) (m i)) = fun i => l • m i := rfl
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, this,
      ContinuousMultilinearMap.smul_apply]
    rw [ContinuousMultilinearMap.map_smul_univ]
    simp
  rw [h2, norm_smul, Real.norm_of_nonneg (by positivity)]

theorem sec_cylWeight_pos {Γ₀ : Finset ℂ} {z : ℂ} (hz : z ∉ (Γ₀ : Set ℂ)) : 0 < cylWeight Γ₀ z :=
  Finset.prod_pos fun w hw => norm_pos_iff.2 (sub_ne_zero.2 fun h => hz (h ▸ hw))

theorem sec_cylWeight_continuous (Γ₀ : Finset ℂ) : Continuous (cylWeight Γ₀) := by
  unfold cylWeight; fun_prop

theorem sec_exists_ccwLoop {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) : ∃ t : ℝ, ccwLoop 1 t = ζ := by
  refine ⟨ζ.arg / (2 * π), ?_⟩
  have h1 := Complex.norm_mul_exp_arg_mul_I ζ
  rw [mem_sphere_zero_iff_norm.1 hζ, Complex.ofReal_one, one_mul] at h1
  have h2 : 2 * π * (ζ.arg / (2 * π)) = ζ.arg := by field_simp
  rw [ccwLoop, h2, Complex.ofReal_one, one_mul, h1]

theorem sec_ccwLoop_mem (t : ℝ) : ccwLoop 1 t ∈ sphere (0 : ℂ) 1 := by
  simp [ccwLoop, Complex.norm_exp]

/-- closure of the punctured open disk -/
theorem sec_mem_closure {Γ₀ : Finset ℂ} {x : ℂ} (hx : x ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) :
    x ∈ closure (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) := by
  have h : x ∈ closure (ball (0 : ℂ) 1) := by rw [closure_ball _ one_ne_zero]; exact hx.1
  have hO : IsOpen ((Γ₀ : Set ℂ)ᶜ) := Γ₀.finite_toSet.isClosed.isOpen_compl
  have := hO.inter_closure (t := ball (0 : ℂ) 1) ⟨hx.2, h⟩
  rwa [inter_comm, ← diff_eq] at this

/-- a linear map within `1/2` of the identity -/
theorem sec_near_id {L : ℂ →L[ℝ] ℂ} (hL : ‖L - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 2) :
    (∀ v, ‖v‖ ≤ 2 * ‖L v‖) ∧ Function.Bijective L := by
  have h1 : ∀ v, ‖v‖ ≤ 2 * ‖L v‖ := fun v => by
    have h := (L - ContinuousLinearMap.id ℝ ℂ).le_of_opNorm_le hL v
    have h2 : v = L v - (L - ContinuousLinearMap.id ℝ ℂ) v := by simp
    have h3 := norm_sub_le (L v) ((L - ContinuousLinearMap.id ℝ ℂ) v)
    rw [← h2] at h3
    linarith
  have hinj : Function.Injective L := (injective_iff_map_eq_zero _).2 fun a ha => by
    have := h1 a
    rw [ha, norm_zero, mul_zero] at this
    exact norm_le_zero_iff.1 this
  exact ⟨h1, hinj, LinearMap.injective_iff_surjective (f := (L : ℂ →ₗ[ℝ] ℂ)).1 hinj⟩

/-- The extended base map. -/
theorem sec_base (Γ₀ : Finset ℂ) (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (pr : ℂ → ℂ) (κ : ℝ)
    (hpr : ContDiffOn ℝ ∞ pr (closedBall 0 1 \ (Γ₀ : Set ℂ))) (hκ : κ ≤ 1 / 2)
    (hκw : ∀ z ∈ ball (0 : ℂ) 1, κ * cylWeight Γ₀ z ≤ 1 / 2)
    (hcl : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ‖pr z - z‖ ≤ κ * cylWeight Γ₀ z ∧
      ‖fderiv ℝ pr z - ContinuousLinearMap.id ℝ ℂ‖ ≤ κ)
    (hS : ∀ t : ℝ, ‖pr (ccwLoop 1 t)‖ = 1) :
    ∃ P : ℂ → ℂ, (∀ z, z ∉ (Γ₀ : Set ℂ) → P z = pr z) ∧ (∀ z ∈ (Γ₀ : Set ℂ), P z = z) ∧
      (∀ x ∈ closedBall (0 : ℂ) 1, ∀ y ∈ closedBall (0 : ℂ) 1,
        1 / 2 * ‖y - x‖ ≤ ‖P y - P x‖ ∧ ‖P y - P x‖ ≤ 2 * ‖y - x‖) ∧
      BijOn P (ball 0 1) (ball 0 1) ∧ InjOn P (closedBall 0 1) ∧
      SurjOn P (sphere 0 1) (sphere 0 1) ∧ MapsTo P (sphere 0 1) (sphere 0 1) := by
  classical
  set P : ℂ → ℂ := fun z => if z ∈ (Γ₀ : Set ℂ) then z else pr z with hP
  have hP1 : ∀ z, z ∉ (Γ₀ : Set ℂ) → P z = pr z := fun z hz => if_neg hz
  have hP2 : ∀ z ∈ (Γ₀ : Set ℂ), P z = z := fun z hz => if_pos hz
  have hcompl : IsOpen ((Γ₀ : Set ℂ)ᶜ) := Γ₀.finite_toSet.isClosed.isOpen_compl
  have hO : IsOpen (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) := isOpen_ball.sdiff Γ₀.finite_toSet.isClosed
  have hPe : ∀ z, z ∉ (Γ₀ : Set ℂ) → P =ᶠ[𝓝 z] pr := fun z hz => by
    filter_upwards [hcompl.mem_nhds hz] with y hy using hP1 y hy
  have hκ0 : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), 0 ≤ κ := fun z hz =>
    (norm_nonneg _).trans (hcl z hz).2
  have hdb : ∀ z ∈ ball (0 : ℂ) 1, ‖P z - z‖ ≤ |κ| * cylWeight Γ₀ z := fun z hz => by
    by_cases h : z ∈ (Γ₀ : Set ℂ)
    · rw [hP2 z h, sub_self, norm_zero]
      exact mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    · rw [hP1 z h]
      exact (hcl z ⟨hz, h⟩).1.trans (mul_le_mul_of_nonneg_right (le_abs_self _)
        (sec_cylWeight_pos h).le)
  have hdc : ContinuousOn (fun z => P z - z) (closedBall 0 1) := by
    intro z hz
    by_cases h : z ∈ (Γ₀ : Set ℂ)
    · refine ContinuousAt.continuousWithinAt ?_
      have hw : cylWeight Γ₀ z = 0 := Finset.prod_eq_zero (Finset.mem_coe.1 h) (by simp)
      have h0 : Tendsto (fun x => |κ| * cylWeight Γ₀ x) (𝓝 z) (𝓝 0) := by
        have := (continuous_const.mul (sec_cylWeight_continuous Γ₀)).tendsto
          (f := fun x => |κ| * cylWeight Γ₀ x) z
        simpa [hw] using this
      have h1 : Tendsto (fun x => P x - x) (𝓝 z) (𝓝 0) :=
        squeeze_zero_norm' (by
          filter_upwards [isOpen_ball.mem_nhds (hΓ₀ h)] with x hx using hdb x hx) h0
      show Tendsto (fun x => P x - x) (𝓝 z) (𝓝 (P z - z))
      rw [hP2 z h, sub_self]; exact h1
    · have h1 : ContinuousWithinAt pr (closedBall 0 1) z := by
        have := (hpr.continuousOn z ⟨hz, h⟩)
        refine this.mono_of_mem_nhdsWithin ?_
        rw [diff_eq]
        exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hcompl.mem_nhds h))
      exact (h1.congr_of_eventuallyEq (mem_nhdsWithin_of_mem_nhds (hPe z h)) (hP1 z h)).sub
        continuousWithinAt_id
  have hds : ContDiffOn ℝ 1 (fun z => P z - z) (ball 0 1 \ (Γ₀ : Set ℂ)) := by
    have h1 : ContDiffOn ℝ 1 (fun z => pr z - z) (ball 0 1 \ (Γ₀ : Set ℂ)) :=
      ((hpr.mono (diff_subset_diff_left ball_subset_closedBall)).of_le
        (by exact_mod_cast le_top)).sub contDiffOn_id
    exact h1.congr fun z hz => by rw [hP1 z hz.2]
  have hdd : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ‖fderiv ℝ (fun z => P z - z) z‖ ≤ 1 / 2 := by
    intro z hz
    have hd : DifferentiableAt ℝ pr z := ((hpr.mono (diff_subset_diff_left
      ball_subset_closedBall)).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
    have h1 : (fun z => P z - z) =ᶠ[𝓝 z] fun z => pr z - z := by
      filter_upwards [hPe z hz.2] with y hy; rw [hy]
    rw [h1.fderiv_eq, fderiv_fun_sub hd differentiableAt_fun_id, fderiv_fun_id]
    exact (hcl z hz).2.trans hκ
  have hL := sec_lip_finite Γ₀ (fun z => P z - z) (1 / 2) hdc hds hdd
  have h1 : ∀ z ∈ closedBall (0 : ℂ) 1, ‖P z - z‖ ≤ 1 / 2 := by
    intro z hz
    refine ContinuousWithinAt.closure_le (s := ball (0 : ℂ) 1)
      (by rw [closure_ball _ one_ne_zero]; exact hz)
      ((hdc z hz).mono ball_subset_closedBall).norm continuousWithinAt_const fun y hy => ?_
    by_cases h : y ∈ (Γ₀ : Set ℂ)
    · rw [hP2 y h, sub_self, norm_zero]; norm_num
    · rw [hP1 y h]; exact (hcl y ⟨hy, h⟩).1.trans (hκw y hy)
  have hsG : ∀ z ∈ sphere (0 : ℂ) 1, z ∉ (Γ₀ : Set ℂ) := fun z hz h =>
    (mem_ball_zero_iff.1 (hΓ₀ h)).ne (mem_sphere_zero_iff_norm.1 hz)
  have hS' : ∀ z ∈ sphere (0 : ℂ) 1, P z ∈ sphere (0 : ℂ) 1 := fun z hz => by
    obtain ⟨t, rfl⟩ := sec_exists_ccwLoop hz
    rw [hP1 _ (hsG _ hz)]
    exact mem_sphere_zero_iff_norm.2 (hS t)
  obtain ⟨h2, h3, h4⟩ := sec_disk_bijOn P hL h1 hS'
  refine ⟨P, hP1, hP2, fun x hx y hy => ?_, h2, h3, h4, hS'⟩
  have h := hL x hx y hy
  constructor
  · have h2 : y - x = (P y - P x) - ((P y - y) - (P x - x)) := by ring
    have h3 := norm_sub_le (P y - P x) ((P y - y) - (P x - x))
    rw [← h2] at h3
    linarith
  · have h2 : P y - P x = (y - x) + ((P y - y) - (P x - x)) := by ring
    have h3 := norm_add_le (y - x) ((P y - y) - (P x - x))
    rw [← h2] at h3
    linarith [norm_nonneg (y - x)]

/-- The section. -/
theorem sec_section (Γ₀ : Finset ℂ) (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (pr b P : ℂ → ℂ)
    (hpr : ContDiffOn ℝ ∞ pr (closedBall 0 1 \ (Γ₀ : Set ℂ)))
    (hb : ContDiffOn ℝ ∞ b (closedBall 0 1 \ (Γ₀ : Set ℂ)))
    (hd : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      ‖fderiv ℝ pr z - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 2)
    (hP1 : ∀ z, z ∉ (Γ₀ : Set ℂ) → P z = pr z) (hP2 : ∀ z ∈ (Γ₀ : Set ℂ), P z = z)
    (hPl : ∀ x ∈ closedBall (0 : ℂ) 1, ∀ y ∈ closedBall (0 : ℂ) 1,
        1 / 2 * ‖y - x‖ ≤ ‖P y - P x‖ ∧ ‖P y - P x‖ ≤ 2 * ‖y - x‖)
    (hPb : BijOn P (ball 0 1) (ball 0 1)) (hPi : InjOn P (closedBall 0 1))
    (hPs : SurjOn P (sphere 0 1) (sphere 0 1)) :
    ∃ v : ℂ → ℂ, ContDiffOn ℝ ∞ v (Γ₀ : Set ℂ)ᶜ ∧
      ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), P z ∈ closedBall (0 : ℂ) 1 → v (P z) = b z := by
  have hcompl : IsOpen ((Γ₀ : Set ℂ)ᶜ) := Γ₀.finite_toSet.isClosed.isOpen_compl
  have hO : IsOpen (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) := isOpen_ball.sdiff Γ₀.finite_toSet.isClosed
  have hsurj : SurjOn P (closedBall 0 1) (closedBall 0 1) := by
    intro y hy
    rcases (mem_closedBall_zero_iff.1 hy).lt_or_eq with h | h
    · obtain ⟨x, hx, rfl⟩ := hPb.2.2 (mem_ball_zero_iff.2 h)
      exact ⟨x, ball_subset_closedBall hx, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := hPs (mem_sphere_zero_iff_norm.2 h)
      exact ⟨x, sphere_subset_closedBall hx, rfl⟩
  set θ : ℂ → ℂ := Function.invFunOn P (closedBall 0 1) with hθ
  have hθm : ∀ y ∈ closedBall (0 : ℂ) 1, θ y ∈ closedBall (0 : ℂ) 1 := fun y hy =>
    Function.invFunOn_mem (hsurj hy)
  have hθe : ∀ y ∈ closedBall (0 : ℂ) 1, P (θ y) = y := fun y hy =>
    Function.invFunOn_eq (hsurj hy)
  have hθΓ : ∀ y ∈ closedBall (0 : ℂ) 1, y ∉ (Γ₀ : Set ℂ) → θ y ∉ (Γ₀ : Set ℂ) :=
    fun y hy hy' h => by
      have h1 := hθe y hy
      rw [hP2 _ h] at h1
      exact hy' (h1 ▸ h)
  have hθP : ∀ z ∈ closedBall (0 : ℂ) 1, P z ∈ closedBall (0 : ℂ) 1 → θ (P z) = z :=
    fun z hz hz' => hPi (hθm _ hz') hz (hθe _ hz')
  have hθc : ContinuousOn θ (closedBall 0 1) := by
    refine LipschitzOnWith.continuousOn (K := 2) (LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_)
    have h := (hPl _ (hθm y hy) _ (hθm x hx)).1
    rw [hθe x hx, hθe y hy] at h
    rw [dist_eq_norm, dist_eq_norm]
    push_cast
    linarith
  obtain ⟨pe, hpes, hpee⟩ := exists_contDiffOn_compl_eqOn_closedBall_diff Γ₀ hΓ₀ pr hpr
  obtain ⟨be, hbes, hbee⟩ := exists_contDiffOn_compl_eqOn_closedBall_diff Γ₀ hΓ₀ b hb
  have hsm : ContDiffOn ℝ ∞ (fun y => b (θ y)) (closedBall 0 1 \ (Γ₀ : Set ℂ)) := by
    intro y hy
    set x := θ y with hx
    have hxm : x ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ) := ⟨hθm y hy.1, hθΓ y hy.1 hy.2⟩
    have hpx : pe x = y := by rw [hpee hxm, ← hP1 x hxm.2, hθe y hy.1]
    have hps : ContDiffAt ℝ ∞ pe x := hpes.contDiffAt (hcompl.mem_nhds hxm.2)
    have hnear : ‖fderiv ℝ pe x - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 2 := by
      have hc : ContinuousAt (fderiv ℝ pe) x :=
        (hpes.continuousOn_fderiv_of_isOpen hcompl (by simp)).continuousAt (hcompl.mem_nhds hxm.2)
      refine ContinuousWithinAt.closure_le (sec_mem_closure hxm)
        ((hc.sub continuousAt_const).norm.continuousWithinAt) continuousWithinAt_const
        fun z hz => ?_
      have : pe =ᶠ[𝓝 z] pr := by
        filter_upwards [hO.mem_nhds hz] with q hq
        exact hpee ⟨ball_subset_closedBall hq.1, hq.2⟩
      show ‖fderiv ℝ pe z - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 2
      rw [this.fderiv_eq]; exact hd z hz
    have hbij := (sec_near_id hnear).2
    let e : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.ofBijective (fderiv ℝ pe x)
      (LinearMap.ker_eq_bot.2 hbij.1) (LinearMap.range_eq_top.2 hbij.2)
    have he : HasFDerivAt pe (e : ℂ →L[ℝ] ℂ) x := by
      have : (e : ℂ →L[ℝ] ℂ) = fderiv ℝ pe x := by ext v; rfl
      rw [this]; exact (hps.differentiableAt (by simp)).hasFDerivAt
    have hn : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
    set L := hps.localInverse he hn with hLdef
    have hLs : ContDiffAt ℝ ∞ L y := hpx ▸ hps.to_localInverse he hn
    have hLy : L y = x := hpx ▸ hps.localInverse_apply_image he hn
    have hLe : ∀ᶠ q in 𝓝 x, L (pe q) = q :=
      (hps.hasStrictFDerivAt' he hn).eventually_left_inverse
    have hbL : ContDiffAt ℝ ∞ (fun q => be (L q)) y :=
      ContDiffAt.comp y (hLy ▸ hbes.contDiffAt (hcompl.mem_nhds hxm.2)) hLs
    refine hbL.contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
    · have ht : Tendsto θ (𝓝[closedBall 0 1 \ (Γ₀ : Set ℂ)] y) (𝓝 x) :=
        ((hθc y hy.1).mono diff_subset).tendsto
      filter_upwards [ht.eventually hLe, self_mem_nhdsWithin] with q hq hqm
      have hqm' : θ q ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ) := ⟨hθm q hqm.1, hθΓ q hqm.1 hqm.2⟩
      rw [hpee hqm', ← hP1 _ hqm'.2, hθe q hqm.1] at hq
      show b (θ q) = be (L q)
      rw [hq, hbee hqm']
    · show b (θ y) = be (L y)
      rw [hLy, hbee hxm]
  obtain ⟨v, hv, hve⟩ := exists_contDiffOn_compl_eqOn_closedBall_diff Γ₀ hΓ₀ _ hsm
  refine ⟨v, hv, fun z hz hPz => ?_⟩
  have hPzΓ : P z ∉ (Γ₀ : Set ℂ) := fun h => hz.2 (by
    have h1 : P (P z) = P z := hP2 _ h
    have := hPi hPz hz.1 h1
    rwa [this] at h)
  rw [hve ⟨hPz, hPzΓ⟩]
  show b (θ (P z)) = b z
  rw [hθP z hz.1 hPz]

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Real

theorem sec_weight_comparable (Γ₀ : Finset ℂ) {x y : ℂ}
    (h : ∀ w ∈ Γ₀, ‖y - w‖ ≤ 2 * ‖x - w‖) : cylWeight Γ₀ y ≤ 2 ^ Γ₀.card * cylWeight Γ₀ x := by
  unfold cylWeight
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) h

theorem exists_section_of_close_param_aux (Γ₀ : Finset ℂ) (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1)
    (β : ℝ) (hβ : 0 < β) (K : ℝ) :
    ∃ K' : ℝ, ∀ κ : ℝ, 0 < κ → ∃ κ₁ : ℝ, 0 < κ₁ ∧ ∀ pr b : ℂ → ℂ,
      ContDiffOn ℝ ∞ pr (closedBall 0 1 \ (Γ₀ : Set ℂ)) →
      ContDiffOn ℝ ∞ b (closedBall 0 1 \ (Γ₀ : Set ℂ)) →
      (∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ‖pr z - z‖ ≤ κ₁ * cylWeight Γ₀ z ∧
        ‖fderiv ℝ pr z - ContinuousLinearMap.id ℝ ℂ‖ ≤ κ₁ ∧
        ‖b z‖ ≤ κ₁ * cylWeight Γ₀ z ^ β ∧
        cylWeight Γ₀ z * ‖fderiv ℝ b z‖ ≤ κ₁ * cylWeight Γ₀ z ^ β) →
      (∀ k, 1 ≤ k → k ≤ 3 → ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
        cylWeight Γ₀ z ^ k * ‖iteratedFDeriv ℝ k pr z‖ ≤ K * cylWeight Γ₀ z ∧
        cylWeight Γ₀ z ^ k * ‖iteratedFDeriv ℝ k b z‖ ≤ K) →
      (∀ t : ℝ, ‖pr (ccwLoop 1 t)‖ = 1 ∧ (b (ccwLoop 1 t)).im = 0) →
      ∃ v : ℂ → ℂ, ContDiffOn ℝ ∞ v (Γ₀ : Set ℂ)ᶜ ∧ (∀ t : ℝ, (v (ccwLoop 1 t)).im = 0) ∧
        BijOn pr (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) ∧
        (∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), Function.Bijective (fderiv ℝ pr z) ∧
          v (pr z) = b z) ∧
        ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ‖v z‖ ≤ κ * cylWeight Γ₀ z ^ β ∧
          cylWeight Γ₀ z * ‖iteratedFDeriv ℝ 1 v z‖ ≤ κ * cylWeight Γ₀ z ^ β ∧
          cylWeight Γ₀ z ^ 3 * ‖iteratedFDeriv ℝ 3 v z‖ ≤ K' := by
  obtain ⟨M, hM⟩ := exists_bound_iteratedFDeriv_of_comp_eq (E := ℂ) (F := ℂ) (G := ℂ) 3 (max K 2)
  obtain ⟨W, hW⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (sec_cylWeight_continuous Γ₀).continuousOn
  set A : ℝ := 2 ^ Γ₀.card with hA
  have hA1 : 1 ≤ A := one_le_pow₀ (by norm_num)
  have hA0 : 0 < A := by linarith
  refine ⟨A ^ 3 * M, fun κ hκ => ?_⟩
  have hAβ : 0 < A ^ β := Real.rpow_pos_of_pos hA0 _
  set κ₁ : ℝ := min (1 / 2) (min (1 / (2 * (|W| + 1))) (κ / (2 * A * A ^ β))) with hκ₁
  have hκ₁0 : 0 < κ₁ := by
    refine lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hκ₁h : κ₁ ≤ 1 / 2 := min_le_left _ _
  have hκ₁W : κ₁ * (|W| + 1) ≤ 1 / 2 := by
    have h : κ₁ ≤ 1 / (2 * (|W| + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    have h0 : 0 < |W| + 1 := by positivity
    calc κ₁ * (|W| + 1) ≤ 1 / (2 * (|W| + 1)) * (|W| + 1) := by gcongr
      _ = 1 / 2 := by field_simp
  have hκ₁κ : κ₁ * (2 * A * A ^ β) ≤ κ := by
    have h : κ₁ ≤ κ / (2 * A * A ^ β) := (min_le_right _ _).trans (min_le_right _ _)
    calc κ₁ * (2 * A * A ^ β) ≤ κ / (2 * A * A ^ β) * (2 * A * A ^ β) := by gcongr
      _ = κ := by field_simp
  refine ⟨κ₁, hκ₁0, fun pr b hpr hb hcl hK hbd => ?_⟩
  have hO : IsOpen (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) := isOpen_ball.sdiff Γ₀.finite_toSet.isClosed
  have hcompl : IsOpen ((Γ₀ : Set ℂ)ᶜ) := Γ₀.finite_toSet.isClosed.isOpen_compl
  obtain ⟨P, hP1, hP2, hPl, hPb, hPi, hPs, hPm⟩ := sec_base Γ₀ hΓ₀ pr κ₁ hpr hκ₁h (fun z hz => by
      refine le_trans ?_ hκ₁W
      have h := hW z (ball_subset_closedBall hz)
      have := (le_abs_self _).trans (h.trans (le_abs_self W))
      gcongr
      linarith) (fun z hz => ⟨(hcl z hz).1, (hcl z hz).2.1⟩) (fun t => (hbd t).1)
  obtain ⟨v, hv, hvP⟩ := sec_section Γ₀ hΓ₀ pr b P hpr hb
    (fun z hz => (hcl z hz).2.1.trans hκ₁h) hP1 hP2 hPl hPb hPi hPs
  have hbB : ball (0 : ℂ) 1 ⊆ closedBall 0 1 := ball_subset_closedBall
  have hPΓ : ∀ z ∈ ball (0 : ℂ) 1, z ∉ (Γ₀ : Set ℂ) → P z ∉ (Γ₀ : Set ℂ) := fun z hz hz' h => by
    have h1 : P (P z) = P z := hP2 _ h
    have := hPi (hbB (hPb.1 hz)) (hbB hz) h1
    rw [this] at h; exact hz' h
  have hbij : BijOn pr (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) := by
    refine BijOn.congr (f₁ := P) ⟨fun z hz => ⟨hPb.1 hz.1, hPΓ z hz.1 hz.2⟩,
      hPb.2.1.mono diff_subset, fun y hy => ?_⟩ fun z hz => hP1 z hz.2
    obtain ⟨x, hx, rfl⟩ := hPb.2.2 hy.1
    exact ⟨x, ⟨hx, fun h => hy.2 (by rw [hP2 x h]; exact h)⟩, rfl⟩
  have hvpr : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), v (pr z) = b z := fun z hz => by
    rw [← hP1 z hz.2]; exact hvP z ⟨hbB hz.1, hz.2⟩ (hbB (hPb.1 hz.1))
  have hsG : ∀ z ∈ sphere (0 : ℂ) 1, z ∉ (Γ₀ : Set ℂ) := fun z hz h =>
    (mem_ball_zero_iff.1 (hΓ₀ h)).ne (mem_sphere_zero_iff_norm.1 hz)
  refine ⟨v, hv, fun t => ?_, hbij, fun z hz =>
    ⟨(sec_near_id ((hcl z hz).2.1.trans hκ₁h)).2, hvpr z hz⟩, ?_⟩
  · obtain ⟨x, hx, hxt⟩ := hPs (sec_ccwLoop_mem t)
    obtain ⟨s, rfl⟩ := sec_exists_ccwLoop hx
    rw [← hxt, hvP _ ⟨sphere_subset_closedBall hx, hsG _ hx⟩
      (sphere_subset_closedBall (hPm hx))]
    exact (hbd s).2
  intro y hy
  obtain ⟨z, hz, rfl⟩ := hbij.2.2 hy
  have hprd : ContDiffAt ℝ ∞ pr z :=
    (hpr.mono (diff_subset_diff_left hbB)).contDiffAt (hO.mem_nhds hz)
  have hbds : ContDiffAt ℝ ∞ b z :=
    (hb.mono (diff_subset_diff_left hbB)).contDiffAt (hO.mem_nhds hz)
  have hvd : ContDiffAt ℝ ∞ v (pr z) := hv.contDiffAt (hcompl.mem_nhds hy.2)
  obtain ⟨hlow, hbijz⟩ := sec_near_id ((hcl z hz).2.1.trans hκ₁h)
  have hw0 : 0 < cylWeight Γ₀ z := sec_cylWeight_pos hz.2
  have hw1 : 0 < cylWeight Γ₀ (pr z) := sec_cylWeight_pos hy.2
  have hcmp : ∀ w ∈ Γ₀, 1 / 2 * ‖z - w‖ ≤ ‖pr z - w‖ ∧ ‖pr z - w‖ ≤ 2 * ‖z - w‖ := fun w hw => by
    have h := hPl w (hbB (hΓ₀ hw)) z (hbB hz.1)
    rwa [hP2 w hw, hP1 z hz.2] at h
  have hww : cylWeight Γ₀ (pr z) ≤ A * cylWeight Γ₀ z :=
    sec_weight_comparable Γ₀ fun w hw => (hcmp w hw).2
  have hww' : cylWeight Γ₀ z ≤ A * cylWeight Γ₀ (pr z) :=
    sec_weight_comparable Γ₀ fun w hw => by linarith [(hcmp w hw).1]
  have hwβ : cylWeight Γ₀ z ^ β ≤ A ^ β * cylWeight Γ₀ (pr z) ^ β := by
    rw [← Real.mul_rpow hA0.le hw1.le]
    exact Real.rpow_le_rpow hw0.le hww' hβ.le
  have hwβ0 : 0 < cylWeight Γ₀ (pr z) ^ β := Real.rpow_pos_of_pos hw1 _
  have hev : ∀ᶠ q in 𝓝 z, v (pr q) = b q := by
    filter_upwards [hO.mem_nhds hz] with q hq using hvpr q hq
  have hfin : ∀ x : ℝ, x ≤ 2 * A * (κ₁ * cylWeight Γ₀ z ^ β) →
      x ≤ κ * cylWeight Γ₀ (pr z) ^ β := fun x hx => by
    refine hx.trans ?_
    calc 2 * A * (κ₁ * cylWeight Γ₀ z ^ β)
        ≤ 2 * A * (κ₁ * (A ^ β * cylWeight Γ₀ (pr z) ^ β)) := by gcongr
      _ = κ₁ * (2 * A * A ^ β) * cylWeight Γ₀ (pr z) ^ β := by ring
      _ ≤ κ * cylWeight Γ₀ (pr z) ^ β := by gcongr
  refine ⟨?_, ?_, ?_⟩
  · refine hfin _ ?_
    rw [hvpr z hz]
    refine (hcl z hz).2.2.1.trans ?_
    have : 0 ≤ κ₁ * cylWeight Γ₀ z ^ β := by positivity
    nlinarith
  · refine hfin _ ?_
    rw [norm_iteratedFDeriv_one]
    have h1 : fderiv ℝ b z = (fderiv ℝ v (pr z)).comp (fderiv ℝ pr z) := by
      rw [← (show (fun q => v (pr q)) =ᶠ[𝓝 z] b from hev).fderiv_eq]
      exact fderiv_comp z (hvd.differentiableAt (by simp)) (hprd.differentiableAt (by simp))
    have h2 : ‖fderiv ℝ v (pr z)‖ ≤ 2 * ‖fderiv ℝ b z‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
      obtain ⟨h', rfl⟩ := hbijz.2 h
      have h3 : fderiv ℝ v (pr z) (fderiv ℝ pr z h') = fderiv ℝ b z h' := by rw [h1]; rfl
      rw [h3]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      nlinarith [hlow h', norm_nonneg (fderiv ℝ b z)]
    calc cylWeight Γ₀ (pr z) * ‖fderiv ℝ v (pr z)‖
        ≤ (A * cylWeight Γ₀ z) * (2 * ‖fderiv ℝ b z‖) := by gcongr
      _ = 2 * A * (cylWeight Γ₀ z * ‖fderiv ℝ b z‖) := by ring
      _ ≤ _ := by
        have := (hcl z hz).2.2.2
        gcongr
  · set l := cylWeight Γ₀ z with hl
    have hz0 : z + l • (0 : ℂ) = z := by simp
    have hline : ContDiffAt ℝ ∞ (fun q : ℂ => z + l • q) 0 := by fun_prop
    have hP' : ContDiffAt ℝ ∞ (fun q : ℂ => pr (z + l • q)) 0 :=
      ContDiffAt.comp (0 : ℂ) (by rw [hz0]; exact hprd) hline
    have hB' : ContDiffAt ℝ ∞ (fun q : ℂ => b (z + l • q)) 0 :=
      ContDiffAt.comp (0 : ℂ) (by rw [hz0]; exact hbds) hline
    set Pt : ℂ → ℂ := fun q => l⁻¹ • pr (z + l • q) with hPt
    have hPt' : ContDiffAt ℝ ∞ Pt 0 := hP'.const_smul _
    have hPt0 : (0 : ℂ) + l • Pt 0 = pr z := by
      simp only [hPt, hz0, zero_add]; rw [smul_inv_smul₀ hw0.ne']
    have hVt : ContDiffAt ℝ ∞ (fun q : ℂ => v ((0 : ℂ) + l • q)) (Pt 0) :=
      ContDiffAt.comp (Pt 0) (by rw [hPt0]; exact hvd) (by fun_prop)
    have hDP : fderiv ℝ Pt 0 = fderiv ℝ pr z := by
      have h1 : HasFDerivAt (fun q : ℂ => z + l • q) (l • ContinuousLinearMap.id ℝ ℂ) 0 :=
        ((hasFDerivAt_id (0 : ℂ)).const_smul l).const_add z
      have h2 : HasFDerivAt pr (fderiv ℝ pr z) (z + l • (0 : ℂ)) := by
        rw [hz0]; exact (hprd.differentiableAt (by simp)).hasFDerivAt
      have h3 : HasFDerivAt Pt (l⁻¹ • (fderiv ℝ pr z).comp (l • ContinuousLinearMap.id ℝ ℂ)) 0 :=
        (HasFDerivAt.comp (0 : ℂ) (f := fun q : ℂ => z + l • q) h2 h1).const_smul l⁻¹
      rw [h3.fderiv]
      ext v
      simp [hw0.ne']
    have hcont : Tendsto (fun q : ℂ => z + l • q) (𝓝 0) (𝓝 z) := by
      have := hline.continuousAt.tendsto
      rwa [hz0] at this
    have h3t : ((3 : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
      WithTop.coe_le_coe.2 (le_top : ((3 : ℕ) : ℕ∞) ≤ ⊤)
    have key := hM Pt (fun q => b (z + l • q)) (fun q => v ((0 : ℂ) + l • q)) 0
      (hPt'.of_le h3t) (hB'.of_le h3t) (hVt.of_le h3t) (by
        filter_upwards [hcont.eventually hev] with q hq
        simp only [hPt, zero_add]
        rw [smul_inv_smul₀ hw0.ne', hq]) (by rw [hDP]; exact hbijz)
      (fun h => by
        rw [hDP]
        refine (hlow h).trans ?_
        gcongr
        exact le_max_right _ _)
      (fun k hk1 hk => ?_) 3 (by norm_num) le_rfl
    · rw [sec_iter_scale v 0 hw0 3, hPt0] at key
      have h0 : 0 ≤ ‖iteratedFDeriv ℝ 3 v (pr z)‖ := norm_nonneg _
      calc cylWeight Γ₀ (pr z) ^ 3 * ‖iteratedFDeriv ℝ 3 v (pr z)‖
          ≤ (A * l) ^ 3 * ‖iteratedFDeriv ℝ 3 v (pr z)‖ := by gcongr
        _ = A ^ 3 * (l ^ 3 * ‖iteratedFDeriv ℝ 3 v (pr z)‖) := by ring
        _ ≤ A ^ 3 * M := by gcongr
    · have hb1 := hK k hk1 hk z hz
      have hkt : ((k : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
      constructor
      · have h1 : iteratedFDeriv ℝ k Pt 0 =
            l⁻¹ • iteratedFDeriv ℝ k (fun q : ℂ => pr (z + l • q)) 0 :=
          iteratedFDeriv_const_smul_apply' (hP'.of_le hkt)
        rw [h1, norm_smul, sec_iter_scale pr z hw0 k, hz0, Real.norm_of_nonneg (by positivity)]
        refine le_trans ?_ (le_max_left K 2)
        rw [inv_mul_le_iff₀ hw0]
        linarith [hb1.1]
      · rw [sec_iter_scale b z hw0 k, hz0]
        exact hb1.2.trans (le_max_left _ _)

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

theorem solution (Γ₀ : Finset ℂ) (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1)
    (β : ℝ) (hβ : 0 < β) (K : ℝ) :
    ∃ K' : ℝ, ∀ κ : ℝ, 0 < κ → ∃ κ₁ : ℝ, 0 < κ₁ ∧ ∀ pr b : ℂ → ℂ,
      ContDiffOn ℝ ∞ pr (closedBall 0 1 \ (Γ₀ : Set ℂ)) →
      ContDiffOn ℝ ∞ b (closedBall 0 1 \ (Γ₀ : Set ℂ)) →
      (∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ‖pr z - z‖ ≤ κ₁ * cylWeight Γ₀ z ∧
        ‖fderiv ℝ pr z - ContinuousLinearMap.id ℝ ℂ‖ ≤ κ₁ ∧
        ‖b z‖ ≤ κ₁ * cylWeight Γ₀ z ^ β ∧
        cylWeight Γ₀ z * ‖fderiv ℝ b z‖ ≤ κ₁ * cylWeight Γ₀ z ^ β) →
      (∀ k, 1 ≤ k → k ≤ 3 → ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
        cylWeight Γ₀ z ^ k * ‖iteratedFDeriv ℝ k pr z‖ ≤ K * cylWeight Γ₀ z ∧
        cylWeight Γ₀ z ^ k * ‖iteratedFDeriv ℝ k b z‖ ≤ K) →
      (∀ t : ℝ, ‖pr (ccwLoop 1 t)‖ = 1 ∧ (b (ccwLoop 1 t)).im = 0) →
      ∃ v : ℂ → ℂ, ContDiffOn ℝ ∞ v (Γ₀ : Set ℂ)ᶜ ∧ (∀ t : ℝ, (v (ccwLoop 1 t)).im = 0) ∧
        BijOn pr (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) ∧
        (∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), Function.Bijective (fderiv ℝ pr z) ∧
          v (pr z) = b z) ∧
        ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ‖v z‖ ≤ κ * cylWeight Γ₀ z ^ β ∧
          cylWeight Γ₀ z * ‖iteratedFDeriv ℝ 1 v z‖ ≤ κ * cylWeight Γ₀ z ^ β ∧
          cylWeight Γ₀ z ^ 3 * ‖iteratedFDeriv ℝ 3 v z‖ ≤ K' :=
  exists_section_of_close_param_aux Γ₀ hΓ₀ β hβ K
