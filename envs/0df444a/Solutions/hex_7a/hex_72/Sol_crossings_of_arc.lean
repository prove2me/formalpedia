-- Prove2me | solution 1 for crossings_of_arc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:26:33.311151+00:00
-- url     : https://prove2.me/submissions/0412c483-4648-429e-a554-739f5de0c6fb

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_77.hex_e7.Thm_finiteDimensional_ker_of_isCompactOperator
public import Theorems.hex_44.hex_fb.Thm_norm_exp_mul_I_sub_sq
public import Theorems.hex_cc.hex_bc.Thm_IsAdmissiblePath_hasDerivWithinAt
public import Theorems.hex_86.hex_38.Thm_IsAdmissiblePath_continuousOn_generator
public import Theorems.hex_2b.hex_78.Thm_IsAdmissiblePath_isCompactOperator
public import Theorems.hex_7d.hex_c5.Thm_exists_finite_approx_path_gen
public import Theorems.hex_07.hex_b0.Thm_norm_isometry_apply
public import Theorems.hex_8b.hex_1d.Thm_inner_compress_gen
public import Theorems.hex_60.hex_79.Thm_compress_gen_isSelfAdjoint
public import Theorems.hex_d7.hex_f7.Thm_norm_sub_smul_le_of_approx
public import Theorems.hex_16.hex_15.Thm_apply_ne_zero_of_approx
public import Theorems.hex_a1.hex_4b.Thm_crossingMult_eq_finrank
public import Theorems.hex_ff.hex_71.Thm_norm_exp_mul_I_sub_le
public import Theorems.hex_b3.hex_2d.Thm_exp_mul_I_ne_one
public import Theorems.hex_bf.hex_a0.Thm_exists_sep_radius_Ioo
public import Theorems.hex_23.hex_be.Thm_crossingMult_eq_zero_of_injective
public import Theorems.hex_68.hex_95.Thm_exists_uniform_lower_bound
public import Theorems.hex_d4.hex_ae.Thm_exists_lower_bound_of_injective
public import Theorems.hex_54.hex_24.Thm_finrank_le_of_gap
public import Theorems.hex_c7.hex_7d.Thm_norm_sub_smul_le_of_mem_span_eigen
public import Theorems.hex_af.hex_c4.Thm_crossings_in_window_le
public import Theorems.hex_eb.hex_37.Thm_crossings_of_arc_finiteDim
public import Theorems.hex_03.hex_de.Thm_finite_crossing_times
public import Theorems.hex_2d.hex_7a.Thm_exists_window_data

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Module Set Metric Filter Topology Complex MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
set_option maxHeartbeats 1600000
theorem _root_.solution {b : ℝ} {U : ℝ → E →L[ℂ] E} (hU : IsAdmissiblePath b U)
    {a b₁ α : ℝ} (ha : 0 < a) (hab : a < b₁) (hb₁ : b₁ ≤ b) (hα0 : 0 < α)
    (hα : α < 2 * Real.pi)
    (hgap : ∀ θ ∈ Ico α (2 * Real.pi), ∀ x : E, U a x = exp (θ * I) • x → x = 0)
    (hend : ∀ x : E, U b₁ x = exp (α * I) • x → x = 0)
    {m : ℕ} (u : Fin m → E) (hu : Orthonormal ℂ u) (θ : Fin m → ℝ)
    (hθ : ∀ j, θ j ∈ Ioo α (2 * Real.pi)) (heig : ∀ j, U b₁ (u j) = exp (θ j * I) • u j) :
    (m : ℕ∞) ≤ crossingCount U α (Ioo a b₁) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp
  have hpi := Real.pi_pos
  have hb0 : 0 ≤ b := hU.pos.le
  have hab' : Icc a b₁ ⊆ Icc 0 b := Icc_subset_Icc ha.le hb₁
  have hab'' : Ioo a b₁ ⊆ Ioo 0 b := Ioo_subset_Ioo ha.le hb₁
  set L := generator U b with hLdef
  have heα : exp (α * I) ≠ 1 := exp_mul_I_ne_one hα0 hα
  have hUc : ContinuousOn U (Icc 0 b) := hU.contDiff.continuousOn
  -- the crossing times of `U` in `(a, b₁)`
  set C := {t ∈ Ioo 0 b | ∃ x : E, x ≠ 0 ∧ U t x = exp (α * I) • x} with hC
  have hCfin : C.Finite := finite_crossing_times hU hα0 hα
  set s : Finset ℝ := hCfin.toFinset.filter (fun t => t ∈ Ioo a b₁) with hsdef
  have hs_sub : ↑s ⊆ Ioo a b₁ := fun t ht => (Finset.mem_filter.1 ht).2
  have hs_mem : ∀ t ∈ Ioo a b₁, (∃ x : E, x ≠ 0 ∧ U t x = exp (α * I) • x) → t ∈ s :=
    fun t ht hx => Finset.mem_filter.2 ⟨hCfin.mem_toFinset.2 ⟨hab'' ht, hx⟩, ht⟩
  set K₀ : ℝ → Submodule ℂ E :=
    fun t => LinearMap.ker ((U t - exp (α * I) • (1 : E →L[ℂ] E) : E →L[ℂ] E) : E →ₗ[ℂ] E)
    with hK₀def
  have hK₀fin : ∀ t ∈ Icc 0 b, FiniteDimensional ℂ (K₀ t) := fun t ht =>
    finiteDimensional_ker_of_isCompactOperator (hU.isCompactOperator ht) heα
  -- windows around the crossing times
  obtain ⟨h₀, hh₀, hwin₀, hsep⟩ := exists_sep_radius_Ioo hs_sub
  have hwin : ∀ t ∈ s, Icc (t - h₀) (t + h₀) ⊆ Ioo 0 b := fun t ht => (hwin₀ t ht).trans hab''
  have hdata : ∀ t ∈ s, ∃ r > 0, r ≤ h₀ ∧ ∃ δ > 0, δ ≤ Real.pi ∧ ∃ c > 0, ∃ g > 0,
      (∀ u ∈ Icc (t - r) (t + r), ∀ x, c * ‖x‖ ≤ ‖(U u - exp ((α + δ : ℝ) * I) • 1) x‖) ∧
      (∀ x, U (t - r) x = exp (α * I) • x → x = 0) ∧
      (∀ x, U (t + r) x = exp (α * I) • x → x = 0) ∧
      (∀ x ∈ (K₀ t)ᗮ, g * ‖x‖ ≤ ‖(U t - exp (α * I) • 1) x‖) ∧
      ‖exp (δ * I) - 1‖ ≤ g / 8 ∧ ‖U (t + r) - U t‖ ≤ g / 4 := by
    intro t ht
    haveI := hK₀fin t (Ioo_subset_Icc_self (hab'' (hs_sub ht)))
    exact exists_window_data hU heα hh₀ (hwin t ht) hCfin
  choose! r hr0 hrh₀ δ hδ0 hδπ c hc g hg hW2 hncl hncr hgapt hδg hUr using hdata
  -- outside the windows, `U - e^{iα}` is uniformly bounded below
  set Kout : Set ℝ := Icc a b₁ \ ⋃ t ∈ s, Ioo (t - r t) (t + r t) with hKout
  have hKout_cpt : IsCompact Kout :=
    isCompact_Icc.diff (isOpen_biUnion fun t _ => isOpen_Ioo)
  have hKout_sub : Kout ⊆ Icc 0 b := fun p hp => hab' hp.1
  have hKout_nc : ∀ p ∈ Kout, ∀ x, U p x = exp (α * I) • x → x = 0 := by
    intro p hp x hx
    obtain ⟨hpI, hpw⟩ := hp
    rcases eq_or_lt_of_le hpI.1 with hpa | hpa
    · subst hpa
      exact hgap α ⟨le_rfl, hα⟩ x hx
    rcases eq_or_lt_of_le hpI.2 with hpb | hpb
    · subst hpb
      exact hend x hx
    by_contra hx0
    have hps := hs_mem p ⟨hpa, hpb⟩ ⟨x, hx0, hx⟩
    exact hpw (mem_biUnion hps ⟨by linarith [hr0 p hps], by linarith [hr0 p hps]⟩)
  obtain ⟨c₃, hc₃, hbd₃⟩ := exists_uniform_lower_bound hKout_cpt
    (T := fun p => U p - exp (α * I) • 1)
    ((hUc.mono hKout_sub).sub continuousOn_const)
    (fun p hp => exists_lower_bound_of_injective
      (hU.isCompactOperator (hKout_sub hp)) heα (hKout_nc p hp))
  -- the arc at the final time `b₁`
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm0⟩, Finset.mem_univ _⟩
  set θmin := Finset.univ.inf' hne θ with hθmin
  set θmax := Finset.univ.sup' hne θ with hθmax
  have hθmin_le : ∀ j, θmin ≤ θ j := fun j => Finset.inf'_le _ (Finset.mem_univ j)
  have hθmax_ge : ∀ j, θ j ≤ θmax := fun j => Finset.le_sup' _ (Finset.mem_univ j)
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_inf' hne θ
  obtain ⟨j₁, -, hj₁⟩ := Finset.exists_mem_eq_sup' hne θ
  have hθmin_gt : α < θmin := lt_of_lt_of_le (hθ j₀).1 (le_of_eq hj₀.symm)
  have hθmax_lt : θmax < 2 * Real.pi := lt_of_le_of_lt (le_of_eq hj₁) (hθ j₁).2
  have hθle : θmin ≤ θmax := (hθmin_le j₀).trans (hθmax_ge j₀)
  set μ := min (θmin - α) (2 * Real.pi - θmax) / 2 with hμ
  have hμ0 : 0 < μ := by
    have : 0 < min (θmin - α) (2 * Real.pi - θmax) := lt_min (by linarith) (by linarith)
    positivity
  have hμ1 : 2 * μ ≤ θmin - α := by
    have := min_le_left (θmin - α) (2 * Real.pi - θmax); linarith
  have hμ2 : 2 * μ ≤ 2 * Real.pi - θmax := by
    have := min_le_right (θmin - α) (2 * Real.pi - θmax); linarith
  set γ := (θmin + θmax) / 2 with hγ
  set w₀ := (θmax - θmin) / 2 with hw₀
  set w := w₀ + μ with hw
  set q := 2 * Real.pi - μ with hq
  have hw₀0 : 0 ≤ w₀ := by rw [hw₀]; linarith
  have hw₀π : w₀ ≤ Real.pi := by rw [hw₀]; linarith
  have hwπ : w ≤ Real.pi := by rw [hw, hw₀]; linarith
  have hαγ : α < γ - w := by rw [hγ, hw, hw₀]; linarith
  have hγq : γ + w ≤ q := by rw [hγ, hw, hw₀, hq]; linarith
  have hq2 : q < 2 * Real.pi := by rw [hq]; linarith
  set M := ‖exp (w₀ * I) - 1‖ with hM
  have hM0 : 0 ≤ M := norm_nonneg _
  have hMj : ∀ j, ‖exp (θ j * I) - exp (γ * I)‖ ≤ M := fun j =>
    norm_exp_mul_I_sub_le (by rw [abs_le]; constructor <;> linarith [hθmin_le j, hθmax_ge j])
      hw₀π
  have hUspan : ∀ y ∈ Submodule.span ℂ (Set.range u), ‖(U b₁ - exp (γ * I) • 1) y‖ ≤ M * ‖y‖ :=
    fun y hy => norm_sub_smul_le_of_mem_span_eigen hu (U b₁) _ heig _ hM0 hMj hy
  set ρ₀ := Real.sqrt (2 - 2 * Real.cos w) with hρ₀
  have hMρ : M < ρ₀ := by
    have hcos : Real.cos w < Real.cos w₀ :=
      Real.cos_lt_cos_of_nonneg_of_le_pi hw₀0 hwπ (by rw [hw]; linarith)
    have hM2 : M ^ 2 = 2 - 2 * Real.cos w₀ := by
      rw [hM, show (exp (w₀ * I) - 1) = exp (w₀ * I) - exp ((0 : ℝ) * I) by simp,
        norm_exp_mul_I_sub_sq, sub_zero]
    rw [hρ₀, ← Real.sqrt_sq hM0, hM2]
    exact Real.sqrt_lt_sqrt (by nlinarith [Real.cos_le_one w₀]) (by linarith)
  -- `U(a) - e^{iθ}` is uniformly bounded below for `θ ∈ [α, q]`
  obtain ⟨c₄, hc₄, hbd₄⟩ := exists_uniform_lower_bound (isCompact_Icc : IsCompact (Icc α q))
    (T := fun θ' : ℝ => U a - exp (θ' * I) • 1)
    (by fun_prop)
    (fun θ' hθ' => exists_lower_bound_of_injective
      (hU.isCompactOperator ⟨ha.le, hab.le.trans hb₁⟩)
      (exp_mul_I_ne_one (by linarith [hθ'.1]) (by linarith [hθ'.2]))
      (hgap θ' ⟨hθ'.1, by linarith [hθ'.2]⟩))
  -- the approximation error
  have hε : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < c₃ ∧ ε < c₄ ∧ ε < ρ₀ - M ∧
      ∀ t ∈ s, ε < c t ∧ ε < g t / 4 := by
    have h1 : ∀ᶠ ε in 𝓝 (0 : ℝ), ε < c₃ ∧ ε < c₄ ∧ ε < ρ₀ - M :=
      (eventually_lt_nhds hc₃).and ((eventually_lt_nhds hc₄).and
        (eventually_lt_nhds (by linarith)))
    have h2 : ∀ t ∈ s, ∀ᶠ ε in 𝓝 (0 : ℝ), ε < c t ∧ ε < g t / 4 := fun t ht =>
      (eventually_lt_nhds (hc t ht)).and (eventually_lt_nhds (by linarith [hg t ht]))
    filter_upwards [nhdsWithin_le_nhds (h1.and ((Filter.eventually_all_finset s).2 h2))]
      with ε hε
    exact ⟨hε.1.1, hε.1.2.1, hε.1.2.2, hε.2⟩
  obtain ⟨ε, ⟨hεc₃, hεc₄, hερ, hεs⟩, hεpos⟩ := (hε.and eventually_mem_nhdsWithin).exists
  -- the finite-dimensional approximation
  set X₀ : Submodule ℂ E := Submodule.span ℂ (Set.range u) with hX₀
  haveI : FiniteDimensional ℂ X₀ := FiniteDimensional.span_of_finite ℂ (Set.finite_range u)
  obtain ⟨F, _, _, _, ι, π, V, hadj, hπι, hX, hV0, hVu, hVd, hcl⟩ :=
    exists_finite_approx_path_gen hb0 hU.start hU.unitary hU.hasDerivWithinAt
      hU.continuousOn_generator hU.posTraceClass X₀ (show (0 : ℝ) < ε from hεpos)
  have hιinj : Function.Injective ι := fun x y hxy => by
    have := congrArg π hxy; rwa [hπι, hπι] at this
  have hVc : ContinuousOn V (Icc 0 b) := fun t ht => (hVd t ht).continuousWithinAt
  have hVd' : ∀ t ∈ Ico 0 b, HasDerivWithinAt V (I • (V t * (π ∘L L t ∘L ι))) (Ici t) t :=
    fun t ht => (hVd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))
  have hAs : ∀ t ∈ Ico 0 b, IsSelfAdjoint (π ∘L L t ∘L ι) := fun t ht =>
    compress_gen_isSelfAdjoint hadj (hU.posTraceClass t (Ico_subset_Icc_self ht)).1.isSelfAdjoint
  have hApos : ∀ t ∈ Icc 0 b, ∀ x, 0 ≤ RCLike.re ⟪x, (π ∘L L t ∘L ι) x⟫_ℂ := fun t ht x => by
    rw [inner_compress_gen hadj]
    exact (hU.posTraceClass t ht).1.re_inner_nonneg_right _
  have hAsp : ∀ t ∈ Ioc 0 b, ∀ x, x ≠ 0 → 0 < RCLike.re ⟪x, (π ∘L L t ∘L ι) x⟫_ℂ :=
    fun t ht x hx => by
      rw [inner_compress_gen hadj]
      exact hU.strictPos t ht (ι x) fun h => hx (hιinj (h.trans (map_zero ι).symm))
  -- global count for `V`
  set YV : Submodule ℂ F := X₀.comap (ι : F →ₗ[ℂ] E) with hYV
  have hYVrank : finrank ℂ X₀ ≤ finrank ℂ YV := by
    let f : X₀ →ₗ[ℂ] YV :=
      { toFun := fun v => ⟨π v, by
          show ι (π v) ∈ X₀
          rw [hX v v.2]; exact v.2⟩
        map_add' := fun v w => by ext; simp
        map_smul' := fun a v => by ext; simp }
    refine LinearMap.finrank_le_finrank_of_injective (f := f) fun v w hvw => ?_
    have h1 : π v = π w := congrArg Subtype.val hvw
    have h2 := congrArg ι h1
    rw [hX v v.2, hX w w.2] at h2
    exact Subtype.ext h2
  have hX₀rank : finrank ℂ X₀ = m := by
    rw [hX₀, finrank_span_eq_card hu.linearIndependent, Fintype.card_fin]
  have hYVbd : ∀ y ∈ YV, ‖(V b₁ - exp (γ * I) • 1) y‖ ≤ (M + ε) * ‖y‖ := by
    intro y hy
    have h1 := (norm_sub_smul_le_of_approx hadj hπι (V b₁) (U b₁)
      (hcl b₁ ⟨hab.le.trans' ha.le, hb₁⟩) (exp (γ * I)) y).2
    have h2 := hUspan (ι y) hy
    rw [norm_isometry_apply hadj hπι] at h2
    calc ‖(V b₁ - exp (γ * I) • 1) y‖ ≤ ‖(U b₁ - exp (γ * I) • 1) (ι y)‖ + ε * ‖y‖ := h1
      _ ≤ M * ‖y‖ + ε * ‖y‖ := by gcongr
      _ = (M + ε) * ‖y‖ := by ring
  have hρ : (M + ε) ^ 2 < 2 - 2 * Real.cos w := by
    have h0 : 0 ≤ 2 - 2 * Real.cos w := by nlinarith [Real.cos_le_one w]
    have : M + ε < ρ₀ := by linarith
    calc (M + ε) ^ 2 < ρ₀ ^ 2 :=
          pow_lt_pow_left₀ this (add_nonneg hM0 (le_of_lt hεpos)) two_ne_zero
      _ = 2 - 2 * Real.cos w := Real.sq_sqrt h0
  have hgapV : ∀ θ' ∈ Icc α q, ∀ y, y ≠ 0 → (V a - exp (θ' * I) • 1) y ≠ 0 :=
    fun θ' hθ' y hy => apply_ne_zero_of_approx hadj hπι (V a) (U a)
      (hcl a ⟨ha.le, hab.le.trans hb₁⟩) hεc₄ (hbd₄ θ' hθ') y hy
  obtain ⟨S, hS, hScount⟩ := crossings_of_arc_finiteDim (n := finrank ℂ F) rfl hb0 hVu hV0 hVc
    hVd' hAs hApos ha.le hab hb₁ hαγ hγq (by positivity) hgapV YV hYVbd hρ
  -- every crossing of `V` lies in one of the windows
  set St : ℝ → Finset ℝ := fun t => S.filter (fun t' => t' ∈ Ioo (t - r t) (t + r t))
    with hSt
  have hSsub : ∀ t' ∈ S, crossingMult V α t' ≠ 0 → t' ∈ s.biUnion St := by
    intro t' ht' hne
    by_contra hnot
    apply hne
    refine crossingMult_eq_zero_of_injective fun y hy => ?_
    have hK : t' ∈ Kout := by
      refine ⟨Ioo_subset_Icc_self (hS ht'), fun hmem => hnot ?_⟩
      obtain ⟨t, ht, htt'⟩ := mem_iUnion₂.1 hmem
      exact Finset.mem_biUnion.2 ⟨t, ht, Finset.mem_filter.2 ⟨ht', htt'⟩⟩
    exact apply_ne_zero_of_approx hadj hπι (V t') (U t') (hcl t' (hKout_sub hK)) hεc₃
      (hbd₃ t' hK) y hy
  have hdisj : (s : Set ℝ).PairwiseDisjoint St := by
    intro t ht t' ht' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro u hu hu'
    have h1 := (Finset.mem_filter.1 hu).2
    have h2 := (Finset.mem_filter.1 hu').2
    have h3 := hsep t ht t' ht' hne
    have h4 := hrh₀ t ht
    have h5 := hrh₀ t' ht'
    have h6 : |t - u| < r t := abs_sub_lt_iff.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
    have h7 : |u - t'| < r t' := abs_sub_lt_iff.2 ⟨by linarith [h2.2], by linarith [h2.1]⟩
    have h8 := abs_sub_le t u t'
    linarith
  -- in each window, the crossings of `V` are bounded by the multiplicity of `U`
  have hwinbd : ∀ t ∈ s, ∑ t' ∈ St t, crossingMult V α t' ≤ crossingMult U α t := by
    intro t ht
    have htI : t ∈ Ioo 0 b := hab'' (hs_sub ht)
    have htIcc := Ioo_subset_Icc_self htI
    haveI := hK₀fin t htIcc
    have hw' : Icc (t - r t) (t + r t) ⊆ Icc 0 b :=
      (Icc_subset_Icc (by linarith [hrh₀ t ht]) (by linarith [hrh₀ t ht])).trans
        ((hwin t ht).trans Ioo_subset_Icc_self)
    have hw'' : Icc (t - r t) (t + r t) ⊆ Ioo 0 b :=
      (Icc_subset_Icc (by linarith [hrh₀ t ht]) (by linarith [hrh₀ t ht])).trans (hwin t ht)
    have hle : t - r t ≤ t + r t := by linarith [hr0 t ht]
    obtain ⟨Y, hYc, hYb⟩ := crossings_in_window_le (n := finrank ℂ F) rfl hle
      (fun u hu => hVu u (hw' hu)) (hVc.mono hw')
      (fun u hu => hVd' u ⟨(hw' (Ico_subset_Icc_self hu)).1,
        lt_of_lt_of_le hu.2 (hw' ⟨hle, le_rfl⟩).2⟩)
      (fun u hu => hAs u ⟨(hw' (Ico_subset_Icc_self hu)).1,
        lt_of_lt_of_le hu.2 (hw' ⟨hle, le_rfl⟩).2⟩)
      (fun u hu x hx => hAsp u ⟨(hw'' (Ico_subset_Icc_self hu)).1,
        (hw' (Ico_subset_Icc_self hu)).2⟩ x hx)
      (hδ0 t ht) (hδπ t ht)
      (fun u hu y hy => apply_ne_zero_of_approx hadj hπι (V u) (U u) (hcl u (hw' hu))
        (hεs t ht).1 (hW2 t ht u hu) y hy)
      (St t) (fun u hu => Ioo_subset_Ico_self (Finset.mem_filter.1 hu).2)
    -- transfer to `U`
    set Z : Submodule ℂ E := Y.map (ι : F →ₗ[ℂ] E) with hZ
    have hZrank : finrank ℂ Z = finrank ℂ Y :=
      (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hιinj Y)).symm
    have hZbd : ∀ z ∈ Z, z ≠ 0 → ‖(U t - exp (α * I) • 1) z‖ < g t * ‖z‖ := by
      rintro z ⟨y, hy, rfl⟩ hz
      have hy0 : y ≠ 0 := fun h => hz (by simp [h])
      have hny : 0 < ‖y‖ := norm_pos_iff.2 hy0
      have h1 := (norm_sub_smul_le_of_approx hadj hπι (V (t + r t)) (U (t + r t))
        (hcl _ (hw' ⟨hle, le_rfl⟩)) (exp (α * I)) y).1
      have h2 := hYb y hy
      have h3 : (U t - exp (α * I) • 1) (ι y) =
          (U (t + r t) - exp (α * I) • 1) (ι y) - (U (t + r t) - U t) (ι y) := by
        simp only [ContinuousLinearMap.sub_apply]; abel
      have h4 : ‖(U (t + r t) - U t) (ι y)‖ ≤ g t / 4 * ‖y‖ := by
        refine ((U (t + r t) - U t).le_opNorm _).trans ?_
        rw [norm_isometry_apply hadj hπι]
        exact mul_le_mul_of_nonneg_right (hUr t ht) (norm_nonneg _)
      have h5 := hδg t ht
      have h6 := (hεs t ht).2
      change ‖(U t - exp (α * I) • 1) (ι y)‖ < g t * ‖ι y‖
      rw [h3, norm_isometry_apply hadj hπι]
      calc ‖(U (t + r t) - exp (α * I) • 1) (ι y) - (U (t + r t) - U t) (ι y)‖
          ≤ ‖(U (t + r t) - exp (α * I) • 1) (ι y)‖ + ‖(U (t + r t) - U t) (ι y)‖ :=
            norm_sub_le _ _
        _ ≤ (‖exp (δ t * I) - 1‖ * ‖y‖ + ε * ‖y‖) + g t / 4 * ‖y‖ := by linarith
        _ < g t * ‖y‖ := by nlinarith [hg t ht]
    have hfr := finrank_le_of_gap (K₀ t) (hgapt t ht) Z hZbd
    calc ∑ t' ∈ St t, crossingMult V α t' ≤ (finrank ℂ Y : ℕ∞) := hYc
      _ = (finrank ℂ Z : ℕ∞) := by rw [hZrank]
      _ ≤ (finrank ℂ (K₀ t) : ℕ∞) := by exact_mod_cast hfr
      _ = crossingMult U α t := crossingMult_eq_finrank.symm
  calc (m : ℕ∞) = (finrank ℂ X₀ : ℕ∞) := by rw [hX₀rank]
    _ ≤ (finrank ℂ YV : ℕ∞) := by exact_mod_cast hYVrank
    _ ≤ ∑ t' ∈ S, crossingMult V α t' := hScount
    _ ≤ ∑ t' ∈ s.biUnion St, crossingMult V α t' := Finset.sum_le_sum_of_ne_zero hSsub
    _ = ∑ t ∈ s, ∑ t' ∈ St t, crossingMult V α t' := Finset.sum_biUnion hdisj
    _ ≤ ∑ t ∈ s, crossingMult U α t := Finset.sum_le_sum hwinbd
    _ ≤ crossingCount U α (Ioo a b₁) := le_iSup₂_of_le s hs_sub le_rfl
