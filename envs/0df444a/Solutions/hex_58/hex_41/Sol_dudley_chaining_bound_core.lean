-- Prove2me | solution 1 for dudley_chaining_bound_core
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:08:52.078304+00:00
-- url     : https://prove2.me/submissions/e372742b-9631-40ca-8395-6b8b2ba82045

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Definitions.hex_8e.hex_5b.Def_SLT_Chaining
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_6b.hex_52.Def_SLT_SeparableSpaceSup
import Definitions.hex_cb.hex_11.Def_SLT_Dudley
import Theorems.hex_b4.hex_5d.Thm_IsSubGaussianProcess_mono
import Theorems.hex_c9.hex_85.Thm_IsSubGaussianProcess_symm
import Theorems.hex_f5.hex_38.Thm_P2M_biSup_eq_sup__of_finset_a11ea021ce68
import Theorems.hex_1f.hex_9f.Thm_P2M_subGaussian_finite_max_bound__0242d9f0bf00
import Theorems.hex_4b.hex_bf.Thm_dist_transitiveProj_consecutive
import Theorems.hex_3c.hex_f8.Thm_expected_max_subGaussian
import Theorems.hex_33.hex_bf.Thm_sqrtEntropy_nonneg
import Theorems.hex_0c.hex_f9.Thm_sqrt_log_card_le_sqrtEntropy_of_card_le
import Theorems.hex_dc.hex_da.Thm_transitiveProj_mem_nets
import Theorems.hex_14.hex_c2.Thm_transitiveProj_of_le
import Theorems.hex_03.hex_ec.Thm_transitiveProj_of_lt
import Theorems.hex_d4.hex_b6.Thm_transitiveProj_self


set_option autoImplicit false
open Set Metric Real MeasureTheory ProbabilityTheory TopologicalSpace
open scoped BigOperators ENNReal
noncomputable section
universe u v
variable {Ω : Type u} [MeasurableSpace Ω]
variable {A : Type v} [PseudoMetricSpace A]
set_option maxHeartbeats 400000
theorem _root_.solution {Ω : Type u} [MeasurableSpace Ω] {A : Type v} [PseudoMetricSpace A]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : A → Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hX : IsSubGaussianProcess μ X σ)
    {s : Set A} (hs : TotallyBounded s)
    {D : ℝ} (hD : 0 < D) (hdiam : Metric.diam s ≤ D)
    (K : ℕ) (hK : 1 ≤ K)
    (hX_meas : ∀ t, Measurable (X t))
    (hX_int : ∀ t s : A, Integrable (fun ω => X t ω - X s ω) μ)
    (hX_centered : ∀ t s : A, ∫ ω, (X t ω - X s ω) ∂μ = 0)
    (hX_int_exp : ∀ t s : A, ∀ l : ℝ, Integrable (fun ω => Real.exp (l * (X t ω - X s ω))) μ)
    (dn : DyadicNets s D)
    (hcard_bound : ∀ k, (dn.nets k).card ≤ (coveringNumber (dyadicScale D (k + 1)) s).untop
        (ne_top_of_lt (coveringNumber_lt_top_of_totallyBounded (dyadicScale_pos hD (k + 1)) hs)))
    (hnet_nonempty : ∀ k, (dn.nets k).Nonempty)
    (t₀ : A) :
    ∫ ω, (dn.nets K).sup' (hnet_nonempty K) (fun u => X u ω - X t₀ ω) ∂μ ≤
        (6 * Real.sqrt 2) * σ * dyadicRHS_real s D (K + 1) := by
  classical

  -- ===== DEFINE CHAINING COMPONENTS =====
  -- Define the finite supremum functions
  -- SBase: sup over level-0 net
  let SBase_fin : Ω → ℝ := fun ω =>
    (dn.nets 0).sup' (hnet_nonempty 0) (fun u => X u ω - X t₀ ω)

  -- For increments, define edge sets: pairs (u, v) with u ∈ net_k, v ∈ net_{k+1}
  let edges : ℕ → Finset (A × A) := fun k =>
    (dn.nets k).product (dn.nets (k + 1))

  have h_edges_nonempty : ∀ k, (edges k).Nonempty := fun k =>
    (hnet_nonempty k).product (hnet_nonempty (k + 1))

  -- SΔ_fin k: sup over edge pairs at level k
  let SΔ_fin : ℕ → Ω → ℝ := fun k ω =>
    (edges k).sup' (h_edges_nonempty k) (fun p => X p.2 ω - X p.1 ω)

  -- Transitive projection: gives dist ≤ εₖ and |pairs| ≤ |nets_{k+1}|
  let transProj : ℕ → A → A := fun k u => transitiveProj dn hnet_nonempty K k u

  -- Chaining pairs: uniquely determined by second component
  let chaining_pairs_trans : ℕ → Set (A × A) := fun k =>
    { p | ∃ u ∈ dn.nets K, p.1 = transProj k u ∧ p.2 = transProj (k + 1) u }

  -- Transitive chaining pairs form a subset of edges k (for finiteness)
  have h_chain_trans_subset : ∀ k, k < K → chaining_pairs_trans k ⊆ ↑(edges k) := by
    intro k hk p ⟨u, hu, hp1, hp2⟩
    apply Finset.mem_coe.mpr
    apply Finset.mem_product.mpr
    constructor
    · simp only [transProj] at hp1
      rw [hp1]
      exact transitiveProj_mem_nets dn hnet_nonempty K k hk u
    · simp only [transProj] at hp2
      rw [hp2]
      by_cases hk1 : k + 1 < K
      · exact transitiveProj_mem_nets dn hnet_nonempty K (k + 1) hk1 u
      · push Not at hk1
        have hk1_eq : k + 1 = K := by omega
        rw [hk1_eq, transitiveProj_self]
        exact hu

  -- Transitive chaining pairs is finite (subset of finite edges k for k < K)
  have h_chain_trans_finite : ∀ k, (chaining_pairs_trans k).Finite := by
    intro k
    by_cases hk : k < K
    · exact Set.Finite.subset (Finset.finite_toSet (edges k)) (h_chain_trans_subset k hk)
    · -- When k ≥ K, both transProj k u = u and transProj (k+1) u = u
      -- So chaining_pairs_trans k ⊆ {(u, u) : u ∈ nets K} ⊆ (nets K) × (nets K)
      push Not at hk
      apply Set.Finite.subset ((dn.nets K).finite_toSet.prod (dn.nets K).finite_toSet)
      intro p ⟨u, hu, hp1, hp2⟩
      simp only [Set.mem_prod, Finset.mem_coe, transProj] at hp1 hp2 ⊢
      constructor
      · rw [hp1, transitiveProj_of_le dn hnet_nonempty K k hk]; exact hu
      · rw [hp2, transitiveProj_of_le dn hnet_nonempty K (k + 1) (by omega)]; exact hu

  -- Transitive chaining pairs is nonempty (project any element of nets_K)
  have h_chain_trans_nonempty : ∀ k, (chaining_pairs_trans k).Nonempty := fun k =>
    let ⟨u, hu⟩ := hnet_nonempty K
    ⟨(transProj k u, transProj (k + 1) u), u, hu, rfl, rfl⟩

  -- ===== DISTANCE AND CARDINALITY BOUNDS =====
  -- Distance bound: dist ≤ εₖ (sharp, via dist_transitiveProj_consecutive)
  have h_chain_trans_dist : ∀ k, k < K → ∀ (p : A × A), p ∈ chaining_pairs_trans k →
      dist p.1 p.2 ≤ dyadicScale D k := by
    intro k hk p ⟨u, hu, hp1, hp2⟩
    calc dist p.1 p.2 = dist (transProj k u) (transProj (k + 1) u) := congrArg₂ dist hp1 hp2
      _ ≤ dyadicScale D k := dist_transitiveProj_consecutive dn hnet_nonempty K k hk u hu

  -- SΔ_trans k: sup over transitive chaining pairs (matches pathwise decomposition)
  let SΔ_trans : ℕ → Ω → ℝ := fun k ω =>
    (h_chain_trans_finite k).toFinset.sup' (by
      rw [Set.Finite.toFinset_nonempty]
      exact h_chain_trans_nonempty k) (fun p => X p.2 ω - X p.1 ω)

  -- SΔ_trans k ≤ SΔ_fin k (transitive pairs ⊆ edges k for k < K)
  have h_SΔ_trans_le_fin : ∀ k, k < K → ∀ ω, SΔ_trans k ω ≤ SΔ_fin k ω := by
    intro k hk ω
    apply Finset.sup'_le
    intro p hp
    simp only [Set.Finite.mem_toFinset] at hp
    have hp' := h_chain_trans_subset k hk hp
    simp only [edges, Finset.mem_coe] at hp'
    exact Finset.le_sup' (fun q => X q.2 ω - X q.1 ω) hp'

  -- Cardinality bound: |pairs| ≤ |nets_{k+1}| (gives single sqrtE term)
  have h_chain_trans_card_le : ∀ k, k < K →
      (h_chain_trans_finite k).toFinset.card ≤ (dn.nets (k + 1)).card := by
    intro k hk
    -- Each pair (transProj k u, transProj (k+1) u) is determined by transProj (k+1) u
    -- because transProj k u = projectToNet k (transProj (k+1) u)
    -- So we map pairs to their second component, which lands in nets (k+1)
    let second : A × A → A := fun p => p.2
    have h_second_inj : Set.InjOn second (chaining_pairs_trans k) := by
      intro p1 hp1 p2 hp2 h_eq
      obtain ⟨u1, hu1, hp1_1, hp1_2⟩ := hp1
      obtain ⟨u2, hu2, hp2_1, hp2_2⟩ := hp2
      -- h_eq says p1.2 = p2.2, i.e., transProj (k+1) u1 = transProj (k+1) u2
      simp only [transProj] at hp1_1 hp1_2 hp2_1 hp2_2
      have h_snd_eq : transitiveProj dn hnet_nonempty K (k + 1) u1 =
          transitiveProj dn hnet_nonempty K (k + 1) u2 := by
        rw [← hp1_2, ← hp2_2]; exact h_eq
      -- Then transProj k u1 = projectToNet k (transProj (k+1) u1)
      --                    = projectToNet k (transProj (k+1) u2)
      --                    = transProj k u2
      have h_fst_eq : transitiveProj dn hnet_nonempty K k u1 =
          transitiveProj dn hnet_nonempty K k u2 := by
        rw [transitiveProj_of_lt dn hnet_nonempty K k hk,
            transitiveProj_of_lt dn hnet_nonempty K k hk, h_snd_eq]
      ext
      · rw [hp1_1, hp2_1, h_fst_eq]
      · rw [hp1_2, hp2_2, h_snd_eq]
    -- The image of pairs under `second` lands in nets (k+1)
    have h_image_subset : second '' (chaining_pairs_trans k) ⊆ ↑(dn.nets (k + 1)) := by
      intro v ⟨p, hp, hpv⟩
      obtain ⟨u, hu, _, hp2⟩ := hp
      simp only [transProj, second] at hpv hp2
      rw [← hpv, hp2]
      by_cases hk1 : k + 1 < K
      · exact transitiveProj_mem_nets dn hnet_nonempty K (k + 1) hk1 u
      · push Not at hk1
        have hk1_eq : k + 1 = K := by omega
        rw [hk1_eq, transitiveProj_self]
        exact hu
    -- Use injectivity to bound cardinality
    calc (h_chain_trans_finite k).toFinset.card
      _ = ((h_chain_trans_finite k).toFinset.image second).card := by
          rw [Finset.card_image_of_injOn]
          intro x hx y hy hxy
          exact h_second_inj ((h_chain_trans_finite k).mem_toFinset.mp hx)
            ((h_chain_trans_finite k).mem_toFinset.mp hy) hxy
      _ ≤ (dn.nets (k + 1)).card := by
          apply Finset.card_le_card
          intro v hv
          simp only [Finset.mem_image] at hv
          obtain ⟨p, hp, hpv⟩ := hv
          have hp' := (h_chain_trans_finite k).mem_toFinset.mp hp
          have := h_image_subset ⟨p, hp', hpv⟩
          simp only [Finset.mem_coe] at this
          exact this

  -- ===== INTEGRABILITY =====
  -- Helper: bound for finite sup in terms of sum of abs values
  have h_sup'_abs_bound : ∀ {T : Finset A} (hT : T.Nonempty) (f : A → ℝ),
      |T.sup' hT f| ≤ ∑ u ∈ T, |f u| := by
    intro T hT f
    rw [abs_le]
    have ⟨a₀, ha₀⟩ := hT
    constructor
    · -- Lower bound: -(∑ |f u|) ≤ sup' f
      calc -(∑ u ∈ T, |f u|)
        _ ≤ -|f a₀| := by
            apply neg_le_neg
            exact Finset.single_le_sum (f := fun u => |f u|) (fun _ _ => abs_nonneg _) ha₀
        _ ≤ f a₀ := neg_abs_le _
        _ ≤ T.sup' hT f := Finset.le_sup' f ha₀
    · -- Upper bound: sup' f ≤ ∑ |f u|
      apply Finset.sup'_le hT
      intro u hu
      calc f u ≤ |f u| := le_abs_self _
        _ ≤ ∑ v ∈ T, |f v| := Finset.single_le_sum (f := fun v => |f v|) (fun _ _ => abs_nonneg _) hu

  -- Similar bound for pairs
  have h_sup'_abs_bound_pair : ∀ {T : Finset (A × A)} (hT : T.Nonempty) (f : A × A → ℝ),
      |T.sup' hT f| ≤ ∑ p ∈ T, |f p| := by
    intro T hT f
    rw [abs_le]
    have ⟨a₀, ha₀⟩ := hT
    constructor
    · calc -(∑ p ∈ T, |f p|)
        _ ≤ -|f a₀| := by
            apply neg_le_neg
            exact Finset.single_le_sum (f := fun p => |f p|) (fun _ _ => abs_nonneg _) ha₀
        _ ≤ f a₀ := neg_abs_le _
        _ ≤ T.sup' hT f := Finset.le_sup' f ha₀
    · apply Finset.sup'_le hT
      intro p hp
      calc f p ≤ |f p| := le_abs_self _
        _ ≤ ∑ q ∈ T, |f q| := Finset.single_le_sum (f := fun q => |f q|) (fun _ _ => abs_nonneg _) hp

  have h_SBase_fin_int : Integrable SBase_fin μ := by
    have h_dom_int : Integrable (fun ω => ∑ u ∈ dn.nets 0, |X u ω - X t₀ ω|) μ :=
      integrable_finsetSum _ (fun u _ => (hX_int u t₀).abs)
    -- Measurability: via Finset.measurable_sup' with explicit application
    -- Define the function-valued form that Finset.measurable_sup' expects
    let SBase_fn : Ω → ℝ := (dn.nets 0).sup' (hnet_nonempty 0) (fun u ω => X u ω - X t₀ ω)
    have h_base_meas' : Measurable SBase_fn :=
      Finset.measurable_sup' (hnet_nonempty 0) (fun u _ => (hX_meas u).sub (hX_meas t₀))
    -- Show SBase_fin = SBase_fn pointwise using Finset.sup'_apply
    have h_eq : SBase_fin = SBase_fn := by
      ext ω
      simp only [SBase_fin, SBase_fn, Finset.sup'_apply]
    have h_base_meas : Measurable SBase_fin := h_eq ▸ h_base_meas'
    refine h_dom_int.mono' h_base_meas.aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs]
    exact h_sup'_abs_bound (hnet_nonempty 0) (fun u => X u ω - X t₀ ω)

  have h_SΔ_fin_int : ∀ k, Integrable (SΔ_fin k) μ := by
    intro k
    have h_dom_int : Integrable (fun ω => ∑ p ∈ edges k, |X p.2 ω - X p.1 ω|) μ :=
      integrable_finsetSum _ (fun p _ => (hX_int p.2 p.1).abs)
    -- Define the function-valued form
    let SΔ_fn : Ω → ℝ := (edges k).sup' (h_edges_nonempty k) (fun p ω => X p.2 ω - X p.1 ω)
    have h_incr_meas' : Measurable SΔ_fn :=
      Finset.measurable_sup' (h_edges_nonempty k) (fun p _ => (hX_meas p.2).sub (hX_meas p.1))
    -- Show SΔ_fin k = SΔ_fn pointwise
    have h_eq : SΔ_fin k = SΔ_fn := by
      ext ω
      simp only [SΔ_fin, SΔ_fn, Finset.sup'_apply]
    have h_incr_meas : Measurable (SΔ_fin k) := h_eq ▸ h_incr_meas'
    refine h_dom_int.mono' h_incr_meas.aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs]
    exact h_sup'_abs_bound_pair (h_edges_nonempty k) (fun p => X p.2 ω - X p.1 ω)

  -- ===== BASE LEVEL BOUNDS =====
  -- Diameter bound: diam(net_k) ≤ diam(s) ≤ D
  have h_netk_diam_bound : ∀ k, Metric.diam ((dn.nets k) : Set A) ≤ D := by
    intro k
    -- s is bounded (totally bounded implies bounded)
    have hs_bdd : Bornology.IsBounded s := hs.isBounded
    -- Net points are in s, so diam(net) ≤ diam(s) ≤ D
    calc Metric.diam ((dn.nets k) : Set A)
      _ ≤ Metric.diam s := Metric.diam_mono (dn.nets_subset k) hs_bdd
      _ ≤ D := hdiam

  -- Net cardinality ≥ 1 (from nonemptiness)
  have h_net_card_pos : ∀ k, 1 ≤ (dn.nets k).card :=
    fun k => Finset.Nonempty.card_pos (hnet_nonempty k)

  -- Base level integral bound: E[SBase_fin] ≤ C * σ * D * √(log |net_0|)
  have h_base_bound_card_ge_2 : (dn.nets 0).card ≥ 2 →
      ∃ C : ℝ, C > 0 ∧ C ≤ Real.sqrt 2 ∧ ∫ ω, SBase_fin ω ∂μ ≤ C * σ * D * Real.sqrt (Real.log (dn.nets 0).card) := by
    intro hcard
    -- Pick a base point u₀ from net_0 using the nonemptiness witness
    let u₀ := (hnet_nonempty 0).choose
    have hu₀_mem : u₀ ∈ dn.nets 0 := (hnet_nonempty 0).choose_spec
    -- Apply subGaussian_finite_max_bound' to get the bound structure
    -- The lemma internally uses C = √2, so the bound is: ∫ ... ≤ √2 * σ * D * √(log |T|)
    have hbound := subGaussian_finite_max_bound' hσ hX
      (dn.nets 0) hcard D hD (h_netk_diam_bound 0) hX_meas hX_int hX_int_exp
    obtain ⟨C, hC_pos, hC_le_sqrt2, hC_bound_all⟩ := hbound
    -- The existential now provides C ≤ √2 directly
    refine ⟨C, hC_pos, hC_le_sqrt2, ?_⟩
    -- For the sup' to biSup conversion, we work with the direct integral
    -- First establish the shifted sup' form
    let SBase_shifted : Ω → ℝ := fun ω =>
      (dn.nets 0).sup' (hnet_nonempty 0) (fun u => X u ω - X u₀ ω)
    -- Relate SBase_fin to SBase_shifted + constant
    have h_shift : ∀ ω, SBase_fin ω = SBase_shifted ω + (X u₀ ω - X t₀ ω) := by
      intro ω
      simp only [SBase_fin, SBase_shifted]
      -- sup_u (X u - X t₀) = sup_u ((X u - X u₀) + (X u₀ - X t₀))
      have h_rewrite : ∀ u, X u ω - X t₀ ω = (X u ω - X u₀ ω) + (X u₀ ω - X t₀ ω) := fun u => by ring
      have h_eq_fns : (fun u => X u ω - X t₀ ω) = (fun u => (X u ω - X u₀ ω) + (X u₀ ω - X t₀ ω)) :=
        funext h_rewrite
      rw [h_eq_fns]
      -- sup (f + c) = sup f + c for constant c
      -- Prove this manually using le_antisymm, sup'_le_iff, and le_sup'
      apply le_antisymm
      · -- (≤): sup' (f + c) ≤ sup' f + c
        rw [Finset.sup'_le_iff]
        intro b hb
        calc (X b ω - X u₀ ω) + (X u₀ ω - X t₀ ω)
          _ ≤ (dn.nets 0).sup' (hnet_nonempty 0) (fun u => X u ω - X u₀ ω) + (X u₀ ω - X t₀ ω) := by
              gcongr
              exact Finset.le_sup' (fun u => X u ω - X u₀ ω) hb
      · -- (≥): sup' f + c ≤ sup' (f + c)
        -- We show: for any u ∈ T, f u ≤ sup' (f + c) - c, hence sup' f ≤ sup' (f + c) - c
        rw [le_sub_iff_add_le.symm]
        rw [Finset.sup'_le_iff]
        intro b hb
        -- Need: X b ω - X u₀ ω ≤ sup' (f + c) - c
        have h1 : (X b ω - X u₀ ω) + (X u₀ ω - X t₀ ω) ≤
            (dn.nets 0).sup' (hnet_nonempty 0) (fun u => (X u ω - X u₀ ω) + (X u₀ ω - X t₀ ω)) :=
          Finset.le_sup' (fun u => (X u ω - X u₀ ω) + (X u₀ ω - X t₀ ω)) hb
        linarith
    -- Integrability of SBase_shifted
    have h_shifted_int : Integrable SBase_shifted μ := by
      have h_dom_int : Integrable (fun ω => ∑ u ∈ dn.nets 0, |X u ω - X u₀ ω|) μ :=
        integrable_finsetSum _ (fun u _ => (hX_int u u₀).abs)
      let SBase_fn : Ω → ℝ := (dn.nets 0).sup' (hnet_nonempty 0) (fun u ω => X u ω - X u₀ ω)
      have h_meas' : Measurable SBase_fn :=
        Finset.measurable_sup' (hnet_nonempty 0) (fun u _ => (hX_meas u).sub (hX_meas u₀))
      have h_eq : SBase_shifted = SBase_fn := by
        ext ω
        simp only [SBase_shifted, SBase_fn, Finset.sup'_apply]
      rw [h_eq]
      refine h_dom_int.mono' h_meas'.aestronglyMeasurable ?_
      filter_upwards with ω
      rw [Real.norm_eq_abs]
      -- SBase_fn ω = (dn.nets 0).sup' ... (fun u ω' => ...) evaluated at ω
      -- By Finset.sup'_apply, this equals (dn.nets 0).sup' ... (fun u => ... ω)
      simp only [SBase_fn, Finset.sup'_apply]
      exact h_sup'_abs_bound (hnet_nonempty 0) (fun u => X u ω - X u₀ ω)
    -- Integrate both sides of h_shift
    have h_int_eq : ∫ ω, SBase_fin ω ∂μ = ∫ ω, SBase_shifted ω ∂μ + ∫ ω, (X u₀ ω - X t₀ ω) ∂μ := by
      calc ∫ ω, SBase_fin ω ∂μ
        _ = ∫ ω, SBase_shifted ω + (X u₀ ω - X t₀ ω) ∂μ := by congr; exact funext h_shift
        _ = ∫ ω, SBase_shifted ω ∂μ + ∫ ω, (X u₀ ω - X t₀ ω) ∂μ := integral_add h_shifted_int (hX_int u₀ t₀)
    -- The centering kills the second term
    rw [h_int_eq, hX_centered u₀ t₀, add_zero]
    -- Now bound the shifted sup using subGaussian_finite_max_bound'
    -- We need to convert sup' to biSup for hbound
    -- Use biSup_eq_sup'_of_finset: requires ∃ t ∈ T, 0 ≤ f t
    have h_nonneg_witness : ∀ ω, ∃ t ∈ dn.nets 0, 0 ≤ X t ω - X u₀ ω := by
      intro ω
      use u₀, hu₀_mem
      simp
    -- Use iSup_subtype_eq_sup' from SubGaussian.lean to relate forms
    have h_sup'_to_biSup : ∀ ω, SBase_shifted ω = ⨆ u ∈ dn.nets 0, (X u ω - X u₀ ω) := by
      intro ω
      simp only [SBase_shifted]
      rw [← biSup_eq_sup'_of_finset (hnet_nonempty 0) (fun u => X u ω - X u₀ ω) (h_nonneg_witness ω)]
    calc ∫ ω, SBase_shifted ω ∂μ
      _ = ∫ ω, ⨆ u ∈ dn.nets 0, (X u ω - X u₀ ω) ∂μ := by congr; exact funext h_sup'_to_biSup
      _ ≤ C * σ * D * Real.sqrt (Real.log (dn.nets 0).card) := hC_bound_all u₀ hu₀_mem

  -- Base level bound when |net_0| = 1 (trivial case)
  have h_base_bound_card_1 : (dn.nets 0).card = 1 →
      ∫ ω, SBase_fin ω ∂μ ≤ 0 := by
    intro hcard
    -- When |net_0| = 1, the sup is over a singleton
    rw [Finset.card_eq_one] at hcard
    obtain ⟨u₀, hu₀⟩ := hcard
    -- SBase_fin ω = X u₀ ω - X t₀ ω
    have h_eq : ∀ ω, SBase_fin ω = X u₀ ω - X t₀ ω := by
      intro ω
      simp only [SBase_fin, hu₀, Finset.sup'_singleton]
    calc ∫ ω, SBase_fin ω ∂μ
      _ = ∫ ω, X u₀ ω - X t₀ ω ∂μ := by congr; exact funext h_eq
      _ = 0 := hX_centered u₀ t₀
      _ ≤ 0 := le_refl 0

  -- ===== PATHWISE DECOMPOSITION =====
  -- S_net: the finite net supremum we're bounding
  let S_net : Ω → ℝ := fun ω => (dn.nets K).sup' (hnet_nonempty K) (fun u => X u ω - X t₀ ω)

  have h_S_net_int : Integrable S_net μ := by
    -- Dominating function: sum of |X u - X t₀| over net_K
    have h_dom : Integrable (fun ω => ∑ u ∈ dn.nets K, |X u ω - X t₀ ω|) μ :=
      integrable_finsetSum _ (fun u _ => (hX_int u t₀).abs)
    -- Measurability
    have h_meas : Measurable S_net := by
      simp only [S_net]
      have hf : ∀ u ∈ dn.nets K, Measurable (fun ω => X u ω - X t₀ ω) :=
        fun u _ => (hX_meas u).sub (hX_meas t₀)
      convert Finset.measurable_sup' (hnet_nonempty K) hf using 1
      ext ω
      simp only [Finset.sup'_apply]
    refine h_dom.mono' h_meas.aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs]
    exact h_sup'_abs_bound (hnet_nonempty K) (fun u => X u ω - X t₀ ω)

  -- Pathwise bound: S_net ≤ SBase_fin + ∑ SΔ_trans k (tail is exactly zero)
  have h_S_net_pathwise_trans : ∀ᵐ ω ∂μ, S_net ω ≤ SBase_fin ω + ∑ k ∈ Finset.range K, SΔ_trans k ω := by
    apply Filter.Eventually.of_forall
    intro ω
    apply Finset.sup'_le (hnet_nonempty K)
    intro u hu
    -- Base: X (transProj 0 u) - X t₀ ≤ SBase_fin
    have h_base : X (transProj 0 u) ω - X t₀ ω ≤ SBase_fin ω := by
      have h_mem : transProj 0 u ∈ dn.nets 0 := by
        simp only [transProj]
        exact transitiveProj_mem_nets dn hnet_nonempty K 0 (Nat.zero_lt_of_lt hK) u
      exact Finset.le_sup' (fun v => X v ω - X t₀ ω) h_mem
    -- Increments: X (transProj (k+1) u) - X (transProj k u) ≤ SΔ_trans k
    have h_incr : ∀ k ∈ Finset.range K,
        X (transProj (k + 1) u) ω - X (transProj k u) ω ≤ SΔ_trans k ω := by
      intro k hk
      have h_pair_mem : (transProj k u, transProj (k + 1) u) ∈ (h_chain_trans_finite k).toFinset := by
        simp only [Set.Finite.mem_toFinset]
        exact ⟨u, hu, rfl, rfl⟩
      exact Finset.le_sup' (fun p => X p.2 ω - X p.1 ω) h_pair_mem
    -- Tail is exactly zero: transProj K u = u for u ∈ nets K
    have h_tail_zero : X u ω - X (transProj K u) ω = 0 := by
      simp only [transProj, transitiveProj_self]; ring
    -- Combine using telescoping
    calc X u ω - X t₀ ω
      _ = (X (transProj 0 u) ω - X t₀ ω) + (X (transProj K u) ω - X (transProj 0 u) ω) +
          (X u ω - X (transProj K u) ω) := by ring
      _ = (X (transProj 0 u) ω - X t₀ ω) +
          (∑ k ∈ Finset.range K, (X (transProj (k + 1) u) ω - X (transProj k u) ω)) +
          (X u ω - X (transProj K u) ω) := by
          congr 1
          have h_tele : ∑ k ∈ Finset.range K, (X (transProj (k + 1) u) ω - X (transProj k u) ω) =
              X (transProj K u) ω - X (transProj 0 u) ω := by
            rw [Finset.sum_range_sub (fun k => X (transProj k u) ω)]
          rw [← h_tele]
      _ = (X (transProj 0 u) ω - X t₀ ω) +
          (∑ k ∈ Finset.range K, (X (transProj (k + 1) u) ω - X (transProj k u) ω)) + 0 := by
          rw [h_tail_zero]
      _ ≤ SBase_fin ω + (∑ k ∈ Finset.range K, SΔ_trans k ω) + 0 := by
          apply add_le_add
          apply add_le_add
          · exact h_base
          · exact Finset.sum_le_sum h_incr
          · exact le_refl 0
      _ = SBase_fin ω + ∑ k ∈ Finset.range K, SΔ_trans k ω := by ring

  -- ===== MAIN BOUND ASSEMBLY =====
  have h_goal : ∫ ω, S_net ω ∂μ ≤ (6 * Real.sqrt 2) * σ * dyadicRHS_real s D (K + 1) := by
    -- Base bound with C ≤ √2
    have h_base_int_bound : ∃ C_base : ℝ, 0 ≤ C_base ∧ C_base ≤ Real.sqrt 2 ∧
        ∫ ω, SBase_fin ω ∂μ ≤ C_base * σ * D * Real.sqrt (Real.log (dn.nets 0).card) := by
      by_cases hcard : (dn.nets 0).card ≥ 2
      · -- Case: |net_0| ≥ 2
        obtain ⟨C, hC_pos, hC_le_sqrt2, hC_bound⟩ := h_base_bound_card_ge_2 hcard
        exact ⟨C, le_of_lt hC_pos, hC_le_sqrt2, hC_bound⟩
      · -- Case: |net_0| < 2, so |net_0| = 1 (since nonempty)
        push Not at hcard
        have h1 : (dn.nets 0).card = 1 := by
          have hpos := h_net_card_pos 0
          omega
        have hbound := h_base_bound_card_1 h1
        -- When card = 1, √(log 1) = √0 = 0, so any C works
        use 0
        refine ⟨le_refl 0, ?_, ?_⟩
        · exact Real.sqrt_nonneg 2
        · simp only [zero_mul]
          exact hbound

    -- Convert net cardinalities to sqrtEntropy using hcard_bound
    have h_net_sqrt_le : ∀ k, Real.sqrt (Real.log (dn.nets k).card) ≤
        sqrtEntropy (dyadicScale D (k + 1)) s := by
      intro k
      apply sqrt_log_card_le_sqrtEntropy_of_card_le (dyadicScale_pos hD (k + 1)) hs
      -- hcard_bound k gives |nets k| ≤ coveringNumber(ε_{k+1}, s)
      -- Convert from ℕ ≤ ℕ (after untop) to WithTop ℕ ≤ WithTop ℕ
      have hne : coveringNumber (dyadicScale D (k + 1)) s ≠ ⊤ :=
        ne_top_of_lt (coveringNumber_lt_top_of_totallyBounded (dyadicScale_pos hD (k + 1)) hs)
      rw [← WithTop.coe_untop (coveringNumber (dyadicScale D (k + 1)) s) hne]
      exact WithTop.coe_le_coe.mpr (hcard_bound k)

    -- Extract bounds from existential hypotheses
    obtain ⟨C_base, hC_base_nonneg, hC_base_le_sqrt2, h_base_bound⟩ := h_base_int_bound

    -- Bound in terms of sqrtEntropy
    have h_base_sqrtE : ∫ ω, SBase_fin ω ∂μ ≤ C_base * σ * D * sqrtEntropy (dyadicScale D 1) s := by
      calc ∫ ω, SBase_fin ω ∂μ
        _ ≤ C_base * σ * D * Real.sqrt (Real.log (dn.nets 0).card) := h_base_bound
        _ ≤ C_base * σ * D * sqrtEntropy (dyadicScale D 1) s := by
            apply mul_le_mul_of_nonneg_left (h_net_sqrt_le 0)
            apply mul_nonneg (mul_nonneg hC_base_nonneg (le_of_lt hσ)) (le_of_lt hD)

    -- h1: ∫ SBase_fin ≤ (2√2) σ · dyadicRHS
    have h1 : ∫ (ω : Ω), SBase_fin ω ∂μ ≤ (2 * Real.sqrt 2) * σ * dyadicRHS_real s D (K + 1) := by
      -- D · sqrtE(ε₁) ≤ 2 · dyadicRHS (k=0 term gives D · 2⁻¹ · sqrtE(ε₁))
            have h_sqrtE_le_rhs : D * sqrtEntropy (dyadicScale D 1) s ≤ 2 * dyadicRHS_real s D (K + 1) := by
              unfold dyadicRHS_real dyadicScale
              -- For (K + 1), the sum is over Finset.range (K + 1), which includes k = 0
              have h_sum_has_zero : 0 ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ K)
              -- The sum includes at least the k=0 term, which has value (1/2) * sqrtE(D/2, s)
              let f : ℕ → ℝ := fun k => (2 : ℝ)^(-((k : ℤ) + 1)) * sqrtEntropy (D * (2 : ℝ)^(-((k : ℤ) + 1))) s
              have h_single := Finset.single_le_sum
                (f := f) (a := 0)
                (fun k _ => mul_nonneg (by positivity) (sqrtEntropy_nonneg _ _))
                h_sum_has_zero
              -- So: f 0 = (1/2) * sqrtE(D/2, s) ≤ sum
              have h_tail_nonneg : 0 ≤ D * (2 : ℝ)^(-((K + 1) : ℤ)) * sqrtEntropy (D * (2 : ℝ)^(-((K + 1) : ℤ))) s := by
                apply mul_nonneg (mul_nonneg (le_of_lt hD) (by positivity)) (sqrtEntropy_nonneg _ _)
              -- Now the main calc: D * sqrtE ≤ 2 * dyadicRHS_real
              -- Convert h_single to explicit form: f 0 = 2^(-1) * sqrtE(D * 2^(-1), s)
              have hf0 : f 0 = (2 : ℝ)⁻¹ * sqrtEntropy (D * (2 : ℝ)⁻¹) s := by
                simp only [f]; norm_num
              have h_D_single : D * f 0 ≤ D * ∑ k ∈ Finset.range (K + 1), f k :=
                mul_le_mul_of_nonneg_left h_single (le_of_lt hD)
              rw [hf0] at h_D_single
              -- Normalize 2^(-1) = 2⁻¹
              have h_two_inv : (2 : ℝ)^(-(1 : ℤ)) = (2 : ℝ)⁻¹ := by norm_num
              calc D * sqrtEntropy (D * (2 : ℝ)^(-(1 : ℤ))) s
                _ = D * sqrtEntropy (D * (2 : ℝ)⁻¹) s := by rw [h_two_inv]
                _ = 2 * (D * (2 : ℝ)⁻¹ * sqrtEntropy (D * (2 : ℝ)⁻¹) s) := by ring
                _ ≤ 2 * (D * ∑ k ∈ Finset.range (K + 1), f k) := by
                    have h_assoc : D * 2⁻¹ * sqrtEntropy (D * 2⁻¹) s = D * (2⁻¹ * sqrtEntropy (D * 2⁻¹) s) := by ring
                    rw [h_assoc]
                    exact mul_le_mul_of_nonneg_left h_D_single (by norm_num : (0 : ℝ) ≤ 2)
                _ = 2 * (D * ∑ k ∈ Finset.range (K + 1), (2 : ℝ)^(-((k : ℤ) + 1)) *
                    sqrtEntropy (D * (2 : ℝ)^(-((k : ℤ) + 1))) s) := by rfl
                _ ≤ 2 * (D * ∑ k ∈ Finset.range (K + 1), (2 : ℝ)^(-((k : ℤ) + 1)) *
                    sqrtEntropy (D * (2 : ℝ)^(-((k : ℤ) + 1))) s +
                    D * (2 : ℝ)^(-((K + 1) : ℤ)) * sqrtEntropy (D * (2 : ℝ)^(-((K + 1) : ℤ))) s) := by
                    linarith
            calc ∫ (ω : Ω), SBase_fin ω ∂μ
              _ ≤ C_base * σ * D * sqrtEntropy (dyadicScale D 1) s := h_base_sqrtE
              _ = C_base * σ * (D * sqrtEntropy (dyadicScale D 1) s) := by ring
              _ ≤ C_base * σ * (2 * dyadicRHS_real s D (K + 1)) := by
                  apply mul_le_mul_of_nonneg_left h_sqrtE_le_rhs
                  exact mul_nonneg hC_base_nonneg (le_of_lt hσ)
              _ = C_base * 2 * σ * dyadicRHS_real s D (K + 1) := by ring
              _ ≤ (2 * Real.sqrt 2) * σ * dyadicRHS_real s D (K + 1) := by
                  -- We have hC_base_le_sqrt2 : C_base ≤ √2, so C_base * 2 ≤ 2√2 exactly
                  have h_CB_bound : C_base * 2 ≤ 2 * Real.sqrt 2 := by
                    calc C_base * 2 ≤ Real.sqrt 2 * 2 :=
                        mul_le_mul_of_nonneg_right hC_base_le_sqrt2 (by norm_num : (0:ℝ) ≤ 2)
                      _ = 2 * Real.sqrt 2 := by ring
                  have h_rhs_nonneg' : 0 ≤ σ * dyadicRHS_real s D (K + 1) := by
                    apply mul_nonneg (le_of_lt hσ)
                    unfold dyadicRHS_real
                    apply add_nonneg
                    · apply mul_nonneg (le_of_lt hD)
                      apply Finset.sum_nonneg
                      intro k _
                      apply mul_nonneg (zpow_nonneg (by norm_num : (0:ℝ) ≤ 2) _) (sqrtEntropy_nonneg _ _)
                    · apply mul_nonneg (mul_nonneg (le_of_lt hD) (zpow_nonneg (by norm_num : (0:ℝ) ≤ 2) _))
                      exact sqrtEntropy_nonneg _ _
                  calc C_base * 2 * σ * dyadicRHS_real s D (K + 1)
                    _ = C_base * 2 * (σ * dyadicRHS_real s D (K + 1)) := by ring
                    _ ≤ (2 * Real.sqrt 2) * (σ * dyadicRHS_real s D (K + 1)) := mul_le_mul_of_nonneg_right h_CB_bound h_rhs_nonneg'
                    _ = (2 * Real.sqrt 2) * σ * dyadicRHS_real s D (K + 1) := by ring

    -- Integrability of SΔ_trans (via domination by SΔ_fin for k < K, constant 0 for k ≥ K)
    have h_SΔ_trans_int : ∀ k, Integrable (fun ω => SΔ_trans k ω) μ := by
      intro k
      have h_ne : ((h_chain_trans_finite k).toFinset).Nonempty := by
        rw [Set.Finite.toFinset_nonempty]; exact h_chain_trans_nonempty k
      obtain ⟨p₀, hp₀⟩ := h_ne
      have h_lower : ∀ ω, X p₀.2 ω - X p₀.1 ω ≤ SΔ_trans k ω :=
        fun ω => Finset.le_sup' (fun p => X p.2 ω - X p.1 ω) hp₀
      have hp₀_int : Integrable (fun ω => X p₀.2 ω - X p₀.1 ω) μ := hX_int p₀.2 p₀.1
      have h_meas : AEStronglyMeasurable (fun ω => SΔ_trans k ω) μ := by
        apply Measurable.aestronglyMeasurable
        have h_ne' : ((h_chain_trans_finite k).toFinset).Nonempty := by
          rw [Set.Finite.toFinset_nonempty]; exact h_chain_trans_nonempty k
        have h_meas_sup : Measurable ((h_chain_trans_finite k).toFinset.sup' h_ne'
            (fun p => fun ω => X p.2 ω - X p.1 ω)) := by
          apply Finset.measurable_sup' h_ne'
          intro p _
          exact (hX_meas p.2).sub (hX_meas p.1)
        convert h_meas_sup using 1
        ext ω
        simp only [SΔ_trans, Finset.sup'_apply]
      by_cases hk : k < K
      · -- For k < K: bound by SΔ_fin k
        have h_upper : ∀ ω, SΔ_trans k ω ≤ SΔ_fin k ω := fun ω => h_SΔ_trans_le_fin k hk ω
        have h_bound : ∀ ω, |SΔ_trans k ω| ≤ |SΔ_fin k ω| + |X p₀.2 ω - X p₀.1 ω| := by
          intro ω
          apply abs_le.mpr
          constructor
          · calc -(|SΔ_fin k ω| + |X p₀.2 ω - X p₀.1 ω|)
              _ ≤ -|X p₀.2 ω - X p₀.1 ω| := by linarith [abs_nonneg (SΔ_fin k ω)]
              _ ≤ X p₀.2 ω - X p₀.1 ω := neg_abs_le _
              _ ≤ SΔ_trans k ω := h_lower ω
          · calc SΔ_trans k ω
              _ ≤ SΔ_fin k ω := h_upper ω
              _ ≤ |SΔ_fin k ω| := le_abs_self _
              _ ≤ |SΔ_fin k ω| + |X p₀.2 ω - X p₀.1 ω| := by linarith [abs_nonneg (X p₀.2 ω - X p₀.1 ω)]
        apply Integrable.mono ((h_SΔ_fin_int k).abs.add hp₀_int.abs) h_meas
        filter_upwards with ω
        simp only [Pi.add_apply, Real.norm_eq_abs]
        have h1 := h_bound ω
        have h2 : |SΔ_fin k ω| + |X p₀.2 ω - X p₀.1 ω| =
            |(|SΔ_fin k ω| + |X p₀.2 ω - X p₀.1 ω|)| :=
          (abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))).symm
        linarith
      · -- For k ≥ K: SΔ_trans k = 0 (all pairs collapse to (u, u))
        push Not at hk
        -- Show SΔ_trans k ω = 0 for all ω
        have h_zero : ∀ ω, SΔ_trans k ω = 0 := by
          intro ω
          apply le_antisymm
          · apply Finset.sup'_le
            intro p hp
            simp only [Set.Finite.mem_toFinset] at hp
            obtain ⟨u, hu, hp1, hp2⟩ := hp
            simp only [transProj] at hp1 hp2
            have h1 : transitiveProj dn hnet_nonempty K k u = u := transitiveProj_of_le dn hnet_nonempty K k hk u
            have h2 : transitiveProj dn hnet_nonempty K (k + 1) u = u := transitiveProj_of_le dn hnet_nonempty K (k + 1) (by omega) u
            rw [hp1, hp2, h1, h2, sub_self]
          · -- 0 ≤ sup (since all elements equal 0)
            have hp₀' := (h_chain_trans_finite k).mem_toFinset.mp hp₀
            obtain ⟨u₀, hu₀, hp₀_1, hp₀_2⟩ := hp₀'
            simp only [transProj] at hp₀_1 hp₀_2
            have h1 : transitiveProj dn hnet_nonempty K k u₀ = u₀ := transitiveProj_of_le dn hnet_nonempty K k hk u₀
            have h2 : transitiveProj dn hnet_nonempty K (k + 1) u₀ = u₀ := transitiveProj_of_le dn hnet_nonempty K (k + 1) (by omega) u₀
            calc (0 : ℝ) = X u₀ ω - X u₀ ω := by ring
              _ = X p₀.2 ω - X p₀.1 ω := by rw [hp₀_1, hp₀_2, h1, h2]
              _ ≤ SΔ_trans k ω := h_lower ω
        simp_rw [h_zero]
        exact integrable_const 0

    -- Per-level bound: √2 factor (cardinality ≤ |nets_{k+1}|)
    have h2a_trans : ∀ k ∈ Finset.range K, ∫ (ω : Ω), SΔ_trans k ω ∂μ ≤
        Real.sqrt 2 * σ * dyadicScale D k * Real.sqrt (Real.log (dn.nets (k + 1)).card) := by
      intro k hk
      have hk' : k < K := Finset.mem_range.mp hk
      by_cases hcard_trans : (h_chain_trans_finite k).toFinset.card ≥ 2
      case pos =>
        have h_ne : ((h_chain_trans_finite k).toFinset).Nonempty := by
          rw [Set.Finite.toFinset_nonempty]; exact h_chain_trans_nonempty k
        have h_ε_k_pos : 0 < dyadicScale D k := dyadicScale_pos hD k
        have hσ'_pos : 0 < σ * dyadicScale D k := by positivity
        -- CGF bound using dist ≤ εₖ
        have hY_cgf : ∀ p ∈ (h_chain_trans_finite k).toFinset, ∀ t : ℝ,
            ProbabilityTheory.cgf (fun ω => X p.2 ω - X p.1 ω) μ t ≤
            t^2 * (σ * dyadicScale D k)^2 / 2 := by
          intro p hp t
          have hp' : p ∈ chaining_pairs_trans k := (h_chain_trans_finite k).mem_toFinset.mp hp
          have h_dist : dist p.1 p.2 ≤ dyadicScale D k := h_chain_trans_dist k hk' p hp'
          rw [ProbabilityTheory.cgf]
          have h_mgf_bound : ProbabilityTheory.mgf (fun ω => X p.2 ω - X p.1 ω) μ t ≤
              Real.exp (t^2 * (σ * dyadicScale D k)^2 / 2) := by
            simp only [ProbabilityTheory.mgf]
            calc μ[fun ω => Real.exp (t * (X p.2 ω - X p.1 ω))]
              _ ≤ Real.exp (t^2 * σ^2 * (dist p.2 p.1)^2 / 2) := hX p.2 p.1 t
              _ ≤ Real.exp (t^2 * σ^2 * (dyadicScale D k)^2 / 2) := by
                  apply Real.exp_le_exp.mpr
                  apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 2)
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  rw [dist_comm] at h_dist
                  have h_dist_nonneg : 0 ≤ dist p.2 p.1 := dist_nonneg
                  exact sq_le_sq' (by linarith [dyadicScale_pos hD k]) h_dist
              _ = Real.exp (t^2 * (σ * dyadicScale D k)^2 / 2) := by ring_nf
          have h_mgf_pos : 0 < ProbabilityTheory.mgf (fun ω => X p.2 ω - X p.1 ω) μ t := by
            simp only [ProbabilityTheory.mgf]
            exact integral_exp_pos (hX_int_exp p.2 p.1 t)
          calc Real.log (ProbabilityTheory.mgf (fun ω => X p.2 ω - X p.1 ω) μ t)
            _ ≤ Real.log (Real.exp (t^2 * (σ * dyadicScale D k)^2 / 2)) :=
                Real.log_le_log h_mgf_pos h_mgf_bound
            _ = t^2 * (σ * dyadicScale D k)^2 / 2 := Real.log_exp _
        calc ∫ ω, SΔ_trans k ω ∂μ
          _ ≤ (σ * dyadicScale D k) * Real.sqrt (2 * Real.log (h_chain_trans_finite k).toFinset.card) :=
              expected_max_subGaussian hσ'_pos h_ne hcard_trans
                (fun p _ => (hX_meas p.2).sub (hX_meas p.1))
                (fun p _ => hX_int p.2 p.1)
                hY_cgf (fun p _ t => hX_int_exp p.2 p.1 t)
          _ ≤ (σ * dyadicScale D k) * Real.sqrt (2 * Real.log (dn.nets (k + 1)).card) := by
              apply mul_le_mul_of_nonneg_left _ (le_of_lt hσ'_pos)
              apply Real.sqrt_le_sqrt
              apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
              apply Real.log_le_log
              · exact Nat.cast_pos.mpr (Finset.Nonempty.card_pos h_ne)
              · exact Nat.cast_le.mpr (h_chain_trans_card_le k hk')
          _ = Real.sqrt 2 * σ * dyadicScale D k * Real.sqrt (Real.log (dn.nets (k + 1)).card) := by
              have h_sqrt_mul : Real.sqrt (2 * Real.log (dn.nets (k + 1)).card) =
                  Real.sqrt 2 * Real.sqrt (Real.log (dn.nets (k + 1)).card) :=
                Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) _
              rw [h_sqrt_mul]; ring
      case neg =>
        push Not at hcard_trans
        have h_ne : ((h_chain_trans_finite k).toFinset).Nonempty := by
          rw [Set.Finite.toFinset_nonempty]; exact h_chain_trans_nonempty k
        have h_card_1 : (h_chain_trans_finite k).toFinset.card = 1 := by
          have h_ge_1 := Finset.Nonempty.card_pos h_ne; omega
        obtain ⟨p₀, hp₀_mem⟩ := h_ne
        have h_singleton : (h_chain_trans_finite k).toFinset = {p₀} := by
          apply Finset.eq_singleton_iff_unique_mem.mpr
          constructor
          · exact hp₀_mem
          · intro p hp
            have h1 : (h_chain_trans_finite k).toFinset.card = 1 := h_card_1
            rw [Finset.card_eq_one] at h1
            obtain ⟨a, ha⟩ := h1
            rw [ha] at hp₀_mem hp
            simp only [Finset.mem_singleton] at hp₀_mem hp
            rw [hp, hp₀_mem]
        calc ∫ ω, SΔ_trans k ω ∂μ
          _ = ∫ ω, X p₀.2 ω - X p₀.1 ω ∂μ := by
              congr 1; ext ω
              simp only [SΔ_trans, h_singleton, Finset.sup'_singleton]
          _ = 0 := hX_centered p₀.2 p₀.1
          _ ≤ Real.sqrt 2 * σ * dyadicScale D k * Real.sqrt (Real.log (dn.nets (k + 1)).card) := by
              apply mul_nonneg; apply mul_nonneg; apply mul_nonneg
              · exact Real.sqrt_nonneg _
              · exact le_of_lt hσ
              · exact le_of_lt (dyadicScale_pos hD k)
              · exact Real.sqrt_nonneg _

    -- h2_trans: sum of increments ≤ (4√2) σ · dyadicRHS
    have h2_trans : ∫ (ω : Ω), ∑ k ∈ Finset.range K, SΔ_trans k ω ∂μ ≤
        (4 * Real.sqrt 2) * σ * dyadicRHS_real s D (K + 1) := by
      calc ∫ (ω : Ω), ∑ k ∈ Finset.range K, SΔ_trans k ω ∂μ
        _ = ∑ k ∈ Finset.range K, ∫ (ω : Ω), SΔ_trans k ω ∂μ := by
            rw [integral_finsetSum]; intro k _; exact h_SΔ_trans_int k
        _ ≤ ∑ k ∈ Finset.range K, Real.sqrt 2 * σ * dyadicScale D k *
            Real.sqrt (Real.log (dn.nets (k + 1)).card) :=
            Finset.sum_le_sum (fun k hk => h2a_trans k hk)
        _ ≤ (4 * Real.sqrt 2) * σ * dyadicRHS_real s D (K + 1) := by
            -- Factor out √2 σ and convert to sqrtEntropy structure
            have h_sum_factored : ∑ k ∈ Finset.range K, Real.sqrt 2 * σ * dyadicScale D k *
                Real.sqrt (Real.log (dn.nets (k + 1)).card) =
                Real.sqrt 2 * σ * ∑ k ∈ Finset.range K, dyadicScale D k *
                Real.sqrt (Real.log (dn.nets (k + 1)).card) := by
              rw [Finset.mul_sum]; congr 1; ext k; ring
            rw [h_sum_factored]
            -- KEY: √(log |nets(k+1)|) ≤ sqrtEntropy(ε_{k+2}) (single term, not sum)
            have h_sqrt_log_le : ∀ k, Real.sqrt (Real.log (dn.nets (k + 1)).card) ≤
                sqrtEntropy (dyadicScale D (k + 2)) s := by
              intro k
              -- Use sqrt_log_card_le_sqrtEntropy_of_card_le (same as h_net_sqrt_le)
              apply sqrt_log_card_le_sqrtEntropy_of_card_le (dyadicScale_pos hD (k + 2)) hs
              -- Convert from ℕ ≤ ℕ (after untop) to WithTop ℕ ≤ WithTop ℕ
              have hne : coveringNumber (dyadicScale D (k + 2)) s ≠ ⊤ :=
                ne_top_of_lt (coveringNumber_lt_top_of_totallyBounded (dyadicScale_pos hD (k + 2)) hs)
              rw [← WithTop.coe_untop (coveringNumber (dyadicScale D (k + 2)) s) hne]
              exact WithTop.coe_le_coe.mpr (hcard_bound (k + 1))
            have h_sum_le : ∑ k ∈ Finset.range K, dyadicScale D k *
                Real.sqrt (Real.log (dn.nets (k + 1)).card) ≤
                ∑ k ∈ Finset.range K, dyadicScale D k * sqrtEntropy (dyadicScale D (k + 2)) s := by
              apply Finset.sum_le_sum; intro k _
              apply mul_le_mul_of_nonneg_left (h_sqrt_log_le k)
              exact le_of_lt (dyadicScale_pos hD k)
            -- Factor: ε_k = 4 × ε_{k+2}
            have h2d_trans : ∑ k ∈ Finset.range K, dyadicScale D k *
                sqrtEntropy (dyadicScale D (k + 2)) s ≤ 4 * dyadicRHS_real s D (K + 1) := by
              have h_scale_factor : ∀ k, dyadicScale D k = 4 * dyadicScale D (k + 2) := by
                intro k; simp only [dyadicScale]; rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
                have h_pow : (2:ℝ)^(k+2) = (2:ℝ)^k * 4 := by rw [pow_add]; norm_num
                rw [h_pow]; field_simp
              have h_sum_eq : ∑ k ∈ Finset.range K, dyadicScale D k * sqrtEntropy (dyadicScale D (k + 2)) s =
                  4 * ∑ k ∈ Finset.range K, dyadicScale D (k + 2) * sqrtEntropy (dyadicScale D (k + 2)) s := by
                have : ∀ k ∈ Finset.range K, dyadicScale D k * sqrtEntropy (dyadicScale D (k + 2)) s =
                    4 * (dyadicScale D (k + 2) * sqrtEntropy (dyadicScale D (k + 2)) s) := by
                  intro k _; rw [h_scale_factor k]; ring
                rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
              rw [h_sum_eq]
              apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 4)
              unfold dyadicRHS_real
              have h_unfold_scale_k2 : ∀ k, dyadicScale D (k + 2) = D * (2:ℝ)^(-((k:ℤ) + 2)) := by
                intro k; simp only [dyadicScale, Nat.cast_add, Nat.cast_ofNat]
              have h_sum_rewrite : ∑ k ∈ Finset.range K, dyadicScale D (k + 2) * sqrtEntropy (dyadicScale D (k + 2)) s =
                  D * ∑ k ∈ Finset.range K, (2:ℝ)^(-((k:ℤ) + 2)) * sqrtEntropy (D * (2:ℝ)^(-((k:ℤ) + 2))) s := by
                have : ∀ k ∈ Finset.range K, dyadicScale D (k + 2) * sqrtEntropy (dyadicScale D (k + 2)) s =
                    D * ((2:ℝ)^(-((k:ℤ) + 2)) * sqrtEntropy (D * (2:ℝ)^(-((k:ℤ) + 2))) s) := by
                  intro k _; rw [h_unfold_scale_k2 k]; ring
                rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
              rw [h_sum_rewrite]
              have h_index_shift : ∑ k ∈ Finset.range K, (2:ℝ)^(-((k:ℤ) + 2)) * sqrtEntropy (D * (2:ℝ)^(-((k:ℤ) + 2))) s ≤
                  ∑ k ∈ Finset.range (K + 1), (2:ℝ)^(-((k:ℤ) + 1)) * sqrtEntropy (D * (2:ℝ)^(-((k:ℤ) + 1))) s := by
                let f := fun j : ℕ => (2:ℝ)^(-((j:ℤ) + 1)) * sqrtEntropy (D * (2:ℝ)^(-((j:ℤ) + 1))) s
                have h_lhs_eq : ∑ k ∈ Finset.range K, (2:ℝ)^(-((k:ℤ) + 2)) * sqrtEntropy (D * (2:ℝ)^(-((k:ℤ) + 2))) s =
                    ∑ k ∈ Finset.range K, f (k + 1) := by
                  apply Finset.sum_congr rfl; intro k _; simp only [f]; congr 2
                rw [h_lhs_eq]
                have h_sum_ico : ∑ k ∈ Finset.range K, f (k + 1) = ∑ j ∈ Finset.Ico 1 (K + 1), f j := by
                  symm; rw [Finset.sum_Ico_eq_sum_range]; simp only [Nat.add_sub_cancel]
                  apply Finset.sum_congr rfl; intro x _; ring_nf
                rw [h_sum_ico]
                apply Finset.sum_le_sum_of_subset_of_nonneg
                · intro j hj; simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega
                · intro j _ _; apply mul_nonneg (zpow_nonneg (by norm_num : (0:ℝ) ≤ 2) _) (sqrtEntropy_nonneg _ _)
              calc D * ∑ k ∈ Finset.range K, (2:ℝ)^(-((k:ℤ) + 2)) * sqrtEntropy (D * (2:ℝ)^(-((k:ℤ) + 2))) s
                _ ≤ D * ∑ k ∈ Finset.range (K + 1), (2:ℝ)^(-((k:ℤ) + 1)) * sqrtEntropy (D * (2:ℝ)^(-((k:ℤ) + 1))) s := by
                    apply mul_le_mul_of_nonneg_left h_index_shift (le_of_lt hD)
                _ ≤ D * ∑ k ∈ Finset.range (K + 1), (2:ℝ)^(-((k:ℤ) + 1)) * sqrtEntropy (D * (2:ℝ)^(-((k:ℤ) + 1))) s +
                    D * (2:ℝ)^(-((K + 1):ℤ)) * sqrtEntropy (D * (2:ℝ)^(-((K + 1):ℤ))) s := by
                    apply le_add_of_nonneg_right
                    apply mul_nonneg (mul_nonneg (le_of_lt hD) _) (sqrtEntropy_nonneg _ _)
                    apply zpow_nonneg (by norm_num : (0:ℝ) ≤ 2)
            -- Final assembly: √2 × 4 = 4√2 (exact)
            calc Real.sqrt 2 * σ * ∑ k ∈ Finset.range K, dyadicScale D k * Real.sqrt (Real.log (dn.nets (k + 1)).card)
              _ ≤ Real.sqrt 2 * σ * ∑ k ∈ Finset.range K, dyadicScale D k * sqrtEntropy (dyadicScale D (k + 2)) s := by
                  apply mul_le_mul_of_nonneg_left h_sum_le
                  apply mul_nonneg (Real.sqrt_nonneg _) (le_of_lt hσ)
              _ ≤ Real.sqrt 2 * σ * (4 * dyadicRHS_real s D (K + 1)) := by
                  apply mul_le_mul_of_nonneg_left h2d_trans
                  apply mul_nonneg (Real.sqrt_nonneg _) (le_of_lt hσ)
              _ = (4 * Real.sqrt 2) * σ * dyadicRHS_real s D (K + 1) := by ring

    -- Integrability for transitive sum
    have h_SΔ_trans_sum_int : Integrable (fun ω => ∑ k ∈ Finset.range K, SΔ_trans k ω) μ := by
      apply integrable_finsetSum
      intro k _
      exact h_SΔ_trans_int k

    -- Sum bound using transitive projection (6√2)
    have h_sum_bound_trans : ∫ (ω : Ω), SBase_fin ω ∂μ + ∫ (ω : Ω), ∑ k ∈ Finset.range K, SΔ_trans k ω ∂μ
        ≤ (6 * Real.sqrt 2) * σ * dyadicRHS_real s D (K + 1) := by
      calc ∫ (ω : Ω), SBase_fin ω ∂μ + ∫ (ω : Ω), ∑ k ∈ Finset.range K, SΔ_trans k ω ∂μ
        _ ≤ (2 * Real.sqrt 2) * σ * dyadicRHS_real s D (K + 1) + (4 * Real.sqrt 2) * σ * dyadicRHS_real s D (K + 1) :=
            add_le_add h1 h2_trans
        _ = (2 * Real.sqrt 2 + 4 * Real.sqrt 2) * σ * dyadicRHS_real s D (K + 1) := by ring
        _ = (6 * Real.sqrt 2) * σ * dyadicRHS_real s D (K + 1) := by ring

    -- Final assembly via pathwise decomposition
    calc ∫ (ω : Ω), S_net ω ∂μ
      _ ≤ ∫ (ω : Ω), SBase_fin ω + ∑ k ∈ Finset.range K, SΔ_trans k ω ∂μ := by
          apply integral_mono_ae h_S_net_int (h_SBase_fin_int.add h_SΔ_trans_sum_int)
          exact h_S_net_pathwise_trans
      _ = ∫ (ω : Ω), SBase_fin ω ∂μ + ∫ (ω : Ω), ∑ k ∈ Finset.range K, SΔ_trans k ω ∂μ := by
          rw [integral_add h_SBase_fin_int h_SΔ_trans_sum_int]
      _ ≤ (6 * Real.sqrt 2) * σ * dyadicRHS_real s D (K + 1) := h_sum_bound_trans

  exact h_goal
