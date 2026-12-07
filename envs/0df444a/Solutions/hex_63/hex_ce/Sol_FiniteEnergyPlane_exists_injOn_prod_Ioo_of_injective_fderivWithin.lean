-- Prove2me | solution 1 for FiniteEnergyPlane.exists_injOn_prod_Ioo_of_injective_fderivWithin
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-06T12:51:48.794474+00:00
-- url     : https://prove2.me/submissions/25599440-4e37-409b-a7d5-90b819ba22fd

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact



/-! Stability of an embedding in a one-parameter family. -/
namespace FiniteEnergyPlane

open Metric Set Topology

theorem exists_injOn_prod_Ioo_of_injective_fderivWithin {X E : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set X) (hK : IsCompact K) (hKc : Convex ℝ K) (hKu : UniqueDiffOn ℝ K) (ε₀ : ℝ)
    (hε₀ : 0 < ε₀) (Φ : ℝ × X → E) (hΦ : ContDiffOn ℝ 1 Φ (Ioo (-ε₀) ε₀ ×ˢ K))
    (hinj : InjOn (fun x => Φ (0, x)) K)
    (hd : ∀ x ∈ K, Function.Injective (fderivWithin ℝ Φ (Ioo (-ε₀) ε₀ ×ˢ K) (0, x))) :
    ∃ ε > 0, ε ≤ ε₀ ∧ InjOn Φ (Ioo (-ε) ε ×ˢ K) ∧
      ∀ p ∈ Ioo (-ε) ε ×ˢ K, Function.Injective (fderivWithin ℝ Φ (Ioo (-ε) ε ×ˢ K) p) := by
  set T₀ := Ioo (-ε₀) ε₀ ×ˢ K with hT₀
  set D := fderivWithin ℝ Φ T₀ with hDdef
  have hT₀u : UniqueDiffOn ℝ T₀ := (uniqueDiffOn_Ioo _ _).prod hKu
  have hT₀c : Convex ℝ T₀ := (convex_Ioo _ _).prod hKc
  have hDc : ContinuousOn D T₀ := hΦ.continuousOn_fderivWithin hT₀u le_rfl
  have hΦd : DifferentiableOn ℝ Φ T₀ := hΦ.differentiableOn one_ne_zero
  have h0K : ∀ x ∈ K, ((0 : ℝ), x) ∈ T₀ := fun x hx => ⟨by simp [hε₀], hx⟩
  -- local lower bounds near `{0} × K`
  have hloc : ∀ x ∈ K, ∃ r > 0, ∃ c > 0,
      (∀ p ∈ T₀ ∩ ball ((0 : ℝ), x) r, ∀ v, c * ‖v‖ ≤ ‖D p v‖) ∧
      (∀ p ∈ T₀ ∩ ball ((0 : ℝ), x) r, ∀ q ∈ T₀ ∩ ball ((0 : ℝ), x) r,
        c * ‖p - q‖ ≤ ‖Φ p - Φ q‖) := by
    intro x hx
    set L := D (0, x) with hL
    obtain ⟨Kc, hKpos, hanti⟩ :=
      (LinearMap.injective_iff_antilipschitz (L : ℝ × X →ₗ[ℝ] E)).1 (hd x hx)
    have hb : ∀ v, ‖v‖ ≤ Kc * ‖L v‖ := fun v =>
      ContinuousLinearMap.bound_of_antilipschitz L hanti v
    have hKpos' : (0 : ℝ) < Kc := by exact_mod_cast hKpos
    set c : ℝ := 1 / (2 * Kc) with hcdef
    have hc : 0 < c := by positivity
    have hLb : ∀ v, 2 * c * ‖v‖ ≤ ‖L v‖ := by
      intro v
      have := hb v
      rw [hcdef, show 2 * (1 / (2 * (Kc : ℝ))) * ‖v‖ = ‖v‖ / Kc by field_simp]
      rw [div_le_iff₀ hKpos']
      linarith
    obtain ⟨r, hr, hrc⟩ := Metric.continuousWithinAt_iff.1 (hDc _ (h0K x hx)) c hc
    have hclose : ∀ p ∈ T₀ ∩ ball ((0 : ℝ), x) r, ‖D p - L‖ ≤ c := fun p hp =>
      (by simpa [dist_eq_norm] using (hrc hp.1 hp.2).le)
    refine ⟨r, hr, c, hc, fun p hp v => ?_, fun p hp q hq => ?_⟩
    · have h1 := hLb v
      have h2 : ‖(D p - L) v‖ ≤ c * ‖v‖ :=
        ((D p - L).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hclose p hp) (norm_nonneg _))
      have h3 : ‖L v‖ ≤ ‖D p v‖ + ‖(D p - L) v‖ := by
        have := norm_sub_le (D p v) ((D p - L) v)
        simpa using this
      linarith
    · set S := T₀ ∩ ball ((0 : ℝ), x) r
      have hS : Convex ℝ S := hT₀c.inter (convex_ball _ _)
      have hg : ∀ y ∈ S, HasFDerivWithinAt (fun y => Φ y - L y) (D y - L) S y := by
        intro y hy
        exact (((hΦd y hy.1).hasFDerivWithinAt).mono inter_subset_left).sub
          L.hasFDerivAt.hasFDerivWithinAt
      have hmv := hS.norm_image_sub_le_of_norm_hasFDerivWithin_le hg hclose hq hp
      have h1 := hLb (p - q)
      have h2 : ‖L (p - q)‖ ≤ ‖Φ p - Φ q‖ + ‖(Φ p - L p) - (Φ q - L q)‖ := by
        have key : L (p - q) = (Φ p - Φ q) - ((Φ p - L p) - (Φ q - L q)) := by
          rw [map_sub]; abel
        rw [key]; exact norm_sub_le _ _
      linarith
  choose! r hr c hc hDb hΦb using hloc
  -- a Lebesgue number for the cover of `{0} × K`
  have hsK : IsCompact ((fun x : X => ((0 : ℝ), x)) '' K) :=
    hK.image (continuous_const.prodMk continuous_id)
  obtain ⟨δ, hδ, hδb⟩ := lebesgue_number_lemma_of_metric (c := fun i : K => ball ((0 : ℝ), (i : X)) (r i))
    hsK (fun _ => isOpen_ball) (by
      rintro _ ⟨x, hx, rfl⟩
      exact mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hr x hx)⟩)
  -- separation of distant points of `K`
  set P := (K ×ˢ K) ∩ {pr : X × X | δ / 4 ≤ ‖pr.1 - pr.2‖} with hPdef
  have hP : IsCompact P :=
    (hK.prod hK).inter_right (isClosed_le continuous_const (continuous_fst.sub continuous_snd).norm)
  have hΦc : ContinuousOn Φ T₀ := hΦ.continuousOn
  have hslice : ContinuousOn (fun x : X => Φ (0, x)) K :=
    hΦc.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx => h0K x hx
  obtain ⟨m, hm, hmle⟩ : ∃ m > 0, ∀ pr ∈ P, m ≤ ‖Φ (0, pr.1) - Φ (0, pr.2)‖ := by
    refine hP.exists_forall_le' (a := 0) ?_ ?_
    · exact ((hslice.comp continuousOn_fst fun pr hpr => hpr.1.1).sub
        (hslice.comp continuousOn_snd fun pr hpr => hpr.1.2)).norm
    · intro pr hpr
      rw [norm_pos_iff, sub_ne_zero]
      intro heq
      have := hinj hpr.1.1 hpr.1.2 heq
      have h2 := hpr.2
      simp only [mem_setOf_eq, this, sub_self, norm_zero] at h2
      linarith
  -- uniform continuity on `[-ε₀/2, ε₀/2] × K`
  set C := Icc (-(ε₀ / 2)) (ε₀ / 2) ×ˢ K with hCdef
  have hCT : C ⊆ T₀ := fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩
  obtain ⟨η, hη, hηb⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc.prod hK).uniformContinuousOn_of_continuous (hΦc.mono hCT)) (m / 2) (by positivity)
  set ε := min (min (ε₀ / 2) η) (δ / 4) with hεdef
  have hε : 0 < ε := by positivity
  have hεε₀ : ε ≤ ε₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hεη : ε ≤ η := (min_le_left _ _).trans (min_le_right _ _)
  have hεδ : ε ≤ δ / 4 := min_le_right _ _
  have hsub : Ioo (-ε) ε ×ˢ K ⊆ T₀ := fun p hp =>
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩
  have hsubC : Ioo (-ε) ε ×ˢ K ⊆ C := fun p hp =>
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩
  -- a point of the thin product is `ε`-close to its foot on `{0} × K`
  have hfoot : ∀ p ∈ Ioo (-ε) ε ×ˢ K, dist p ((0 : ℝ), p.2) < ε := by
    rintro ⟨τ, k⟩ ⟨hτ, hk⟩
    rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero]
    exact max_lt (abs_lt.2 ⟨hτ.1, hτ.2⟩) hε
  have hball : ∀ p ∈ Ioo (-ε) ε ×ˢ K, ∃ i ∈ K, ball p (δ / 2) ⊆ ball ((0 : ℝ), i) (r i) := by
    intro p hp
    obtain ⟨⟨i, hi⟩, hsub'⟩ := hδb _ ⟨p.2, hp.2, rfl⟩
    refine ⟨i, hi, fun q hq => hsub' ?_⟩
    rw [mem_ball] at hq ⊢
    have := hfoot p hp
    calc dist q ((0 : ℝ), p.2) ≤ dist q p + dist p ((0 : ℝ), p.2) := dist_triangle _ _ _
      _ < δ / 2 + δ / 4 := add_lt_add hq (lt_of_lt_of_le this hεδ)
      _ < δ := by linarith
  refine ⟨ε, hε, by linarith, ?_, ?_⟩
  · intro p hp q hq hpq
    by_contra hne
    by_cases hclose : dist q p < δ / 2
    · obtain ⟨i, hi, hsub'⟩ := hball p hp
      have hpb : p ∈ T₀ ∩ ball ((0 : ℝ), i) (r i) :=
        ⟨hsub hp, hsub' (mem_ball_self (by positivity))⟩
      have hqb : q ∈ T₀ ∩ ball ((0 : ℝ), i) (r i) := ⟨hsub hq, hsub' hclose⟩
      have h := hΦb i hi p hpb q hqb
      rw [hpq, sub_self, norm_zero] at h
      have : ‖p - q‖ = 0 := by
        have := hc i hi
        nlinarith [norm_nonneg (p - q)]
      exact hne (sub_eq_zero.1 (norm_eq_zero.1 this))
    · push_neg at hclose
      rcases p with ⟨τ, k⟩
      obtain ⟨hτ, hk⟩ := hp
      obtain ⟨σ, k'⟩ := q
      obtain ⟨hσ, hk'⟩ := hq
      have hτσ : dist σ τ < δ / 2 := by
        rw [Real.dist_eq]
        have h1 := hτ.1; have h2 := hτ.2; have h3 := hσ.1; have h4 := hσ.2
        rw [abs_lt]; constructor <;> linarith
      have hkk : δ / 2 ≤ ‖k - k'‖ := by
        rw [Prod.dist_eq] at hclose
        rcases le_max_iff.1 hclose with h | h
        · linarith
        · rw [dist_comm, dist_eq_norm] at h; exact h
      have hmem : (k, k') ∈ P := ⟨⟨hk, hk'⟩, by simp only [mem_setOf_eq]; linarith⟩
      have hm1 := hmle _ hmem
      have hC0 : ∀ x ∈ K, ((0 : ℝ), x) ∈ C := fun x hx => ⟨⟨by linarith, by linarith⟩, hx⟩
      have hp1 : dist (Φ (τ, k)) (Φ (0, k)) < m / 2 :=
        hηb _ (hsubC ⟨hτ, hk⟩) _ (hC0 k hk) (lt_of_lt_of_le (hfoot (τ, k) ⟨hτ, hk⟩) hεη)
      have hq1 : dist (Φ (σ, k')) (Φ (0, k')) < m / 2 :=
        hηb _ (hsubC ⟨hσ, hk'⟩) _ (hC0 k' hk') (lt_of_lt_of_le (hfoot (σ, k') ⟨hσ, hk'⟩) hεη)
      have h4 := dist_triangle4 (Φ (0, k)) (Φ (τ, k)) (Φ (σ, k')) (Φ (0, k'))
      rw [hpq, dist_self] at h4
      rw [hpq, dist_comm] at hp1
      have hm1' : m ≤ dist (Φ (0, k)) (Φ (0, k')) := by
        rw [dist_eq_norm]; exact hm1
      linarith [h4, hp1, hq1, hm1']
  · intro p hp
    obtain ⟨i, hi, hsub'⟩ := hball p hp
    have hpb : p ∈ T₀ ∩ ball ((0 : ℝ), i) (r i) :=
      ⟨hsub hp, hsub' (mem_ball_self (by positivity))⟩
    have hset : Ioo (-ε) ε ×ˢ K = T₀ ∩ (Ioo (-ε) ε ×ˢ (univ : Set X)) := by
      ext ⟨a, b⟩
      simp only [hT₀, mem_prod, mem_inter_iff, mem_univ, and_true, mem_Ioo]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨⟨by linarith, by linarith⟩, h3⟩, h1, h2⟩
      · rintro ⟨⟨-, h3⟩, h1, h2⟩
        exact ⟨⟨h1, h2⟩, h3⟩
    rw [hset, fderivWithin_inter ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hp.1, mem_univ _⟩)]
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h := hDb i hi p hpb v
    rw [hv, norm_zero] at h
    have : ‖v‖ = 0 := by
      have := hc i hi
      nlinarith [norm_nonneg v]
    exact norm_eq_zero.1 this

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Set Topology

theorem solution {X E : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set X) (hK : IsCompact K) (hKc : Convex ℝ K) (hKu : UniqueDiffOn ℝ K) (ε₀ : ℝ)
    (hε₀ : 0 < ε₀) (Φ : ℝ × X → E) (hΦ : ContDiffOn ℝ 1 Φ (Ioo (-ε₀) ε₀ ×ˢ K))
    (hinj : InjOn (fun x => Φ (0, x)) K)
    (hd : ∀ x ∈ K, Function.Injective (fderivWithin ℝ Φ (Ioo (-ε₀) ε₀ ×ˢ K) (0, x))) :
    ∃ ε > 0, ε ≤ ε₀ ∧ InjOn Φ (Ioo (-ε) ε ×ˢ K) ∧
      ∀ p ∈ Ioo (-ε) ε ×ˢ K, Function.Injective (fderivWithin ℝ Φ (Ioo (-ε) ε ×ˢ K) p) :=
  exists_injOn_prod_Ioo_of_injective_fderivWithin K hK hKc hKu ε₀ hε₀ Φ hΦ hinj hd
