-- Prove2me | solution 1 for FiniteEnergyPlane.comp_family_C1_estimates
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-06T18:25:53.337469+00:00
-- url     : https://prove2.me/submissions/84446d5f-2f10-42b4-84b0-03adfdfe7e18

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension



namespace FiniteEnergyPlane

open Metric Set

theorem comp_family_C1_estimates_aux {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ψ : P → ℂ → ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hΨ : ∀ x : P × ℂ, ‖x.1‖ ≤ ρ → ‖x.2‖ ≤ 1 → ContDiffAt ℝ 1 (fun x : P × ℂ => Ψ x.1 x.2) x)
    (hΨ0 : ∀ z, Ψ 0 z = z)
    (hmaps : ∀ p : P, ‖p‖ ≤ ρ → ∀ z ∈ closedBall (0 : ℂ) 1, Ψ p z ∈ closedBall (0 : ℂ) 1)
    (u : ℂ → E) (hu : ContDiffOn ℝ 1 u (closedBall 0 1)) (ε : ℝ) (hε : 0 < ε) :
    ∃ r > 0, r ≤ ρ ∧ ∃ δ > 0, ∃ L : ℝ, ∀ w : ℂ → E, ContDiffOn ℝ 1 w (closedBall 0 1) →
      (∀ z ∈ closedBall (0 : ℂ) 1, ‖w z - u z‖ ≤ δ ∧
        ‖fderivWithin ℝ w (closedBall 0 1) z - fderivWithin ℝ u (closedBall 0 1) z‖ ≤ δ) →
      ∀ p ∈ closedBall (0 : P) r,
        (∀ z ∈ closedBall (0 : ℂ) 1, ‖w (Ψ p z) - u z‖ ≤ ε ∧
          ‖fderivWithin ℝ (fun z => w (Ψ p z)) (closedBall 0 1) z -
            fderivWithin ℝ u (closedBall 0 1) z‖ ≤ ε) ∧
        ∀ q ∈ closedBall (0 : P) r, ∀ z ∈ closedBall (0 : ℂ) 1,
          ‖w (Ψ p z) - w (Ψ q z) - fderivWithin ℝ u (closedBall 0 1) z
              (fderiv ℝ (fun p => Ψ p z) 0 (p - q))‖ ≤ ε * ‖p - q‖ ∧
          ‖w (Ψ p z) - w (Ψ q z)‖ ≤ L * ‖p - q‖ := by
  set D := closedBall (0 : ℂ) 1 with hD
  set K := closedBall (0 : P) ρ ×ˢ D with hK
  set Ψu : P × ℂ → ℂ := fun x => Ψ x.1 x.2 with hΨu
  set Ψ' := fderiv ℝ Ψu with hΨ'
  set Du := fderivWithin ℝ u D with hDu
  have hUD : UniqueDiffOn ℝ D := uniqueDiffOn_convex (convex_closedBall 0 1)
    ⟨0, mem_interior_iff_mem_nhds.2 (closedBall_mem_nhds 0 one_pos)⟩
  have hDc : IsCompact D := isCompact_closedBall 0 1
  have hKc : IsCompact K := (isCompact_closedBall 0 ρ).prod hDc
  have hmemK : ∀ x ∈ K, ‖x.1‖ ≤ ρ ∧ ‖x.2‖ ≤ 1 := fun x hx => by
    simpa [hK, hD, mem_prod, mem_closedBall, dist_zero_right] using hx
  have hKmem : ∀ (p : P) (z : ℂ), ‖p‖ ≤ ρ → z ∈ D → ((p, z) : P × ℂ) ∈ K := fun p z hp hz =>
    ⟨by simpa [mem_closedBall, dist_zero_right] using hp, hz⟩
  have hzD : ∀ z ∈ D, ‖z‖ ≤ 1 := fun z hz => by simpa [hD, mem_closedBall, dist_zero_right] using hz
  have hpd : ∀ x ∈ K, HasFDerivAt Ψu (Ψ' x) x := fun x hx =>
    ((hΨ x (hmemK x hx).1 (hmemK x hx).2).differentiableAt (by norm_num)).hasFDerivAt
  have hΨc : ContinuousOn Ψu K := fun x hx =>
    (hΨ x (hmemK x hx).1 (hmemK x hx).2).continuousAt.continuousWithinAt
  have hΨ'c : ContinuousOn Ψ' K := fun x hx =>
    ((hΨ x (hmemK x hx).1 (hmemK x hx).2).fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  have hDuc : ContinuousOn Du D := hu.continuousOn_fderivWithin hUD le_rfl
  have huc : ContinuousOn u D := hu.continuousOn
  obtain ⟨BΨ0, hBΨ0⟩ := hKc.exists_bound_of_continuousOn hΨ'c
  obtain ⟨Bu0, hBu0⟩ := hDc.exists_bound_of_continuousOn hDuc
  set BΨ := max BΨ0 0 with hBΨdef
  set Bu := max Bu0 0 with hBudef
  have hBΨ : ∀ x ∈ K, ‖Ψ' x‖ ≤ BΨ := fun x hx => (hBΨ0 x hx).trans (le_max_left _ _)
  have hBu : ∀ z ∈ D, ‖Du z‖ ≤ Bu := fun z hz => (hBu0 z hz).trans (le_max_left _ _)
  have hBΨn : 0 ≤ BΨ := le_max_right _ _
  have hBun : 0 ≤ Bu := le_max_right _ _
  set ε₁ := ε / (3 * (BΨ + 1)) with hε₁def
  set ε₂ := ε / (3 * (Bu + 1)) with hε₂def
  have hε₁ : 0 < ε₁ := by positivity
  have hε₂ : 0 < ε₂ := by positivity
  have hε₁B : ε₁ * BΨ ≤ ε / 3 := by
    rw [hε₁def, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hε₂B : Bu * ε₂ ≤ ε / 3 := by
    rw [hε₂def, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hε₁3 : ε₁ ≤ ε / 3 := by
    rw [hε₁def, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨s₁, hs₁, hs₁'⟩ :=
    Metric.uniformContinuousOn_iff.1 (hDc.uniformContinuousOn_of_continuous hDuc) ε₁ hε₁
  obtain ⟨s₀, hs₀, hs₀'⟩ :=
    Metric.uniformContinuousOn_iff.1 (hDc.uniformContinuousOn_of_continuous huc) (ε / 3)
      (by positivity)
  obtain ⟨s₂, hs₂, hs₂'⟩ :=
    Metric.uniformContinuousOn_iff.1 (hKc.uniformContinuousOn_of_continuous hΨc) (min s₀ s₁)
      (lt_min hs₀ hs₁)
  obtain ⟨s₃, hs₃, hs₃'⟩ :=
    Metric.uniformContinuousOn_iff.1 (hKc.uniformContinuousOn_of_continuous hΨ'c) ε₂ hε₂
  set r := min ρ (min (s₂ / 2) (s₃ / 2)) with hrdef
  have hr : 0 < r := lt_min hρ (lt_min (half_pos hs₂) (half_pos hs₃))
  have hrρ : r ≤ ρ := min_le_left _ _
  have hrs₂ : r < s₂ := (min_le_right _ _).trans_lt
    ((min_le_left _ _).trans_lt (half_lt_self hs₂))
  have hrs₃ : r < s₃ := (min_le_right _ _).trans_lt
    ((min_le_right _ _).trans_lt (half_lt_self hs₃))
  set δ := min ε₁ (ε / 3) with hδdef
  have hδ : 0 < δ := lt_min hε₁ (by positivity)
  -- closeness of the family to the identity, uniformly on `D`
  have hnear : ∀ p : P, ‖p‖ ≤ r → ∀ z ∈ D,
      ((p, z) : P × ℂ) ∈ K ∧ dist (Ψ p z) z < min s₀ s₁ ∧ ‖Ψ' (p, z) - Ψ' (0, z)‖ < ε₂ := by
    intro p hp z hz
    have hpK := hKmem p z (hp.trans hrρ) hz
    have h0K := hKmem 0 z (by simpa using hρ.le) hz
    have hd : dist ((p, z) : P × ℂ) (0, z) < s₂ ∧ dist ((p, z) : P × ℂ) (0, z) < s₃ := by
      rw [Prod.dist_eq, dist_self, dist_zero_right, max_eq_left (norm_nonneg _)]
      exact ⟨hp.trans_lt hrs₂, hp.trans_lt hrs₃⟩
    refine ⟨hpK, ?_, ?_⟩
    · have := hs₂' _ hpK _ h0K hd.1
      simpa [hΨu, hΨ0] using this
    · have := hs₃' _ hpK _ h0K hd.2
      rwa [dist_eq_norm] at this
  -- the common three-term estimate
  have est : ∀ y ∈ D, ∀ z ∈ D, dist y z < s₁ → ∀ Wd : ℂ →L[ℝ] E, ‖Wd - Du y‖ ≤ δ →
      ∀ (V V0 : ℂ) (n : ℝ), 0 ≤ n → ‖V‖ ≤ BΨ * n → ‖V - V0‖ ≤ ε₂ * n →
      ‖Wd V - Du z V0‖ ≤ ε * n := by
    intro y hy z hz hyz Wd hWd V V0 n hn hV hVV
    have hid : Wd V - Du z V0 = (Wd - Du y) V + (Du y - Du z) V + Du z (V - V0) := by
      simp only [ContinuousLinearMap.sub_apply, map_sub]; abel
    have h1 : ‖(Wd - Du y) V‖ ≤ ε₁ * (BΨ * n) :=
      ((Wd - Du y).le_opNorm V).trans (mul_le_mul (hWd.trans (min_le_left _ _)) hV
        (norm_nonneg _) hε₁.le)
    have h2 : ‖(Du y - Du z) V‖ ≤ ε₁ * (BΨ * n) := by
      have hc := hs₁' y hy z hz hyz
      rw [dist_eq_norm] at hc
      exact ((Du y - Du z).le_opNorm V).trans (mul_le_mul hc.le hV (norm_nonneg _) hε₁.le)
    have h3 : ‖Du z (V - V0)‖ ≤ Bu * (ε₂ * n) :=
      ((Du z).le_opNorm _).trans (mul_le_mul (hBu z hz) hVV (norm_nonneg _) hBun)
    rw [hid]
    calc ‖(Wd - Du y) V + (Du y - Du z) V + Du z (V - V0)‖
        ≤ ‖(Wd - Du y) V‖ + ‖(Du y - Du z) V‖ + ‖Du z (V - V0)‖ := norm_add₃_le
      _ ≤ ε₁ * (BΨ * n) + ε₁ * (BΨ * n) + Bu * (ε₂ * n) := by gcongr
      _ = (ε₁ * BΨ + ε₁ * BΨ + Bu * ε₂) * n := by ring
      _ ≤ (ε / 3 + ε / 3 + ε / 3) * n := by gcongr
      _ = ε * n := by ring
  -- parameter derivative at `0`
  have hfd0 : ∀ z ∈ D, ∀ h : P, fderiv ℝ (fun p => Ψ p z) 0 h = Ψ' (0, z) (h, 0) := by
    intro z hz h
    have h1 : HasFDerivAt (fun p : P => ((p, z) : P × ℂ))
        ((ContinuousLinearMap.id ℝ P).prod 0) 0 :=
      (hasFDerivAt_id (0 : P)).prodMk (hasFDerivAt_const z 0)
    have h2 := (hpd (0, z) (hKmem 0 z (by simpa using hρ.le) hz)).comp (0 : P) h1
    rw [show (fun p => Ψ p z) = Ψu ∘ (fun p : P => ((p, z) : P × ℂ)) from rfl, h2.fderiv]
    simp
  -- point derivative
  have hzd : ∀ p : P, ‖p‖ ≤ ρ → ∀ z ∈ D, HasFDerivAt (fun z => Ψ p z)
      ((Ψ' (p, z)).comp ((0 : ℂ →L[ℝ] P).prod (ContinuousLinearMap.id ℝ ℂ))) z := by
    intro p hp z hz
    have h1 : HasFDerivAt (fun z : ℂ => ((p, z) : P × ℂ))
        ((0 : ℂ →L[ℝ] P).prod (ContinuousLinearMap.id ℝ ℂ)) z :=
      (hasFDerivAt_const p z).prodMk (hasFDerivAt_id z)
    exact (hpd (p, z) (hKmem p z hp hz)).comp z h1
  have hT0 : ∀ z ∈ D, ∀ e : ℂ, Ψ' (0, z) (0, e) = e := by
    intro z hz e
    have h1 := hzd 0 (by simpa using hρ.le) z hz
    have h2 : HasFDerivAt (fun z => Ψ 0 z) (ContinuousLinearMap.id ℝ ℂ) z := by
      rw [show (fun z => Ψ 0 z) = fun z => z from funext hΨ0]; exact hasFDerivAt_id z
    have := congrArg (fun T : ℂ →L[ℝ] ℂ => T e) (h1.unique h2)
    simpa using this
  have hnorm1 : ∀ v : P, ‖((v, (0 : ℂ)) : P × ℂ)‖ = ‖v‖ := fun v => by
    rw [Prod.norm_def]; simp
  have hnorm2 : ∀ e : ℂ, ‖(((0 : P), e) : P × ℂ)‖ = ‖e‖ := fun e => by
    rw [Prod.norm_def]; simp
  refine ⟨r, hr, hrρ, δ, hδ, ε + Bu * BΨ, ?_⟩
  intro w hw hwu p hp
  have hpr : ‖p‖ ≤ r := by simpa [mem_closedBall, dist_zero_right] using hp
  have hwd : ∀ y ∈ D, HasFDerivWithinAt w (fderivWithin ℝ w D y) D y := fun y hy =>
    ((hw.differentiableOn (by norm_num)) y hy).hasFDerivWithinAt
  refine ⟨fun z hz => ?_, fun q hq z hz => ?_⟩
  · obtain ⟨hpK, hdist, hΨ'near⟩ := hnear p hpr z hz
    have hy : Ψ p z ∈ D := hmaps p (hpr.trans hrρ) z hz
    constructor
    · have h1 := (hwu (Ψ p z) hy).1
      have h2 := hs₀' _ hy _ hz (hdist.trans_le (min_le_left _ _))
      rw [dist_eq_norm] at h2
      calc ‖w (Ψ p z) - u z‖ = ‖(w (Ψ p z) - u (Ψ p z)) + (u (Ψ p z) - u z)‖ := by
            congr 1; abel
        _ ≤ ‖w (Ψ p z) - u (Ψ p z)‖ + ‖u (Ψ p z) - u z‖ := norm_add_le _ _
        _ ≤ ε / 3 + ε / 3 := add_le_add (h1.trans (min_le_right _ _)) h2.le
        _ ≤ ε := by linarith
    · have hcomp : HasFDerivWithinAt (fun z => w (Ψ p z))
          ((fderivWithin ℝ w D (Ψ p z)).comp
            ((Ψ' (p, z)).comp ((0 : ℂ →L[ℝ] P).prod (ContinuousLinearMap.id ℝ ℂ)))) D z :=
        (hwd (Ψ p z) hy).comp z (hzd p (hpr.trans hrρ) z hz).hasFDerivWithinAt
          (fun z' hz' => hmaps p (hpr.trans hrρ) z' hz')
      rw [hcomp.fderivWithin (hUD z hz)]
      refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun e => ?_
      have := est (Ψ p z) hy z hz (hdist.trans_le (min_le_right _ _))
        (fderivWithin ℝ w D (Ψ p z)) (hwu (Ψ p z) hy).2 (Ψ' (p, z) (0, e)) e ‖e‖ (norm_nonneg _)
        (by
          have := (Ψ' (p, z)).le_opNorm ((0 : P), e)
          rw [hnorm2] at this
          exact this.trans (mul_le_mul_of_nonneg_right (hBΨ _ hpK) (norm_nonneg _)))
        (by
          have := (Ψ' (p, z) - Ψ' (0, z)).le_opNorm ((0 : P), e)
          rw [hnorm2, ContinuousLinearMap.sub_apply, hT0 z hz] at this
          exact this.trans (mul_le_mul_of_nonneg_right hΨ'near.le (norm_nonneg _)))
      simpa using this
  · have hqr : ‖q‖ ≤ r := by simpa [mem_closedBall, dist_zero_right] using hq
    set v := p - q with hv
    have hcmem : ∀ t ∈ Icc (0 : ℝ) 1, q + t • v ∈ closedBall (0 : P) r := fun t ht =>
      (convex_closedBall (0 : P) r).add_smul_sub_mem hq hp ht
    have hcn : ∀ t ∈ Icc (0 : ℝ) 1, ‖q + t • v‖ ≤ r := fun t ht => by
      simpa [mem_closedBall, dist_zero_right] using hcmem t ht
    set X := Du z (Ψ' (0, z) (v, 0)) with hX
    have hγ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => Ψ (q + t • v) z)
        (Ψ' (q + t • v, z) (v, 0)) t := by
      intro t ht
      have h1 : HasDerivAt (fun t : ℝ => q + t • v) v t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_add q
      have h2 := h1.prodMk (hasDerivAt_const t z)
      exact (hpd _ (hKmem _ z ((hcn t ht).trans hrρ) hz)).comp_hasDerivAt t h2
    have hmapsγ : MapsTo (fun t : ℝ => Ψ (q + t • v) z) (Icc 0 1) D := fun t ht =>
      hmaps _ ((hcn t ht).trans hrρ) z hz
    have hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt
        (fun t : ℝ => w (Ψ (q + t • v) z) - t • X)
        (fderivWithin ℝ w D (Ψ (q + t • v) z) (Ψ' (q + t • v, z) (v, 0)) - (1 : ℝ) • X)
        (Icc 0 1) t := by
      intro t ht
      have h1 := (hwd _ (hmapsγ ht)).comp_hasDerivWithinAt t (hγ t ht).hasDerivWithinAt hmapsγ
      exact h1.sub ((hasDerivAt_id t).smul_const X).hasDerivWithinAt
    have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
        ‖fderivWithin ℝ w D (Ψ (q + t • v) z) (Ψ' (q + t • v, z) (v, 0)) - (1 : ℝ) • X‖ ≤
          ε * ‖v‖ := by
      intro t ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
      obtain ⟨hcK, hdist, hΨ'near⟩ := hnear _ (hcn t ht') z hz
      have hy := hmapsγ ht'
      rw [one_smul, hX]
      exact est _ hy z hz (hdist.trans_le (min_le_right _ _)) _ (hwu _ hy).2 _ _ ‖v‖
        (norm_nonneg _)
        (by
          have := (Ψ' (q + t • v, z)).le_opNorm (v, (0 : ℂ))
          rw [hnorm1] at this
          exact this.trans (mul_le_mul_of_nonneg_right (hBΨ _ hcK) (norm_nonneg _)))
        (by
          have := (Ψ' (q + t • v, z) - Ψ' (0, z)).le_opNorm (v, (0 : ℂ))
          rw [hnorm1, ContinuousLinearMap.sub_apply] at this
          exact this.trans (mul_le_mul_of_nonneg_right hΨ'near.le (norm_nonneg _)))
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hf hbound 1 (right_mem_Icc.2 zero_le_one)
    simp only [zero_smul, add_zero, one_smul, sub_zero, hv, add_sub_cancel] at hmv
    have hexp : ‖w (Ψ p z) - w (Ψ q z) - Du z (fderiv ℝ (fun p => Ψ p z) 0 (p - q))‖ ≤
        ε * ‖p - q‖ := by
      rw [hfd0 z hz]
      have : w (Ψ p z) - w (Ψ q z) - Du z (Ψ' (0, z) (p - q, 0)) =
          w (Ψ p z) - Du z (Ψ' (0, z) (p - q, 0)) - w (Ψ q z) := by abel
      rw [this]; simpa using hmv
    refine ⟨hexp, ?_⟩
    have hXb : ‖Du z (fderiv ℝ (fun p => Ψ p z) 0 (p - q))‖ ≤ Bu * BΨ * ‖p - q‖ := by
      rw [hfd0 z hz]
      have h1 := (Du z).le_opNorm (Ψ' (0, z) (p - q, 0))
      have h2 := (Ψ' (0, z)).le_opNorm (p - q, (0 : ℂ))
      rw [hnorm1] at h2
      have h3 := hBΨ _ (hKmem 0 z (by simpa using hρ.le) hz)
      calc _ ≤ ‖Du z‖ * ‖Ψ' (0, z) (p - q, 0)‖ := h1
        _ ≤ Bu * (BΨ * ‖p - q‖) := mul_le_mul (hBu z hz)
            (h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))) (norm_nonneg _) hBun
        _ = Bu * BΨ * ‖p - q‖ := by ring
    calc ‖w (Ψ p z) - w (Ψ q z)‖
        = ‖(w (Ψ p z) - w (Ψ q z) - Du z (fderiv ℝ (fun p => Ψ p z) 0 (p - q))) +
            Du z (fderiv ℝ (fun p => Ψ p z) 0 (p - q))‖ := by congr 1; abel
      _ ≤ ε * ‖p - q‖ + Bu * BΨ * ‖p - q‖ := (norm_add_le _ _).trans (add_le_add hexp hXb)
      _ = (ε + Bu * BΨ) * ‖p - q‖ := by ring

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Set

theorem solution {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ψ : P → ℂ → ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hΨ : ∀ x : P × ℂ, ‖x.1‖ ≤ ρ → ‖x.2‖ ≤ 1 → ContDiffAt ℝ 1 (fun x : P × ℂ => Ψ x.1 x.2) x)
    (hΨ0 : ∀ z, Ψ 0 z = z)
    (hmaps : ∀ p : P, ‖p‖ ≤ ρ → ∀ z ∈ closedBall (0 : ℂ) 1, Ψ p z ∈ closedBall (0 : ℂ) 1)
    (u : ℂ → E) (hu : ContDiffOn ℝ 1 u (closedBall 0 1)) (ε : ℝ) (hε : 0 < ε) :
    ∃ r > 0, r ≤ ρ ∧ ∃ δ > 0, ∃ L : ℝ, ∀ w : ℂ → E, ContDiffOn ℝ 1 w (closedBall 0 1) →
      (∀ z ∈ closedBall (0 : ℂ) 1, ‖w z - u z‖ ≤ δ ∧
        ‖fderivWithin ℝ w (closedBall 0 1) z - fderivWithin ℝ u (closedBall 0 1) z‖ ≤ δ) →
      ∀ p ∈ closedBall (0 : P) r,
        (∀ z ∈ closedBall (0 : ℂ) 1, ‖w (Ψ p z) - u z‖ ≤ ε ∧
          ‖fderivWithin ℝ (fun z => w (Ψ p z)) (closedBall 0 1) z -
            fderivWithin ℝ u (closedBall 0 1) z‖ ≤ ε) ∧
        ∀ q ∈ closedBall (0 : P) r, ∀ z ∈ closedBall (0 : ℂ) 1,
          ‖w (Ψ p z) - w (Ψ q z) - fderivWithin ℝ u (closedBall 0 1) z
              (fderiv ℝ (fun p => Ψ p z) 0 (p - q))‖ ≤ ε * ‖p - q‖ ∧
          ‖w (Ψ p z) - w (Ψ q z)‖ ≤ L * ‖p - q‖ :=
  comp_family_C1_estimates_aux Ψ ρ hρ hΨ hΨ0 hmaps u hu ε hε
