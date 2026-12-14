-- Prove2me | solution 1 for PoincareFormalization.exists_sphereMap_hurewiczMap
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-14T04:34:07.6482+00:00
-- url     : https://prove2.me/submissions/0e172758-3710-46ce-a4fe-ff0d928f291e

import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Definitions.hex_5d.hex_16.Def_PoincareFormalization_HurewiczMap

set_option autoImplicit false

open scoped Topology
open CategoryTheory PoincareFormalization

namespace HurewiczMapTheory

/-! ### Continuity and quotient-map properties of `cubeToSphere` -/

lemma continuous_cubeCenteredVec (n : ℕ) : Continuous (cubeCenteredVec n) := by
  unfold cubeCenteredVec
  refine (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp (continuous_pi fun i => ?_)
  exact (continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))).sub continuous_const

lemma continuous_cubeSupNorm (n : ℕ) (hn : 1 ≤ n) : Continuous (cubeSupNorm n hn) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hgen : ∀ (S : Finset (Fin n)) (hS : S.Nonempty),
      Continuous (fun u : Fin n → unitInterval => S.sup' hS (fun i => |cubeCenteredVec n u i|)) := by
    intro S hS
    induction S using Finset.cons_induction with
    | empty => exact absurd rfl hS.ne_empty
    | cons a s has ih =>
      rcases s.eq_empty_or_nonempty with rfl | hs
      · simp only [Finset.cons_empty, Finset.sup'_singleton]
        exact continuous_abs.comp
          ((continuous_apply a).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ)).comp
            (continuous_cubeCenteredVec n)))
      · simp only [Finset.sup'_cons hs]
        exact (continuous_abs.comp
          ((continuous_apply a).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ)).comp
            (continuous_cubeCenteredVec n)))).max (ih hs)
  exact hgen Finset.univ Finset.univ_nonempty

lemma cubeSupNorm_eq_zero_iff (n : ℕ) (hn : 1 ≤ n) (u : Fin n → unitInterval) :
    cubeSupNorm n hn u = 0 ↔ cubeCenteredVec n u = 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  constructor
  · intro h0
    ext i
    have hle : |cubeCenteredVec n u i| ≤ cubeSupNorm n hn u :=
      Finset.le_sup' (fun j => |cubeCenteredVec n u j|) (Finset.mem_univ i)
    rw [h0] at hle
    exact abs_nonpos_iff.mp hle
  · intro hv0
    refine le_antisymm ?_ (cubeSupNorm_nonneg n hn u)
    refine Finset.sup'_le Finset.univ_nonempty _ fun i _ => ?_
    rw [hv0]
    simp

lemma continuous_cubeToBall (n : ℕ) (hn : 1 ≤ n) : Continuous (cubeToBall n hn) := by
  rw [continuous_iff_continuousAt]
  intro u
  by_cases hv : cubeCenteredVec n u = 0
  · rw [ContinuousAt]
    have hval : cubeToBall n hn u = 0 := by dsimp [cubeToBall]; rw [if_pos hv]
    rw [hval, Metric.tendsto_nhds]
    intro ε hε
    have hM0 : cubeSupNorm n hn u = 0 := (cubeSupNorm_eq_zero_iff n hn u).mpr hv
    have hMc : ContinuousAt (cubeSupNorm n hn) u := (continuous_cubeSupNorm n hn).continuousAt
    rw [ContinuousAt, hM0, Metric.tendsto_nhds] at hMc
    filter_upwards [hMc ε hε] with u' hu'
    rw [dist_zero_right, norm_cubeToBall]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (cubeSupNorm_nonneg n hn u')] at hu'
    exact hu'
  · have hopen : IsOpen ((cubeCenteredVec n) ⁻¹' ({0}ᶜ)) :=
      isOpen_compl_singleton.preimage (continuous_cubeCenteredVec n)
    have hnhds : (cubeCenteredVec n) ⁻¹' ({0}ᶜ) ∈ nhds u := hopen.mem_nhds hv
    have hdiv : ContinuousAt (fun u' => cubeSupNorm n hn u' / ‖cubeCenteredVec n u'‖) u :=
      (continuous_cubeSupNorm n hn).continuousAt.div
        (continuous_norm.comp (continuous_cubeCenteredVec n)).continuousAt
        (norm_ne_zero_iff.mpr hv)
    have hsmul : ContinuousAt
        (fun u' => (cubeSupNorm n hn u' / ‖cubeCenteredVec n u'‖) • cubeCenteredVec n u') u :=
      hdiv.smul (continuous_cubeCenteredVec n).continuousAt
    have hval : cubeToBall n hn u =
        (cubeSupNorm n hn u / ‖cubeCenteredVec n u‖) • cubeCenteredVec n u := by
      dsimp [cubeToBall]; rw [if_neg hv]
    rw [ContinuousAt, hval]
    refine Filter.Tendsto.congr' ?_ hsmul
    filter_upwards [hnhds] with u' hu'
    have hu'' : cubeCenteredVec n u' ≠ 0 := hu'
    dsimp [cubeToBall]
    rw [if_neg hu'']

lemma continuous_ballToSphereVec (n : ℕ) : Continuous (ballToSphereVec n) := by
  unfold ballToSphereVec
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp (continuous_pi fun k => ?_)
  refine Fin.lastCases ?_ (fun i => ?_) k
  · simp only [Fin.snoc_last]
    exact (continuous_const.mul (continuous_norm.pow 2)).sub continuous_const
  · simp only [Fin.snoc_castSucc]
    have hrad : Continuous fun w : EuclideanSpace ℝ (Fin n) =>
        2 * Real.sqrt (1 - ‖w‖ ^ 2) :=
      continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub (continuous_norm.pow 2)))
    have hcoord : Continuous fun w : EuclideanSpace ℝ (Fin n) => w.ofLp i :=
      (continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ))
    exact hrad.mul hcoord

lemma continuous_cubeToSphere (n : ℕ) (hn : 1 ≤ n) : Continuous (cubeToSphere n hn) :=
  Continuous.subtype_mk ((continuous_ballToSphereVec n).comp (continuous_cubeToBall n hn)) _

/-! ### Boundary characterization, injectivity off boundary, and surjectivity -/

lemma cubeSupNorm_eq_one_iff_boundary (n : ℕ) (hn : 1 ≤ n) (u : Fin n → unitInterval) :
    cubeSupNorm n hn u = 1 ↔ u ∈ Cube.boundary (Fin n) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  constructor
  · intro h1
    by_contra hnb
    have hlt : cubeSupNorm n hn u < 1 := by
      unfold cubeSupNorm
      rw [Finset.sup'_lt_iff]
      intro i _
      have hi0 : (u i : ℝ) ≠ 0 := fun h => hnb ⟨i, Or.inl (Subtype.ext h)⟩
      have hi1 : (u i : ℝ) ≠ 1 := fun h => hnb ⟨i, Or.inr (Subtype.ext h)⟩
      have h0lt : 0 < (u i : ℝ) := lt_of_le_of_ne (u i).2.1 hi0.symm
      have hlt1 : (u i : ℝ) < 1 := lt_of_le_of_ne (u i).2.2 hi1
      rw [abs_lt]
      change -1 < 2 * (u i : ℝ) - 1 ∧ 2 * (u i : ℝ) - 1 < 1
      exact ⟨by linarith, by linarith⟩
    linarith
  · rintro ⟨i, hi0 | hi1⟩
    · refine le_antisymm (cubeSupNorm_le_one n hn u) ?_
      have hle : |cubeCenteredVec n u i| ≤ cubeSupNorm n hn u :=
        Finset.le_sup' (fun j => |cubeCenteredVec n u j|) (Finset.mem_univ i)
      have hval : |cubeCenteredVec n u i| = 1 := by
        change |2 * (u i : ℝ) - 1| = 1
        rw [hi0]; norm_num
      linarith
    · refine le_antisymm (cubeSupNorm_le_one n hn u) ?_
      have hle : |cubeCenteredVec n u i| ≤ cubeSupNorm n hn u :=
        Finset.le_sup' (fun j => |cubeCenteredVec n u j|) (Finset.mem_univ i)
      have hval : |cubeCenteredVec n u i| = 1 := by
        change |2 * (u i : ℝ) - 1| = 1
        rw [hi1]; norm_num
      linarith

lemma cubeToSphere_eq_northPole_iff (n : ℕ) (hn : 1 ≤ n) (u : Fin n → unitInterval) :
    cubeToSphere n hn u = northPole n ↔ u ∈ Cube.boundary (Fin n) := by
  rw [← cubeSupNorm_eq_one_iff_boundary n hn u, ← norm_cubeToBall n hn u]
  set w := cubeToBall n hn u
  have hw_le : ‖w‖ ≤ 1 := (norm_cubeToBall n hn u).trans_le (cubeSupNorm_le_one n hn u)
  constructor
  · intro heq
    have hlast : (ballToSphereVec n w).ofLp (Fin.last n) =
        (EuclideanSpace.single (Fin.last n) (1 : ℝ)).ofLp (Fin.last n) :=
      congrFun (congrArg WithLp.ofLp (congrArg Subtype.val heq)) (Fin.last n)
    rw [ballToSphereVec_last] at hlast
    have hs : (EuclideanSpace.single (Fin.last n) (1 : ℝ)).ofLp (Fin.last n) = 1 := by simp
    rw [hs] at hlast
    nlinarith [norm_nonneg w]
  · intro hw1
    apply Subtype.ext
    ext k
    refine Fin.lastCases ?_ (fun i => ?_) k
    · change (ballToSphereVec n w).ofLp (Fin.last n) =
        (EuclideanSpace.single (Fin.last n) (1 : ℝ)).ofLp (Fin.last n)
      rw [ballToSphereVec_last, hw1]
      simp; ring
    · change (ballToSphereVec n w).ofLp i.castSucc =
        (EuclideanSpace.single (Fin.last n) (1 : ℝ)).ofLp i.castSucc
      rw [ballToSphereVec_castSucc, hw1]
      have hne : i.castSucc ≠ Fin.last n := Fin.castSucc_ne_last i
      simp [hne]

lemma cubeToBall_injective (n : ℕ) (hn : 1 ≤ n) :
    Function.Injective (cubeToBall n hn) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  intro u₁ u₂ heq
  have hM : cubeSupNorm n hn u₁ = cubeSupNorm n hn u₂ := by
    rw [← norm_cubeToBall n hn u₁, ← norm_cubeToBall n hn u₂, heq]
  by_cases hv₁ : cubeCenteredVec n u₁ = 0
  · have hM₁ : cubeSupNorm n hn u₁ = 0 := (cubeSupNorm_eq_zero_iff n hn u₁).mpr hv₁
    have hM₂ : cubeSupNorm n hn u₂ = 0 := by linarith
    have hv₂ : cubeCenteredVec n u₂ = 0 := (cubeSupNorm_eq_zero_iff n hn u₂).mp hM₂
    funext i
    apply Subtype.ext
    have h1 : 2 * (u₁ i : ℝ) - 1 = 0 := congrFun (congrArg WithLp.ofLp hv₁) i
    have h2 : 2 * (u₂ i : ℝ) - 1 = 0 := congrFun (congrArg WithLp.ofLp hv₂) i
    linarith
  · have hM₁_pos : 0 < cubeSupNorm n hn u₁ :=
      lt_of_le_of_ne (cubeSupNorm_nonneg n hn u₁)
        (fun h => hv₁ ((cubeSupNorm_eq_zero_iff n hn u₁).mp h.symm))
    have hM₂_pos : 0 < cubeSupNorm n hn u₂ := by linarith
    have hv₂ : cubeCenteredVec n u₂ ≠ 0 := fun h =>
      hM₂_pos.ne' ((cubeSupNorm_eq_zero_iff n hn u₂).mpr h)
    dsimp [cubeToBall] at heq
    rw [if_neg hv₁, if_neg hv₂, ← hM] at heq
    set c₁ := cubeSupNorm n hn u₁ / ‖cubeCenteredVec n u₁‖
    set c₂ := cubeSupNorm n hn u₁ / ‖cubeCenteredVec n u₂‖
    have hc₁_pos : 0 < c₁ := div_pos hM₁_pos (norm_pos_iff.mpr hv₁)
    have hc₂_pos : 0 < c₂ := div_pos hM₁_pos (norm_pos_iff.mpr hv₂)
    have hsup_eq : Finset.univ.sup' Finset.univ_nonempty
        (fun i => |(c₁ • cubeCenteredVec n u₁).ofLp i|) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i => |(c₂ • cubeCenteredVec n u₂).ofLp i|) := by rw [heq]
    have hpull : ∀ (c : ℝ) (hc : 0 < c) (u : Fin n → unitInterval),
        Finset.univ.sup' Finset.univ_nonempty
          (fun i => |(c • cubeCenteredVec n u).ofLp i|) = c * cubeSupNorm n hn u := by
      intro c hc u
      apply le_antisymm
      · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ => ?_
        change |c * cubeCenteredVec n u i| ≤ _
        rw [abs_mul, abs_of_pos hc]
        exact mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun j => |cubeCenteredVec n u j|) (Finset.mem_univ i)) hc.le
      · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun j => |cubeCenteredVec n u j|)
        have hval : c * cubeSupNorm n hn u = |(c • cubeCenteredVec n u).ofLp i| := by
          unfold cubeSupNorm
          rw [hi]
          change c * |cubeCenteredVec n u i| = |c * cubeCenteredVec n u i|
          rw [abs_mul, abs_of_pos hc]
        rw [hval]
        exact Finset.le_sup' (fun j => |(c • cubeCenteredVec n u).ofLp j|) (Finset.mem_univ i)
    rw [hpull c₁ hc₁_pos u₁, hpull c₂ hc₂_pos u₂, ← hM] at hsup_eq
    have hc_eq : c₁ = c₂ := mul_right_cancel₀ hM₁_pos.ne' hsup_eq
    rw [hc_eq] at heq
    have hv_eq : cubeCenteredVec n u₁ = cubeCenteredVec n u₂ :=
      smul_right_injective _ hc₂_pos.ne' heq
    funext i
    apply Subtype.ext
    have hi : 2 * (u₁ i : ℝ) - 1 = 2 * (u₂ i : ℝ) - 1 :=
      congrFun (congrArg WithLp.ofLp hv_eq) i
    linarith

lemma cubeToSphere_fiber (n : ℕ) (hn : 1 ≤ n) {u₁ u₂ : Fin n → unitInterval}
    (heq : cubeToSphere n hn u₁ = cubeToSphere n hn u₂) :
    u₁ = u₂ ∨ (u₁ ∈ Cube.boundary (Fin n) ∧ u₂ ∈ Cube.boundary (Fin n)) := by
  by_cases hb₁ : u₁ ∈ Cube.boundary (Fin n)
  · right
    have hnp₁ : cubeToSphere n hn u₁ = northPole n :=
      (cubeToSphere_eq_northPole_iff n hn u₁).mpr hb₁
    have hnp₂ : cubeToSphere n hn u₂ = northPole n := heq.symm.trans hnp₁
    exact ⟨hb₁, (cubeToSphere_eq_northPole_iff n hn u₂).mp hnp₂⟩
  · left
    have hM₁_lt : ‖cubeToBall n hn u₁‖ < 1 :=
      lt_of_le_of_ne ((norm_cubeToBall n hn u₁).trans_le (cubeSupNorm_le_one n hn u₁))
        (fun h1 => hb₁ ((cubeSupNorm_eq_one_iff_boundary n hn u₁).mp
          ((norm_cubeToBall n hn u₁).symm.trans h1)))
    set w₁ := cubeToBall n hn u₁
    set w₂ := cubeToBall n hn u₂
    have hlast : (ballToSphereVec n w₁).ofLp (Fin.last n) =
        (ballToSphereVec n w₂).ofLp (Fin.last n) :=
      congrFun (congrArg WithLp.ofLp (congrArg Subtype.val heq)) (Fin.last n)
    rw [ballToSphereVec_last, ballToSphereVec_last] at hlast
    have hnorm_sq : ‖w₁‖ ^ 2 = ‖w₂‖ ^ 2 := by linarith
    have hrad_pos : 0 < 2 * Real.sqrt (1 - ‖w₁‖ ^ 2) := by
      have h1 : 0 < 1 - ‖w₁‖ ^ 2 := by nlinarith [norm_nonneg w₁]
      positivity
    have hw_eq : w₁ = w₂ := by
      ext i
      have hi : (ballToSphereVec n w₁).ofLp i.castSucc =
          (ballToSphereVec n w₂).ofLp i.castSucc :=
        congrFun (congrArg WithLp.ofLp (congrArg Subtype.val heq)) i.castSucc
      rw [ballToSphereVec_castSucc, ballToSphereVec_castSucc, ← hnorm_sq] at hi
      exact mul_left_cancel₀ hrad_pos.ne' hi
    exact cubeToBall_injective n hn hw_eq

lemma surjective_cubeToBall_closedBall (n : ℕ) (hn : 1 ≤ n)
    {w : EuclideanSpace ℝ (Fin n)} (hw : ‖w‖ ≤ 1) :
    ∃ u : Fin n → unitInterval, cubeToBall n hn u = w := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  by_cases hw0 : w = 0
  · subst hw0
    let u₀ : Fin n → unitInterval := fun _ => ⟨1 / 2, by norm_num, by norm_num⟩
    refine ⟨u₀, ?_⟩
    have hv0 : cubeCenteredVec n u₀ = 0 := by
      ext i; change 2 * (1 / 2 : ℝ) - 1 = 0; ring
    dsimp [cubeToBall]
    rw [if_pos hv0]
  · let Mw : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i => |w.ofLp i|)
    have hMw_pos : 0 < Mw := by
      by_contra hle
      push Not at hle
      apply hw0
      ext i
      have hi : |w.ofLp i| ≤ Mw :=
        Finset.le_sup' (fun j => |w.ofLp j|) (Finset.mem_univ i)
      exact abs_nonpos_iff.mp (hi.trans hle)
    let u : Fin n → unitInterval := fun i =>
      ⟨((‖w‖ / Mw) * w.ofLp i + 1) / 2,
        by
          have hbound : |(‖w‖ / Mw) * w.ofLp i| ≤ 1 := by
            rw [abs_mul, abs_of_nonneg (div_nonneg (norm_nonneg w) hMw_pos.le)]
            have hi : |w.ofLp i| ≤ Mw :=
              Finset.le_sup' (fun j => |w.ofLp j|) (Finset.mem_univ i)
            calc (‖w‖ / Mw) * |w.ofLp i| ≤ (‖w‖ / Mw) * Mw :=
                  mul_le_mul_of_nonneg_left hi (div_nonneg (norm_nonneg w) hMw_pos.le)
              _ = ‖w‖ := div_mul_cancel₀ _ hMw_pos.ne'
              _ ≤ 1 := hw
          have hlow := (abs_le.mp hbound).1
          linarith,
        by
          have hbound : |(‖w‖ / Mw) * w.ofLp i| ≤ 1 := by
            rw [abs_mul, abs_of_nonneg (div_nonneg (norm_nonneg w) hMw_pos.le)]
            have hi : |w.ofLp i| ≤ Mw :=
              Finset.le_sup' (fun j => |w.ofLp j|) (Finset.mem_univ i)
            calc (‖w‖ / Mw) * |w.ofLp i| ≤ (‖w‖ / Mw) * Mw :=
                  mul_le_mul_of_nonneg_left hi (div_nonneg (norm_nonneg w) hMw_pos.le)
              _ = ‖w‖ := div_mul_cancel₀ _ hMw_pos.ne'
              _ ≤ 1 := hw
          have hhigh := (abs_le.mp hbound).2
          linarith⟩
    have hv : cubeCenteredVec n u = (‖w‖ / Mw) • w := by
      ext i
      change 2 * (((‖w‖ / Mw) * w.ofLp i + 1) / 2) - 1 = (‖w‖ / Mw) * w.ofLp i
      ring
    have hc_pos : 0 < ‖w‖ / Mw := div_pos (norm_pos_iff.mpr hw0) hMw_pos
    have hv_ne : cubeCenteredVec n u ≠ 0 := by
      rw [hv]
      exact smul_ne_zero hc_pos.ne' hw0
    have hM_eq : cubeSupNorm n hn u = ‖w‖ := by
      unfold cubeSupNorm
      rw [hv]
      apply le_antisymm
      · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ => ?_
        change |(‖w‖ / Mw) * w.ofLp i| ≤ ‖w‖
        rw [abs_mul, abs_of_pos hc_pos]
        calc (‖w‖ / Mw) * |w.ofLp i| ≤ (‖w‖ / Mw) * Mw :=
              mul_le_mul_of_nonneg_left
                (Finset.le_sup' (fun j => |w.ofLp j|) (Finset.mem_univ i)) hc_pos.le
          _ = ‖w‖ := div_mul_cancel₀ _ hMw_pos.ne'
      · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun j => |w.ofLp j|)
        have hval : ‖w‖ = |((‖w‖ / Mw) • w).ofLp i| := by
          change ‖w‖ = |(‖w‖ / Mw) * w.ofLp i|
          rw [abs_mul, abs_of_pos hc_pos, ← hi, div_mul_cancel₀ _ hMw_pos.ne']
        exact hval.le.trans
          (Finset.le_sup' (fun j => |((‖w‖ / Mw) • w).ofLp j|) (Finset.mem_univ i))
    refine ⟨u, ?_⟩
    dsimp [cubeToBall]
    rw [if_neg hv_ne, hM_eq, hv, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, smul_smul]
    have hcancel : (‖w‖ / (‖w‖ / Mw * ‖w‖)) * (‖w‖ / Mw) = 1 := by
      have hw_ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
      have hMw_ne : Mw ≠ 0 := hMw_pos.ne'
      field_simp
    rw [hcancel, one_smul]

lemma surjective_cubeToSphere (n : ℕ) (hn : 1 ≤ n) :
    Function.Surjective (cubeToSphere n hn) := by
  intro z
  have hz_norm : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
  have hz_sq : ∑ i : Fin n, ‖z.1.ofLp i.castSucc‖ ^ 2 + ‖z.1.ofLp (Fin.last n)‖ ^ 2 = 1 := by
    have h1 := PiLp.norm_sq_eq_of_L2 (fun _ : Fin (n + 1) => ℝ) z.1
    rw [hz_norm, one_pow, Fin.sum_univ_castSucc] at h1
    exact h1.symm
  set zn : ℝ := z.1.ofLp (Fin.last n)
  have hzn_sq : zn ^ 2 ≤ 1 := by
    have hsum_nonneg : 0 ≤ ∑ i : Fin n, ‖z.1.ofLp i.castSucc‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hzn_norm : ‖zn‖ ^ 2 = zn ^ 2 := by simp [Real.norm_eq_abs]
    linarith
  by_cases hzn1 : zn = 1
  · let u₀ : Fin n → unitInterval := fun _ => 0
    have hb₀ : u₀ ∈ Cube.boundary (Fin n) := ⟨⟨0, hn⟩, Or.inl rfl⟩
    refine ⟨u₀, ((cubeToSphere_eq_northPole_iff n hn u₀).mpr hb₀).trans ?_⟩
    apply Subtype.ext
    ext k
    refine Fin.lastCases ?_ (fun i => ?_) k
    · change (EuclideanSpace.single (Fin.last n) (1 : ℝ)).ofLp (Fin.last n) = zn
      rw [hzn1]; simp
    · change (EuclideanSpace.single (Fin.last n) (1 : ℝ)).ofLp i.castSucc = z.1.ofLp i.castSucc
      have hne : i.castSucc ≠ Fin.last n := Fin.castSucc_ne_last i
      simp only [PiLp.single_apply, if_neg hne]
      have hsum0 : ∑ j : Fin n, ‖z.1.ofLp j.castSucc‖ ^ 2 = 0 := by
        have hzn_norm : ‖zn‖ ^ 2 = 1 := by rw [hzn1]; simp
        linarith
      have hi0 : ‖z.1.ofLp i.castSucc‖ ^ 2 = 0 :=
        le_antisymm
          ((Finset.single_le_sum (f := fun j : Fin n => ‖z.1.ofLp j.castSucc‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hsum0.le)
          (sq_nonneg _)
      have hnorm0 : ‖z.1.ofLp i.castSucc‖ = 0 := by nlinarith [norm_nonneg (z.1.ofLp i.castSucc)]
      exact (norm_eq_zero.mp hnorm0).symm
  · have hzn_lt : zn < 1 := lt_of_le_of_ne (by nlinarith) hzn1
    have h1m_pos : 0 < 1 - zn := by linarith
    let c : ℝ := Real.sqrt (2 * (1 - zn))
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (by linarith)
    have hc_sq : c ^ 2 = 2 * (1 - zn) := Real.sq_sqrt (by linarith)
    let w : EuclideanSpace ℝ (Fin n) :=
      (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i => z.1.ofLp i.castSucc / c)
    have hw_sq : ‖w‖ ^ 2 = (1 + zn) / 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hsum : ∑ i : Fin n, ‖w.ofLp i‖ ^ 2 =
          (∑ i : Fin n, ‖z.1.ofLp i.castSucc‖ ^ 2) / c ^ 2 := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        change ‖z.1.ofLp i.castSucc / c‖ ^ 2 = _
        rw [norm_div, div_pow, Real.norm_eq_abs (r := c), sq_abs]
      have hnum : ∑ i : Fin n, ‖z.1.ofLp i.castSucc‖ ^ 2 = 1 - zn ^ 2 := by
        have hzn_norm : ‖zn‖ ^ 2 = zn ^ 2 := by simp [Real.norm_eq_abs]
        linarith
      rw [hsum, hnum, hc_sq]
      have h1m_ne : 1 - zn ≠ 0 := h1m_pos.ne'
      field_simp
      ring
    have hw_le : ‖w‖ ≤ 1 := by nlinarith [norm_nonneg w]
    obtain ⟨u, hu⟩ := surjective_cubeToBall_closedBall n hn hw_le
    refine ⟨u, ?_⟩
    apply Subtype.ext
    change ballToSphereVec n (cubeToBall n hn u) = z.1
    rw [hu]
    ext k
    refine Fin.lastCases ?_ (fun i => ?_) k
    · rw [ballToSphereVec_last, hw_sq]
      change 2 * ((1 + zn) / 2) - 1 = zn
      ring
    · rw [ballToSphereVec_castSucc, hw_sq]
      have hrad : 2 * Real.sqrt (1 - (1 + zn) / 2) = c := by
        calc 2 * Real.sqrt (1 - (1 + zn) / 2)
            = Real.sqrt (2 ^ 2) * Real.sqrt (1 - (1 + zn) / 2) := by
                rw [Real.sqrt_sq (by norm_num)]
          _ = Real.sqrt (2 ^ 2 * (1 - (1 + zn) / 2)) :=
                (Real.sqrt_mul (by norm_num) _).symm
          _ = c := by dsimp [c]; congr 1; ring
      rw [hrad]
      change c * (z.1.ofLp i.castSucc / c) = z.1.ofLp i.castSucc
      exact mul_div_cancel₀ _ hc_pos.ne'

lemma isQuotientMap_cubeToSphere (n : ℕ) (hn : 1 ≤ n) :
    Topology.IsQuotientMap (cubeToSphere n hn) :=
  Topology.IsQuotientMap.of_surjective_continuous
    (surjective_cubeToSphere n hn) (continuous_cubeToSphere n hn)

/-! ### Descent of generalized loops and relative homotopies -/

noncomputable def descendGenLoop (n : ℕ) (hn : 1 ≤ n) {X : Type} [TopologicalSpace X] {x : X}
    (γ : GenLoop (Fin n) X x) : C(SphereN n, X) :=
  let s : SphereN n → (Fin n → unitInterval) :=
    fun z => Classical.choose (surjective_cubeToSphere n hn z)
  let g : SphereN n → X := fun z => γ (s z)
  have hcomp : g ∘ cubeToSphere n hn = γ.1 := by
    funext u
    dsimp [g, s]
    have hq : cubeToSphere n hn (Classical.choose (surjective_cubeToSphere n hn (cubeToSphere n hn u))) =
        cubeToSphere n hn u :=
      Classical.choose_spec (surjective_cubeToSphere n hn (cubeToSphere n hn u))
    rcases cubeToSphere_fiber n hn hq with heq | ⟨hb₁, hb₂⟩
    · rw [heq]
    · exact (GenLoop.boundary γ _ hb₁).trans (GenLoop.boundary γ _ hb₂).symm
  ⟨g, (isQuotientMap_cubeToSphere n hn).continuous_iff.mpr (by rw [hcomp]; exact γ.1.continuous)⟩

lemma descendGenLoop_comp (n : ℕ) (hn : 1 ≤ n) {X : Type} [TopologicalSpace X] {x : X}
    (γ : GenLoop (Fin n) X x) (u : Fin n → unitInterval) :
    descendGenLoop n hn γ (cubeToSphere n hn u) = γ u := by
  dsimp [descendGenLoop]
  have hq : cubeToSphere n hn (Classical.choose (surjective_cubeToSphere n hn (cubeToSphere n hn u))) =
      cubeToSphere n hn u :=
    Classical.choose_spec (surjective_cubeToSphere n hn (cubeToSphere n hn u))
  rcases cubeToSphere_fiber n hn hq with heq | ⟨hb₁, hb₂⟩
  · rw [heq]
  · exact (GenLoop.boundary γ _ hb₁).trans (GenLoop.boundary γ _ hb₂).symm

lemma descendGenLoop_northPole (n : ℕ) (hn : 1 ≤ n) {X : Type} [TopologicalSpace X] {x : X}
    (γ : GenLoop (Fin n) X x) :
    descendGenLoop n hn γ (northPole n) = x := by
  let u₀ : Fin n → unitInterval := fun _ => 0
  have hb₀ : u₀ ∈ Cube.boundary (Fin n) := ⟨⟨0, hn⟩, Or.inl rfl⟩
  have hnp : cubeToSphere n hn u₀ = northPole n :=
    (cubeToSphere_eq_northPole_iff n hn u₀).mpr hb₀
  rw [← hnp, descendGenLoop_comp, GenLoop.boundary γ u₀ hb₀]

lemma eq_descendGenLoop_of_comp (n : ℕ) (hn : 1 ≤ n) {X : Type} [TopologicalSpace X] {x : X}
    (γ : GenLoop (Fin n) X x) (f : C(SphereN n, X))
    (hf : ∀ u, f (cubeToSphere n hn u) = γ u) :
    f = descendGenLoop n hn γ := by
  ext z
  obtain ⟨u, rfl⟩ := surjective_cubeToSphere n hn z
  rw [hf u, descendGenLoop_comp]

lemma homotopic_descendGenLoop (n : ℕ) (hn : 1 ≤ n) {X : Type} [TopologicalSpace X] {x : X}
    {γ₁ γ₂ : GenLoop (Fin n) X x} (hrel : GenLoop.Homotopic γ₁ γ₂) :
    (descendGenLoop n hn γ₁).Homotopic (descendGenLoop n hn γ₂) := by
  obtain ⟨H⟩ := hrel
  let P : unitInterval × (Fin n → unitInterval) → unitInterval × SphereN n :=
    Prod.map id (cubeToSphere n hn)
  have hP_cont : Continuous P := continuous_id.prodMap (continuous_cubeToSphere n hn)
  have hP_surj : Function.Surjective P := Function.Surjective.prodMap Function.surjective_id
    (surjective_cubeToSphere n hn)
  have hP_quot : Topology.IsQuotientMap P :=
    Topology.IsQuotientMap.of_surjective_continuous hP_surj hP_cont
  let s : SphereN n → (Fin n → unitInterval) :=
    fun z => Classical.choose (surjective_cubeToSphere n hn z)
  let G : unitInterval × SphereN n → X := fun p => H (p.1, s p.2)
  have hGcomp : G ∘ P = H := by
    funext ⟨t, u⟩
    dsimp [G, P, s]
    have hq : cubeToSphere n hn (Classical.choose (surjective_cubeToSphere n hn (cubeToSphere n hn u))) =
        cubeToSphere n hn u :=
      Classical.choose_spec (surjective_cubeToSphere n hn (cubeToSphere n hn u))
    rcases cubeToSphere_fiber n hn hq with heq | ⟨hb₁, hb₂⟩
    · rw [heq]
    · rw [H.eq_fst t hb₁, H.eq_fst t hb₂]
      exact (GenLoop.boundary γ₁ _ hb₁).trans (GenLoop.boundary γ₁ _ hb₂).symm
  have hGcont : Continuous G :=
    hP_quot.continuous_iff.mpr (by rw [hGcomp]; exact H.continuous)
  refine ⟨{ toFun := G, continuous_toFun := hGcont, map_zero_left := ?_, map_one_left := ?_ }⟩
  · intro z
    obtain ⟨u, rfl⟩ := surjective_cubeToSphere n hn z
    change (G ∘ P) (0, u) = descendGenLoop n hn γ₁ (cubeToSphere n hn u)
    rw [hGcomp, H.apply_zero, descendGenLoop_comp]
    rfl
  · intro z
    obtain ⟨u, rfl⟩ := surjective_cubeToSphere n hn z
    change (G ∘ P) (1, u) = descendGenLoop n hn γ₂ (cubeToSphere n hn u)
    rw [hGcomp, H.apply_one, descendGenLoop_comp]
    rfl

lemma homologyMap_congr (n : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f₁ f₂ : C(X, Y)} (h : f₁.Homotopic f₂) :
    SP4Homology.map n f₁ = SP4Homology.map n f₂ := by
  obtain ⟨F⟩ := h
  exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (f := TopCat.ofHom f₁) (g := TopCat.ofHom f₂) F (ModuleCat.of ℤ ℤ) n

lemma hurewiczMap_mk (n : ℕ) (hn : 1 ≤ n) {X : Type} [TopologicalSpace X] {x : X}
    (α : SP4Homology.H n (SphereN n)) (γ : GenLoop (Fin n) X x) :
    hurewiczMap n hn α (⟦γ⟧ : HomotopyGroup.Pi n X x) =
      (SP4Homology.map n (descendGenLoop n hn γ)).hom α := by
  classical
  have hex : ∃ c : SP4Homology.H n X, HurewiczRel n hn α (⟦γ⟧ : HomotopyGroup.Pi n X x) c :=
    ⟨(SP4Homology.map n (descendGenLoop n hn γ)).hom α,
      γ, descendGenLoop n hn γ, rfl, descendGenLoop_comp n hn γ, rfl⟩
  unfold hurewiczMap
  rw [dif_pos hex]
  obtain ⟨γ', f', hq, hf', hmap⟩ := Classical.choose_spec hex
  rw [← hmap]
  have hfeq : f' = descendGenLoop n hn γ' := eq_descendGenLoop_of_comp n hn γ' f' hf'
  rw [hfeq]
  have hrel : GenLoop.Homotopic γ' γ := Quotient.exact hq
  rw [homologyMap_congr n (homotopic_descendGenLoop n hn hrel)]

end HurewiczMapTheory

theorem solution
    (n : ℕ) (hn : 1 ≤ n) (X : Type) [TopologicalSpace X] (x : X)
    (α : SP4Homology.H n (SphereN n)) :
    (∀ ξ : HomotopyGroup.Pi n X x,
      ∃ f : C(SphereN n, X), f (northPole n) = x ∧
        (SP4Homology.map n f).hom α = hurewiczMap n hn (X := X) (x := x) α ξ) ∧
    (∃ ξ₀ : HomotopyGroup.Pi n (SphereN n) (northPole n),
      hurewiczMap n hn (X := SphereN n) (x := northPole n) α ξ₀ = α) := by
  constructor
  · intro ξ
    induction ξ using Quotient.inductionOn with
    | h γ =>
      refine ⟨HurewiczMapTheory.descendGenLoop n hn γ,
        HurewiczMapTheory.descendGenLoop_northPole n hn γ, ?_⟩
      rw [HurewiczMapTheory.hurewiczMap_mk]
  · let γ₀ : GenLoop (Fin n) (SphereN n) (northPole n) :=
      ⟨⟨cubeToSphere n hn, HurewiczMapTheory.continuous_cubeToSphere n hn⟩,
        fun u hu => (HurewiczMapTheory.cubeToSphere_eq_northPole_iff n hn u).mpr hu⟩
    refine ⟨(⟦γ₀⟧ : HomotopyGroup.Pi n (SphereN n) (northPole n)), ?_⟩
    rw [HurewiczMapTheory.hurewiczMap_mk]
    have hid : ContinuousMap.id (SphereN n) = HurewiczMapTheory.descendGenLoop n hn γ₀ :=
      HurewiczMapTheory.eq_descendGenLoop_of_comp n hn γ₀ (ContinuousMap.id (SphereN n))
        (fun _ => rfl)
    rw [← hid, SP4Homology.map_id]
    rfl
