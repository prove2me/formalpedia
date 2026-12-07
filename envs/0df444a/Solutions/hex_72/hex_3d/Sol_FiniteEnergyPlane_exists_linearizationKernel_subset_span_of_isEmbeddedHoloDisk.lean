-- Prove2me | solution 1 for FiniteEnergyPlane.exists_linearizationKernel_subset_span_of_isEmbeddedHoloDisk
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-07T18:12:24.069949+00:00
-- url     : https://prove2.me/submissions/74500952-c808-41df-9b10-11a4757e395c

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Mathlib
import Theorems.hex_68.hex_e4.Thm_FiniteEnergyPlane_fderivWithin_ccwLoop_mem_range_fderiv
import Theorems.hex_b7.hex_f1.Thm_FiniteEnergyPlane_exists_normalFrame_of_isEmbeddedHoloDisk
import Theorems.hex_79.hex_ec.Thm_FiniteEnergyPlane_disk_riemannHilbert_solvable
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Theorems.hex_e0.hex_7a.Thm_FiniteEnergyPlane_deriv_dbarJ_add_smul_frame
import Theorems.hex_66.hex_c9.Thm_FiniteEnergyPlane_exists_real_smul_of_add_mem_range
import Theorems.hex_a6.hex_08.Thm_FiniteEnergyPlane_exists_transverse_kernel_of_isEmbeddedHoloDisk
import Theorems.hex_19.hex_98.Thm_FiniteEnergyPlane_exists_eq_infinitesimalMobius_of_dbar_eq_zero
import Theorems.hex_d6.hex_41.Thm_FiniteEnergyPlane_isEmbeddedHoloDisk_rescale



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem kcm_hasLoopWind_const (c : ℂ) (hc : c ≠ 0) : HasLoopWind (fun _ => c) ((0 : ℕ) : ℤ) := by
  refine ⟨continuous_const, fun _ => rfl, fun _ => hc, fun _ => Complex.arg c, continuous_const,
    fun _ => ?_, by simp⟩
  exact (Complex.norm_mul_exp_arg_mul_I c).symm

theorem kcm_uniqueDiffOn : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) :=
  uniqueDiffOn_convex (convex_closedBall 0 1) (by
    rw [interior_closedBall (0 : ℂ) one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩)

theorem kcm_norm_ccwLoop (t : ℝ) : ‖ccwLoop 1 t‖ = 1 := by
  unfold ccwLoop
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I]; simp

theorem kcm_ccwLoop_mem (t : ℝ) : ccwLoop 1 t ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall, dist_zero_right, kcm_norm_ccwLoop]

theorem kcm_ccwLoop_ne (t : ℝ) : ccwLoop 1 t ≠ 0 := by
  intro h; have := kcm_norm_ccwLoop t; rw [h, norm_zero] at this; exact zero_ne_one this

theorem kcm_dbar_sub_smul (f g : ℂ → ℂ) (β : ℝ) (z : ℂ) (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    ds (fun w => f w - β • g w) z + Complex.I * dt (fun w => f w - β • g w) z =
      (ds f z + Complex.I * dt f z) - β • (ds g z + Complex.I * dt g z) := by
  unfold ds dt
  have h : fderiv ℝ (fun w => f w - β • g w) z = fderiv ℝ f z - β • fderiv ℝ g z := by
    exact (hf.hasFDerivAt.sub (hg.hasFDerivAt.const_smul β)).fderiv
  rw [h]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, Complex.real_smul]
  ring

theorem exists_linearizationKernel_subset_span_unit (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) :
    ∃ κ₃ : ℂ → V 1, ∀ κ : ℂ → V 1, ContDiffOn ℝ ∞ κ (closedBall 0 1) →
      (∀ t, κ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) →
      (∀ z ∈ ball (0 : ℂ) 1,
        deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • κ) z) 0 = 0) →
      ∃ a : Fin 4 → ℝ, ∀ z ∈ closedBall (0 : ℂ) 1, κ z = ∑ j, a j •
        ![fun z => fderivWithin ℝ u₀ (closedBall 0 1) z (1 - z ^ 2),
          fun z => fderivWithin ℝ u₀ (closedBall 0 1) z (Complex.I * (1 + z ^ 2)),
          fun z => fderivWithin ℝ u₀ (closedBall 0 1) z (Complex.I * z), κ₃] j z := by
  classical
  set D : Set ℂ := closedBall 0 1 with hD
  set J := Jtilde H J₀ with hJdef
  obtain ⟨ξ, hξs, hξb, hξL, hξt⟩ :=
    exists_transverse_kernel_of_isEmbeddedHoloDisk H hH e ρ he z₀ hz₀ J₀ hJ₀ u₀ hu₀ c₀ hc₀
  obtain ⟨N, hN, hNJ, hNinj, hNb⟩ :=
    exists_normalFrame_of_isEmbeddedHoloDisk H hH e ρ he z₀ hz₀ J₀ hJ₀ u₀ hu₀ c₀ hc₀
  have hu₀' := hu₀
  obtain ⟨⟨-, hu, hu0, -, -, -⟩, -⟩ := hu₀'
  simp only [Finset.coe_empty, Set.diff_empty] at hu hu0
  have hDU : UniqueDiffOn ℝ D := kcm_uniqueDiffOn
  have hBD : ball (0 : ℂ) 1 ⊆ D := ball_subset_closedBall
  have hnD : ∀ w ∈ ball (0 : ℂ) 1, D ∈ 𝓝 w := fun w hw =>
    mem_of_superset (isOpen_ball.mem_nhds hw) hBD
  obtain ⟨hOo, hJc, -⟩ := (jtilde_isAlmostComplexOn H hH J₀ hJ₀).1
  have huO : Set.MapsTo u₀ D {y : V 1 | y ≠ 0} := fun z hz => hu0 z hz
  -- the frame `Ψ z (a, b) = Du₀(z) a + N z b`
  set Du : ℂ → ℂ →L[ℝ] V 1 := fun z => fderivWithin ℝ u₀ D z with hDudef
  have hDus : ContDiffOn ℝ ∞ Du D := hu.fderivWithin hDU (by simp)
  set Ψ : ℂ → ℂ × ℂ →L[ℝ] V 1 := fun z =>
    (Du z).comp (ContinuousLinearMap.fst ℝ ℂ ℂ) + (N z).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
    with hΨdef
  have hΨapp : ∀ z p, Ψ z p = Du z p.1 + N z p.2 := fun z p => rfl
  have hΨs : ContDiffOn ℝ ∞ Ψ D :=
    (hDus.clm_comp contDiffOn_const).add (hN.clm_comp contDiffOn_const)
  have hΨbij : ∀ z ∈ D, Function.Bijective (Ψ z) := by
    intro z hz
    have hinj : Function.Injective (Ψ z) := by
      intro p q hpq
      rw [hΨapp, hΨapp] at hpq
      have h0 : Du z (p.1 - q.1) + N z (p.2 - q.2) = 0 := by
        rw [map_sub, map_sub, ← sub_eq_zero.mpr hpq]; abel
      obtain ⟨h1, h2⟩ := hNinj z hz _ _ h0
      exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)
    refine ⟨hinj, ?_⟩
    have hrank : Module.finrank ℝ (ℂ × ℂ) = Module.finrank ℝ (V 1) := by
      simp [Module.finrank_prod, Complex.finrank_real_complex]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank
      (f := (Ψ z : ℂ × ℂ →ₗ[ℝ] V 1))).mp hinj
  have hEq : ∀ z ∈ D, ∃ E : (ℂ × ℂ) ≃L[ℝ] V 1, (E : ℂ × ℂ →L[ℝ] V 1) = Ψ z := by
    intro z hz
    exact ⟨(LinearEquiv.ofBijective (Ψ z : ℂ × ℂ →ₗ[ℝ] V 1) (hΨbij z hz)).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun x => rfl⟩
  have hΨinvs : ContDiffOn ℝ ∞ (fun z => (Ψ z).inverse) D := by
    intro z hz
    obtain ⟨E, hE⟩ := hEq z hz
    have h := contDiffAt_map_inverse (n := ∞) E
    rw [hE] at h
    exact h.comp_contDiffWithinAt z (hΨs z hz)
  have hΨright : ∀ z ∈ D, ∀ y, Ψ z ((Ψ z).inverse y) = y := by
    intro z hz y
    obtain ⟨E, hE⟩ := hEq z hz
    rw [← hE, ContinuousLinearMap.inverse_equiv]
    simp
  have hΨleft : ∀ z ∈ D, ∀ v, (Ψ z).inverse (Ψ z v) = v := by
    intro z hz v
    obtain ⟨E, hE⟩ := hEq z hz
    rw [← hE, ContinuousLinearMap.inverse_equiv]
    simp
  -- the zeroth-order term on the normal part
  set dN : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] V 1 := fun z => fderivWithin ℝ N D z with hdNdef
  have hdNs : ContDiffOn ℝ ∞ dN D := hN.fderivWithin hDU (by simp)
  set Kw : ℂ → ℂ →L[ℝ] V 1 := fun z => dN z 1 + (J (u₀ z)).comp (dN z Complex.I) +
      ((fderiv ℝ J (u₀ z)).flip (Du z Complex.I)).comp (N z) with hKwdef
  have hJu : ContDiffOn ℝ ∞ (fun z => J (u₀ z)) D := hJc.comp hu huO
  have hdJ : ContDiffOn ℝ ∞ (fderiv ℝ J) {y : V 1 | y ≠ 0} := hJc.fderiv_of_isOpen hOo (by simp)
  have hdJu : ContDiffOn ℝ ∞ (fun z => fderiv ℝ J (u₀ z)) D := hdJ.comp hu huO
  have hKs : ContDiffOn ℝ ∞ Kw D := by
    have h1 : ContDiffOn ℝ ∞ (fun z => dN z 1) D := hdNs.clm_apply contDiffOn_const
    have h2 : ContDiffOn ℝ ∞ (fun z => dN z Complex.I) D := hdNs.clm_apply contDiffOn_const
    have h3 : ContDiffOn ℝ ∞ (fun z => Du z Complex.I) D := hDus.clm_apply contDiffOn_const
    have h4 : ContDiffOn ℝ ∞ (fun z => (fderiv ℝ J (u₀ z)).flip (Du z Complex.I)) D := by
      have := ((ContinuousLinearMap.flipₗᵢ ℝ (V 1) (V 1) (V 1)).contDiff.comp_contDiffOn
        hdJu).clm_apply h3
      simpa using this
    exact (h1.add (hJu.clm_comp h2)).add (h4.clm_comp hN)
  set M : ℂ → ℂ →L[ℝ] ℂ × ℂ := fun z => ((Ψ z).inverse).comp (Kw z) with hMdef
  have hMs : ContDiffOn ℝ ∞ M D := hΨinvs.clm_comp hKs
  set A₁ : ℂ → ℂ →L[ℝ] ℂ := fun z => (ContinuousLinearMap.fst ℝ ℂ ℂ).comp (M z) with hA₁def
  set A₂ : ℂ → ℂ →L[ℝ] ℂ := fun z => (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (M z) with hA₂def
  have hA₂s : ContDiffOn ℝ ∞ A₂ D := contDiffOn_const.clm_comp hMs
  have hKsplit : ∀ z ∈ D, ∀ x, Kw z x = Du z (A₁ z x) + N z (A₂ z x) := by
    intro z hz x
    rw [← hΨright z hz (Kw z x), hΨapp]; rfl
  -- the frame identity
  have hFI : ∀ a b : ℂ → ℂ, ContDiffOn ℝ ∞ a D → ContDiffOn ℝ ∞ b D → ∀ z ∈ ball (0 : ℂ) 1,
      deriv (fun τ : ℝ => JHolomorphic.dbarJ J (u₀ + τ • fun w => Du w (a w) + N w (b w)) z) 0 =
        Ψ z (ds a z + Complex.I * dt a z + A₁ z (b z), ds b z + Complex.I * dt b z + A₂ z (b z)) := by
    intro a b has hbs z hz
    have h := deriv_dbarJ_add_smul_frame H hH e z₀ J₀ hJ₀ u₀ hu₀ N hN hNJ a b has hbs z hz
    rw [h, hΨapp]
    have hk := hKsplit z (hBD hz) (b z)
    simp only [hKwdef, hdNdef, hDudef] at hk
    rw [hk]
    simp only [map_add]
    abel
  -- the germ of the variation
  have hgerm : ∀ ξ₁ ξ₂ : ℂ → V 1, ∀ z ∈ ball (0 : ℂ) 1, (∀ w ∈ D, ξ₁ w = ξ₂ w) →
      deriv (fun τ : ℝ => JHolomorphic.dbarJ J (u₀ + τ • ξ₁) z) 0 =
        deriv (fun τ : ℝ => JHolomorphic.dbarJ J (u₀ + τ • ξ₂) z) 0 := by
    intro ξ₁ ξ₂ z hz h12
    congr 1
    funext τ
    have hev : (u₀ + τ • ξ₁) =ᶠ[𝓝 z] (u₀ + τ • ξ₂) := by
      filter_upwards [hnD z hz] with w hw
      simp only [Pi.add_apply, Pi.smul_apply, h12 w hw]
    unfold JHolomorphic.dbarJ
    rw [hev.fderiv_eq, hev.eq_of_nhds]
  -- boundary data
  have hc0c : Continuous c₀ := by
    have : Continuous fun t => (c₀ t - z₀) + z₀ := hc₀.2.1.add continuous_const
    simpa using this
  have hinjDe : ∀ t, Function.Injective (fderiv ℝ e (c₀ t)) := fun t =>
    he.2.2.2.2 (c₀ t) (ball_subset_ball he.2.1.le (hc₀.1 t).1)
  have hDuB : ∀ t, Du (ccwLoop 1 t) (Complex.I * ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t)) :=
    fun t => fderivWithin_ccwLoop_mem_range_fderiv e (he.1.of_le (by simp)) c₀ hc0c hinjDe
      u₀ (hu.of_le (by simp)) (fun t => (hc₀.1 t).2) t
  have hbdec : ∀ t, ∀ x y : ℂ, Du (ccwLoop 1 t) x + N (ccwLoop 1 t) y ∈
      Set.range (fderiv ℝ e (c₀ t)) →
      ∃ r s : ℝ, x = r • (Complex.I * ccwLoop 1 t) ∧ y = s • (1 : ℂ) := fun t x y hxy =>
    exists_real_smul_of_add_mem_range (fderiv ℝ e (c₀ t)) (Du (ccwLoop 1 t)) (N (ccwLoop 1 t))
      (hinjDe t) (ccwLoop 1 t) (kcm_ccwLoop_ne t) (hNinj _ (kcm_ccwLoop_mem t)) (hDuB t) (hNb t)
      x y hxy
  -- decomposition of a kernel element in the frame
  have hdec : ∀ η : ℂ → V 1, ContDiffOn ℝ ∞ η D →
      (∀ t, η (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) →
      (∀ z ∈ ball (0 : ℂ) 1, deriv (fun τ : ℝ => JHolomorphic.dbarJ J (u₀ + τ • η) z) 0 = 0) →
      ∃ a b : ℂ → ℂ, ContDiffOn ℝ ∞ a D ∧ ContDiffOn ℝ ∞ b D ∧
        (∀ z ∈ D, η z = Du z (a z) + N z (b z)) ∧
        (∀ t, ∃ r : ℝ, a (ccwLoop 1 t) = r • (Complex.I * ccwLoop 1 t)) ∧
        (∀ t, ∃ s : ℝ, b (ccwLoop 1 t) = s • (1 : ℂ)) ∧
        (∀ z ∈ ball (0 : ℂ) 1, ds a z + Complex.I * dt a z + A₁ z (b z) = 0) ∧
        (∀ z ∈ ball (0 : ℂ) 1, ds b z + Complex.I * dt b z + A₂ z (b z) = 0) := by
    intro η hη hηb hηL
    set a : ℂ → ℂ := fun z => ((Ψ z).inverse (η z)).1 with hadef
    set b : ℂ → ℂ := fun z => ((Ψ z).inverse (η z)).2 with hbdef
    have has : ContDiffOn ℝ ∞ a D := contDiff_fst.comp_contDiffOn (hΨinvs.clm_apply hη)
    have hbs : ContDiffOn ℝ ∞ b D := contDiff_snd.comp_contDiffOn (hΨinvs.clm_apply hη)
    have hrep : ∀ z ∈ D, η z = Du z (a z) + N z (b z) := by
      intro z hz
      rw [← hΨapp z ((Ψ z).inverse (η z)), hΨright z hz]
    have hpair : ∀ z ∈ ball (0 : ℂ) 1, (ds a z + Complex.I * dt a z + A₁ z (b z),
        ds b z + Complex.I * dt b z + A₂ z (b z)) = 0 := by
      intro z hz
      have h := hηL z hz
      rw [hgerm _ (fun w => Du w (a w) + N w (b w)) z hz hrep, hFI a b has hbs z hz] at h
      have := congrArg (Ψ z).inverse h
      rwa [hΨleft z (hBD hz), map_zero] at this
    refine ⟨a, b, has, hbs, hrep, fun t => ?_, fun t => ?_, fun z hz => ?_, fun z hz => ?_⟩
    · have h := hηb t
      rw [hrep _ (kcm_ccwLoop_mem t)] at h
      obtain ⟨r, s, hr, -⟩ := hbdec t _ _ h
      exact ⟨r, hr⟩
    · have h := hηb t
      rw [hrep _ (kcm_ccwLoop_mem t)] at h
      obtain ⟨r, s, -, hs⟩ := hbdec t _ _ h
      exact ⟨s, hs⟩
    · exact congrArg Prod.fst (hpair z hz)
    · exact congrArg Prod.snd (hpair z hz)
  -- the normal Riemann–Hilbert problem has a one-dimensional kernel
  have hRHb := disk_riemannHilbert_solvable A₂ hA₂s (fun _ => (1 : ℂ)) contDiff_const 0
    (kcm_hasLoopWind_const 1 one_ne_zero)
  dsimp only at hRHb
  obtain ⟨bs, -, hbuniq⟩ := hRHb.2.1
  have hbline : ∀ b : ℂ → ℂ, ContDiffOn ℝ ∞ b D →
      (∀ t, ∃ s : ℝ, b (ccwLoop 1 t) = s • (1 : ℂ)) →
      (∀ z ∈ ball (0 : ℂ) 1, ds b z + Complex.I * dt b z + A₂ z (b z) = 0) →
      ∃ c : ℝ, ∀ z ∈ D, b z = c • bs 0 z := by
    intro b hbs hbb hbe
    obtain ⟨c, hc, -⟩ := hbuniq b ⟨hbs, fun z hz => by simpa using hbe z hz, hbb⟩
    exact ⟨c 0, fun z hz => by simpa using hc z hz⟩
  refine ⟨ξ, fun κ hκ hκb hκL => ?_⟩
  obtain ⟨aκ, bκ, haκ, hbκ, hκrep, haκb, hbκb, haκe, hbκe⟩ := hdec κ hκ hκb hκL
  obtain ⟨aξ, bξ, haξ, hbξ, hξrep, haξb, hbξb, haξe, hbξe⟩ := hdec ξ hξs hξb hξL
  obtain ⟨cκ, hcκ⟩ := hbline bκ hbκ hbκb hbκe
  obtain ⟨cξ, hcξ⟩ := hbline bξ hbξ hbξb hbξe
  have hcξ0 : cξ ≠ 0 := by
    intro h0
    have hz : (0 : ℂ) ∈ D := by simp [hD]
    apply hξt 0 hz
    refine ⟨aξ 0, ?_⟩
    rw [hξrep 0 hz, hcξ 0 hz, h0, zero_smul, map_zero, add_zero]
  set β : ℝ := cκ / cξ with hβ
  have hbrel : ∀ z ∈ D, bκ z = β • bξ z := by
    intro z hz
    rw [hcκ z hz, hcξ z hz, smul_smul, hβ, div_mul_cancel₀ _ hcξ0]
  -- the tangential remainder lies in the Möbius span
  set w : ℂ → ℂ := fun z => aκ z - β • aξ z with hwdef
  have hws : ContDiffOn ℝ ∞ w D := haκ.sub (haξ.const_smul β)
  have hwe : ∀ z ∈ ball (0 : ℂ) 1, ds w z + Complex.I * dt w z = 0 := by
    intro z hz
    have hda : DifferentiableAt ℝ aκ z := (haκ.contDiffAt (hnD z hz)).differentiableAt (by simp)
    have hdb : DifferentiableAt ℝ aξ z := (haξ.contDiffAt (hnD z hz)).differentiableAt (by simp)
    rw [kcm_dbar_sub_smul aκ aξ β z hda hdb, eq_neg_of_add_eq_zero_left (haκe z hz),
      eq_neg_of_add_eq_zero_left (haξe z hz), hbrel z (hBD hz), map_smul]
    simp
  have hwb : ∀ t, ∃ r : ℝ, w (ccwLoop 1 t) = r • (Complex.I * ccwLoop 1 t) := by
    intro t
    obtain ⟨r₁, h₁⟩ := haκb t
    obtain ⟨r₂, h₂⟩ := haξb t
    exact ⟨r₁ - β * r₂, by simp only [hwdef, h₁, h₂, smul_smul, sub_smul]⟩
  obtain ⟨d, hd⟩ := exists_eq_infinitesimalMobius_of_dbar_eq_zero w hws hwe hwb
  refine ⟨![d 0, d 1, d 2, β], fun z hz => ?_⟩
  have haκz : aκ z = w z + β • aξ z := by simp [hwdef]
  rw [Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  rw [hκrep z hz, hξrep z hz, haκz, hd z hz, hbrel z hz]
  simp only [map_add, map_smul, smul_add, hDudef]
  abel

theorem kcm_range_fderiv_rescale (e : ℂ → V 1) (he : ContDiff ℝ ∞ e) (s : ℝ) (hs : s ≠ 0)
    (c : ℂ) : Set.range (fderiv ℝ e c) ⊆
      Set.range (fderiv ℝ (fun z => e ((s : ℂ) * z)) (c / s)) := by
  rintro y ⟨x, rfl⟩
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  have hfun : (fun z : ℂ => e ((s : ℂ) * z)) = fun z => e (s • z) := by
    funext z; rw [Complex.real_smul]
  have hed : DifferentiableAt ℝ e (s • (c / s)) := (he.differentiable (by simp)) _
  have hd : HasFDerivAt (fun z : ℂ => e (s • z))
      ((fderiv ℝ e (s • (c / s))).comp (s • ContinuousLinearMap.id ℝ ℂ)) (c / s) :=
    hed.hasFDerivAt.comp (c / s) ((hasFDerivAt_id (c / s)).const_smul s)
  have hc : s • (c / (s : ℂ)) = c := by rw [Complex.real_smul, mul_div_cancel₀ _ hsC]
  refine ⟨s⁻¹ • x, ?_⟩
  rw [hfun, hd.fderiv, hc]
  simp [smul_smul, hs]
  rw [← map_smul, Complex.real_smul, ← mul_assoc, mul_inv_cancel₀ hsC, one_mul]

theorem exists_linearizationKernel_subset_span_of_isEmbeddedHoloDisk_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (r : ℝ) (hr : r < ρ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (u : ℂ → V 1)
    (hu : IsEmbeddedHoloDisk H J e z₀ (ball 0 r) u) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 r) u c₀) :
    ∃ κ₃ : ℂ → V 1, ∀ κ : ℂ → V 1, ContDiffOn ℝ ∞ κ (closedBall 0 1) →
      (∀ t, κ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) →
      (∀ z ∈ ball (0 : ℂ) 1,
        deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J) (u + τ • κ) z) 0 = 0) →
      ∃ a : Fin 4 → ℝ, ∀ z ∈ closedBall (0 : ℂ) 1, κ z = ∑ j, a j •
        ![fun z => fderivWithin ℝ u (closedBall 0 1) z (1 - z ^ 2),
          fun z => fderivWithin ℝ u (closedBall 0 1) z (Complex.I * (1 + z ^ 2)),
          fun z => fderivWithin ℝ u (closedBall 0 1) z (Complex.I * z), κ₃] j z := by
  set s : ℝ := max 1 r with hsdef
  have h1s : 1 ≤ s := le_max_left _ _
  have hrs : r ≤ s := le_max_right _ _
  have hsρ : s < ρ := max_lt he.2.1 hr
  obtain ⟨he', hz₀', hu', hc₀'⟩ :=
    isEmbeddedHoloDisk_rescale H J e ρ he z₀ hz₀ r u hu c₀ hc₀ s h1s hrs hsρ
  obtain ⟨κ₃, hκ₃⟩ := exists_linearizationKernel_subset_span_unit H hH _ _ he' _ hz₀' J hJ u hu' _
    hc₀'
  refine ⟨κ₃, fun κ hκ hκb hκL => hκ₃ κ hκ (fun t => ?_) hκL⟩
  exact kcm_range_fderiv_rescale e he.1 s (by linarith) (c₀ t) (hκb t)

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (r : ℝ) (hr : r < ρ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (u : ℂ → V 1)
    (hu : IsEmbeddedHoloDisk H J e z₀ (ball 0 r) u) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 r) u c₀) :
    ∃ κ₃ : ℂ → V 1, ∀ κ : ℂ → V 1, ContDiffOn ℝ ∞ κ (closedBall 0 1) →
      (∀ t, κ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) →
      (∀ z ∈ ball (0 : ℂ) 1,
        deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J) (u + τ • κ) z) 0 = 0) →
      ∃ a : Fin 4 → ℝ, ∀ z ∈ closedBall (0 : ℂ) 1, κ z = ∑ j, a j •
        ![fun z => fderivWithin ℝ u (closedBall 0 1) z (1 - z ^ 2),
          fun z => fderivWithin ℝ u (closedBall 0 1) z (Complex.I * (1 + z ^ 2)),
          fun z => fderivWithin ℝ u (closedBall 0 1) z (Complex.I * z), κ₃] j z :=
  exists_linearizationKernel_subset_span_of_isEmbeddedHoloDisk_aux H hH J hJ e ρ he z₀ r hr hz₀ u hu c₀ hc₀
