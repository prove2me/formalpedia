-- Prove2me | solution 1 for FiniteEnergyPlane.exists_transverse_kernel_of_isEmbeddedHoloDisk
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-06T17:05:04.876663+00:00
-- url     : https://prove2.me/submissions/3443e75c-99a3-46ce-b1a8-0618bc0b2c78

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Mathlib
import Theorems.hex_58.hex_0d.Thm_JHolomorphic_hasDerivAt_dbarJ_add_smul
import Theorems.hex_ab.hex_d0.Thm_JHolomorphic_hasDerivAt_dbarJ_add_smul_fderiv
import Theorems.hex_68.hex_e4.Thm_FiniteEnergyPlane_fderivWithin_ccwLoop_mem_range_fderiv
import Theorems.hex_b7.hex_f1.Thm_FiniteEnergyPlane_exists_normalFrame_of_isEmbeddedHoloDisk
import Theorems.hex_79.hex_ec.Thm_FiniteEnergyPlane_disk_riemannHilbert_solvable
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Theorems.hex_72.hex_58.Thm_FiniteEnergyPlane_hasLoopWind_mul
import Theorems.hex_89.hex_a9.Thm_FiniteEnergyPlane_hasLoopWind_ccwLoop_pow



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem ktr_hasLoopWind_const (c : ℂ) (hc : c ≠ 0) : HasLoopWind (fun _ => c) ((0 : ℕ) : ℤ) := by
  refine ⟨continuous_const, fun _ => rfl, fun _ => hc, fun _ => Complex.arg c, continuous_const,
    fun _ => ?_, by simp⟩
  exact (Complex.norm_mul_exp_arg_mul_I c).symm

theorem ktr_uniqueDiffOn : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) :=
  uniqueDiffOn_convex (convex_closedBall 0 1) (by
    rw [interior_closedBall (0 : ℂ) one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩)

theorem exists_transverse_kernel_of_isEmbeddedHoloDisk_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (hz₀ : HasNicelyEllipticPoint e z₀ ρ)
    (J₀ : V 1 → V 1 →L[ℝ] V 1) (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) :
    ∃ ξ : ℂ → V 1, ContDiffOn ℝ ∞ ξ (closedBall 0 1) ∧
      (∀ t, ξ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • ξ) z) 0 = 0) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, ξ z ∉ Set.range (fderivWithin ℝ u₀ (closedBall 0 1) z) := by
  classical
  set D : Set ℂ := closedBall 0 1 with hD
  set J := Jtilde H J₀ with hJdef
  set O : Set (V 1) := {y | y ≠ 0} with hO
  -- the hypotheses on `u₀`
  obtain ⟨N, hN, hNJ, hNinj, hNb⟩ :=
    exists_normalFrame_of_isEmbeddedHoloDisk H hH e ρ he z₀ hz₀ J₀ hJ₀ u₀ hu₀ c₀ hc₀
  obtain ⟨⟨-, hu, hu0, hhol, -, -⟩, -⟩ := hu₀
  simp only [Finset.coe_empty, Set.diff_empty] at hu hu0 hhol
  have hDU : UniqueDiffOn ℝ D := ktr_uniqueDiffOn
  have hBD : ball (0 : ℂ) 1 ⊆ D := ball_subset_closedBall
  have hJs : JHolomorphic.IsAlmostComplexOn J O := (jtilde_isAlmostComplexOn H hH J₀ hJ₀).1
  obtain ⟨hOo, hJc, hJJ⟩ := hJs
  have huO : Set.MapsTo u₀ D O := fun z hz => hu0 z hz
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
  -- the zeroth-order term on the normal part
  set dN : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] V 1 := fun z => fderivWithin ℝ N D z with hdNdef
  have hdNs : ContDiffOn ℝ ∞ dN D := hN.fderivWithin hDU (by simp)
  set Kw : ℂ → ℂ →L[ℝ] V 1 := fun z => dN z 1 + (J (u₀ z)).comp (dN z Complex.I) +
      ((fderiv ℝ J (u₀ z)).flip (Du z Complex.I)).comp (N z) with hKwdef
  have hJu : ContDiffOn ℝ ∞ (fun z => J (u₀ z)) D := hJc.comp hu huO
  have hdJ : ContDiffOn ℝ ∞ (fderiv ℝ J) O := hJc.fderiv_of_isOpen hOo (by simp)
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
  have hA₁s : ContDiffOn ℝ ∞ A₁ D := contDiffOn_const.clm_comp hMs
  have hA₂s : ContDiffOn ℝ ∞ A₂ D := contDiffOn_const.clm_comp hMs
  -- the normal part `b`: a nowhere vanishing homogeneous solution
  have hRHb := disk_riemannHilbert_solvable A₂ hA₂s (fun _ => (1 : ℂ)) contDiff_const 0
    (ktr_hasLoopWind_const 1 one_ne_zero)
  dsimp only at hRHb
  obtain ⟨bs, hbsol, hbuniq⟩ := hRHb.2.1
  obtain ⟨hbs, hbeq, hbb⟩ := hbsol 0
  set b : ℂ → ℂ := bs 0 with hbdef
  have hsol0 : ContDiffOn ℝ ∞ (fun _ : ℂ => (0 : ℂ)) (closedBall 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ds (fun _ : ℂ => (0 : ℂ)) z + Complex.I * dt (fun _ : ℂ => (0 : ℂ)) z +
        A₂ z ((fun _ : ℂ => (0 : ℂ)) z) = (0 : ℂ → ℂ) z) ∧
      ∀ t : ℝ, ∃ r : ℝ, (fun _ : ℂ => (0 : ℂ)) (ccwLoop 1 t) = r • (fun _ : ℝ => (1 : ℂ)) t :=
    ⟨contDiffOn_const, fun z _ => by simp [ds, dt], fun t => ⟨0, by simp⟩⟩
  have hbne : ∀ z ∈ D, b z ≠ 0 := by
    intro z hz hbz
    have hall := hRHb.2.2 rfl b (hbsol 0) ⟨z, hz, hbz⟩
    obtain ⟨c, -, huniq⟩ := hbuniq _ hsol0
    have h0 := huniq (fun _ => 0) (fun w _ => by simp)
    have h1 := huniq (fun _ => 1) (fun w hw => by
      simp [Fin.sum_univ_succ, ← hbdef, hall w hw])
    have := congrFun (h0.trans h1.symm) 0
    simp at this
  -- the tangential part `a`
  have hφ : ContDiff ℝ ∞ (fun t : ℝ => Complex.I * ccwLoop 1 t) := by
    have hre : ContDiff ℝ ∞ (fun t : ℝ => ((2 * π * t : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)
    unfold ccwLoop
    exact contDiff_const.mul (contDiff_const.mul (Complex.contDiff_exp.comp
      (hre.mul contDiff_const)))
  have hwind : HasLoopWind (fun t : ℝ => Complex.I * ccwLoop 1 t) ((1 : ℕ) : ℤ) := by
    have h := hasLoopWind_mul (ktr_hasLoopWind_const Complex.I Complex.I_ne_zero)
      (hasLoopWind_ccwLoop_pow 1)
    simpa using h
  have hRHa := disk_riemannHilbert_solvable (fun _ => (0 : ℂ →L[ℝ] ℂ)) contDiffOn_const
    (fun t : ℝ => Complex.I * ccwLoop 1 t) hφ 1 hwind
  dsimp only at hRHa
  obtain ⟨a, has, haeq, hab⟩ := hRHa.1 (fun z => -A₁ z (b z))
    (hA₁s.clm_apply hbs).neg
  -- the solution
  refine ⟨fun z => Du z (a z) + N z (b z), (hDus.clm_apply has).add (hN.clm_apply hbs), ?_, ?_, ?_⟩
  · intro t
    obtain ⟨r, hr⟩ := hab t
    obtain ⟨s, hs⟩ := hbb t
    have hc0c : Continuous c₀ := by
      have : Continuous fun t => (c₀ t - z₀) + z₀ := hc₀.2.1.add continuous_const
      simpa using this
    have hinj : ∀ t, Function.Injective (fderiv ℝ e (c₀ t)) := fun t =>
      he.2.2.2.2 (c₀ t) (ball_subset_ball he.2.1.le (hc₀.1 t).1)
    obtain ⟨x, hx⟩ := fderivWithin_ccwLoop_mem_range_fderiv e (he.1.of_le (by simp)) c₀ hc0c hinj
      u₀ (hu.of_le (by simp)) (fun t => (hc₀.1 t).2) t
    obtain ⟨y, hy⟩ := hNb t
    refine ⟨r • x + s • y, ?_⟩
    rw [map_add, map_smul, map_smul, hx, hy]
    show _ = Du (ccwLoop 1 t) (a (ccwLoop 1 t)) + N (ccwLoop 1 t) (b (ccwLoop 1 t))
    rw [hr, hs, map_smul, map_smul]
  · intro z hz
    have hzD : z ∈ D := hBD hz
    have hnD : ∀ w ∈ ball (0 : ℂ) 1, D ∈ 𝓝 w := fun w hw =>
      mem_of_superset (isOpen_ball.mem_nhds hw) hBD
    have hBn : ball (0 : ℂ) 1 ∈ 𝓝 z := isOpen_ball.mem_nhds hz
    have hud : ∀ w ∈ ball (0 : ℂ) 1, DifferentiableAt ℝ u₀ w := fun w hw =>
      (hu.contDiffAt (hnD w hw)).differentiableAt (by simp)
    have had : ∀ w ∈ ball (0 : ℂ) 1, DifferentiableAt ℝ a w := fun w hw =>
      (has.contDiffAt (hnD w hw)).differentiableAt (by simp)
    have hbd : DifferentiableAt ℝ b z := (hbs.contDiffAt (hnD z hz)).differentiableAt (by simp)
    have hNd : DifferentiableAt ℝ N z := (hN.contDiffAt (hnD z hz)).differentiableAt (by simp)
    have hJd : ∀ w ∈ ball (0 : ℂ) 1, DifferentiableAt ℝ J (u₀ w) := fun w hw =>
      (hJc.contDiffAt (hOo.mem_nhds (hu0 w (hBD hw)))).differentiableAt (by simp)
    have hDuz : ∀ w ∈ ball (0 : ℂ) 1, Du w = fderiv ℝ u₀ w := fun w hw =>
      fderivWithin_of_mem_nhds (hnD w hw)
    have hdNz : dN z = fderiv ℝ N z := fderivWithin_of_mem_nhds (hnD z hz)
    set ξ₁ : ℂ → V 1 := fun w => fderiv ℝ u₀ w (a w) with hξ₁
    set ξ₂ : ℂ → V 1 := fun w => N w (b w) with hξ₂
    have hξeq : (fun w => Du w (a w) + N w (b w)) =ᶠ[𝓝 z] ξ₁ + ξ₂ := by
      filter_upwards [hBn] with w hw
      simp only [Pi.add_apply, hξ₁, hξ₂, hDuz w hw]
    -- the variation only depends on the germ of the field
    have hgerm : ∀ τ : ℝ, JHolomorphic.dbarJ J (u₀ + τ • fun w => Du w (a w) + N w (b w)) z =
        JHolomorphic.dbarJ J (u₀ + τ • (ξ₁ + ξ₂)) z := by
      intro τ
      have hev : (u₀ + τ • fun w => Du w (a w) + N w (b w)) =ᶠ[𝓝 z] (u₀ + τ • (ξ₁ + ξ₂)) := by
        filter_upwards [hξeq] with w hw
        simp only [Pi.add_apply, Pi.smul_apply] at hw ⊢
        rw [hw]
      unfold JHolomorphic.dbarJ
      rw [hev.fderiv_eq, hev.eq_of_nhds]
    -- derivative of `ξ₁` and `ξ₂`
    have hfd1 : ContDiffOn ℝ ∞ (fderiv ℝ u₀) (ball 0 1) :=
      (hu.mono hBD).fderiv_of_isOpen isOpen_ball (by simp)
    have hξ₁d : DifferentiableAt ℝ ξ₁ z :=
      ((hfd1.contDiffAt hBn).differentiableAt (by simp)).clm_apply (had z hz)
    have hξ₂h : HasFDerivAt ξ₂ ((N z).comp (fderiv ℝ b z) + (fderiv ℝ N z).flip (b z)) z :=
      HasFDerivAt.clm_apply hNd.hasFDerivAt hbd.hasFDerivAt
    have hL := JHolomorphic.hasDerivAt_dbarJ_add_smul J u₀ (ξ₁ + ξ₂) z (hud z hz)
      (hξ₁d.add hξ₂h.differentiableAt) (hJd z hz)
    have hL1 := JHolomorphic.hasDerivAt_dbarJ_add_smul J u₀ ξ₁ z (hud z hz) hξ₁d (hJd z hz)
    have hC2 := JHolomorphic.hasDerivAt_dbarJ_add_smul_fderiv J (ball 0 1) isOpen_ball u₀
      ((hu.mono hBD).of_le (WithTop.coe_le_coe.2 le_top)) hJd (fun w hw => hJJ (u₀ w) (hu0 w (hBD hw)))
      hhol a had z hz
    have hT := hL1.unique hC2
    rw [show (fun τ : ℝ => JHolomorphic.dbarJ J (u₀ + τ • fun w => Du w (a w) + N w (b w)) z) =
      fun τ : ℝ => JHolomorphic.dbarJ J (u₀ + τ • (ξ₁ + ξ₂)) z from funext hgerm, hL.deriv]
    rw [fderiv_add hξ₁d hξ₂h.differentiableAt, hξ₂h.fderiv]
    -- the equations for `a` and `b`
    have hae := haeq z hz
    have hbe := hbeq z hz
    simp only [ds, dt, ContinuousLinearMap.zero_apply, add_zero, Pi.zero_apply] at hae hbe
    have hpair : (fderiv ℝ a z 1 + Complex.I * fderiv ℝ a z Complex.I,
        fderiv ℝ b z 1 + Complex.I * fderiv ℝ b z Complex.I) = -M z (b z) := by
      refine Prod.ext ?_ ?_
      · rw [hae]; rfl
      · rw [Prod.snd_neg, eq_neg_of_add_eq_zero_left hbe]; simp [hA₂def]
    have hfin : Ψ z (-M z (b z)) + Kw z (b z) = 0 := by
      rw [map_neg, hMdef]
      simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, hΨright z hzD]
      abel
    rw [← hfin, ← hpair, hΨapp]
    simp only [hKwdef, hdNz, hDuz z hz, ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_comp',
      Function.comp_apply, ContinuousLinearMap.flip_apply, Pi.add_apply, map_add, hξ₂]
    rw [map_add] at hT
    rw [hNJ z hzD, ← hT]
    abel
  · rintro z hz ⟨x, hx⟩
    have hx' : Du z x = Du z (a z) + N z (b z) := hx
    have h0 : Du z (a z - x) + N z (b z - 0) = 0 := by
      rw [map_sub, map_sub, map_zero, sub_zero, hx']
      abel
    exact hbne z hz (sub_eq_zero.mp (hNinj z hz _ _ h0).2)

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) :
    ∃ ξ : ℂ → V 1, ContDiffOn ℝ ∞ ξ (closedBall 0 1) ∧
      (∀ t, ξ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • ξ) z) 0 = 0) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, ξ z ∉ Set.range (fderivWithin ℝ u₀ (closedBall 0 1) z) :=
  exists_transverse_kernel_of_isEmbeddedHoloDisk_aux H hH e ρ he z₀ hz₀ J₀ hJ₀ u₀ hu₀ c₀ hc₀
