-- Prove2me | solution 1 for FiniteEnergyPlane.exists_chart_dbar_iteratedFDeriv_le
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-06T11:21:19.841708+00:00
-- url     : https://prove2.me/submissions/d2fdc626-ef4f-4bb2-8d42-0421aa5ab57d

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Theorems.hex_d8.hex_ea.Thm_FiniteEnergyPlane_contDiffOn_jtilde_of_contDiff
import Theorems.hex_84.hex_19.Thm_FiniteEnergyPlane_jtilde_sub_jtilde_eq_comp
import Theorems.hex_88.hex_54.Thm_DbarRegularity_exists_norm_iteratedFDeriv_clm_comp_apply_le
import Theorems.hex_81.hex_88.Thm_DbarRegularity_exists_bound_iteratedFDerivWithin_of_isCompact
import Theorems.hex_36.hex_16.Thm_DbarRegularity_exists_pos_forall_norm_le_ne_zero_of_continuousOn



namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Within-derivatives along a set that is a neighbourhood of `x` agree with plain derivatives. -/
lemma cht_iter_eq {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {T : Set X} (hT : UniqueDiffOn ℝ T) {f : X → F} (hf : ContDiffOn ℝ 3 f T)
    {x : X} (hx : T ∈ 𝓝 x) {m : ℕ} (hm : m ≤ 3) :
    iteratedFDeriv ℝ m f x = iteratedFDerivWithin ℝ m f T x :=
  (iteratedFDerivWithin_eq_iteratedFDeriv hT ((hf.contDiffAt hx).of_le (by exact_mod_cast hm))
    (mem_of_mem_nhds hx)).symm

theorem exists_chart_dbar_iteratedFDeriv_le_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J₀ : V 1 → V 1 →L[ℝ] V 1) (hJ₀ : IsCompatibleXiStructure H J₀) (r : ℝ) (hr : 0 < r)
    (Φ : ℂ × V 1 → V 1) (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r))
    (hΦ0 : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) ≠ 0)
    (f : (V 1 → V 1 →L[ℝ] V 1) → ℂ × (V 1 × (ℂ →L[ℝ] V 1)) → V 1)
    (hf : ∀ J x, f J x = fderiv ℝ Φ (x.1, x.2.1) (1, x.2.2 1) +
      Jtilde H J (Φ (x.1, x.2.1)) (fderiv ℝ Φ (x.1, x.2.1) (Complex.I, x.2.2 Complex.I))) :
    ∃ ρ M : ℝ, 0 < ρ ∧ ρ ≤ r ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ∀ v : V 1, ‖v‖ < ρ → Φ (z, v) ≠ 0) ∧
      ∀ ε : ℝ, ε ≤ 1 → ∀ J : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J →
        IsXiClose H 3 ε J J₀ →
        ContDiffOn ℝ 3 (f J) (ball (0 : ℂ) 1 ×ˢ ball (0 : V 1 × (ℂ →L[ℝ] V 1)) ρ) ∧
        ∀ x ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : V 1 × (ℂ →L[ℝ] V 1)) ρ,
          (∀ m ≤ 3, ‖iteratedFDeriv ℝ m (f J) x‖ ≤ M) ∧
          ∀ m ≤ 2, ‖iteratedFDeriv ℝ m (fun y => f J y - f J₀ y) x‖ ≤ M * ε := by
  -- notation
  set s : Set (ℂ × V 1) := closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r with hsdef
  have h3 : (3 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 (le_top : (3 : ℕ∞) ≤ ⊤)
  have h4 : (4 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 (le_top : (4 : ℕ∞) ≤ ⊤)
  have hD1 : (interior (closedBall (0 : ℂ) 1)).Nonempty :=
    ⟨0, by rw [interior_closedBall _ one_ne_zero]; exact mem_ball_self one_pos⟩
  have hsU : UniqueDiffOn ℝ s :=
    uniqueDiffOn_convex ((convex_closedBall _ _).prod (convex_ball _ _))
      (by rw [interior_prod_eq, isOpen_ball.interior_eq]
          exact hD1.prod ⟨0, mem_ball_self hr⟩)
  -- radius
  obtain ⟨δ, hδ, hδr, hδΦ⟩ := DbarRegularity.exists_pos_forall_norm_le_ne_zero_of_continuousOn
    (closedBall (0 : ℂ) 1) (isCompact_closedBall _ _) r hr Φ hΦ.continuousOn hΦ0
  set ρ : ℝ := δ / 2 with hρdef
  have hρ : 0 < ρ := by positivity
  have hρδ : ρ < δ := by linarith
  set T : Set (ℂ × (V 1 × (ℂ →L[ℝ] V 1))) :=
    closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1 × (ℂ →L[ℝ] V 1)) δ with hTdef
  set Kc : Set (ℂ × (V 1 × (ℂ →L[ℝ] V 1))) :=
    closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : V 1 × (ℂ →L[ℝ] V 1)) ρ with hKdef
  set Ω : Set (ℂ × (V 1 × (ℂ →L[ℝ] V 1))) :=
    ball (0 : ℂ) 1 ×ˢ ball (0 : V 1 × (ℂ →L[ℝ] V 1)) ρ with hΩdef
  have hTU : UniqueDiffOn ℝ T :=
    uniqueDiffOn_convex ((convex_closedBall _ _).prod (convex_ball _ _))
      (by rw [interior_prod_eq, isOpen_ball.interior_eq]
          exact hD1.prod ⟨0, mem_ball_self hδ⟩)
  have hΩo : IsOpen Ω := isOpen_ball.prod isOpen_ball
  have hΩT : Ω ⊆ T := Set.prod_mono ball_subset_closedBall (ball_subset_ball hρδ.le)
  have hΩK : Ω ⊆ Kc := Set.prod_mono ball_subset_closedBall ball_subset_closedBall
  have hKT : Kc ⊆ T := Set.prod_mono (Set.Subset.refl _) (closedBall_subset_ball hρδ)
  have hKc : IsCompact Kc := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hTn : ∀ x ∈ Ω, T ∈ 𝓝 x := fun x hx => mem_of_superset (hΩo.mem_nhds hx) hΩT
  -- the chart point
  set q : ℂ × (V 1 × (ℂ →L[ℝ] V 1)) → ℂ × V 1 := fun x => (x.1, x.2.1) with hqdef
  have hq : ContDiff ℝ ∞ q := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hqT : Set.MapsTo q T s := by
    rintro ⟨z, v, P⟩ ⟨hz, hv⟩
    refine ⟨hz, ?_⟩
    rw [mem_ball_zero_iff] at hv ⊢
    exact (norm_fst_le (v, P)).trans_lt (hv.trans hδr)
  have hqne : ∀ x ∈ T, Φ (q x) ≠ 0 := by
    rintro ⟨z, v, P⟩ ⟨hz, hv⟩
    rw [mem_ball_zero_iff] at hv
    exact hδΦ z hz v ((norm_fst_le (v, P)).trans hv.le)
  -- smooth pieces on `T`
  set dΦ := fderivWithin ℝ Φ s with hdΦdef
  have hdΦ : ContDiffOn ℝ 3 dΦ s := (hΦ.of_le h4).fderivWithin hsU (by norm_num)
  have hdΦq : ContDiffOn ℝ 3 (fun x => dΦ (q x)) T := hdΦ.comp (hq.of_le h3).contDiffOn hqT
  set Ψ : ℂ × (V 1 × (ℂ →L[ℝ] V 1)) → V 1 := fun x => Φ (q x) with hΨdef
  have hΨ : ContDiffOn ℝ 3 Ψ T := (hΦ.of_le h3).comp (hq.of_le h3).contDiffOn hqT
  have hΨne : Set.MapsTo Ψ T {y | y ≠ 0} := fun x hx => hqne x hx
  obtain ⟨-, hprojC, -, hPS, -⟩ := jtilde_isAlmostComplexOn H hH J₀ hJ₀
  set P : ℂ × (V 1 × (ℂ →L[ℝ] V 1)) → V 1 := fun x => proj H (Ψ x) with hPdef
  have hP : ContDiffOn ℝ 3 P T := (hprojC.of_le h3).comp hΨ hΨne
  have hPS' : ∀ x ∈ T, P x ∈ energySurface H := fun x hx => (hPS _ (hqne x hx)).1
  set a : ℂ × (V 1 × (ℂ →L[ℝ] V 1)) → V 1 := fun x => dΦ (q x) (1, x.2.2 1) with hadef
  set b : ℂ × (V 1 × (ℂ →L[ℝ] V 1)) → V 1 := fun x => dΦ (q x) (Complex.I, x.2.2 Complex.I)
    with hbdef
  have hpr : ContDiff ℝ ∞ (fun x : ℂ × (V 1 × (ℂ →L[ℝ] V 1)) => x.2.2) :=
    contDiff_snd.comp contDiff_snd
  have ha : ContDiffOn ℝ 3 a T :=
    hdΦq.clm_apply (contDiffOn_const.prodMk ((hpr.clm_apply contDiff_const).contDiffOn.of_le h3))
  have hb : ContDiffOn ℝ 3 b T :=
    hdΦq.clm_apply (contDiffOn_const.prodMk ((hpr.clm_apply contDiff_const).contDiffOn.of_le h3))
  have hJt0 : ContDiffOn ℝ ∞ (Jtilde H (fun _ => (0 : V 1 →L[ℝ] V 1))) {y | y ≠ 0} :=
    contDiffOn_jtilde_of_contDiff H hH _ contDiff_const
  have hJt1 : ContDiffOn ℝ ∞ (Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1))) {y | y ≠ 0} :=
    contDiffOn_jtilde_of_contDiff H hH _ contDiff_const
  set W : V 1 → V 1 →L[ℝ] V 1 := fun y =>
    Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) y - Jtilde H (fun _ => 0) y with hWdef
  have hW : ContDiffOn ℝ 3 (fun x => W (Ψ x)) T :=
    ((hJt1.sub hJt0).of_le h3).comp hΨ hΨne
  set g : ℂ × (V 1 × (ℂ →L[ℝ] V 1)) → V 1 := fun x =>
    a x + Jtilde H (fun _ => 0) (Ψ x) (b x) with hgdef
  have hg : ContDiffOn ℝ 3 g T := ha.add (((hJt0.of_le h3).comp hΨ hΨne).clm_apply hb)
  set u : ℂ × (V 1 × (ℂ →L[ℝ] V 1)) → V 1 := fun x => W (Ψ x) (b x) with hudef
  have hu : ContDiffOn ℝ 3 u T := hW.clm_apply hb
  set F : (V 1 → V 1 →L[ℝ] V 1) → ℂ × (V 1 × (ℂ →L[ℝ] V 1)) → V 1 := fun J x =>
    g x + J (P x) (u x) with hFdef
  have hF : ∀ J : V 1 → V 1 →L[ℝ] V 1, ContDiff ℝ ∞ J → ContDiffOn ℝ 3 (F J) T := fun J hJ =>
    hg.add (((hJ.of_le h3).comp_contDiffOn hP).clm_apply hu)
  -- `f J = F J` on `Ω`
  have hfF : ∀ J, Set.EqOn (f J) (F J) Ω := by
    intro J x hx
    have hqs : s ∈ 𝓝 (q x) := by
      refine mem_of_superset ((isOpen_ball.prod isOpen_ball).mem_nhds
        (⟨hx.1, ?_⟩ : q x ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : V 1) r)) ?_
      · have hv := hx.2
        rw [mem_ball_zero_iff] at hv ⊢
        exact (norm_fst_le x.2).trans_lt (hv.trans (hρδ.trans hδr))
      · exact Set.prod_mono ball_subset_closedBall (Set.Subset.refl _)
    have hd : fderiv ℝ Φ (x.1, x.2.1) = dΦ (q x) := (fderivWithin_of_mem_nhds hqs).symm
    have hJ := jtilde_sub_jtilde_eq_comp H J (fun _ => 0) (Φ (q x))
    have hJv := congrArg (fun L : V 1 →L[ℝ] V 1 => L (b x)) hJ
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, sub_zero] at hJv
    rw [hf J x, hd]
    simp only [hFdef, hgdef, hudef, hadef, hbdef, hPdef, hΨdef, hWdef]
    rw [sub_eq_iff_eq_add'] at hJv
    rw [hJv]
    simp only [ContinuousLinearMap.sub_apply]
    abel
  -- the difference
  have hFsub : ∀ J y, F J y - F J₀ y = (fun p => J p - J₀ p) (P y) (u y) := by
    intro J y
    simp only [hFdef, ContinuousLinearMap.sub_apply]
    abel
  -- uniform bounds of the `J`-independent pieces
  obtain ⟨Mp, hMp⟩ := DbarRegularity.exists_bound_iteratedFDerivWithin_of_isCompact T hTU 3 P hP Kc hKc hKT
  obtain ⟨Mu, hMu⟩ := DbarRegularity.exists_bound_iteratedFDerivWithin_of_isCompact T hTU 3 u hu Kc hKc hKT
  obtain ⟨M0, hM0⟩ := DbarRegularity.exists_bound_iteratedFDerivWithin_of_isCompact T hTU 3 (F J₀)
    (hF J₀ hJ₀.1) Kc hKc hKT
  obtain ⟨c, hc0, hc⟩ := DbarRegularity.exists_norm_iteratedFDeriv_clm_comp_apply_le (K := V 1) Ω hΩo 3 P u
    (hP.mono hΩT) (hu.mono hΩT) Mp Mu
    (fun x hx i _ hi => by
      rw [cht_iter_eq hTU hP (hTn x hx) hi]; exact hMp x (hΩK hx) i hi)
    (fun x hx i hi => by
      rw [cht_iter_eq hTU hu (hTn x hx) hi]; exact hMu x (hΩK hx) i hi)
  set M0' : ℝ := max M0 0 with hM0'
  refine ⟨ρ, M0' + c, hρ, by linarith, fun z hz v hv => hδΦ z hz v (by linarith), ?_⟩
  intro ε hε1 J hJ hclose
  have hFJ := hF J hJ.1
  refine ⟨(hFJ.mono hΩT).congr (hfF J), fun x hx => ?_⟩
  have hxT : x ∈ T := hΩT hx
  have hL : ContDiff ℝ (3 : ℕ) (fun p => J p - J₀ p) := (hJ.1.sub hJ₀.1).of_le h3
  have hLb : ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (fun p => J p - J₀ p) (P x)‖ ≤ ε :=
    fun i hi => hclose i hi _ (hPS' x hxT)
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hLb 0 (by norm_num))
  have hdiff := hc _ hL ε x hx hLb
  -- `f J - f J₀` agrees with the difference map near `x`
  have hdeq : ∀ m : ℕ, iteratedFDeriv ℝ m (fun y => f J y - f J₀ y) x =
      iteratedFDeriv ℝ m (fun y => (fun p => J p - J₀ p) (P y) (u y)) x := by
    intro m
    rw [← iteratedFDerivWithin_of_isOpen m hΩo hx, ← iteratedFDerivWithin_of_isOpen m hΩo hx]
    refine iteratedFDerivWithin_congr (fun y hy => ?_) hx m
    simp only [hfF J hy, hfF J₀ hy]
    exact hFsub J y
  have hM0'0 : 0 ≤ M0' := le_max_right _ _
  refine ⟨fun m hm => ?_, fun m hm => ?_⟩
  · -- `f J = F J₀ + difference` near `x`
    have hFeq : iteratedFDeriv ℝ m (f J) x = iteratedFDeriv ℝ m (F J₀) x +
        iteratedFDeriv ℝ m (fun y => (fun p => J p - J₀ p) (P y) (u y)) x := by
      have hcd : ContDiffAt ℝ m (fun y => (fun p => J p - J₀ p) (P y) (u y)) x :=
        (((hL.comp_contDiffOn hP).clm_apply hu).contDiffAt (hTn x hx)).of_le
          (by exact_mod_cast hm)
      have hc0' : ContDiffAt ℝ m (F J₀) x :=
        ((hF J₀ hJ₀.1).contDiffAt (hTn x hx)).of_le (by exact_mod_cast hm)
      rw [← iteratedFDeriv_add_apply hc0' hcd, ← iteratedFDerivWithin_of_isOpen m hΩo hx,
        ← iteratedFDerivWithin_of_isOpen m hΩo hx]
      refine iteratedFDerivWithin_congr (fun y hy => ?_) hx m
      rw [hfF J hy, Pi.add_apply, ← hFsub J y]
      abel
    rw [hFeq]
    have h0 : ‖iteratedFDeriv ℝ m (F J₀) x‖ ≤ M0' := by
      rw [cht_iter_eq hTU (hF J₀ hJ₀.1) (hTn x hx) hm]
      exact (hM0 x (hΩK hx) m hm).trans (le_max_left _ _)
    have h1 := hdiff m hm
    refine (norm_add_le (iteratedFDeriv ℝ m (F J₀) x)
      (iteratedFDeriv ℝ m (fun y => (fun p => J p - J₀ p) (P y) (u y)) x)).trans ?_
    calc _ ≤ M0' + c * ε := add_le_add h0 h1
      _ ≤ M0' + c := by nlinarith
  · rw [hdeq m]
    refine (hdiff m (by omega)).trans ?_
    nlinarith

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric
open scoped ContDiff

theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J₀ : V 1 → V 1 →L[ℝ] V 1) (hJ₀ : IsCompatibleXiStructure H J₀) (r : ℝ) (hr : 0 < r)
    (Φ : ℂ × V 1 → V 1) (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r))
    (hΦ0 : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) ≠ 0)
    (f : (V 1 → V 1 →L[ℝ] V 1) → ℂ × (V 1 × (ℂ →L[ℝ] V 1)) → V 1)
    (hf : ∀ J x, f J x = fderiv ℝ Φ (x.1, x.2.1) (1, x.2.2 1) +
      Jtilde H J (Φ (x.1, x.2.1)) (fderiv ℝ Φ (x.1, x.2.1) (Complex.I, x.2.2 Complex.I))) :
    ∃ ρ M : ℝ, 0 < ρ ∧ ρ ≤ r ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ∀ v : V 1, ‖v‖ < ρ → Φ (z, v) ≠ 0) ∧
      ∀ ε : ℝ, ε ≤ 1 → ∀ J : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J →
        IsXiClose H 3 ε J J₀ →
        ContDiffOn ℝ 3 (f J) (ball (0 : ℂ) 1 ×ˢ ball (0 : V 1 × (ℂ →L[ℝ] V 1)) ρ) ∧
        ∀ x ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : V 1 × (ℂ →L[ℝ] V 1)) ρ,
          (∀ m ≤ 3, ‖iteratedFDeriv ℝ m (f J) x‖ ≤ M) ∧
          ∀ m ≤ 2, ‖iteratedFDeriv ℝ m (fun y => f J y - f J₀ y) x‖ ≤ M * ε :=
  exists_chart_dbar_iteratedFDeriv_le_aux H hH J₀ hJ₀ r hr Φ hΦ hΦ0 f hf
