-- Prove2me | solution 1 for FiniteEnergyPlane.exists_contDiff_hasCompactSupport_leftInverse_of_injOn
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-05T17:46:02.731967+00:00
-- url     : https://prove2.me/submissions/88089a60-c23a-4eae-ab51-2de4d9663484

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib
import Theorems.hex_d2.hex_2b.Thm_FiniteEnergyPlane_exists_contDiff_mem_convex_eq_comp_of_injOn



namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- The pairing `w ↦ ⟪τ (De c 1), τ w⟫ + ⟪τ (De c I), τ w⟫ i`. -/
noncomputable def bchPair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (T : ℂ →L[ℝ] E) (w : E) : ℂ :=
  ((inner ℝ (toEuclidean (T 1)) (toEuclidean w) : ℝ) : ℂ) +
    ((inner ℝ (toEuclidean (T Complex.I)) (toEuclidean w) : ℝ) : ℂ) * Complex.I

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem bchPair_smul (T : ℂ →L[ℝ] E) (a : ℝ) (w : E) :
    bchPair T (a • w) = (a : ℂ) * bchPair T w := by
  simp only [bchPair, map_smul, inner_smul_right]
  push_cast; ring

theorem bchPair_zero (T : ℂ →L[ℝ] E) : bchPair T 0 = 0 := by
  simp [bchPair]

theorem bchPair_neg (T : ℂ →L[ℝ] E) (w : E) : bchPair T (-w) = -bchPair T w := by
  have := bchPair_smul T (-1) w
  simpa using this

theorem bchPair_self_eq_zero {T : ℂ →L[ℝ] E} (hT : Function.Injective T) {x : ℂ}
    (h : bchPair T (T x) = 0) : x = 0 := by
  have h1 : inner ℝ (toEuclidean (T 1)) (toEuclidean (T x)) = (0 : ℝ) := by
    have := congrArg Complex.re h; simpa [bchPair] using this
  have h2 : inner ℝ (toEuclidean (T Complex.I)) (toEuclidean (T x)) = (0 : ℝ) := by
    have := congrArg Complex.im h; simpa [bchPair] using this
  have hx : x = x.re • (1 : ℂ) + x.im • Complex.I := by
    apply Complex.ext <;> simp
  have hTx : toEuclidean (T x) = x.re • toEuclidean (T 1) + x.im • toEuclidean (T Complex.I) := by
    conv_lhs => rw [hx]
    simp only [map_add, map_smul]
  have h0 : inner ℝ (toEuclidean (T x)) (toEuclidean (T x)) = (0 : ℝ) := by
    calc inner ℝ (toEuclidean (T x)) (toEuclidean (T x))
        = inner ℝ (x.re • toEuclidean (T 1) + x.im • toEuclidean (T Complex.I))
            (toEuclidean (T x)) := by rw [← hTx]
      _ = 0 := by rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, h1, h2]; simp
  have : toEuclidean (T x) = 0 := inner_self_eq_zero.mp h0
  have : T x = 0 := by simpa using this
  exact hT (by rw [this, map_zero])

end

theorem exists_contDiff_hasCompactSupport_leftInverse_of_injOn_aux {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (e : ℂ → E)
    (he : ContDiff ℝ ∞ e) (K : Set ℂ) (hK : IsCompact K) (hinj : Set.InjOn e K)
    (hdinj : ∀ c ∈ K, Function.Injective (fderiv ℝ e c)) :
    ∃ p : E → ℂ, ContDiff ℝ ∞ p ∧ HasCompactSupport p ∧ ∀ c ∈ K, p (e c) = c := by
  -- the auxiliary map `f (c, w) = (bchPair (De c) w, e c + w)`
  set f : ℂ × E → ℂ × E := fun q => (bchPair (fderiv ℝ e q.1) q.2, e q.1 + q.2) with hfdef
  have hde : ContDiff ℝ ∞ (fderiv ℝ e) :=
    he.fderiv_right (m := ∞) (by exact le_rfl)
  have hτ : ContDiff ℝ ∞ (toEuclidean : E → EuclideanSpace ℝ (Fin _)) :=
    (toEuclidean : E ≃L[ℝ] _).contDiff
  have hf : ContDiff ℝ ∞ f := by
    refine ContDiff.prodMk ?_ ((he.comp contDiff_fst).add contDiff_snd)
    have ha : ∀ v : ℂ, ContDiff ℝ ∞ (fun q : ℂ × E => toEuclidean (fderiv ℝ e q.1 v)) :=
      fun v => hτ.comp ((hde.comp contDiff_fst).clm_apply contDiff_const)
    have hw : ContDiff ℝ ∞ (fun q : ℂ × E => toEuclidean q.2) := hτ.comp contDiff_snd
    have h1 := Complex.ofRealCLM.contDiff.comp ((ha 1).inner ℝ hw)
    have h2 := Complex.ofRealCLM.contDiff.comp ((ha Complex.I).inner ℝ hw)
    exact h1.add (h2.mul contDiff_const)
  -- the compact set `K × {0}`
  set K' : Set (ℂ × E) := K ×ˢ {0}
  have hK' : IsCompact K' := hK.prod isCompact_singleton
  have hinj' : Set.InjOn f K' := by
    rintro ⟨c, w⟩ ⟨hc, hw⟩ ⟨c', w'⟩ ⟨hc', hw'⟩ h
    simp only [Set.mem_singleton_iff] at hw hw'
    subst hw hw'
    have := congrArg Prod.snd h
    simp only [hfdef, add_zero] at this
    exact Prod.ext (hinj hc hc' this) rfl
  have hbij : ∀ q ∈ K', Function.Bijective (fderiv ℝ f q) := by
    rintro ⟨c, w⟩ ⟨hc, hw⟩
    simp only [Set.mem_singleton_iff] at hw
    subst hw
    set L := fderiv ℝ f (c, 0)
    have hfd : HasFDerivAt f L (c, 0) :=
      (hf.differentiable (by simp)).differentiableAt.hasFDerivAt
    have hed : HasFDerivAt e (fderiv ℝ e c) c :=
      (he.differentiable (by simp)).differentiableAt.hasFDerivAt
    -- the derivative in the direction `(0, dw)`
    have hL2 : ∀ dw : E, L (0, dw) = (bchPair (fderiv ℝ e c) dw, dw) := by
      intro dw
      have hcurve : HasDerivAt (fun t : ℝ => ((c, t • dw) : ℂ × E)) ((0, dw) : ℂ × E) 0 := by
        have := (hasDerivAt_const (0 : ℝ) c).prodMk ((hasDerivAt_id (0 : ℝ)).smul_const dw)
        simpa using this
      have hfd' : HasFDerivAt f L (c, (0 : ℝ) • dw) := by simpa using hfd
      have hA := hfd'.comp_hasDerivAt (0 : ℝ) hcurve
      have hB : HasDerivAt (fun t : ℝ => f (c, t • dw))
          ((bchPair (fderiv ℝ e c) dw, dw) : ℂ × E) 0 := by
        have hfun : (fun t : ℝ => f (c, t • dw)) =
            fun t : ℝ => ((t : ℂ) * bchPair (fderiv ℝ e c) dw, e c + t • dw) := by
          funext t; simp only [hfdef, bchPair_smul]
        rw [hfun]
        have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * bchPair (fderiv ℝ e c) dw)
            (bchPair (fderiv ℝ e c) dw) 0 := by
          have := (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
            (bchPair (fderiv ℝ e c) dw)
          simpa using this
        have h2 : HasDerivAt (fun t : ℝ => e c + t • dw) dw 0 := by
          have := ((hasDerivAt_id (0 : ℝ)).smul_const dw).const_add (e c)
          simpa using this
        exact h1.prodMk h2
      exact hA.unique hB
    -- the derivative in the direction `(dc, 0)`
    have hL1 : ∀ dc : ℂ, L (dc, 0) = (0, fderiv ℝ e c dc) := by
      intro dc
      have hcurve : HasDerivAt (fun t : ℝ => ((c + t • dc, 0) : ℂ × E)) ((dc, 0) : ℂ × E) 0 := by
        have := (((hasDerivAt_id (0 : ℝ)).smul_const dc).const_add c).prodMk
          (hasDerivAt_const (0 : ℝ) (0 : E))
        simpa using this
      have hfd' : HasFDerivAt f L (c + (0 : ℝ) • dc, 0) := by simpa using hfd
      have hA := hfd'.comp_hasDerivAt (0 : ℝ) hcurve
      have hB : HasDerivAt (fun t : ℝ => f (c + t • dc, 0))
          ((0, fderiv ℝ e c dc) : ℂ × E) 0 := by
        have hfun : (fun t : ℝ => f (c + t • dc, 0)) =
            fun t : ℝ => ((0 : ℂ), e (c + t • dc)) := by
          funext t; simp only [hfdef, bchPair_zero, add_zero]
        rw [hfun]
        have hl : HasDerivAt (fun t : ℝ => c + t • dc) dc 0 := by
          have := ((hasDerivAt_id (0 : ℝ)).smul_const dc).const_add c
          simpa using this
        have h2 : HasDerivAt (fun t : ℝ => e (c + t • dc)) (fderiv ℝ e c dc) 0 := by
          have hed' : HasFDerivAt e (fderiv ℝ e c) (c + (0 : ℝ) • dc) := by simpa using hed
          exact hed'.comp_hasDerivAt (0 : ℝ) hl
        exact (hasDerivAt_const (0 : ℝ) (0 : ℂ)).prodMk h2
      exact hA.unique hB
    have hinjL : Function.Injective L := by
      refine (injective_iff_map_eq_zero L).mpr ?_
      rintro ⟨dc, dw⟩ hq
      have hsplit : ((dc, dw) : ℂ × E) = (dc, 0) + (0, dw) := by simp
      rw [hsplit, map_add, hL1, hL2] at hq
      have hq1 := congrArg Prod.fst hq
      have hq2 := congrArg Prod.snd hq
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero, zero_add] at hq1 hq2
      have hdw : dw = -fderiv ℝ e c dc := eq_neg_of_add_eq_zero_right hq2
      rw [hdw, bchPair_neg, neg_eq_zero] at hq1
      have hdc : dc = 0 := bchPair_self_eq_zero (hdinj c hc) hq1
      subst hdc
      simp [hdw]
    have hinjL' : Function.Injective (L : ℂ × E →ₗ[ℝ] ℂ × E) := hinjL
    exact ⟨hinjL, LinearMap.injective_iff_surjective.mp hinjL'⟩
  obtain ⟨g, hg, -, hgf⟩ := exists_contDiff_mem_convex_eq_comp_of_injOn f Set.univ isOpen_univ
    hf.contDiffOn K' hK' (Set.subset_univ _) hinj' hbij Prod.fst contDiff_fst.contDiffOn
    Set.univ convex_univ (Set.mapsTo_univ _ _) (0 : ℂ) (Set.mem_univ _)
  have hg0 : ∀ c ∈ K, g (0, e c) = c := by
    intro c hc
    have := hgf (c, 0) ⟨hc, rfl⟩
    simpa [hfdef, bchPair_zero] using this
  -- a bump function equal to `1` on `e '' K`
  obtain ⟨R, hR⟩ := (hK.image he.continuous).isBounded.subset_closedBall (0 : E)
  let ψ : ContDiffBump (0 : E) := ⟨max R 0 + 1, max R 0 + 2, by positivity, by linarith⟩
  refine ⟨fun y => (ψ y : ℝ) • g (0, y), ?_, ?_, ?_⟩
  · exact ψ.contDiff.smul (hg.comp (contDiff_const.prodMk contDiff_id))
  · exact ψ.hasCompactSupport.smul_right
  · intro c hc
    have hmem : e c ∈ closedBall (0 : E) (max R 0 + 1) := by
      have := hR ⟨c, hc, rfl⟩
      exact closedBall_subset_closedBall (by linarith [le_max_left R 0]) this
    simp only [ψ.one_of_mem_closedBall hmem, one_smul, hg0 c hc]

end FiniteEnergyPlane

open FiniteEnergyPlane

open scoped ContDiff

theorem solution {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (e : ℂ → E)
    (he : ContDiff ℝ ∞ e) (K : Set ℂ) (hK : IsCompact K) (hinj : Set.InjOn e K)
    (hdinj : ∀ c ∈ K, Function.Injective (fderiv ℝ e c)) :
    ∃ p : E → ℂ, ContDiff ℝ ∞ p ∧ HasCompactSupport p ∧ ∀ c ∈ K, p (e c) = c :=
  exists_contDiff_hasCompactSupport_leftInverse_of_injOn_aux e he K hK hinj hdinj
