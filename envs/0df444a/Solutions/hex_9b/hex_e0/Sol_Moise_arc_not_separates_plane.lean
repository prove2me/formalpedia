-- Prove2me | solution 1 for Moise.arc_not_separates_plane
-- status  : ACCEPTED   (prove)
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T20:01:18.05549+00:00
-- url     : https://prove2.me/submissions/2314a752-44be-4ba5-8031-cb20436a93ba

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Homotopy.Lifting

open Set Topology

/-- Any continuous map `γ : Set.Icc (0 : ℝ) 1 → ℂ` avoiding `0` admits a continuous logarithm. -/
private lemma exists_continuous_log_Icc (γ : Set.Icc (0 : ℝ) 1 → ℂ)
    (hγ : Continuous γ) (hne : ∀ t, γ t ≠ 0) :
    ∃ L : Set.Icc (0 : ℝ) 1 → ℂ, Continuous L ∧ ∀ t, Complex.exp (L t) = γ t := by
  let g : C(unitInterval, {z : ℂ // z ≠ 0}) :=
    ⟨fun t ↦ ⟨γ t, hne t⟩, hγ.subtype_mk hne⟩
  obtain ⟨L, hL, _⟩ := Complex.isCoveringMap_exp.exists_path_lifts g
    (Complex.log (γ (0 : unitInterval)))
    (Subtype.ext (Complex.exp_log (hne (0 : unitInterval))).symm)
  exact ⟨L, L.continuous, fun t ↦ congrArg Subtype.val (congrFun hL t)⟩

/-- A continuous map `F : ℂ → ℂ` avoiding `0` cannot equal `z - p` on a circle `‖z - p‖ = R`. -/
private lemma no_nonvanishing_extension_circle (F : ℂ → ℂ) (hF : Continuous F)
    (hne : ∀ z, F z ≠ 0) (p : ℂ) (R : ℝ) (hR : 0 < R)
    (hcircle : ∀ z ∈ Metric.sphere p R, F z = z - p) : False := by
  have hsc : IsSimplyConnected (univ : Set ℂ) :=
    (Homeomorph.Set.univ ℂ).toHomotopyEquiv.simplyConnectedSpace_iff.mpr inferInstance
  obtain ⟨L, hL, hexp⟩ := Complex.exists_continuousOn_eqOn_exp_comp
    hsc isOpen_univ hF.continuousOn (by simpa using hne)
  let c : ℝ → ℂ := circleMap p R
  let A : ℝ → ℂ := L ∘ c
  let B : ℝ → ℂ := fun t ↦ A 0 + (t : ℂ) * Complex.I
  have hA : Continuous A := (continuousOn_univ.mp hL).comp (by unfold c circleMap; fun_prop)
  have hB : Continuous B := by fun_prop
  have heA (t : ℝ) : Complex.exp (A t) = (R : ℂ) * Complex.exp ((t : ℂ) * Complex.I) :=
    calc
      Complex.exp (A t) = F (c t) := hexp (mem_univ _)
      _ = c t - p := hcircle _ (circleMap_mem_sphere p hR.le t)
      _ = _ := by simp [c, circleMap_zero]
  have heB (t : ℝ) : Complex.exp (B t) = Complex.exp (A t) := by
    change Complex.exp (A 0 + (t : ℂ) * Complex.I) = _
    rw [Complex.exp_add, heA 0, heA t]
    simp
  -- The two lifts agree at angle zero, so they agree for every angle.
  have hAB : A = B := Complex.isCoveringMap_exp.eq_of_comp_eq hA hB
    (funext fun t ↦ Subtype.ext (heB t).symm) 0 (by simp [B])
  have hc : c (2 * Real.pi) = c 0 := by
    simp [c, circleMap, Complex.ofReal_mul, Complex.exp_two_pi_mul_I]
  have hperiod : B (2 * Real.pi) = B 0 := by
    rw [← hAB]
    exact congrArg L hc
  have hturn : (2 : ℝ) * Real.pi = 0 := by
    have him := congrArg Complex.im hperiod
    simp [B] at him
  exact (mul_pos (by norm_num) Real.pi_pos).ne' hturn

/-- If `K ⊆ ℂ` is compact, then `Kᶜ` has a connected component containing all sufficiently large
points, so every other connected component of `Kᶜ` is bounded. -/
private lemma bounded_component_of_not_connected {K : Set ℂ} (hK : IsCompact K)
    (hnot : ¬ IsConnected Kᶜ) :
    ∃ p ∈ Kᶜ, Bornology.IsBounded (connectedComponentIn Kᶜ p) := by
  obtain ⟨r, hr, hKr⟩ := hK.isBounded.exists_pos_norm_le
  let ray : Set ℂ := Complex.ofReal '' Ioi r
  let q : ℂ := ((r + 1 : ℝ) : ℂ)
  have hq : q ∈ ray := ⟨r + 1, by simp, rfl⟩
  have houtside {z : ℂ} (hz : r < ‖z‖) : z ∈ Kᶜ :=
    fun hzK ↦ (not_le_of_gt hz) (hKr z hzK)
  have hray : ray ⊆ Kᶜ := by
    rintro z ⟨t, ht, rfl⟩
    have hrt : r < t := ht
    apply houtside
    simpa [abs_of_pos (hr.trans hrt)] using hrt
  have hqK : q ∈ Kᶜ := hray hq
  have hmain : ∀ z : ℂ, r < ‖z‖ → z ∈ connectedComponentIn Kᶜ q := by
    intro z hz
    -- The sphere through z meets the ray at the positive real point of the same norm.
    have hs : IsPreconnected (Metric.sphere (0 : ℂ) ‖z‖) :=
      (isPathConnected_sphere (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) 0
        (norm_nonneg z)).isConnected.isPreconnected
    have hinter : (ray ∩ Metric.sphere (0 : ℂ) ‖z‖).Nonempty :=
      ⟨(‖z‖ : ℝ), ⟨‖z‖, hz, rfl⟩, by simp⟩
    have hrc : IsPreconnected ray :=
      isPreconnected_Ioi.image _ Complex.continuous_ofReal.continuousOn
    have hu := IsPreconnected.union' hinter hrc hs
    refine hu.subset_connectedComponentIn (mem_union_left _ hq) (union_subset hray ?_)
      (mem_union_right _ (by simp))
    intro w hw
    apply houtside
    rwa [show ‖w‖ = ‖z‖ by simpa using hw]
  have hp : ∃ p ∈ Kᶜ, p ∉ connectedComponentIn Kᶜ q := by
    by_contra! h
    have heq : connectedComponentIn Kᶜ q = Kᶜ :=
      (connectedComponentIn_subset _ _).antisymm h
    exact hnot (heq ▸ isConnected_connectedComponentIn_iff.mpr hqK)
  obtain ⟨p, hpK, hp⟩ := hp
  refine ⟨p, hpK, Metric.isBounded_closedBall (x := (0 : ℂ)) (r := r) |>.subset ?_⟩
  intro z hz
  show dist z 0 ≤ r
  rw [dist_zero_right]
  by_contra! hrz
  apply hp
  rw [connectedComponentIn_eq (hmain z hrz), ← connectedComponentIn_eq hz]
  exact mem_connectedComponentIn hpK

theorem solution (α : Set.Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 2))
    (hα : Continuous α) (hinj : Function.Injective α) :
    _root_.IsConnected (Set.range α)ᶜ := by
  classical
  let e := Complex.orthonormalBasisOneI.repr.symm
  let β := e ∘ α
  have hβ : Continuous β := e.continuous.comp hα
  have hβinj : Function.Injective β := e.injective.comp hinj
  let K := range β
  have hK : IsCompact K := isCompact_range hβ
  have hpre : e ⁻¹' Kᶜ = (range α)ᶜ := by
    rw [preimage_compl]
    congr 1
    ext x
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, e.injective ht⟩, fun ⟨t, ht⟩ ↦ ⟨t, congrArg e ht⟩⟩
  rw [← hpre]
  change IsConnected (e.toHomeomorph ⁻¹' Kᶜ)
  rw [e.toHomeomorph.isConnected_preimage]
  by_contra hnot
  obtain ⟨p, hpK, hbounded⟩ := bounded_component_of_not_connected hK hnot
  let U := connectedComponentIn Kᶜ p
  have hopen : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  have hU : IsOpen U := hopen.connectedComponentIn
  have hpU : p ∈ U := mem_connectedComponentIn hpK
  have hfront : frontier U ⊆ K := by
    rw [frontier, hU.interior_eq]
    intro z hz
    by_contra hzK
    have hzopen : IsOpen (connectedComponentIn Kᶜ z) := hopen.connectedComponentIn
    obtain ⟨w, hwz, hwp⟩ :=
      mem_closure_iff.mp hz.1 _ hzopen (mem_connectedComponentIn hzK)
    have heq : connectedComponentIn Kᶜ z = U :=
      (connectedComponentIn_eq hwz).trans (connectedComponentIn_eq hwp).symm
    exact hz.2 (heq ▸ mem_connectedComponentIn hzK)
  obtain ⟨L, hL, hexp⟩ := exists_continuous_log_Icc (fun t ↦ β t - p)
    (hβ.sub continuous_const) (fun t ht ↦ hpK ⟨t, sub_eq_zero.mp ht⟩)
  let l : C(unitInterval, ℂ) := ⟨L, hL⟩
  obtain ⟨G, hG⟩ := l.exists_extension (hβ.isClosedEmbedding hβinj)
  have hGexp : ∀ z ∈ K, Complex.exp (G z) = z - p := by
    rintro z ⟨t, rfl⟩
    have ht : G (β t) = L t := congrArg (fun g : C(unitInterval, ℂ) ↦ g t) hG
    rw [ht, hexp]
  let F := U.piecewise (Complex.exp ∘ G) (fun z ↦ z - p)
  have hF : Continuous F :=
    Continuous.piecewise (fun z hz ↦ hGexp z (hfront hz))
      (Complex.continuous_exp.comp G.continuous) (continuous_id.sub continuous_const)
  have hFne (z : ℂ) : F z ≠ 0 := by
    change U.piecewise (Complex.exp ∘ G) (fun w ↦ w - p) z ≠ 0
    by_cases hz : z ∈ U
    · rw [piecewise_eq_of_mem U _ _ hz]
      exact Complex.exp_ne_zero _
    · rw [piecewise_eq_of_notMem U _ _ hz]
      exact sub_ne_zero.mpr (fun h ↦ hz (h.symm ▸ hpU))
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall p).mp hbounded
  let R := max r 0 + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hrR : r < R := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  refine no_nonvanishing_extension_circle F hF hFne p R hR (fun z hz ↦ ?_)
  apply piecewise_eq_of_notMem
  intro hzU
  exact hrR.not_ge (Metric.mem_sphere.mp hz ▸ Metric.mem_closedBall.mp (hr hzU))
