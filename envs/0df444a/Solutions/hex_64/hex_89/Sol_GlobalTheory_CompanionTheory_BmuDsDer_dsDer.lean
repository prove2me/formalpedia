-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BmuDsDer.dsDer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:06:45.893157+00:00
-- url     : https://prove2.me/submissions/398ef10a-6749-42a8-9d4e-6808140a9cb9

import Mathlib
import Definitions.hex_1e.hex_e7.Def_CompanionTheory_AutomorphicTheory_BesselOrbitBounds_BesselMapUniqueness_BesselMapUniqGap
import Definitions.hex_f9.hex_c7.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_SmoothCyc
import Definitions.hex_a7.hex_ec.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_PhMeas
import Definitions.hex_95.hex_20.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_IwaCore
import Definitions.hex_81.hex_dd.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_DerivedSeriesDerivation
import Theorems.hex_6c.hex_07.Thm_GlobalTheory_CompanionTheory_BmuDsDer_contDiff_dR
import Theorems.hex_8e.hex_03.Thm_GlobalTheory_CompanionTheory_BmuDsDer_contDiff_mulR
import Theorems.hex_39.hex_d9.Thm_GlobalTheory_CompanionTheory_BmuDsDer_contDiff_dW
import Theorems.hex_b0.hex_77.Thm_GlobalTheory_CompanionTheory_BmuDsDer_dR_dW
import Theorems.hex_60.hex_9b.Thm_GlobalTheory_CompanionTheory_BmuDsDer_hasDerivAt_dL
import Theorems.hex_15.hex_ac.Thm_GlobalTheory_CompanionTheory_BmuDsDer_hasDerivAt_dR
import Theorems.hex_ec.hex_b1.Thm_CompanionTheory_D_Upq_Sm_IsSm_apply
import Theorems.hex_07.hex_ad.Thm_CompanionTheory_D_Upq_Sm_IsSm_differentiableAt
import Theorems.hex_89.hex_08.Thm_CompanionTheory_D_Upq_Sm_IsSm_smul
import Theorems.hex_1b.hex_60.Thm_CompanionTheory_D_Upq_Sm_dsW_cons
import Theorems.hex_a3.hex_7a.Thm_CompanionTheory_D_Upq_Sm_ex_mem_of_lie

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Matrix Formalism.QuantumDeterminants CompanionTheory.D.Upq.Sm CompanionTheory.Bmu
open scoped ContDiff
noncomputable section
namespace GlobalTheory.CompanionTheory.BmuDsDer
section general
variable {E E' V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup V] [NormedSpace ℝ V]
end general
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
variable {G : Set (Mat n)} {σ : Mat n → (H →L[ℂ] H)}
private theorem dW_eq_smul_dsW_of_eq_on_open (h : RepOn G σ) {u : H} (hu : IsSm G σ u) {Φ : Mat n × Mat n → H}
    (hΦ : ContDiff ℝ ∞ Φ) {y : Mat n} {O : Set (Mat n)} (hO : IsOpen O)
    (hΦu : ∀ g ∈ G, g ∈ O → Φ (g, y) = σ g u) :
    ∀ {W : List (Mat n)}, LieW G W → ∀ g ∈ G, g ∈ O → dW W Φ (g, y) = σ g (dsW σ W u) := by
  intro W
  induction W with
  | nil => intro _ g hg hgO; exact hΦu g hg hgO
  | cons Y W ih =>
    intro hW g hg hgO
    have hY : ∀ t, ex Y t ∈ G := hW Y (by simp)
    have hW' : LieW G W := fun X hX => hW X (by simp [hX])
    have hc : ContinuousAt (fun t : ℝ => g * ex Y t) 0 := (hasDerivAt_mul_ex g Y).continuousAt
    have hO' : O ∈ nhds (g * ex Y 0) := by rw [ex_zero, mul_one]; exact hO.mem_nhds hgO
    have hev : (fun t => σ (g * ex Y t) (dsW σ W u)) =ᶠ[nhds 0] fun t => dW W Φ (g * ex Y t, y) := by
      filter_upwards [hc.preimage_mem_nhds hO'] with t ht
      exact (ih hW' _ (h.mul_mem g hg _ (hY t)) ht).symm
    have hd := (hasDerivAt_dL (contDiff_dW hΦ W) Y g y).congr_of_eventuallyEq hev
    rw [dsW_cons, apply_ds h hY hg (CompanionTheory.D.Upq.Sm.IsSm.differentiableAt h (CompanionTheory.D.Upq.Sm.IsSm.dsW h hu hW') hY)]
    exact hd.deriv.symm
private theorem hasDerivAt_dsW_smul_mul_ex (h : RepOn G σ) {x : H} (hx : IsSm G σ x) {F : Mat n → H}
    (hF : ContDiff ℝ ∞ F) {O : Set (Mat n)} (hO : IsOpen O) (hFx : ∀ g ∈ G, g ∈ O → σ g x = F g)
    {W : List (Mat n)} (hW : LieW G W) {p : Mat n} (hp : p ∈ G) (hpO : p ∈ O) {X : Mat n}
    (hX : ∀ t, ex X t ∈ G) :
    HasDerivAt (fun τ : ℝ => dsW σ W (σ (p * ex X τ) x)) (dsW σ W (σ p (ds σ X x))) 0 := by
  have hΦ : ContDiff ℝ ∞ (fun q : Mat n × Mat n => F (q.1 * q.2)) := hF.comp contDiff_mul
  have h1 : (1 : Mat n) ∈ G := h.one_mem
  have hσ1 : ∀ v, σ 1 v = v := fun v => by rw [h.map_one]; rfl
  have hcont : ∀ y : Mat n, Continuous (fun g : Mat n => g * y) := fun y => (contDiff_mulR y).continuous
  have hpτ : ∀ᶠ τ in nhds (0 : ℝ), p * ex X τ ∈ O := by
    have hc : ContinuousAt (fun t : ℝ => p * ex X t) 0 := (hasDerivAt_mul_ex p X).continuousAt
    have hO' : O ∈ nhds (p * ex X 0) := by rw [ex_zero, mul_one]; exact hO.mem_nhds hpO
    exact hc.preimage_mem_nhds hO'
  have hev : (fun τ : ℝ => dW W (fun q : Mat n × Mat n => F (q.1 * q.2)) (1, p * ex X τ)) =ᶠ[nhds 0]
      fun τ : ℝ => dsW σ W (σ (p * ex X τ) x) := by
    filter_upwards [hpτ] with τ hτ
    have hpτG : p * ex X τ ∈ G := h.mul_mem p hp _ (hX τ)
    have key := dW_eq_smul_dsW_of_eq_on_open (y := p * ex X τ) (O := (fun g => g * (p * ex X τ)) ⁻¹' O) h
      (CompanionTheory.D.Upq.Sm.IsSm.apply h hx hpτG) hΦ (hO.preimage (hcont _))
      (fun g hg hgO => by
        show F (g * (p * ex X τ)) = σ g (σ (p * ex X τ) x)
        rw [← hFx _ (h.mul_mem g hg _ hpτG) hgO, h.apply_mul hg hpτG]) hW 1 h1
      (by show 1 * (p * ex X τ) ∈ O; rw [one_mul]; exact hτ)
    rw [key, hσ1]
  have hd := hasDerivAt_dR (contDiff_dW hΦ W) X 1 p
  rw [dR_dW (contDiff_mulR X) hΦ W] at hd
  have hX1 : LieW G [X] := by
    intro Y hY t
    simp only [List.mem_singleton] at hY
    subst hY
    exact hX t
  have hds : IsSm G σ (ds σ X x) := CompanionTheory.D.Upq.Sm.IsSm.dsW h hx hX1
  have hΦ2 : ∀ g ∈ G, g ∈ (fun g => g * p) ⁻¹' O →
      dR (fun y => y * X) (fun q : Mat n × Mat n => F (q.1 * q.2)) (g, p) = σ g (σ p (ds σ X x)) := by
    intro g hg hgO
    rw [← (hasDerivAt_dR hΦ X g p).deriv]
    have hgp : g * p ∈ G := h.mul_mem g hg p hp
    rw [← h.apply_mul hg hp, apply_ds h hX hgp (CompanionTheory.D.Upq.Sm.IsSm.differentiableAt h hx hX)]
    apply Filter.EventuallyEq.deriv_eq
    have hc : ContinuousAt (fun t : ℝ => g * p * ex X t) 0 := (hasDerivAt_mul_ex (g * p) X).continuousAt
    have hO' : O ∈ nhds (g * p * ex X 0) := by rw [ex_zero, mul_one]; exact hO.mem_nhds hgO
    filter_upwards [hc.preimage_mem_nhds hO'] with t ht
    show F (g * (p * ex X t)) = σ (g * p * ex X t) x
    rw [← mul_assoc, hFx _ (h.mul_mem _ hgp _ (hX t)) ht]
  have key2 := dW_eq_smul_dsW_of_eq_on_open h (CompanionTheory.D.Upq.Sm.IsSm.apply h hds hp) (contDiff_dR (contDiff_mulR X) hΦ)
    (hO.preimage (hcont p)) hΦ2 hW 1 h1 (by show 1 * p ∈ O; rw [one_mul]; exact hpO)
  rw [key2, hσ1] at hd
  exact hd.congr_of_eventuallyEq hev.symm
private theorem exists_contDiff_eq_on_nhds_of_contDiffOn {F : Mat n → H} {U : Set (Mat n)} {p : Mat n} (hU : IsOpen U) (hpU : p ∈ U)
    (hF : ContDiffOn ℝ ∞ F U) :
    ∃ F' : Mat n → H, ContDiff ℝ ∞ F' ∧ ∃ O : Set (Mat n), IsOpen O ∧ p ∈ O ∧ O ⊆ U ∧ ∀ g ∈ O, F' g = F g := by
  obtain ⟨r, hr0, hrU⟩ := Metric.isOpen_iff.1 hU p hpU
  let φ : ContDiffBump p := ⟨r / 4, r / 2, by positivity, by linarith⟩
  refine ⟨fun g => (φ g : ℝ) • F g, ?_, Metric.ball p (r / 4), Metric.isOpen_ball,
    Metric.mem_ball_self (by positivity), fun g hg => hrU (Metric.ball_subset_ball (by linarith) hg),
    fun g hg => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ Metric.ball p r
    · exact (φ.contDiff.contDiffAt).smul (hF.contDiffAt (hU.mem_nhds (hrU hz)))
    · have hzc : z ∈ (Metric.closedBall p (r / 2))ᶜ := by
        intro hz'
        exact hz (Metric.closedBall_subset_ball (by linarith) hz')
      have hev0 : ∀ᶠ g in nhds z, φ g = 0 := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hzc] with g hg
        apply φ.zero_of_le_dist
        simp only [Set.mem_compl_iff, Metric.mem_closedBall, not_le] at hg
        exact hg.le
      have hev : (fun g => (φ g : ℝ) • F g) =ᶠ[nhds z] fun _ => (0 : H) := by
        filter_upwards [hev0] with g hg
        simp [hg]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · show (φ g : ℝ) • F g = F g
    rw [φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hg), one_smul]
end GlobalTheory.CompanionTheory.BmuDsDer
end
end

set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants CompanionTheory.D.Upq.Sm CompanionTheory.Bmu
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BmuDsDer
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
variable {G : Set (Mat n)} {σ : Mat n → (H →L[ℂ] H)}
namespace GlobalTheory.CompanionTheory.BmuDsDer
theorem _root_.solution : DsDer := by
  intro n Hm H _ _ _ σ hσ W hW p hp X hX x hx
  have h := hσ.rep
  have hLX : ∀ Y : Mat n, CompanionTheory.Bmu.Lie Hm Y → ∀ t, ex Y t ∈ Formalism.QuantumDeterminants.UH Hm :=
    fun Y hY t => ex_mem_of_lie hY t
  obtain ⟨U, F, hU, hpU, hFU, hFx⟩ := hx p hp
  obtain ⟨F', hF', O, hO, hpO, hOU, hF'O⟩ := exists_contDiff_eq_on_nhds_of_contDiffOn hU hpU hFU
  exact hasDerivAt_dsW_smul_mul_ex h hx hF' hO
    (fun g hg hgO => by rw [hF'O g hgO]; exact hFx g (hOU hgO) hg)
    (fun Y hY => hLX Y (hW Y hY)) hp hpO (hLX X hX)
end GlobalTheory.CompanionTheory.BmuDsDer
