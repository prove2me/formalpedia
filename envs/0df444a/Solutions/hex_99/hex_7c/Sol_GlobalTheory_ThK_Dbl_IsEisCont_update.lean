-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.IsEisCont.update
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:25:30.523481+00:00
-- url     : https://prove2.me/submissions/eae8b849-3be6-4e54-a732-2395fc78fc6f

import Definitions.hex_c2.hex_bf.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsStable
import Definitions.hex_1a.hex_d7.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SWFull
import Theorems.hex_13.hex_67.Thm_GlobalTheory_ThK_Dbl_contAt_of_sphere
import Theorems.hex_91.hex_c0.Thm_GlobalTheory_ThK_Dbl_mero_eq
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}
theorem solution {f : ℂ → G2 σ Y → ℂ} {U : Set ℂ} {Ê : ℂ → G2 σ Y → ℂ} (h : IsEisCont f U Ê) {s₀ : ℂ} {k : ℕ}
    (hr : IsRegAt Ê s₀ k) {val : G2 σ Y → ℂ} (hv : EisValueAt f s₀ val) :
    IsEisCont f (insert s₀ U) (Function.update Ê s₀ val) := by
  obtain ⟨r, H, r0, hH, -, -, C, N, hC⟩ := hr
  obtain ⟨t, half⟩ := h.half
  have op : IsOpen (insert s₀ U) := isOpen_iff_mem_nhds.2 fun s hs => hs.elim
    (fun e => e ▸ insert_mem_nhds_iff.2 (h.disc s)) fun hs => mem_of_superset (h.isOpen.mem_nhds hs) (Set.subset_insert _ _)
  have ev : ∀ s ≠ s₀, ∀ᶠ z in 𝓝 s, Function.update Ê s₀ val z = Ê z := fun s hs => by
    filter_upwards [isOpen_ne.mem_nhds hs] with z hz using Function.update_of_ne hz _ _
  have hol : ∀ x, DifferentiableOn ℂ (Function.update Ê s₀ val · x) (insert s₀ U) := fun x s hs => by
    refine DifferentiableAt.differentiableWithinAt ?_
    by_cases e0 : s = s₀
    · obtain ⟨e, he, ⟨t', h1⟩, h2, h3⟩ := hv x
      subst e0
      refine h2.differentiableAt.congr_of_eventuallyEq ?_
      filter_upwards [h2.eventually_analyticAt, op.mem_nhds hs] with z hz hz'
      by_cases e1 : z = s
      · rw [e1, Function.update_self, h3]
      · rw [Function.update_of_ne e1]
        exact (mero_eq h.isOpen h.conn he (h.hol x) (t := max t t') (fun s hs => ⟨(half s (max_lt_iff.1 hs).1).1,
          (h1 s (max_lt_iff.1 hs).2).unique ((half s (max_lt_iff.1 hs).1).2 x)⟩)
          (hz'.resolve_left e1) hz.continuousAt).symm
    · exact ((h.hol x).differentiableAt (h.isOpen.mem_nhds (hs.resolve_left e0))).congr_of_eventuallyEq
        ((ev s e0).mono fun z hz => congrFun hz x)
  obtain ⟨ρ, ρ0, hρ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem (op.mem_nhds (Set.mem_insert _ _)) (Metric.ball_mem_nhds s₀ r0))
  have dc : ∀ x, DiffContOnCl ℂ (Function.update Ê s₀ val · x) (Metric.ball s₀ ρ) := fun x =>
    (hol x).diffContOnCl_ball fun z hz => (hρ hz).1
  have sp : ∀ z ∈ Metric.sphere s₀ ρ, z ≠ s₀ := fun z hz => Metric.ne_of_mem_sphere hz ρ0.ne'
  have ca : ∀ s ∈ U, s ≠ s₀ → ∀ x, ContinuousAt (fun y : ℂ × G2 σ Y => Function.update Ê s₀ val y.1 y.2) (s, x) := fun s hs e x =>
    (h.cont.continuousAt (prod_mem_nhds (h.isOpen.mem_nhds hs) univ_mem)).congr
      ((continuous_fst.continuousAt.eventually (ev s e)).mono fun y hy => (congrFun hy y.2).symm)
  refine ⟨op, h.conn.subset_closure (Set.subset_insert _ _) (Set.insert_subset ?_ subset_closure),
    fun s => (h.disc s).mono fun z hz => .inr hz, ⟨max t s₀.re, fun s hs => ⟨.inr (half s (max_lt_iff.1 hs).1).1, fun x => ?_⟩⟩, hol, fun y hy => ?_, fun s hs => ?_⟩
  · exact mem_closure_iff_frequently.2 ((h.disc s₀).frequently.filter_mono nhdsWithin_le_nhds)
  · rw [Function.update_of_ne fun e => (max_lt_iff.1 hs).2.ne (by rw [e])]; exact (half s (max_lt_iff.1 hs).1).2 x
  · refine ContinuousAt.continuousWithinAt ?_
    by_cases e0 : y.1 = s₀
    · rw [show y = (s₀, y.2) from Prod.ext e0 rfl]
      exact contAt_of_sphere ρ0 dc (fun z hz => (ca z.1 ((hρ (Metric.sphere_subset_closedBall hz.1)).1.resolve_left (sp _ hz.1))
        (sp _ hz.1) z.2).continuousWithinAt) _
    · exact ca y.1 (hy.1.resolve_left e0) e0 y.2
  · by_cases e0 : s = s₀
    · subst e0
      refine ⟨ρ, C / ρ ^ k, N, ρ0, fun z hz x => Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball (dc x)
        (fun w hw => ?_) (subset_closure hz)⟩
      rw [frontier_ball _ ρ0.ne'] at hw
      have b := (hρ (Metric.sphere_subset_closedBall hw)).2
      have := hC w b x
      rw [hH w b (sp w hw), norm_mul, norm_pow, mem_sphere_iff_norm.1 hw] at this
      rw [Function.update_of_ne (sp w hw), div_mul_eq_mul_div, le_div_iff₀' (pow_pos ρ0 k)]
      exact this
    · obtain ⟨ε, C', N', ε0, hb⟩ := h.grow s (hs.resolve_left e0)
      obtain ⟨δ, δ0, hδ⟩ := Metric.mem_nhds_iff.1 (inter_mem (ev s e0) (Metric.ball_mem_nhds s ε0))
      exact ⟨δ, C', N', δ0, fun z hz x => by rw [(hδ hz).1]; exact hb z (hδ hz).2 x⟩
