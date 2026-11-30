-- Prove2me | solution 1 for OnlineSteinitz.Reduction.quota_repair
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:45:10.779585+00:00
-- url     : https://prove2.me/submissions/f996f8aa-420c-4a7e-9e7f-82484dc5fa5d

import Theorems.hex_af.hex_54.Thm_OnlineSteinitz_Reduction_router_history_facts
import Theorems.hex_98.hex_17.Thm_OnlineSteinitz_Reduction_router_ancestor_dependence
import Theorems.hex_37.hex_cd.Thm_OnlineSteinitz_Reduction_router_finite_measurable
import Theorems.hex_81.hex_55.Thm_OnlineSteinitz_Reduction_router_completion
import Theorems.hex_2f.hex_7d.Thm_OnlineSteinitz_Reduction_local_mgf_bounds
import Theorems.hex_b7.hex_19.Thm_OnlineSteinitz_Reduction_pi_rank_chain_lintegral
import Theorems.hex_d5.hex_fb.Thm_OnlineSteinitz_Reduction_local_repair_bound

open MeasureTheory
open scoped BigOperators

set_option linter.unusedSectionVars false

namespace OnlineSteinitz.Reduction.MileAux
open OnlineSteinitz.Reduction

lemma measurable_of_finite_fibers {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    (F : α → β) (hfin : (Set.range F).Finite) (hfib : ∀ b, MeasurableSet (F ⁻¹' {b}))
    (g : β → γ) : Measurable (fun a => g (F a)) := by
  intro s _
  have : (fun a => g (F a)) ⁻¹' s = ⋃ b ∈ {b ∈ Set.range F | g b ∈ s}, F ⁻¹' {b} := by
    ext a
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      Set.mem_range, exists_prop]
    constructor
    · intro ha; exact ⟨F a, ⟨⟨a, rfl⟩, ha⟩, rfl⟩
    · rintro ⟨b, ⟨_, hb⟩, rfl⟩; exact hb
  rw [this]
  exact (hfin.subset (fun b hb => hb.1)).measurableSet_biUnion (fun b _ => hfib b)

lemma bounded_of_finite_range {α β : Type*} (F : α → β) (hfin : (Set.range F).Finite)
    (g : β → ℝ) : ∃ M, ∀ a, |g (F a)| ≤ M := by
  obtain ⟨M, hM⟩ := (hfin.image (fun b => |g b|)).bddAbove
  exact ⟨M, fun a => hM ⟨F a, ⟨a, rfl⟩, rfl⟩⟩

lemma proposed_repair {E : Type*} (m : ℕ) (xs : ProposalHistory E) :
    proposedHistory (repair m xs) = xs := by
  unfold repair
  suffices ∀ acc : List (Visit E), proposedHistory
      (xs.foldl (fun h e => h ++ [⟨e.1, e.2, quotaSign m h e.2⟩]) acc) =
        proposedHistory acc ++ xs by simpa [proposedHistory] using this []
  induction xs with
  | nil => intro acc; simp
  | cons e xs ih =>
    intro acc
    rw [List.foldl_cons, ih]
    simp [proposedHistory]

variable {T d : ℕ} {Ω : Type} [MeasurableSpace Ω]

lemma augmented_measurable (r : Node T → Signer (Vec (d + 1)) Ω)
    (hr : ∀ u ∈ internalNodes T, MeasurableSigner (r u)) :
    ∀ u ∈ internalNodes T, MeasurableSigner (augmentedRule (r u)) := by
  intro u hu h x
  exact hr u hu _ _

lemma run_finite (r : Node T → Signer (Vec (d + 1)) Ω)
    (hr : ∀ u ∈ internalNodes T, MeasurableSigner (r u)) (v : Fin T → Vec d) :
    (Set.range (fun ω => euclideanRun r v ω)).Finite ∧
      ∀ R, MeasurableSet ((fun ω => euclideanRun r v ω) ⁻¹' {R}) :=
  router_finite_measurable (fun u => augmentedRule (r u)) (augmented_measurable r hr) (List.ofFn v)

lemma run_measurable (r : Node T → Signer (Vec (d + 1)) Ω)
    (hr : ∀ u ∈ internalNodes T, MeasurableSigner (r u)) (v : Fin T → Vec d)
    {γ : Type*} [MeasurableSpace γ] (g : Run T (Vec d) → γ) :
    Measurable (fun ω => g (euclideanRun r v ω)) :=
  measurable_of_finite_fibers _ (run_finite r hr v).1 (run_finite r hr v).2 g

lemma run_bounded (r : Node T → Signer (Vec (d + 1)) Ω)
    (hr : ∀ u ∈ internalNodes T, MeasurableSigner (r u)) (v : Fin T → Vec d)
    (g : Run T (Vec d) → ℝ) : ∃ M, ∀ ω, |g (euclideanRun r v ω)| ≤ M :=
  bounded_of_finite_range _ (run_finite r hr v).1 g

/-- The stream of vectors reaching `u`. -/
noncomputable def stream (r : Node T → Signer (Vec (d + 1)) Ω) (v : Fin T → Vec d)
    (u : Node T) (ω : Node T → Ω) : List (Vec d) :=
  ((euclideanRun r v ω).localHistory u).map Visit.vector

lemma proposed_eq (r : Node T → Signer (Vec (d + 1)) Ω) (v : Fin T → Vec d) (u : Node T)
    (hu : u ∈ internalNodes T) (ω : Node T → Ω) :
    proposedHistory ((euclideanRun r v ω).localHistory u) =
      signHistory (augmentedRule (r u)) (ω u) (stream r v u ω) :=
  (router_history_facts (fun u => augmentedRule (r u)) ω (List.ofFn v) u hu).1

lemma hist_eq (r : Node T → Signer (Vec (d + 1)) Ω) (v : Fin T → Vec d) (u : Node T)
    (hu : u ∈ internalNodes T) (ω : Node T → Ω) :
    (euclideanRun r v ω).localHistory u =
      repair u.2.val (signHistory (augmentedRule (r u)) (ω u) (stream r v u ω)) := by
  have h := router_history_facts (fun u => augmentedRule (r u)) ω (List.ofFn v) u hu
  exact h.2.1.trans (congrArg _ h.1)

lemma stream_congr (r : Node T → Signer (Vec (d + 1)) Ω) (v : Fin T → Vec d) (u : Node T)
    (hu : u ∈ internalNodes T) (ω ω' : Node T → Ω) (h : ∀ w ∈ ancestors u, ω w = ω' w) :
    stream r v u ω = stream r v u ω' :=
  router_ancestor_dependence (fun u => augmentedRule (r u)) (List.ofFn v) u hu ω ω' h

lemma rank_of_mem_ancestors {u w : Node T} (hw : w ∈ ancestors u) : u.2.val < w.2.val := by
  unfold ancestors at hw
  exact (Finset.mem_filter.1 hw).2.2.2

lemma stream_update (r : Node T → Signer (Vec (d + 1)) Ω) (v : Fin T → Vec d) (u : Node T)
    (hu : u ∈ internalNodes T) (ω : Node T → Ω) (t : Ω) :
    stream r v u (Function.update ω u t) = stream r v u ω := by
  apply stream_congr r v u hu
  intro w hw
  have : w ≠ u := by
    rintro rfl
    exact lt_irrefl _ (rank_of_mem_ancestors hw)
  simp [Function.update_of_ne this]

lemma hist_update (r : Node T → Signer (Vec (d + 1)) Ω) (v : Fin T → Vec d) (u : Node T)
    (hu : u ∈ internalNodes T) (ω : Node T → Ω) (t : Ω) :
    (euclideanRun r v (Function.update ω u t)).localHistory u =
      repair u.2.val (signHistory (augmentedRule (r u)) t (stream r v u ω)) := by
  rw [hist_eq r v u hu, stream_update r v u hu]
  simp

lemma hist_congr (r : Node T → Signer (Vec (d + 1)) Ω) (v : Fin T → Vec d) (u : Node T)
    (hu : u ∈ internalNodes T) (ω ω' : Node T → Ω)
    (h : ∀ x, (x = u ∨ u.2.val < x.2.val) → ω x = ω' x) :
    (euclideanRun r v ω).localHistory u = (euclideanRun r v ω').localHistory u := by
  rw [hist_eq r v u hu ω, hist_eq r v u hu ω', h u (Or.inl rfl),
    stream_congr r v u hu ω ω' (fun w hw => h w (Or.inr (rank_of_mem_ancestors hw)))]

lemma stream_ofFn (hT : 0 < T) (r : Node T → Signer (Vec (d + 1)) Ω) (v : Fin T → Vec d)
    (hv : ∀ i, ‖v i‖ ≤ 1) (u : Node T) (hu : u ∈ internalNodes T) (ω : Node T → Ω) :
    ∃ x : Fin u.2.val → Vec d, List.ofFn x = stream r v u ω ∧ ∀ i, ‖x i‖ ≤ 1 := by
  have hlen := ((router_completion hT (fun u => augmentedRule (r u)) ω v).2 u hu).1
  have hsub := (router_history_facts (fun u => augmentedRule (r u)) ω (List.ofFn v) u hu).2.2
  have key : ∀ (l : List (Vec d)) (n : ℕ), l.length = n → l.Sublist (List.ofFn v) →
      ∃ x : Fin n → Vec d, List.ofFn x = l ∧ ∀ i, ‖x i‖ ≤ 1 := by
    intro l n hl hls
    subst hl
    refine ⟨l.get, List.ofFn_get l, ?_⟩
    intro i
    have hmem : l.get i ∈ List.ofFn v := hls.subset (List.get_mem l i)
    rw [List.mem_ofFn] at hmem
    obtain ⟨j, hj⟩ := hmem
    rw [← hj]
    exact hv j
  exact key (stream r v u ω) u.2.val (by simp only [stream, List.length_map]; exact hlen) hsub

/-- Per-node lintegral bound: averaging over the tape of `u` with all other tapes fixed. -/
lemma node_bound (hT : 0 < T) (μ : Node T → Measure Ω)
    (r : Node T → Signer (Vec (d + 1)) Ω) (v : Fin T → Vec d) (hv : ∀ i, ‖v i‖ ≤ 1)
    (u : Node T) (hu : u ∈ internalNodes T) (Ψ : List (Visit (Vec d)) → ℝ)
    (hnn : ∀ p, 0 ≤ Ψ p) (c : ℝ)
    (hfix : ∀ x : Fin u.2.val → Vec d, (∀ i, ‖x i‖ ≤ 1) →
      Integrable (fun t => Ψ (repair u.2.val (signHistory (augmentedRule (r u)) t
        (List.ofFn x)))) (μ u) ∧
      ∫ t, Ψ (repair u.2.val (signHistory (augmentedRule (r u)) t (List.ofFn x))) ∂(μ u) ≤ c)
    (ω : Node T → Ω) :
    ∫⁻ t, ENNReal.ofReal (Ψ ((euclideanRun r v (Function.update ω u t)).localHistory u))
      ∂(μ u) ≤ ENNReal.ofReal c := by
  simp only [hist_update r v u hu ω]
  obtain ⟨x, hx, hxb⟩ := stream_ofFn hT r v hv u hu ω
  rw [← hx]
  obtain ⟨hi, hle⟩ := hfix x hxb
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (fun t => hnn _))]
  exact ENNReal.ofReal_le_ofReal hle

end OnlineSteinitz.Reduction.MileAux

namespace OnlineSteinitz.Reduction.MileAux
open OnlineSteinitz.Reduction

variable {T d : ℕ} {Ω : Type} [MeasurableSpace Ω]

lemma integrable_run (μ : Node T → Measure Ω) [∀ u, IsProbabilityMeasure (μ u)]
    (r : Node T → Signer (Vec (d + 1)) Ω) (hr : ∀ u ∈ internalNodes T, MeasurableSigner (r u))
    (v : Fin T → Vec d) (g : Run T (Vec d) → ℝ) :
    Integrable (fun ω => g (euclideanRun r v ω)) (tapeLaw μ) := by
  have : IsProbabilityMeasure (tapeLaw μ) := by unfold tapeLaw; infer_instance
  obtain ⟨M, hM⟩ := run_bounded r hr v g
  exact Integrable.of_bound (run_measurable r hr v g).aestronglyMeasurable M
    (Filter.Eventually.of_forall (fun ω => by rw [Real.norm_eq_abs]; exact hM ω))

lemma ancestorSigma_le (u : Node T) :
    ancestorSigma (Ω := Ω) u ≤ (MeasurableSpace.pi : MeasurableSpace (Node T → Ω)) := by
  unfold ancestorSigma
  exact Measurable.comap_le (measurable_pi_lambda _ (fun w => measurable_pi_apply w.val))

lemma condExp_le_of_node (μ : Node T → Measure Ω) [∀ u, IsProbabilityMeasure (μ u)]
    (u : Node T) (f : (Node T → Ω) → ℝ) (hf_int : Integrable f (tapeLaw μ))
    (hf_nn : ∀ ω, 0 ≤ f ω) (hfmeas : Measurable f)
    (hdep : ∀ ω ω' : Node T → Ω, (∀ x, (x = u ∨ u.2.val < x.2.val) → ω x = ω' x) → f ω = f ω')
    (c : ℝ) (hc0 : 0 ≤ c)
    (hc : ∀ ω, ∫⁻ t, ENNReal.ofReal (f (Function.update ω u t)) ∂(μ u) ≤ ENNReal.ofReal c) :
    ∀ᵐ ω ∂(tapeLaw μ), (tapeLaw μ)[f | ancestorSigma u] ω ≤ c := by
  classical
  have hm := ancestorSigma_le (Ω := Ω) u
  unfold tapeLaw at hf_int ⊢
  have hsm : StronglyMeasurable[ancestorSigma u] ((Measure.pi μ)[f | ancestorSigma u]) :=
    stronglyMeasurable_condExp
  have key : ∀ᵐ ω ∂((Measure.pi μ).trim hm), (Measure.pi μ)[f | ancestorSigma u] ω ≤ c := by
    refine ae_le_of_forall_setIntegral_le (integrable_condExp.trim hm hsm) (integrable_const c) ?_
    intro s hs _
    rw [← setIntegral_trim hm hsm hs, setIntegral_condExp hm hf_int hs, setIntegral_const,
      Measure.real, trim_measurableSet_eq hm hs, smul_eq_mul]
    have hsP : MeasurableSet s := hm s hs
    obtain ⟨B, -, hBs⟩ := hs
    have hHdep : ∀ ω ω' : Node T → Ω, (∀ x, x ∉ ({u} : Finset (Node T)) → ω x = ω' x) →
        s.indicator 1 ω = s.indicator (1 : (Node T → Ω) → ENNReal) ω' := by
      intro ω ω' h
      have hres : (fun w : {w // w ∈ ancestors u} => ω w.val) =
          (fun w : {w // w ∈ ancestors u} => ω' w.val) := by
        funext w
        apply h
        intro hw
        rw [Finset.mem_singleton] at hw
        have := rank_of_mem_ancestors w.2
        rw [hw] at this
        exact lt_irrefl _ this
      have hmem : ω ∈ s ↔ ω' ∈ s := by
        rw [← hBs]
        simp only [Set.mem_preimage]
        rw [hres]
      by_cases hω : ω ∈ s
      · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (hmem.1 hω)]; rfl
      · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem (fun h' => hω (hmem.2 h'))]
    have hchain := pi_rank_chain_lintegral μ (fun x : Node T => x.2.val) {u} (s.indicator 1)
      (fun _ ω => ENNReal.ofReal (f ω)) (fun _ => ENNReal.ofReal c)
      (measurable_one.indicator hsP) hHdep
      (fun _ _ => ENNReal.measurable_ofReal.comp hfmeas)
      (fun w hw ω ω' h => by
        rw [Finset.mem_singleton] at hw
        subst hw
        rw [hdep ω ω' h])
      (fun w hw ω => by
        rw [Finset.mem_singleton] at hw
        subst hw
        exact hc ω)
    simp only [Finset.prod_singleton, lintegral_indicator_one hsP] at hchain
    have hlin : ∫⁻ x in s, ENNReal.ofReal (f x) ∂(Measure.pi μ) =
        ∫⁻ ω, s.indicator 1 ω * ENNReal.ofReal (f ω) ∂(Measure.pi μ) := by
      rw [← lintegral_indicator hsP]
      congr 1
      funext ω
      by_cases hω : ω ∈ s
      · simp [Set.indicator_of_mem hω]
      · simp [Set.indicator_of_notMem hω]
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf_nn)
      hf_int.aestronglyMeasurable.restrict, hlin]
    calc (∫⁻ ω, s.indicator 1 ω * ENNReal.ofReal (f ω) ∂(Measure.pi μ)).toReal
        ≤ (ENNReal.ofReal c * (Measure.pi μ) s).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
            hchain
      _ = ((Measure.pi μ) s).toReal * c := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0, mul_comm]
  exact ae_of_ae_trim hm key

end OnlineSteinitz.Reduction.MileAux

open OnlineSteinitz.Reduction OnlineSteinitz.Reduction.MileAux

theorem solution :
    (∀ (d m : ℕ), 0 < d → 2 ≤ m →
      ∀ (x : Fin m → Vec d) (ε : Fin m → Bool), (∀ i, ‖x i‖ ≤ 1) →
        let h := repair m (List.ofFn (fun i => (x i, ε i)))
        localError m h = (1 / 2 : ℝ) • centeredSum h + remainder m h ∧
          ‖remainder m h‖ ≤ |signedCount (proposedHistory h)| + 1) ∧
    (∀ (T d : ℕ), 0 < T → 0 < d →
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Node T → Measure Ω)
        [∀ u, IsProbabilityMeasure (μ u)]
        (r : Node T → Signer (Vec (d + 1)) Ω),
      (∀ u ∈ internalNodes T, MeasurableSigner (r u)) →
      ∀ sigma : ℝ, 1 ≤ sigma →
      (∀ u ∈ internalNodes T, HasScale (μ u) u.2.val (r u) sigma) →
      ∀ v : Fin T → Vec d, (∀ i, ‖v i‖ ≤ 1) →
      ∀ u ∈ internalNodes T, ∀ z : Vec d, ‖z‖ = 1 → ∀ lam : ℝ,
        Integrable (directionExp r v u z lam) (tapeLaw μ) ∧
        Integrable (countExp r v u lam) (tapeLaw μ) ∧
        (∀ᵐ ω ∂tapeLaw μ,
          (tapeLaw μ)[directionExp r v u z lam | ancestorSigma u] ω ≤
            Real.exp (sigma ^ 2 * lam ^ 2 / 2)) ∧
        (∀ᵐ ω ∂tapeLaw μ,
          (tapeLaw μ)[countExp r v u lam | ancestorSigma u] ω ≤
            Real.exp (sigma ^ 2 * lam ^ 2))) := by
  refine ⟨?_, ?_⟩
  · intro d m _ _ x ε hx h
    have hb := local_repair_bound m (List.ofFn fun i => (x i, ε i)) (by simp)
      (by
        intro e he
        rw [List.mem_ofFn] at he
        obtain ⟨i, rfl⟩ := he
        exact hx i)
    refine ⟨?_, ?_⟩
    · simp only [remainder]; abel
    · simp only [h, remainder, proposed_repair]
      exact hb.2.2.2
  · intro T d hT _ Ω _ μ _ r hr σ _ hsc v hv u hu z hz lam
    have hdir_int : Integrable (directionExp r v u z lam) (tapeLaw μ) :=
      integrable_run μ r hr v (fun R => Real.exp (lam * inner ℝ z (centeredSum (R.localHistory u)) / 2))
    have hcnt_int : Integrable (countExp r v u lam) (tapeLaw μ) :=
      integrable_run μ r hr v (fun R => Real.exp (lam * signedCount (proposedHistory (R.localHistory u))))
    refine ⟨hdir_int, hcnt_int, ?_, ?_⟩
    · refine condExp_le_of_node μ u _ hdir_int (fun ω => (Real.exp_pos _).le)
        (run_measurable r hr v (fun R => Real.exp (lam * inner ℝ z (centeredSum (R.localHistory u)) / 2)))
        (fun ω ω' h => by
          unfold directionExp
          rw [hist_congr r v u hu ω ω' h])
        _ (Real.exp_pos _).le (fun ω => ?_)
      refine node_bound hT μ r v hv u hu
        (fun p => Real.exp (lam * inner ℝ z (centeredSum p) / 2))
        (fun p => (Real.exp_pos _).le) _ (fun x hx => ?_) ω
      have hL := local_mgf_bounds (μ u) (r u) (hr u hu) σ (hsc u hu) x hx (lam • z) 0
      simp only [real_inner_smul_left] at hL
      have hn : ‖lam • z‖ ^ 2 = lam ^ 2 := by
        rw [norm_smul, hz, mul_one, Real.norm_eq_abs, sq_abs]
      rw [hn] at hL
      exact ⟨hL.1, hL.2.1⟩
    · refine condExp_le_of_node μ u _ hcnt_int (fun ω => (Real.exp_pos _).le)
        (run_measurable r hr v (fun R => Real.exp (lam * signedCount (proposedHistory (R.localHistory u)))))
        (fun ω ω' h => by
          unfold countExp
          rw [hist_congr r v u hu ω ω' h])
        _ (Real.exp_pos _).le (fun ω => ?_)
      refine node_bound hT μ r v hv u hu
        (fun p => Real.exp (lam * signedCount (proposedHistory p)))
        (fun p => (Real.exp_pos _).le) _ (fun x hx => ?_) ω
      have hL := local_mgf_bounds (μ u) (r u) (hr u hu) σ (hsc u hu) x hx 0 lam
      simp only [proposed_repair]
      exact ⟨hL.2.2.1, hL.2.2.2⟩
