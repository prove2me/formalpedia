-- Prove2me | solution 1 for Arxiv1810_02867.correlation_reciprocity
-- status  : ACCEPTED   (disprove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:58:14.283382+00:00
-- url     : https://prove2.me/submissions/1e63788a-bca9-4682-a874-7f17ec398c55

import Mathlib
import Definitions.hex_1f.hex_1f.Def_Arxiv1810_02867_Basic
open MeasureTheory Matrix Arxiv1810_02867

lemma e67ins0 (x : Fin 1 → ℝ) (c : ℝ) :
    (Fin.insertNth (α := fun _ => ℝ) (0 : Fin 2) c x : Fin 2 → ℝ) = ![c, x 0] := by
  ext j; fin_cases j
  · simpa using Fin.insertNth_apply_same (α := fun _ => ℝ) (0 : Fin 2) c x
  · have := Fin.insertNth_apply_succAbove (α := fun _ => ℝ) (0 : Fin 2) c x 0
    simpa using this
lemma e67ins1 (x : Fin 1 → ℝ) (c : ℝ) :
    (Fin.insertNth (α := fun _ => ℝ) (1 : Fin 2) c x : Fin 2 → ℝ) = ![x 0, c] := by
  ext j; fin_cases j
  · have := Fin.insertNth_apply_succAbove (α := fun _ => ℝ) (1 : Fin 2) c x 0
    simpa using this
  · simpa using Fin.insertNth_apply_same (α := fun _ => ℝ) (1 : Fin 2) c x

noncomputable def e67nrm (x : Plane) : Fin 2 → ℝ :=
  if x 0 = 1 then ![1, 0] else if x 0 = 0 then ![-1, 0] else if x 1 = 1 then ![0, 1] else ![0, -1]

lemma e67nrm_meas : Measurable e67nrm := by
  unfold e67nrm
  have h0 : ∀ c : ℝ, ∀ k : Fin 2, MeasurableSet {x : Plane | x k = c} :=
    fun c k => (measurableSet_singleton c).preimage (measurable_pi_apply k)
  exact Measurable.ite (h0 1 0) measurable_const (Measurable.ite (h0 0 0) measurable_const
    (Measurable.ite (h0 1 1) measurable_const measurable_const))

lemma e67nrm_unit (x : Plane) : ∑ r, e67nrm x r ^ 2 = 1 := by
  unfold e67nrm
  split_ifs <;> simp [Fin.sum_univ_two]

def e67J : Set (Fin 1 → ℝ) := Set.pi Set.univ (fun _ => Set.Ioo 0 1)
def e67D : Set Plane := Set.pi Set.univ (fun _ => Set.Ioo 0 1)

noncomputable def e67nu : Measure (Fin 1 → ℝ) := volume.restrict e67J

def e67psi0 (c : ℝ) (x : Fin 1 → ℝ) : Plane := ![c, x 0]
def e67psi1 (c : ℝ) (x : Fin 1 → ℝ) : Plane := ![x 0, c]

noncomputable def e67sigma : Measure Plane :=
  e67nu.map (e67psi0 1) + e67nu.map (e67psi0 0) + e67nu.map (e67psi1 1) + e67nu.map (e67psi1 0)

lemma e67psi0_cont (c : ℝ) : Continuous (e67psi0 c) := by
  unfold e67psi0
  rw [continuous_pi_iff]; intro i; fin_cases i <;> simp <;> fun_prop
lemma e67psi1_cont (c : ℝ) : Continuous (e67psi1 c) := by
  unfold e67psi1
  rw [continuous_pi_iff]; intro i; fin_cases i <;> simp <;> fun_prop

lemma e67J_meas : MeasurableSet e67J := MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)

lemma e67face {ψ : (Fin 1 → ℝ) → Plane} (hψ : Continuous ψ) (F : Plane → Fin 2 → ℂ)
    (hF : Continuous F) (k : Fin 2) (s : ℝ)
    (hg : ∀ x ∈ e67J, ∑ r, F (ψ x) r * (e67nrm (ψ x) r : ℂ) = (s : ℂ) * F (ψ x) k) :
    Integrable (fun y => ∑ r, F y r * (e67nrm y r : ℂ)) (e67nu.map ψ) ∧
    ∫ y, ∑ r, F y r * (e67nrm y r : ℂ) ∂(e67nu.map ψ) = (s : ℂ) * ∫ x in e67J, F (ψ x) k := by
  have hm : Measurable (fun y => ∑ r, F y r * (e67nrm y r : ℂ)) := by
    refine Finset.measurable_sum _ (fun r _ => ?_)
    refine Measurable.mul ?_ ?_
    · exact (measurable_pi_apply r).comp hF.measurable
    · exact Complex.measurable_ofReal.comp ((measurable_pi_apply r).comp e67nrm_meas)
  have hint : IntegrableOn (fun x => (s : ℂ) * F (ψ x) k) e67J := by
    have : Continuous (fun x => (s : ℂ) * F (ψ x) k) :=
      continuous_const.mul ((continuous_apply k).comp (hF.comp hψ))
    refine (this.integrableOn_Icc (a := (0 : Fin 1 → ℝ)) (b := 1)).mono_set ?_
    intro x hx
    simp only [e67J, Set.mem_pi, Set.mem_univ, true_implies] at hx
    exact ⟨fun i => (hx i).1.le, fun i => (hx i).2.le⟩
  have hint2 : IntegrableOn (fun x => ∑ r, F (ψ x) r * (e67nrm (ψ x) r : ℂ)) e67J :=
    hint.congr_fun (fun x hx => (hg x hx).symm) e67J_meas
  have hmap : AEMeasurable ψ e67nu := hψ.measurable.aemeasurable
  constructor
  · exact (integrable_map_measure hm.aestronglyMeasurable hmap).2 hint2
  · rw [integral_map hmap hm.aestronglyMeasurable]
    unfold e67nu
    rw [setIntegral_congr_fun e67J_meas hg, integral_const_mul]

lemma e67D_open : IsOpen e67D := isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)

lemma e67D_closure : closure e67D = Set.pi Set.univ (fun _ => Set.Icc (0:ℝ) 1) := by
  unfold e67D
  rw [closure_pi_set]
  simp [closure_Ioo (zero_ne_one' ℝ)]

lemma e67J_vol : volume e67J < ⊤ := by
  have : e67J ⊆ Set.Icc (0 : Fin 1 → ℝ) 1 := by
    intro x hx
    simp only [e67J, Set.mem_pi, Set.mem_univ, true_implies] at hx
    exact ⟨fun i => (hx i).1.le, fun i => (hx i).2.le⟩
  exact lt_of_le_of_lt (measure_mono this) measure_Icc_lt_top

instance : IsFiniteMeasure e67nu := ⟨by
  unfold e67nu; rw [Measure.restrict_apply_univ]; exact e67J_vol⟩

lemma e67face_front {ψ : (Fin 1 → ℝ) → Plane} (hψ : Continuous ψ)
    (h : ∀ x ∈ e67J, ψ x ∈ frontier e67D) :
    e67nu.map ψ (frontier e67D)ᶜ = 0 := by
  rw [Measure.map_apply hψ.measurable isClosed_frontier.measurableSet.compl]
  unfold e67nu
  rw [Measure.restrict_apply (hψ.measurable isClosed_frontier.measurableSet.compl)]
  have : ψ ⁻¹' (frontier e67D)ᶜ ∩ e67J = ∅ := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro h1 h2; exact h1 (h x h2)
  rw [this]; simp

lemma e67front_mem (y : Plane) (hy : y ∈ Set.pi Set.univ (fun _ => Set.Icc (0:ℝ) 1))
    (hn : y ∉ e67D) : y ∈ frontier e67D := by
  rw [frontier, e67D_closure, e67D_open.interior_eq]
  exact ⟨hy, hn⟩

lemma e67pd_eq (f : Plane → ℂ) (hf : Differentiable ℝ f) (j : Fin 2) (x : Plane) :
    pd j f x = fderiv ℝ f x (Pi.single j 1) := by
  unfold pd
  have h1 : HasFDerivAt f (fderiv ℝ f x) (Function.update x j (x j)) := by
    rw [Function.update_eq_self]; exact (hf x).hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ => Function.update x j t) (Pi.single j 1 : Plane) (x j) := by
    rw [hasDerivAt_pi]
    intro i
    by_cases h : i = j
    · subst h; simpa using hasDerivAt_id' (x i)
    · simp [Function.update_of_ne h, Pi.single_eq_of_ne h]
      exact hasDerivAt_const _ _
  have h3 := h1.comp_hasDerivAt (x j) h2
  exact h3.deriv

lemma e67J_ae : e67J =ᵐ[volume] Set.Icc (0 : Fin 1 → ℝ) 1 := by
  have := Measure.univ_pi_Ioo_ae_eq_Icc (ι := Fin 1) (μ := fun _ => (volume : Measure ℝ))
    (f := fun _ => 0) (g := fun _ => 1)
  rw [← volume_pi] at this
  exact this

lemma e67D_ae : e67D =ᵐ[volume] Set.Icc (0 : Plane) 1 := by
  have := Measure.univ_pi_Ioo_ae_eq_Icc (ι := Fin 2) (μ := fun _ => (volume : Measure ℝ))
    (f := fun _ => 0) (g := fun _ => 1)
  rw [← volume_pi] at this
  exact this

lemma e67gauss (F : Plane → Fin 2 → ℂ) (hF : ContDiff ℝ 1 F) :
    ∫ x, ∑ r, F x r * (e67nrm x r : ℂ) ∂e67sigma = ∫ x in e67D, ∑ r, pd r (fun y => F y r) x := by
  have cF : ∀ i, ContDiff ℝ 1 (fun x => F x i) := fun i => contDiff_pi.mp hF i
  have hd : ∀ i, Differentiable ℝ (fun x => F x i) := fun i => (cF i).differentiable (by norm_num)
  have hdiv := integral_divergence_of_hasFDerivAt_off_countable' (n := 1) (E := ℂ)
    (0 : Fin 2 → ℝ) 1 (by intro i; simp)
    (fun i x => F x i) (fun i x => fderiv ℝ (fun y => F y i) x) ∅ Set.countable_empty
    (fun i => (hd i).continuous.continuousOn) (fun x _ i => (hd i x).hasFDerivAt)
    (by
      refine Continuous.integrableOn_Icc ?_
      refine continuous_finsetSum _ (fun i _ => ?_)
      exact ((cF i).continuous_fderiv (by norm_num)).clm_apply continuous_const)
  have hc : Continuous F := hF.continuous
  have hxJ : ∀ x ∈ e67J, 0 < x 0 ∧ x 0 < 1 := by
    intro x hx
    simp only [e67J, Set.mem_pi, Set.mem_univ, true_implies] at hx
    exact hx 0
  have A1 := e67face (e67psi0_cont 1) F hc 0 1 (by
    intro x hx; simp [e67psi0, e67nrm, Fin.sum_univ_two])
  have A2 := e67face (e67psi0_cont 0) F hc 0 (-1) (by
    intro x hx; simp [e67psi0, e67nrm, Fin.sum_univ_two])
  have A3 := e67face (e67psi1_cont 1) F hc 1 1 (by
    intro x hx
    obtain ⟨h0, h1⟩ := hxJ x hx
    simp [e67psi1, e67nrm, Fin.sum_univ_two, h0.ne', h1.ne])
  have A4 := e67face (e67psi1_cont 0) F hc 1 (-1) (by
    intro x hx
    obtain ⟨h0, h1⟩ := hxJ x hx
    simp [e67psi1, e67nrm, Fin.sum_univ_two, h0.ne', h1.ne])
  unfold e67sigma
  rw [integral_add_measure, integral_add_measure, integral_add_measure, A1.2, A2.2, A3.2, A4.2]
  · rw [setIntegral_congr_set e67D_ae]
    have hR : ∫ x in Set.Icc (0 : Plane) 1, ∑ r, pd r (fun y => F y r) x =
        ∫ x in Set.Icc (0 : Plane) 1, ∑ i, (fderiv ℝ (fun y => F y i) x) (Pi.single i 1) := by
      refine setIntegral_congr_fun measurableSet_Icc (fun x _ => ?_)
      exact Finset.sum_congr rfl (fun i _ => e67pd_eq _ (hd i) i x)
    rw [hR, hdiv, Fin.sum_univ_two]
    have f0 : Set.Icc ((0 : Plane) ∘ (0 : Fin 2).succAbove) ((1 : Plane) ∘ (0 : Fin 2).succAbove)
        = Set.Icc (0 : Fin 1 → ℝ) 1 := rfl
    have f1 : Set.Icc ((0 : Plane) ∘ (1 : Fin 2).succAbove) ((1 : Plane) ∘ (1 : Fin 2).succAbove)
        = Set.Icc (0 : Fin 1 → ℝ) 1 := rfl
    rw [f0, f1]
    simp only [Pi.one_apply, Pi.zero_apply, e67ins0, e67ins1]
    rw [← setIntegral_congr_set e67J_ae, ← setIntegral_congr_set e67J_ae,
      ← setIntegral_congr_set e67J_ae, ← setIntegral_congr_set e67J_ae]
    simp only [e67psi0, e67psi1]
    push_cast
    ring
  all_goals (repeat' apply Integrable.add_measure) <;> first | exact A1.1 | exact A2.1 | exact A3.1 | exact A4.1

lemma e67psi_front (x : Fin 1 → ℝ) (hx : x ∈ e67J) :
    e67psi0 1 x ∈ frontier e67D ∧ e67psi0 0 x ∈ frontier e67D ∧
    e67psi1 1 x ∈ frontier e67D ∧ e67psi1 0 x ∈ frontier e67D := by
  simp only [e67J, Set.mem_pi, Set.mem_univ, true_implies] at hx
  obtain ⟨h0, h1⟩ := hx 0
  have mem : ∀ y : Plane, (0 ≤ y 0 ∧ y 0 ≤ 1) → (0 ≤ y 1 ∧ y 1 ≤ 1) →
      y ∈ Set.pi Set.univ (fun _ => Set.Icc (0:ℝ) 1) := by
    intro y a b i _
    fin_cases i
    · exact a
    · exact b
  have nmem : ∀ y : Plane, (y 0 = 0 ∨ y 0 = 1 ∨ y 1 = 0 ∨ y 1 = 1) → y ∉ e67D := by
    intro y h hy
    simp only [e67D, Set.mem_pi, Set.mem_univ, true_implies] at hy
    have a := hy 0
    have b := hy 1
    rcases h with h | h | h | h <;> [skip; skip; skip; skip] <;>
      simp only [Set.mem_Ioo] at a b <;> grind
  refine ⟨e67front_mem _ (mem _ (by simp [e67psi0]) (by simp [e67psi0]; grind)) (nmem _ (by simp [e67psi0])),
    e67front_mem _ (mem _ (by simp [e67psi0]) (by simp [e67psi0]; grind)) (nmem _ (by simp [e67psi0])),
    e67front_mem _ (mem _ (by simp [e67psi1]; grind) (by simp [e67psi1])) (nmem _ (by simp [e67psi1])),
    e67front_mem _ (mem _ (by simp [e67psi1]; grind) (by simp [e67psi1])) (nmem _ (by simp [e67psi1]))⟩

noncomputable def e67G : GaussDomain where
  D := e67D
  sigma := e67sigma
  normal := e67nrm
  isOpen_D := e67D_open
  isBounded_D := (Metric.isBounded_Icc (0 : Plane) 1).subset (by
    intro y hy
    simp only [e67D, Set.mem_pi, Set.mem_univ, true_implies] at hy
    exact ⟨fun i => (hy i).1.le, fun i => (hy i).2.le⟩)
  isFiniteMeasure_sigma := by unfold e67sigma; infer_instance
  sigma_compl_frontier := by
    unfold e67sigma
    simp only [Measure.add_apply]
    rw [e67face_front (e67psi0_cont 1) (fun x hx => (e67psi_front x hx).1),
      e67face_front (e67psi0_cont 0) (fun x hx => (e67psi_front x hx).2.1),
      e67face_front (e67psi1_cont 1) (fun x hx => (e67psi_front x hx).2.2.1),
      e67face_front (e67psi1_cont 0) (fun x hx => (e67psi_front x hx).2.2.2)]
    simp
  normal_unit := fun x _ => e67nrm_unit x
  gauss := fun F hF => e67gauss F hF

lemma e67D_vol : volume e67D = 1 := by
  unfold e67D
  rw [Real.volume_pi_Ioo]; simp

def e67SA : FreqState where
  P := fun _ => 1
  Q := fun _ _ => 0
  B := fun _ => 0
  C := fun _ _ => 0
  alpha := fun _ => 0
  beta := fun _ _ _ => 0
  gamma := fun _ _ => 0

def e67SB : FreqState where
  P := fun _ => 1
  Q := fun _ _ => 0
  B := fun _ => -Complex.I
  C := fun _ _ => 0
  alpha := fun _ => 1
  beta := fun _ _ _ => 0
  gamma := fun _ _ => 0

lemma e67pd_const (c : ℂ) (j : Fin 2) (x : Plane) : pd j (fun _ => c) x = 0 := by
  simp [pd]

lemma e67hA : FreqEqs 1 e67SA e67G.D := by
  intro x _
  constructor
  · simp [e67SA, e67pd_const]
  · intro s; simp [e67SA, e67pd_const]

lemma e67hB : FreqEqs 1 e67SB e67G.D := by
  intro x _
  constructor
  · simp [e67SB, e67pd_const]
  · intro s; simp [e67SB, e67pd_const]

lemma e67regA : e67SA.Regular := by
  refine ⟨contDiff_const, contDiff_const, continuous_const, continuous_const, continuous_const,
    continuous_const, continuous_const⟩

lemma e67regB : e67SB.Regular := by
  refine ⟨contDiff_const, contDiff_const, continuous_const, continuous_const, continuous_const,
    continuous_const, continuous_const⟩

theorem solution : ¬ (∀ (ω : ℝ) (G : GaussDomain) (SA SB : FreqState)
    (hA : FreqEqs ω SA G.D) (hB : FreqEqs ω SB G.D) (hregA : SA.Regular) (hregB : SB.Regular)
    (hsymA : ∀ x r s, SA.beta x r s = SA.beta x s r)
    (hsymB : ∀ x r s, SB.beta x r s = SB.beta x s r),
    ∫ x, ∑ r, (starRingEnd ℂ (SA.P x) * SB.Q x r + starRingEnd ℂ (SA.Q x r) * SB.P x) *
        (G.normal x r : ℂ) ∂G.sigma =
      Complex.I * ω * ∫ x in G.D, (((SB.alpha x - SA.alpha x : ℝ) : ℂ) * starRingEnd ℂ (SA.P x) *
          SB.P x + ∑ r, ∑ s, ((SB.beta x r s - SA.beta x r s : ℝ) : ℂ) *
            starRingEnd ℂ (SA.Q x r) * SB.Q x s) +
      Complex.I * ω * ∫ x in G.D, ∑ r, ((SB.gamma x r - SA.gamma x r : ℝ) : ℂ) *
          (starRingEnd ℂ (SA.P x) * SB.Q x r + starRingEnd ℂ (SA.Q x r) * SB.P x) +
      ∫ x in G.D, (∑ r, (starRingEnd ℂ (SA.C x r) * SB.Q x r + starRingEnd ℂ (SA.Q x r) * SB.C x r) +
          starRingEnd ℂ (SA.P x) * SB.B x + starRingEnd ℂ (SA.B x) * SB.P x)) := by
  intro h
  have := h 1 e67G e67SA e67SB e67hA e67hB e67regA e67regB (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  have hD : e67G.D = e67D := rfl
  simp only [hD, e67SA, e67SB] at this
  simp [Measure.real, e67D_vol] at this
