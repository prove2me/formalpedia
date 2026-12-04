-- Prove2me | solution 1 for TemporalVoter.theorem_3_1
-- status  : ACCEPTED   (prove)
-- author  : @holgerdell
-- created : 2026-12-04T10:58:05.391648+00:00
-- url     : https://prove2.me/submissions/56230d2b-dd0f-4a30-8e27-685731a563a3

import Theorems.hex_a6.hex_bc.Thm_TemporalVoter_lemma_3_8
import Theorems.hex_97.hex_d5.Thm_TemporalVoter_corollary_3_11
import Theorems.hex_d9.hex_2c.Thm_TemporalVoter_corollary_2_7
import Definitions.hex_90.hex_b4.Def_TemporalVoter_TwoOpinionBound
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory TemporalVoter Finset Preorder
open scoped Classical

noncomputable section

namespace TemporalVoter

variable {V : Type} [Fintype V]

private def candidates (T : TemporalGraph V) (Δ : ℕ → ℕ) (j : ℕ) (ω : ℕ → V → Fin 2) : Set ℕ :=
  {t | stoppingTimes T Δ j ω ≤ t ∧
    (T.vol (minoritySet T (ω t)) ∉
      Set.Icc (T.vol (minoritySet T (ω (stoppingTimes T Δ j ω))) / 2)
        (3 * T.vol (minoritySet T (ω (stoppingTimes T Δ j ω))) / 2) ∨
      minoritySet T (ω t) = ∅)} ∪ {Iplus Δ j + 1}

private theorem stop_mem (T : TemporalGraph V) (Δ : ℕ → ℕ) (j : ℕ) (ω : ℕ → V → Fin 2) :
    stoppingTimes T Δ (j + 1) ω ∈ candidates T Δ j ω :=
  Nat.sInf_mem ⟨Iplus Δ j + 1, Or.inr rfl⟩

private theorem stop_le_of_mem (T : TemporalGraph V) (Δ : ℕ → ℕ) (j : ℕ)
    (ω : ℕ → V → Fin 2) {n : ℕ} (hn : n ∈ candidates T Δ j ω) :
    stoppingTimes T Δ (j + 1) ω ≤ n := Nat.sInf_le hn

private theorem stop_cap (T : TemporalGraph V) (Δ : ℕ → ℕ) (j : ℕ) (ω : ℕ → V → Fin 2) :
    stoppingTimes T Δ (j + 1) ω ≤ Iplus Δ j + 1 :=
  stop_le_of_mem T Δ j ω (Or.inr rfl)

private theorem stop_mono_succ (T : TemporalGraph V) (Δ : ℕ → ℕ) (j : ℕ)
    (ω : ℕ → V → Fin 2) : stoppingTimes T Δ j ω ≤ stoppingTimes T Δ (j + 1) ω := by
  rcases stop_mem T Δ j ω with h | h
  · exact h.1
  · change stoppingTimes T Δ (j + 1) ω = Iplus Δ j + 1 at h
    rw [h]
    cases j with
    | zero => exact Nat.zero_le _
    | succ j =>
      refine (stop_cap T Δ j ω).trans ?_
      unfold Iplus Iminus
      rw [Finset.sum_range_succ (f := Δ)]
      omega

private theorem stop_prefix (T : TemporalGraph V) (Δ : ℕ → ℕ) (j c : ℕ)
    (ω η : ℕ → V → Fin 2) (hagree : ∀ i ≤ c, ω i = η i)
    (hω : stoppingTimes T Δ j ω ≤ c) : stoppingTimes T Δ j ω = stoppingTimes T Δ j η := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hb := (stop_mono_succ T Δ j ω).trans hω
    have he := ih hb
    have hmem (i : ℕ) (hi : i ≤ c) : i ∈ candidates T Δ j ω ↔ i ∈ candidates T Δ j η := by
      simp only [candidates, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff,
        hagree i hi, hagree (stoppingTimes T Δ j ω) hb, ← he]
    have h₁ := stop_le_of_mem T Δ j η ((hmem _ hω).1 (stop_mem T Δ j ω))
    have h₂ := stop_le_of_mem T Δ j ω ((hmem _ (h₁.trans hω)).2 (stop_mem T Δ j η))
    exact le_antisymm h₂ h₁

private theorem measurable_prefix_event {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Fintype α] (c : ℕ) (E : Set (ℕ → α))
    (hE : ∀ ω η, (∀ i ≤ c, ω i = η i) → (ω ∈ E ↔ η ∈ E)) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ => α) c] E := by
  rw [Filtration.piLE_eq_comap_frestrictLe]
  refine ⟨(frestrictLe c) '' E, MeasurableSet.of_discrete, ?_⟩
  ext ω
  change (∃ η ∈ E, frestrictLe c η = frestrictLe c ω) ↔ ω ∈ E
  constructor
  · rintro ⟨η, hη, he⟩
    apply (hE η ω ?_).1 hη
    intro i hi
    exact congrFun he (⟨i, Finset.mem_Iic.2 hi⟩ : ↥(Finset.Iic c))
  · intro hω
    exact ⟨ω, hω, rfl⟩

private theorem stop_isStoppingTime (T : TemporalGraph V) (Δ : ℕ → ℕ) (j : ℕ) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ => V → Fin 2))
      (fun ω => (stoppingTimes T Δ j ω : WithTop ℕ)) := by
  intro c
  apply measurable_prefix_event
  intro ω η hagree
  change (↑(stoppingTimes T Δ j ω) : WithTop ℕ) ≤ ↑c ↔
    (↑(stoppingTimes T Δ j η) : WithTop ℕ) ≤ ↑c
  have hcoe (n m : ℕ) : (n : WithTop ℕ) ≤ (m : WithTop ℕ) ↔ n ≤ m := WithTop.coe_le_coe
  rw [hcoe, hcoe]
  constructor
  · intro hω
    rwa [← stop_prefix T Δ j c ω η hagree hω]
  · intro hη
    rwa [← stop_prefix T Δ j c η ω (fun i hi => (hagree i hi).symm) hη]

private theorem stoppedHistory_measurable (T : TemporalGraph V) (Δ : ℕ → ℕ) (j tj : ℕ)
    (h : ℕ → V → Fin 2) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ => V → Fin 2) tj]
      (stoppedHistoryEvent T Δ j tj h) := by
  apply measurable_prefix_event
  intro ω η hagree
  constructor
  · rintro ⟨hω, hp⟩
    exact ⟨(stop_prefix T Δ j tj ω η hagree hω.le).symm.trans hω,
      fun i hi => (hagree i hi).symm.trans (hp i hi)⟩
  · rintro ⟨hη, hp⟩
    exact ⟨(stop_prefix T Δ j tj η ω (fun i hi => (hagree i hi).symm) hη.le).symm.trans hη,
      fun i hi => (hagree i hi).trans (hp i hi)⟩

end TemporalVoter

open scoped ENNReal

private abbrev HistoryIndex (α : Type) (M : ℕ) := Σ t : Fin (M + 1), ↥(Finset.Iic (t : ℕ)) → α

private def extendHistory {α : Type} [Inhabited α] {t : ℕ} (p : ↥(Finset.Iic t) → α) : ℕ → α :=
  fun s => if hs : s ≤ t then p ⟨s, Finset.mem_Iic.mpr hs⟩ else default

private theorem integral_le_of_stopped_histories {α : Type} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [Fintype α] [Inhabited α]
    (P : Measure (ℕ → α)) [IsFiniteMeasure P] (τ : (ℕ → α) → ℕ) (M : ℕ)
    (hcap : ∀ ω, τ ω ≤ M)
    (hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ => α)) (fun ω => (τ ω : WithTop ℕ)))
    (f g : (ℕ → α) → ℝ) (hf : Integrable f P) (hg : Integrable g P)
    (hs : ∀ (t : ℕ) (h : ℕ → α),
      let E := {ω | τ ω = t ∧ ∀ i ≤ t, ω i = h i}
      0 < P E → (∫ ω, f ω ∂P[|E]) ≤ ∫ ω, g ω ∂P[|E]) :
    (∫ ω, f ω ∂P) ≤ ∫ ω, g ω ∂P := by
  let E (p : HistoryIndex α M) : Set (ℕ → α) :=
    {ω | τ ω = p.1 ∧ frestrictLe (p.1 : ℕ) ω = p.2}
  have hE (p) : MeasurableSet (E p) := by
    change MeasurableSet ({ω | τ ω = (p.1 : ℕ)} ∩ (frestrictLe (p.1 : ℕ)) ⁻¹' {p.2})
    refine MeasurableSet.inter ?_ ((measurable_frestrictLe _ : Measurable (frestrictLe (p.1 : ℕ) :
      (ℕ → α) → _)) (MeasurableSet.singleton _))
    have he := (Filtration.piLE (X := fun _ : ℕ => α)).le (p.1 : ℕ) _
      (hτ.measurableSet_eq (p.1 : ℕ))
    have hs : {ω | (τ ω : WithTop ℕ) = ((p.1 : ℕ) : WithTop ℕ)} =
        {ω | τ ω = (p.1 : ℕ)} := by ext ω; exact WithTop.coe_inj
    exact hs ▸ he
  have hdisjoint : Pairwise (fun p q => Disjoint (E p) (E q)) := by
    intro p q hpq
    apply Set.disjoint_left.2
    intro ω hωp hωq
    rcases p with ⟨p, hp⟩
    rcases q with ⟨q, hq⟩
    have he : p = q := Fin.ext (hωp.1.symm.trans hωq.1)
    subst q
    have hp_eq : hp = hq := hωp.2.symm.trans hωq.2
    subst hq
    exact hpq rfl
  have hcover : (⋃ p, E p) = Set.univ := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    let t : Fin (M + 1) := ⟨τ ω, Nat.lt_succ_of_le (hcap ω)⟩
    exact ⟨⟨t, frestrictLe (t : ℕ) ω⟩, rfl, rfl⟩
  have hInt (u : (ℕ → α) → ℝ) (hu : Integrable u P) :
      (∫ ω, u ω ∂P) = ∑ p, ∫ ω in E p, u ω ∂P := by
    calc
      _ = ∫ ω in ⋃ p, E p, u ω ∂P := by rw [hcover, setIntegral_univ]
      _ = _ := integral_iUnion_fintype hE hdisjoint (fun _ => hu.integrableOn)
  rw [hInt f hf, hInt g hg]
  refine Finset.sum_le_sum fun p _ => ?_
  have hrep : E p = {ω | τ ω = p.1 ∧ ∀ i ≤ (p.1 : ℕ), ω i = extendHistory p.2 i} := by
    ext ω
    constructor
    · intro hw
      refine ⟨hw.1, fun i hi => ?_⟩
      have he := congrFun hw.2 ⟨i, Finset.mem_Iic.mpr hi⟩
      change ω i = _ at he
      simpa only [extendHistory, dif_pos hi] using he
    · intro hw
      refine ⟨hw.1, ?_⟩
      funext i
      have hi := Finset.mem_Iic.mp i.2
      change ω (i : ℕ) = p.2 i
      simpa only [extendHistory, dif_pos hi] using hw.2 i hi
  by_cases hpos : 0 < P (E p)
  · have hcondition := hs (p.1 : ℕ) (extendHistory p.2) (hrep ▸ hpos)
    rw [← hrep] at hcondition
    simp only [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul] at hcondition
    exact le_of_mul_le_mul_left hcondition
      (ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top P _))
        (ENNReal.inv_ne_top.mpr hpos.ne'))
  · rw [Measure.restrict_eq_zero.mpr (le_antisymm (not_lt.mp hpos) bot_le),
      integral_zero_measure, integral_zero_measure]

private theorem measurable_stopped_eval {α : Type} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [Countable α] (τ : (ℕ → α) → ℕ)
    (hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ => α)) (fun ω => (τ ω : WithTop ℕ))) :
    Measurable (fun ω : ℕ → α => ω (τ ω)) := by
  refine measurable_to_countable' fun a => ?_
  have he : (fun ω : ℕ → α => ω (τ ω)) ⁻¹' {a} =
      ⋃ i : ℕ, {ω | τ ω = i} ∩ (fun ω : ℕ → α => ω i) ⁻¹' {a} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨τ ω, rfl, h⟩, fun ⟨_, hi, h⟩ => hi.symm ▸ h⟩
  rw [he]
  refine MeasurableSet.iUnion fun i => MeasurableSet.inter ?_ (measurable_pi_apply i (MeasurableSet.singleton a))
  have ha := (Filtration.piLE (X := fun _ : ℕ => α)).le i _ (hτ.measurableSet_eq i)
  have hs : {ω | (τ ω : WithTop ℕ) = (i : WithTop ℕ)} = {ω | τ ω = i} := by
    ext ω
    exact WithTop.coe_inj
  exact hs ▸ ha

private theorem vol_pos_of_ne_empty {V : Type} [Fintype V] (T : TemporalGraph V) (S : Finset V)
    (hS : S ≠ ∅) : 0 < T.vol S := by
  obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hS
  exact (by exact_mod_cast T.one_le_d v : (0 : ℝ) < T.d v).trans_le
    (Finset.single_le_sum (fun _ _ => Nat.cast_nonneg _) hv)

private theorem consensus_of_zero {V : Type} [Fintype V] (T : TemporalGraph V) (x : V → Fin 2)
    (hx : T.vol (minoritySet T x) = 0) : IsConsensus x := by
  have he : minoritySet T x = ∅ := by
    by_contra hn
    exact (ne_of_gt (vol_pos_of_ne_empty T _ hn)) hx
  unfold minoritySet at he
  split_ifs at he
  · have hon (v : V) : x v ≠ 0 := by
      intro hv
      have hm : v ∈ opinionZeroSet x := by simp [opinionZeroSet, hv]
      rw [he] at hm
      exact Finset.notMem_empty _ hm
    have h1 (v : V) : x v = 1 := by
      have h := hon v
      have : (x v).val < 2 := (x v).isLt
      have hne : (x v).val ≠ 0 := fun h₀ => h (Fin.ext h₀)
      exact Fin.ext (by omega)
    exact fun u v => (h1 u).trans (h1 v).symm
  · have hz (v : V) : x v = 0 := by
      by_contra hn
      have hm : v ∈ (opinionZeroSet x)ᶜ := by simp [opinionZeroSet, hn]
      rw [he] at hm
      exact Finset.notMem_empty _ hm
    exact fun u v => (hz u).trans (hz v).symm

private theorem initial_path_state {V : Type} [Fintype V] (T : TemporalGraph V) (σ₀ : V → Fin 2) :
    ∀ᵐ ω ∂voterLaw T 2 σ₀, ω 0 = σ₀ := by
  let P := voterLaw T 2 σ₀
  let u : ↥(Finset.Iic (0 : ℕ)) → V → Fin 2 := fun _ => σ₀
  have hmap : P.map (frestrictLe 0) = Measure.dirac u := by
    change (Kernel.traj (X := fun _ => V → Fin 2) (stepKernel T 2) 0 u).map (frestrictLe 0) = _
    rw [Kernel.traj_map_frestrictLe_apply, Kernel.partialTraj_self, Kernel.id_apply]
  have he : ∀ᵐ ω ∂P, frestrictLe 0 ω = u := by
    apply (ae_map_iff (measurable_frestrictLe 0).aemeasurable (MeasurableSet.singleton _)).1
    rw [hmap, ae_dirac_eq]
    rfl
  exact he.mono fun ω hω => congrFun hω (⟨0, Finset.mem_Iic.mpr le_rfl⟩ : ↥(Finset.Iic (0 : ℕ)))

private theorem sum_range_telescope (F : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, (F j - F (j + 1))) = F 0 - F n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

set_option maxHeartbeats 1400000 in
theorem solution : ∃ b : ℝ, 0 < b ∧ TwoOpinionBound b := by
  refine ⟨80000, by norm_num, ?_⟩
  intro V _ T σ₀ Δ φ hΔ hφ hcond hJ
  let P := voterLaw T 2 σ₀
  have : IsProbabilityMeasure P := by unfold P voterLaw; infer_instance
  let F := Filtration.piLE (X := fun _ : ℕ => V → Fin 2)
  let J := Nat.find hJ
  let H := ∑ j ∈ Finset.range (J + 1), Δ j
  let X (t : ℕ) (ω : ℕ → V → Fin 2) := T.vol (minoritySet T (ω t))
  let τ (j : ℕ) := stoppingTimes T Δ j
  let v₀ := T.vol (minoritySet T σ₀)
  let Q : Set (ℕ → V → Fin 2) := {ω | ∃ t, t ≤ H ∧ IsConsensus (ω t)}
  have hQ : MeasurableSet Q := by
    have hQeq : Q = ⋃ i : Fin (H + 1), (fun ω : ℕ → V → Fin 2 => ω i) ⁻¹' {y | IsConsensus y} := by
      ext ω
      change (∃ t, t ≤ H ∧ IsConsensus (ω t)) ↔ _
      simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq]
      exact ⟨fun ⟨t, ht, hc⟩ => ⟨⟨t, Nat.lt_succ_of_le ht⟩, hc⟩,
        fun ⟨i, hc⟩ => ⟨i, Nat.le_of_lt_succ i.2, hc⟩⟩
    rw [hQeq]
    exact MeasurableSet.iUnion fun _ => measurable_pi_apply _ MeasurableSet.of_discrete
  have hv₀ : 0 ≤ v₀ := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hinit := initial_path_state T σ₀
  change (1 / 2 : ℝ≥0∞) ≤ P Q
  rcases hv₀.eq_or_lt with hzero | hv₀pos
  · have hae : ∀ᵐ ω ∂P, ω ∈ Q := hinit.mono fun ω hω =>
      ⟨0, Nat.zero_le H, hω.symm ▸ consensus_of_zero T σ₀ hzero.symm⟩
    have hzeroQ : P Qᶜ = 0 := ae_iff.mp hae
    have hmass := prob_add_prob_compl (μ := P) hQ
    rw [hzeroQ, add_zero] at hmass
    rw [hmass]
    norm_num
  have hs₀ : minoritySet T σ₀ ≠ ∅ := fun he => hv₀pos.ne' (by simp [v₀, he, TemporalGraph.vol])
  have : Nonempty V := by
    obtain ⟨a, _⟩ := Finset.nonempty_iff_ne_empty.mpr hs₀
    exact ⟨a⟩
  have hd : 0 < T.dmin := by
    have h : (1 : ℝ) ≤ T.dmin := le_ciInf fun a => by exact_mod_cast T.one_le_d a
    linarith
  by_contra! hfailure
  let Z (j : ℕ) (ω : ℕ → V → Fin 2) := X (τ j ω) ω
  let G (j : ℕ) : Set (ℕ → V → Fin 2) := {ω | 0 < Z j ω ∧ Z j ω ≤ 4 * v₀}
  let A := 1000 * Real.sqrt v₀ / T.dmin
  let B : ℝ := 10000
  let Ψ (j : ℕ) (ω : ℕ → V → Fin 2) := psi T (minoritySet T (ω (τ j ω)))
  let χ (j : ℕ) (ω : ℕ → V → Fin 2) := chi T (minoritySet T (ω (τ j ω)))
  let Y (j : ℕ) (ω : ℕ → V → Fin 2) := A * Ψ j ω + B * χ j ω
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by norm_num [B]
  have hτ (j) : IsStoppingTime F (fun ω => (τ j ω : WithTop ℕ)) := stop_isStoppingTime T Δ j
  have hcap (j) (ω : ℕ → V → Fin 2) : τ j ω ≤ Iminus Δ j := by
    cases j with
    | zero => exact Nat.zero_le _
    | succ j =>
      refine (stop_cap T Δ j ω).trans ?_
      unfold Iplus Iminus
      rw [Finset.sum_range_succ (f := Δ)]
      have := hΔ j
      omega
  have hHorizon (j : ℕ) (hj : j ≤ J + 1) (ω : ℕ → V → Fin 2) : τ j ω ≤ H := by
    refine (hcap j ω).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj) (fun _ _ _ => Nat.zero_le _)
  have hmeas (j : ℕ) : Measurable (fun ω : ℕ → V → Fin 2 => ω (τ j ω)) :=
    measurable_stopped_eval (τ j) (hτ j)
  have hG (j) : MeasurableSet (G j) := by
    have hz : Measurable (Z j) := (measurable_of_finite (fun y => T.vol (minoritySet T y))).comp (hmeas j)
    exact (measurableSet_lt measurable_const hz).inter (measurableSet_le hz measurable_const)
  have hintegrable (R : Measure (ℕ → V → Fin 2)) [IsFiniteMeasure R] (j : ℕ) (f : (V → Fin 2) → ℝ) :
      Integrable (fun ω => f (ω (τ j ω))) R :=
    (Integrable.of_finite (μ := R.map _) (f := f)).comp_measurable (hmeas j)
  have hΨ (R : Measure (ℕ → V → Fin 2)) [IsFiniteMeasure R] (j : ℕ) : Integrable (Ψ j) R :=
    hintegrable R j (fun y => psi T (minoritySet T y))
  have hχ (R : Measure (ℕ → V → Fin 2)) [IsFiniteMeasure R] (j : ℕ) : Integrable (χ j) R :=
    hintegrable R j (fun y => chi T (minoritySet T y))
  have hY (R : Measure (ℕ → V → Fin 2)) [IsFiniteMeasure R] (j : ℕ) : Integrable (Y j) R :=
    ((hΨ R j).const_mul A).add ((hχ R j).const_mul B)
  have hY_nonneg (j : ℕ) (ω : ℕ → V → Fin 2) : 0 ≤ Y j ω := by
    have hx : 0 ≤ Z j ω := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    exact add_nonneg (mul_nonneg hA (Real.sqrt_nonneg _))
      (mul_nonneg hB (Real.log_nonneg (by change 1 ≤ 1 + Z j ω; linarith)))
  have hZmean (j : ℕ) : (∫ ω, Z j ω ∂P) ≤ v₀ := by
    have hsuper : Supermartingale X F P := corollary_2_7 T σ₀
    let Tj (ω : ℕ → V → Fin 2) : WithTop ℕ := τ j ω
    have hτj : IsStoppingTime F Tj := hτ j
    have hstop : Supermartingale (stoppedProcess X Tj) F P := by
      have H' := (hsuper.neg.stoppedProcess hτj).neg
      have he : stoppedProcess (-X) Tj = -(stoppedProcess X Tj) := rfl
      simpa only [he, neg_neg] using H'
    have heM (ω : ℕ → V → Fin 2) : stoppedProcess X Tj (Iminus Δ j) ω = Z j ω :=
      stoppedProcess_eq_of_ge (u := X) (WithTop.coe_le_coe.mpr (hcap j ω))
    have he₀ (ω : ℕ → V → Fin 2) : stoppedProcess X Tj 0 ω = X 0 ω :=
      stoppedProcess_eq_of_le (u := X) (show (0 : WithTop ℕ) ≤ Tj ω from
        WithTop.coe_le_coe.mpr (Nat.zero_le (τ j ω)))
    have hmon := hstop.setIntegral_le (Nat.zero_le (Iminus Δ j))
      (MeasurableSet.univ : MeasurableSet[F 0] (Set.univ : Set (ℕ → V → Fin 2)))
    rw [setIntegral_univ, setIntegral_univ,
      integral_congr_ae (ae_of_all _ heM), integral_congr_ae (ae_of_all _ he₀)] at hmon
    refine hmon.trans_eq ?_
    rw [integral_congr_ae (hinit.mono fun ω hω => congrArg (fun y => T.vol (minoritySet T y)) hω)]
    simp [v₀]
  have hQr : (P Q).toReal < 1 / 2 := by
    have := ENNReal.toReal_strict_mono (by norm_num : (1 / 2 : ℝ≥0∞) ≠ ∞) hfailure
    simpa [ENNReal.toReal_div] using this
  have hQcr : 1 / 2 < (P Qᶜ).toReal := by
    rw [prob_compl_eq_one_sub hQ, ENNReal.toReal_sub_of_le (prob_le_one : P Q ≤ 1) ENNReal.one_ne_top,
      ENNReal.toReal_one]
    linarith
  have hGprob (j : ℕ) (hj : j ≤ J) : (1 / 4 : ℝ) ≤ (P (G j)).toReal := by
    let one : (ℕ → V → Fin 2) → ℝ := 1
    have hb (ω : ℕ → V → Fin 2) :
        Qᶜ.indicator one ω ≤ (G j).indicator one ω + Z j ω / (4 * v₀) := by
      have hz : 0 ≤ Z j ω := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      have hI : 0 ≤ (G j).indicator one ω := Set.indicator_nonneg (fun _ _ => zero_le_one) ω
      by_cases hw : ω ∈ Qᶜ
      · have hzpos : 0 < Z j ω := by
          by_contra! hle
          apply hw
          exact ⟨τ j ω, hHorizon j (hj.trans (Nat.le_succ _)) ω,
            consensus_of_zero T _ (le_antisymm hle hz)⟩
        by_cases hzg : Z j ω ≤ 4 * v₀
        · rw [Set.indicator_of_mem hw, Set.indicator_of_mem (show ω ∈ G j from ⟨hzpos, hzg⟩)]
          exact le_add_of_nonneg_right (div_nonneg hz (by positivity))
        · rw [Set.indicator_of_mem hw]
          have hratio : 1 ≤ Z j ω / (4 * v₀) := (le_div_iff₀ (by positivity)).2 (by linarith)
          exact hratio.trans (le_add_of_nonneg_left hI)
      · rw [Set.indicator_of_notMem hw]
        exact add_nonneg hI (div_nonneg hz (by positivity))
    have hintZ : Integrable (Z j) P := hintegrable P j (fun y => T.vol (minoritySet T y))
    have hscale : Integrable (fun ω => Z j ω / (4 * v₀)) P := hintZ.div_const _
    have hOne : Integrable one P := integrable_const 1
    have hIndicator : Integrable ((G j).indicator (1 : (ℕ → V → Fin 2) → ℝ)) P := hOne.indicator (hG j)
    have hin := integral_mono (hOne.indicator hQ.compl)
      ((hOne.indicator (hG j)).add hscale) hb
    change (∫ ω, Qᶜ.indicator (1 : (ℕ → V → Fin 2) → ℝ) ω ∂P) ≤
      ∫ ω, ((G j).indicator (1 : (ℕ → V → Fin 2) → ℝ) ω + Z j ω / (4 * v₀)) ∂P at hin
    rw [integral_add hIndicator hscale, integral_div] at hin
    change (∫ ω, Qᶜ.indicator (1 : (ℕ → V → Fin 2) → ℝ) ω ∂P) ≤
      (∫ ω, (G j).indicator (1 : (ℕ → V → Fin 2) → ℝ) ω ∂P) + (∫ ω, Z j ω ∂P) / (4 * v₀) at hin
    rw [integral_indicator_one hQ.compl, integral_indicator_one (hG j), measureReal_def, measureReal_def] at hin
    have hterm := div_le_div_of_nonneg_right (hZmean j) (show 0 ≤ 4 * v₀ by positivity)
    have he : v₀ / (4 * v₀) = 1 / 4 := by field_simp
    rw [he] at hterm
    linarith
  have hdrift (j : ℕ) (hj : j ≤ J) :
      φ j / 4 ≤ (∫ ω, Y j ω ∂P) - ∫ ω, Y (j + 1) ω ∂P := by
    let f (ω : ℕ → V → Fin 2) := Y (j + 1) ω - Y j ω
    let g (ω : ℕ → V → Fin 2) := -(φ j) * (G j).indicator (1 : (ℕ → V → Fin 2) → ℝ) ω
    have hf : Integrable f P := (hY P (j + 1)).sub (hY P j)
    have hg : Integrable g P := ((integrable_const _).indicator (hG j)).const_mul _
    have hdrop : (∫ ω, f ω ∂P) ≤ ∫ ω, g ω ∂P := by
      apply integral_le_of_stopped_histories P (τ j) (Iminus Δ j) (hcap j) (hτ j) f g hf hg
      intro tj h
      dsimp only
      intro hpossible
      let E := stoppedHistoryEvent T Δ j tj h
      let ν := P[|E]
      let S := minoritySet T (h tj)
      let ψ₀ := psi T S
      let χ₀ := chi T S
      let Lψ (ω : ℕ → V → Fin 2) := Ψ (j + 1) ω - ψ₀
      let Lχ (ω : ℕ → V → Fin 2) := χ (j + 1) ω - χ₀
      change 0 < P E at hpossible
      change (∫ ω, f ω ∂ν) ≤ ∫ ω, g ω ∂ν
      have : IsProbabilityMeasure ν := cond_isProbabilityMeasure hpossible.ne'
      have hE := F.le tj E (stoppedHistory_measurable T Δ j tj h)
      have hae : ∀ᵐ ω ∂ν, ω ∈ E := Measure.ae_smul_measure (ae_restrict_mem (μ := P) hE) (P E)⁻¹
      have hstate (ω : ℕ → V → Fin 2) (hw : ω ∈ E) : ω (τ j ω) = h tj := by
        rw [show τ j ω = tj from hw.1]
        exact hw.2 tj le_rfl
      have hcomb : (∫ ω, f ω ∂ν) = A * (∫ ω, Lψ ω ∂ν) + B * ∫ ω, Lχ ω ∂ν := by
        have he (ω : ℕ → V → Fin 2) (hw : ω ∈ E) : f ω = A * Lψ ω + B * Lχ ω := by
          dsimp only [f, Y, Lψ, Lχ, Ψ, χ, ψ₀, χ₀, S]
          rw [hstate ω hw]
          ring
        have hψInt : Integrable (fun ω => A * Lψ ω) ν :=
          ((hΨ ν (j + 1)).sub (integrable_const ψ₀)).const_mul A
        have hχInt : Integrable (fun ω => B * Lχ ω) ν :=
          ((hχ ν (j + 1)).sub (integrable_const χ₀)).const_mul B
        rw [integral_congr_ae (hae.mono he), integral_add hψInt hχInt,
          integral_const_mul, integral_const_mul]
      have hψ := lemma_3_8 T σ₀ Δ φ hΔ hφ hcond j tj h hpossible
      have hχ' := corollary_3_11 T σ₀ Δ hΔ j tj h hpossible
      let good := 0 < T.vol S ∧ T.vol S ≤ 4 * v₀
      have hright : (∫ ω, g ω ∂ν) = (if good then -(φ j) else 0) := by
        have he (ω : ℕ → V → Fin 2) (hw : ω ∈ E) : (ω ∈ G j) ↔ good := by
          change (0 < Z j ω ∧ Z j ω ≤ 4 * v₀) ↔ _
          dsimp only [Z, X]
          rw [hstate ω hw]
        have hg_const (ω : ℕ → V → Fin 2) (hw : ω ∈ E) : g ω = (if good then -(φ j) else 0) := by
          by_cases hgood : good
          · simp [g, Set.indicator_of_mem ((he ω hw).2 hgood), hgood]
          · simp [g, Set.indicator_of_notMem (fun hz => hgood ((he ω hw).1 hz)), hgood]
        rw [integral_congr_ae (hae.mono hg_const)]
        simp
      rw [hcomb, hright]
      have hψ₀' : (∫ ω, Lψ ω ∂ν) ≤ 0 := hψ.1
      have hχ₀' : (∫ ω, Lχ ω ∂ν) ≤ 0 := hχ'.1
      by_cases hgood : good
      · rw [if_pos hgood]
        have hs : S ≠ ∅ := by
          intro he
          have hv : T.vol S = 0 := by simp [TemporalGraph.vol, he]
          exact hgood.1.ne' hv
        by_cases stable : IsStable T σ₀ Δ j tj h
        · have hsψ : 0 < ψ₀ := Real.sqrt_pos.mpr hgood.1
          have hroot : Real.sqrt (4 : ℝ) = 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
          have hψle : ψ₀ ≤ 2 * Real.sqrt v₀ := calc
            ψ₀ ≤ Real.sqrt (4 * v₀) := Real.sqrt_le_sqrt hgood.2
            _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hroot]
          have hcoef : φ j ≤ A * (T.dmin * φ j / (500 * ψ₀)) := by
            have heq : A * (T.dmin * φ j / (500 * ψ₀)) = 2 * Real.sqrt v₀ * φ j / ψ₀ := by
              dsimp only [A]
              field_simp <;> ring
            rw [heq]
            have hscaled := mul_le_mul_of_nonneg_right hψle (hφ j).1
            exact (le_div_iff₀ hsψ).2 (by simpa only [mul_comm] using hscaled)
          have hL : (∫ ω, Lψ ω ∂ν) ≤ -(T.dmin * φ j / (500 * ψ₀)) := hψ.2 hs stable
          have hbound := mul_le_mul_of_nonneg_left hL hA
          rw [mul_neg] at hbound
          linarith [mul_nonpos_of_nonneg_of_nonpos hB hχ₀']
        · have hL : (∫ ω, Lχ ω ∂ν) ≤ -(1 / 10000 : ℝ) := hχ'.2 hs stable
          have hbound := mul_le_mul_of_nonneg_left hL hB
          have hcoef : B * (-(1 / 10000 : ℝ)) = -1 := by norm_num [B]
          rw [hcoef] at hbound
          linarith [mul_nonpos_of_nonneg_of_nonpos hA hψ₀', (hφ j).2]
      · rw [if_neg hgood]
        exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hA hψ₀')
          (mul_nonpos_of_nonneg_of_nonpos hB hχ₀')
    change (∫ ω, (Y (j + 1) ω - Y j ω) ∂P) ≤
      ∫ ω, (-(φ j) * (G j).indicator (1 : (ℕ → V → Fin 2) → ℝ) ω) ∂P at hdrop
    rw [integral_sub (hY P _) (hY P _), integral_const_mul, integral_indicator_one (hG j),
      measureReal_def] at hdrop
    have := mul_le_mul_of_nonneg_left (hGprob j hj) (hφ j).1
    linarith
  have hy₀ : (∫ ω, Y 0 ω ∂P) = 1000 * (v₀ / T.dmin) + 10000 * Real.log (1 + v₀) := by
    have he (ω : ℕ → V → Fin 2) (hw : ω 0 = σ₀) :
        Y 0 ω = 1000 * (v₀ / T.dmin) + 10000 * Real.log (1 + v₀) := by
      change A * Real.sqrt (T.vol (minoritySet T (ω 0))) +
          B * Real.log (1 + T.vol (minoritySet T (ω 0))) = _
      rw [hw]
      change (1000 * Real.sqrt v₀ / T.dmin) * Real.sqrt v₀ + 10000 * Real.log (1 + v₀) = _
      rw [div_mul_eq_mul_div, mul_assoc, Real.mul_self_sqrt hv₀]
      ring
    rw [integral_congr_ae (hinit.mono he)]
    simp
  have hsum := Finset.sum_le_sum (s := Finset.range (J + 1))
    (fun j hj => hdrift j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  rw [← Finset.sum_div, sum_range_telescope (fun j => ∫ ω, Y j ω ∂P), hy₀] at hsum
  have hsumφ := Nat.find_spec hJ
  change (80000 : ℝ) * (v₀ / T.dmin + Real.log (1 + v₀)) ≤ ∑ j ∈ Finset.range (J + 1), φ j at hsumφ
  have hfinal : 0 ≤ ∫ ω, Y (J + 1) ω ∂P := integral_nonneg (hY_nonneg (J + 1))
  have hvolR : 0 < v₀ / T.dmin := div_pos hv₀pos hd
  have hlog : 0 ≤ Real.log (1 + v₀) := Real.log_nonneg (by linarith)
  linarith
