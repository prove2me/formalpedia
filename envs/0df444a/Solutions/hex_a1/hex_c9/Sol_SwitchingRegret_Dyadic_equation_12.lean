-- Prove2me | solution 1 for SwitchingRegret.Dyadic.equation_12
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:01:24.063131+00:00
-- url     : https://prove2.me/submissions/2d9313b0-6d30-4862-b3ab-76ff197414bb

import Theorems.hex_80.hex_be.Thm_SwitchingRegret_Dyadic_run_measurable
import Theorems.hex_a7.hex_e6.Thm_SwitchingRegret_Dyadic_run_epoch_structure
import Theorems.hex_39.hex_37.Thm_SwitchingRegret_Dyadic_run_epoch_agree
import Theorems.hex_fa.hex_79.Thm_SwitchingRegret_Dyadic_cont_invariants
import Theorems.hex_37.hex_0e.Thm_SwitchingRegret_Dyadic_trajectory_round_local
import Theorems.hex_11.hex_f2.Thm_SwitchingRegret_Dyadic_trajectory_measurable
import Theorems.hex_95.hex_1c.Thm_SwitchingRegret_Dyadic_sample_spec
import Theorems.hex_93.hex_b6.Thm_SwitchingRegret_Dyadic_pi_update_preserving

open MeasureTheory

namespace SwitchingRegret.Dyadic.E12
open SwitchingRegret.Dyadic

instance E12_uniform01_prob : IsProbabilityMeasure uniform01 := by
  constructor
  simp [uniform01]

instance E12_epochLaw_prob (T : ℕ) : IsProbabilityMeasure (epochLaw T) := by
  unfold epochLaw; infer_instance

instance E12_runLaw_prob (T : ℕ) : IsProbabilityMeasure (runLaw T) := by
  unfold runLaw; infer_instance

theorem E12_integral_sample {K : ℕ} [NeZero K] (p : Vec K) (hp : simplex p) (G : Fin K → ℝ) :
    ∫ x, G (sample p x) ∂uniform01 = ∑ i, p i * G i := by
  have hm : ∀ i, MeasurableSet {x : ℝ | sample p x = i} := by
    intro i
    have := (sample_spec (K := K)).1
    exact (this.comp (measurable_const.prodMk measurable_id)) (measurableSet_singleton i)
  have : (fun x => G (sample p x)) =
      fun x => ∑ i, Set.indicator {x | sample p x = i} (fun _ => G i) x := by
    funext x
    rw [Finset.sum_eq_single (sample p x)]
    · simp [Set.indicator]
    · intro b _ hb; simp [Set.indicator, Ne.symm hb]
    · simp
  rw [this, integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_indicator_const _ (hm i), measureReal_def, (sample_spec (K := K)).2 p hp i,
      ENNReal.toReal_ofReal (hp.1 i)]
    simp
  · intro i _
    exact (integrable_const (G i)).indicator (hm i)

theorem E12_traj_arm {K T : ℕ} [NeZero K] (ell : LossTable K) (seeds : ℕ → EpochSeed T)
    (restart : Bool) (tau j t : ℕ) :
    (trajectory ell seeds restart tau j t).arm =
      sample (trajectory ell seeds restart tau j t).p
        (if (trajectory ell seeds restart tau j t).main then
          mainSeed (seeds (trajectory ell seeds restart tau j t).state.epoch) t
        else chalSeed (seeds (trajectory ell seeds restart tau j t).state.epoch) t) := rfl

theorem E12_traj_p_main {K T : ℕ} [NeZero K] (ell : LossTable K) (seeds : ℕ → EpochSeed T)
    (restart : Bool) (tau j t : ℕ) (h : (trajectory ell seeds restart tau j t).main = true) :
    (trajectory ell seeds restart tau j t).p = (trajectory ell seeds restart tau j t).state.q := by
  revert h
  simp only [trajectory, choose]
  intro h
  simp [h]

theorem E12_dot_bounds {K T : ℕ} (ell : LossTable K) (hell : validLoss T ell) (p : Vec K)
    (hp : simplex p) (t : ℕ) (ht : t ∈ Finset.Icc 1 T) :
    0 ≤ dot p (ell t) ∧ dot p (ell t) ≤ 1 := by
  unfold dot
  constructor
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (hp.1 i) (hell t ht i).1
  · calc ∑ i, p i * ell t i ≤ ∑ i, p i := Finset.sum_le_sum fun i _ =>
          mul_le_of_le_one_right (hp.1 i) (hell t ht i).2
      _ = 1 := hp.2

theorem E12_run_inv {K T : ℕ} [NeZero K] (hK : 2 ≤ K) (hT : K < T)
    (ell : LossTable K) (hell : validLoss T ell) (omega : RunSeed T) (t : ℕ)
    (ht : t ∈ Finset.Icc 1 T) :
    (run ell omega t).state.epoch ∈ Finset.Icc 1 T ∧ simplex (run ell omega t).state.q ∧
      (∀ i, 0 < (run ell omega t).state.q i) ∧ simplex (run ell omega t).p ∧
      (∀ i, (run ell omega t).state.q i ≤ 2 * (run ell omega t).p i) ∧
      |creditSample (run ell omega t) (ell t (run ell omega t).arm)| ≤ 1 := by
  obtain ⟨hN1, hNT, hlab, hstart, -, -⟩ := run_epoch_structure hK hT ell hell omega
  have heN := hlab t ht
  have heT : (run ell omega t).state.epoch ∈ Finset.Icc 1 T := by
    simp only [Finset.mem_Icc] at heN ⊢; omega
  have hs := hstart _ heN
  obtain ⟨-, hagree⟩ := run_epoch_agree hK hT ell hell omega _ heT
  obtain ⟨hrounds, hcont⟩ := hagree hs
  have htmem : t ∈ epochRounds (run ell omega) (run ell omega t).state.epoch := by
    simp [epochRounds, ht]
  have heq := hcont t htmem
  have htmem2 := htmem
  rw [hrounds] at htmem2
  have htau : epochStart (run ell omega) (run ell omega t).state.epoch ∈ Finset.Icc 1 T := by
    have hmem : epochStart (run ell omega) (run ell omega t).state.epoch ∈
        epochRounds (run ell omega) (run ell omega t).state.epoch := by
      rw [hrounds]; simp only [Finset.mem_Icc] at htmem2 ⊢; omega
    simp only [epochRounds, Finset.mem_filter] at hmem
    exact hmem.1
  have hinv := cont_invariants hK hT ell hell _ _ heT htau
    (omega (timeKey T (run ell omega t).state.epoch)) t
    (by simp only [Finset.mem_Icc] at htmem2 ht ⊢; omega)
  obtain ⟨-, -, hq, hqpos, hp, hqp, -, -, -, -, -, -, -, hZ⟩ := hinv
  refine ⟨heT, ?_, ?_, ?_, ?_, ?_⟩
  · rw [heq]; exact hq
  · intro i; rw [heq]
    have hKT : (0:ℝ) < 1 / ((K:ℝ) * T) := by
      have : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
      have : (0:ℝ) < T := by exact_mod_cast (show 0 < T by omega)
      positivity
    exact lt_of_lt_of_le hKT (hqpos i)
  · rw [heq]; exact hp
  · rw [heq]; exact hqp
  · rw [heq]; exact hZ

noncomputable def E12D {K T : ℕ} [NeZero K] (ell : LossTable K) (t : ℕ) (omega : RunSeed T) : ℝ :=
  dot (run ell omega t).p (ell t) - dot (run ell omega t).state.q (ell t) +
    creditSample (run ell omega t) (ell t (run ell omega t).arm)

theorem E12_eval_meas {K : ℕ} {Θ : Type*} [MeasurableSpace Θ] (v : Θ → Vec K) (a : Θ → Fin K)
    (hv : ∀ i, Measurable fun θ => v θ i) (ha : Measurable a) :
    Measurable fun θ => v θ (a θ) := by
  have h1 : Measurable fun θ => (v θ, a θ) := (measurable_pi_lambda _ hv).prodMk ha
  have h2 : Measurable fun z : Vec K × Fin K => z.1 z.2 :=
    measurable_from_prod_countable_left fun y => measurable_pi_apply y
  exact h2.comp h1

theorem E12_run_meas {K T : ℕ} [NeZero K] (ell : LossTable K) (t : ℕ) :
    (∀ i, Measurable fun θ : RunSeed T => (run ell θ t).p i) ∧
    (∀ i, Measurable fun θ : RunSeed T => (run ell θ t).state.q i) ∧
    Measurable (fun θ : RunSeed T => (run ell θ t).arm) ∧
    Measurable (fun θ : RunSeed T => (run ell θ t).main) ∧
    Measurable (fun θ : RunSeed T => (run ell θ t).state.epoch) := by
  obtain ⟨hp, hq, -, -, -, harm, hmain, hep, -⟩ := trajectory_measurable (Θ := RunSeed T) ell
    (fun θ e => θ (timeKey T e))
    (fun e k => (measurable_pi_apply k).comp (measurable_pi_apply (timeKey T e))) true 1 1 t
  exact ⟨hp, hq, harm, hmain, hep⟩

theorem E12D_measurable {K T : ℕ} [NeZero K] (ell : LossTable K) (t : ℕ) :
    Measurable (E12D (T := T) ell t) := by
  obtain ⟨hp, hq, harm, hmain, -⟩ := E12_run_meas (T := T) ell t
  unfold E12D dot creditSample
  refine Measurable.add (Measurable.sub ?_ ?_) ?_
  · exact Finset.measurable_sum _ fun i _ => (hp i).mul_const _
  · exact Finset.measurable_sum _ fun i _ => (hq i).mul_const _
  · refine Measurable.ite (measurableSet_eq_fun hmain measurable_const) measurable_const ?_
    have hl := E12_eval_meas (fun _ => ell t) _ (fun i => measurable_const) harm
    have hqa := E12_eval_meas _ _ hq harm
    have hpa := E12_eval_meas _ _ hp harm
    exact hl.mul ((hqa.div hpa).sub measurable_const)

theorem E12D_bound {K T : ℕ} [NeZero K] (hK : 2 ≤ K) (hT : K < T)
    (ell : LossTable K) (hell : validLoss T ell) (t : ℕ) (ht : t ∈ Finset.Icc 1 T)
    (omega : RunSeed T) : |E12D ell t omega| ≤ 3 := by
  obtain ⟨-, hq, -, hp, -, hZ⟩ := E12_run_inv hK hT ell hell omega t ht
  have h1 := E12_dot_bounds ell hell _ hp t ht
  have h2 := E12_dot_bounds ell hell _ hq t ht
  unfold E12D
  rw [abs_le] at hZ ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, hZ.1, hZ.2]

theorem E12_inner {K T : ℕ} [NeZero K] (hK : 2 ≤ K) (hT : K < T)
    (ell : LossTable K) (hell : validLoss T ell) (t : ℕ) (ht : t ∈ Finset.Icc 1 T) (e : ℕ)
    (omega : RunSeed T) :
    ∫ x, (fun ω : RunSeed T => if (run ell ω t).state.epoch = e then E12D ell t ω else 0)
      (Function.update omega (timeKey T e) (Function.update (omega (timeKey T e))
        (.inr (.inr (.inl (timeKey T t)))) x)) ∂uniform01 = 0 := by
  set kc : SeedKey T := .inr (.inr (.inl (timeKey T t))) with hkc
  set om' : ℝ → RunSeed T := fun x => Function.update omega (timeKey T e)
    (Function.update (omega (timeKey T e)) kc x) with hom'
  have hag : ∀ x e' (k : SeedKey T), k ≠ kc → om' x (timeKey T e') k = omega (timeKey T e') k := by
    intro x e' k hk
    by_cases h1 : timeKey T e' = timeKey T e
    · rw [h1]; simp [om', Function.update_of_ne hk]
    · simp [om', Function.update_of_ne h1]
  have hloc : ∀ x, (run ell (om' x) t).state = (run ell omega t).state ∧
      (run ell (om' x) t).main = (run ell omega t).main ∧
      (run ell (om' x) t).p = (run ell omega t).p := by
    intro x
    obtain ⟨h1, h2⟩ := trajectory_round_local ell (fun j => om' x (timeKey T j))
      (fun j => omega (timeKey T j)) true 1 1 t ht
      (fun e' k _ _ h3 => hag x e' k h3)
    obtain ⟨h3, h4⟩ := h2 (fun e' => hag x e' _ (by simp [kc]))
    exact ⟨h1, h3, h4⟩
  show ∫ x, (if (run ell (om' x) t).state.epoch = e then E12D ell t (om' x) else 0) ∂uniform01 = 0
  by_cases he : (run ell omega t).state.epoch = e
  swap
  · have : ∀ x, (if (run ell (om' x) t).state.epoch = e then E12D ell t (om' x) else 0) = 0 := by
      intro x; rw [(hloc x).1, if_neg he]
    simp [this]
  have hrw : ∀ x, (if (run ell (om' x) t).state.epoch = e then E12D ell t (om' x) else 0) =
      E12D ell t (om' x) := by
    intro x; rw [(hloc x).1, if_pos he]
  simp_rw [hrw]
  cases hm : (run ell omega t).main
  · -- challenge round
    obtain ⟨-, hq, hqpos, hp, hqp, -⟩ := E12_run_inv hK hT ell hell omega t ht
    set p := (run ell omega t).p
    set q := (run ell omega t).state.q
    have hppos : ∀ i, 0 < p i := fun i => by linarith [hqpos i, hqp i]
    have harm : ∀ x, (run ell (om' x) t).arm = sample p x := by
      intro x
      have hmx : (trajectory ell (fun j => om' x (timeKey T j)) true 1 1 t).main = false :=
        (hloc x).2.1.trans hm
      have hex : (trajectory ell (fun j => om' x (timeKey T j)) true 1 1 t).state.epoch = e :=
        (congrArg State.epoch (hloc x).1).trans he
      have hpx : (trajectory ell (fun j => om' x (timeKey T j)) true 1 1 t).p = p := (hloc x).2.2
      have := E12_traj_arm ell (fun j => om' x (timeKey T j)) true 1 1 t
      rw [hmx, hex, hpx] at this
      change (run ell (om' x) t).arm = _ at this
      rw [this]
      simp [chalSeed, om', kc]
    have hD : ∀ x, E12D ell t (om' x) = (dot p (ell t) - dot q (ell t)) +
        (fun i => ell t i * (q i / p i - 1)) (sample p x) := by
      intro x
      unfold E12D creditSample
      rw [(hloc x).2.1, hm, (hloc x).2.2, harm x]
      have hq' : (run ell (om' x) t).state.q = q := by rw [(hloc x).1]
      rw [hq']
      simp
    simp_rw [hD]
    have hI := E12_integral_sample p hp (fun i => ell t i * (q i / p i - 1))
    rw [integral_add (integrable_const _), integral_const, hI]
    · simp only [probReal_univ, one_smul, dot]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      have := (hppos i).ne'
      field_simp
      ring
    · have hm' : Measurable fun x : ℝ => sample p x :=
        (sample_spec (K := K)).1.comp (measurable_const.prodMk measurable_id)
      exact Integrable.of_bound ((measurable_of_countable
          (fun i => ell t i * (q i / p i - 1))).comp hm').aestronglyMeasurable
        (∑ i, |ell t i * (q i / p i - 1)|) (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs]
          exact Finset.single_le_sum (f := fun i => |ell t i * (q i / p i - 1)|)
            (fun i _ => abs_nonneg _) (Finset.mem_univ _))
  · -- main round
    have hz : ∀ x, E12D ell t (om' x) = 0 := by
      intro x
      have hmx : (run ell (om' x) t).main = true := by rw [(hloc x).2.1, hm]
      have hpq := E12_traj_p_main ell (fun j => om' x (timeKey T j)) true 1 1 t hmx
      change (run ell (om' x) t).p = (run ell (om' x) t).state.q at hpq
      unfold E12D creditSample
      rw [hpq, hmx]
      simp
    simp [hz]

theorem E12_piece_zero {K T : ℕ} [NeZero K] (hK : 2 ≤ K) (hT : K < T)
    (ell : LossTable K) (hell : validLoss T ell) (t : ℕ) (ht : t ∈ Finset.Icc 1 T) (e : ℕ) :
    Integrable (fun ω : RunSeed T => if (run ell ω t).state.epoch = e then E12D ell t ω else 0)
      (runLaw T) ∧
    ∫ ω, (fun ω : RunSeed T => if (run ell ω t).state.epoch = e then E12D ell t ω else 0) ω
      ∂runLaw T = 0 := by
  set kc : SeedKey T := .inr (.inr (.inl (timeKey T t))) with hkc
  have hin : MeasurePreserving (fun p : EpochSeed T × ℝ => Function.update p.1 kc ((p.1 kc, p.2).2))
      ((epochLaw T).prod uniform01) (epochLaw T) :=
    pi_update_preserving (fun _ : SeedKey T => uniform01) uniform01 kc Prod.snd measurePreserving_snd
  have hout := pi_update_preserving (fun _ : Fin (T + 1) => epochLaw T) uniform01 (timeKey T e) _ hin
  set h := fun ω : RunSeed T => if (run ell ω t).state.epoch = e then E12D ell t ω else 0 with hh
  have hmeas : Measurable h := by
    obtain ⟨-, -, -, -, hep⟩ := E12_run_meas (T := T) ell t
    exact Measurable.ite (measurableSet_eq_fun hep measurable_const) (E12D_measurable ell t)
      measurable_const
  have hbd : ∀ ω, ‖h ω‖ ≤ 3 := by
    intro ω
    rw [Real.norm_eq_abs]
    simp only [h]
    split_ifs
    · exact E12D_bound hK hT ell hell t ht ω
    · simp
  refine ⟨Integrable.of_bound hmeas.aestronglyMeasurable 3 (ae_of_all _ hbd), ?_⟩
  change ∫ ω, h ω ∂(Measure.pi fun _ : Fin (T + 1) => epochLaw T) = 0
  rw [← hout.map_eq, integral_map hout.measurable.aemeasurable hmeas.aestronglyMeasurable,
    integral_prod]
  · have hz := fun ω => E12_inner hK hT ell hell t ht e ω
    have hz' : ∀ ω : RunSeed T, ∫ y, h (Function.update ω (timeKey T e)
        (Function.update (ω (timeKey T e)) kc y)) ∂uniform01 = 0 := hz
    simp only [hz', integral_zero]
  · exact Integrable.of_bound (hmeas.comp hout.measurable).aestronglyMeasurable 3
      (ae_of_all _ fun z => hbd _)

theorem E12_integral_D_zero {K T : ℕ} [NeZero K] (hK : 2 ≤ K) (hT : K < T)
    (ell : LossTable K) (hell : validLoss T ell) (t : ℕ) (ht : t ∈ Finset.Icc 1 T) :
    Integrable (E12D (T := T) ell t) (runLaw T) ∧ ∫ ω, E12D ell t ω ∂runLaw T = 0 := by
  refine ⟨Integrable.of_bound (E12D_measurable ell t).aestronglyMeasurable 3
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact E12D_bound hK hT ell hell t ht ω), ?_⟩
  have hsplit : ∀ ω : RunSeed T, E12D ell t ω = ∑ e ∈ Finset.Icc 1 T,
      (if (run ell ω t).state.epoch = e then E12D ell t ω else 0) := by
    intro ω
    rw [Finset.sum_ite_eq, if_pos (E12_run_inv hK hT ell hell ω t ht).1]
  rw [integral_congr_ae (ae_of_all _ hsplit),
    integral_finsetSum _ (fun e _ => (E12_piece_zero hK hT ell hell t ht e).1)]
  exact Finset.sum_eq_zero fun e _ => (E12_piece_zero hK hT ell hell t ht e).2

end SwitchingRegret.Dyadic.E12

open SwitchingRegret.Dyadic SwitchingRegret.Dyadic.E12

theorem solution
    {K T : ℕ} [NeZero K] (hK : 2 ≤ K) (hT : K < T)
    (ell : LossTable K) (hell : validLoss T ell)
    (S : ℕ) (hS : S < T) (u : ℕ → Fin K) (hu : switches T u ≤ S) :
    let f := fun omega : RunSeed T => regretOn (run ell omega) ell u (Finset.Icc 1 T) false
    let g := fun omega : RunSeed T => decomposition (run ell omega) ell u
    Integrable f (runLaw T) ∧ Integrable g (runLaw T) ∧
      (∫ omega, f omega ∂runLaw T) = ∫ omega, g omega ∂runLaw T := by
  intro f g
  obtain ⟨hfm, -, -⟩ := run_measurable (T := T) ell u
  have hterm : ∀ (ω : RunSeed T) (t : ℕ), t ∈ Finset.Icc 1 T →
      |dot (run ell ω t).p (ell t) - ell t (u t)| ≤ 1 := by
    intro ω t ht
    obtain ⟨-, -, -, hp, -, -⟩ := E12_run_inv hK hT ell hell ω t ht
    have h1 := E12_dot_bounds ell hell _ hp t ht
    have h2 := hell t ht (u t)
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hf_eq : ∀ ω, f ω = ∑ t ∈ Finset.Icc 1 T, (dot (run ell ω t).p (ell t) - ell t (u t)) := by
    intro ω; simp [f, regretOn]
  have hf_int : Integrable f (runLaw T) := by
    refine Integrable.of_bound hfm.aestronglyMeasurable (T : ℝ) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, hf_eq]
    calc |∑ t ∈ Finset.Icc 1 T, (dot (run ell ω t).p (ell t) - ell t (u t))|
        ≤ ∑ t ∈ Finset.Icc 1 T, |dot (run ell ω t).p (ell t) - ell t (u t)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) := Finset.sum_le_sum fun t ht => hterm ω t ht
      _ = T := by simp
  have hg_eq : ∀ ω, g ω = f ω - ∑ t ∈ Finset.Icc 1 T, E12D ell t ω := by
    intro ω
    obtain ⟨-, -, hlab, -, -, -⟩ := run_epoch_structure hK hT ell hell ω
    have hfib : ∀ F : ℕ → ℝ, ∑ j ∈ Finset.Icc 1 (numEpochs (run ell ω)),
        ∑ t ∈ epochRounds (run ell ω) j, F t = ∑ t ∈ Finset.Icc 1 T, F t := by
      intro F
      unfold epochRounds
      exact Finset.sum_fiberwise_of_maps_to (g := fun t => (run ell ω t).state.epoch) hlab F
    simp only [g, decomposition, regretOn, epochCredit, if_true, hfib, hf_eq, E12D]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro t _
    ring
  have hD := fun t (ht : t ∈ Finset.Icc 1 T) => E12_integral_D_zero hK hT ell hell t ht
  have hsum_int : Integrable (fun ω => ∑ t ∈ Finset.Icc 1 T, E12D ell t ω) (runLaw T) :=
    integrable_finsetSum _ fun t ht => (hD t ht).1
  have hg_int : Integrable g (runLaw T) :=
    (hf_int.sub hsum_int).congr (ae_of_all _ fun ω => (hg_eq ω).symm)
  refine ⟨hf_int, hg_int, ?_⟩
  rw [integral_congr_ae (ae_of_all _ hg_eq), integral_sub hf_int hsum_int,
    integral_finsetSum _ fun t ht => (hD t ht).1,
    Finset.sum_eq_zero fun t ht => (hD t ht).2, sub_zero]
