-- Prove2me | solution 1 for SmallBufferQueues.exists_period_drift
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:00:58.586576+00:00
-- url     : https://prove2.me/submissions/efc1dc3d-f202-404e-a7c7-4f18cd33ed49

import Theorems.hex_1e.hex_76.Thm_SmallBufferQueues_good_period_conditional_probability
import Theorems.hex_e8.hex_6e.Thm_SmallBufferQueues_good_period_potential_decrease
import Theorems.hex_1c.hex_f3.Thm_SmallBufferQueues_traj_history_measurable

open SmallBufferQueues MeasureTheory ProbabilityTheory Filter
private theorem period_change {n m : ℕ} (S : System n m) (π : Policy n m) (x : State n m)
    (ω : ℕ → Noise n m) (s T : ℕ) (b : Fin n → ℕ) :
    let X := fun t => ((∑ i, ((traj S π x ω t).queue i - b i) : ℕ) : ℝ)
    |X (s+T) - X s| ≤ (n*T : ℕ) := by
  let q := fun t i => (traj S π x ω t).queue i
  have pair (i : Fin n) (u : ℕ) : q (s+u) i ≤ q s i + u ∧ q s i ≤ q (s+u) i + u := by
    induction u with
    | zero => simp
    | succ u ih =>
      have h : q (s+u+1) i ≤ q (s+u) i + 1 ∧ q (s+u) i ≤ q (s+u+1) i + 1 := by
        dsimp only [q]
        rw [traj]
        simp only [step, afterArrival]
        split <;> split <;> omega
      change q (s+u+1) i ≤ q s i + (u+1) ∧ q s i ≤ q (s+u+1) i + (u+1)
      exact ⟨by omega, by omega⟩
  have addBound (t v : ℕ) (h : ∀ i, q t i ≤ q v i + T) :
      (∑ i, (q t i - b i)) ≤ (∑ i, (q v i - b i)) + n*T := by
    have hh (i : Fin n) : q t i - b i ≤ (q v i - b i) + T := by have := h i; omega
    simpa [Finset.sum_add_distrib] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i)
  have hu := addBound (s+T) s fun i => (pair i T).1
  have hl := addBound s (s+T) fun i => (pair i T).2
  dsimp only
  rw [abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add]
    exact_mod_cast hl
  · rw [sub_le_iff_le_add]
    exact_mod_cast (by omega : (∑ i, (q (s+T) i - b i)) ≤ n*T + ∑ i, (q s i - b i))

theorem solution {n m : ℕ} (S : System n m) (π : Policy n m) (hπ : π.IsMeasurable)
    (x₀ : State n m) (hcap : ∑ i, S.lam i < (1 / 3) * ∑ j, S.mu j)
    (hlam : ∀ i, S.lam i < 1 / 2) (hreg : ∀ i, HasLowRegretWHP S π x₀ i) :
    ∃ (T : ℕ) (b : Fin n → ℕ) (α β : ℝ) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Noise n m))),
      0 < T ∧ 0 < α ∧ 0 < β ∧
      let X := fun (k : ℕ) (ω : ℕ → Noise n m) =>
        ((∑ i, ((traj S π x₀ ω (k*T)).queue i - b i) : ℕ) : ℝ)
      StronglyAdapted ℱ X ∧
        ∀ k, ∀ᵐ ω ∂(pathLaw n m), β ≤ X k ω →
          ((pathLaw n m)[fun v => X (k+1) v - X k v | ℱ k]) ω < -α := by
  classical
  obtain ⟨δ,ρ,hδ,hρ,he⟩ := good_period_potential_decrease S π x₀ hcap hlam
  let η := ρ/(2*(n+ρ))
  have hn : (0:ℝ) ≤ n := by positivity
  have hη : 0 < η := by dsimp [η]; positivity
  have hηeq : η * (2*(n+ρ)) = ρ := by dsimp [η]; field_simp
  obtain ⟨T,⟨b,β,hβ,hdet⟩,hp,hT⟩ := (he.and ((good_period_conditional_probability S π x₀ hπ hreg δ η hδ hη).and
    (eventually_gt_atTop 0))).exists
  let μ := pathLaw n m
  have : IsProbabilityMeasure μ := by dsimp [μ,pathLaw]; infer_instance
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Noise n m)) :=
    { seq := fun k => history n m (k*T)
      mono' := fun k l h => iSup_le fun u => iSup_le fun hu =>
        le_iSup_of_le u (le_iSup_of_le (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hu) (Nat.mul_le_mul_right T h))) le_rfl)
      le' := fun k => iSup_le fun u => iSup_le fun _ => (measurable_pi_apply u).comap_le }
  let X := fun (k : ℕ) (ω : ℕ → Noise n m) => ((∑ i, ((traj S π x₀ ω (k*T)).queue i - b i) : ℕ) : ℝ)
  have had : StronglyAdapted ℱ X := by
    intro k
    have hm i := (traj_history_measurable S π hπ x₀ (k*T)).1 i
    have hh : Measurable[ℱ k] (fun ω => ∑ i, ((traj S π x₀ ω (k*T)).queue i - b i)) :=
      Finset.measurable_fun_sum _ fun i _ => (hm i).sub measurable_const
    exact ((measurable_from_nat (f := fun n : ℕ => (n : ℝ))).comp hh).stronglyMeasurable
  refine ⟨T,b,ρ*T/4,β,ℱ,hT,by positivity,hβ,had,?_⟩
  intro k
  let d := fun ω => X (k+1) ω - X k ω
  let L : ℝ := n*T
  let c : ℝ := L+ρ*T
  let G := {ω | goodPeriod S π x₀ (k*T) T δ ω}
  let Z := G.indicator (fun _ => (1:ℝ))
  let H := {ω | β ≤ X k ω}
  have hh : MeasurableSet[ℱ k] H := measurableSet_le measurable_const (had k).measurable
  have hmH := (ℱ.le k) H hh
  obtain ⟨hg, hp'⟩ := hp k
  have hz : Integrable Z μ := (integrable_const _).indicator hg
  have hu ω : |d ω| ≤ L := by
    simpa [X,d,L,Nat.add_mul] using period_change S π x₀ ω (k*T) T b
  have hd : Integrable d μ := Integrable.of_bound
    (((had _).mono (ℱ.le _)).sub ((had _).mono (ℱ.le _))).aestronglyMeasurable L (.of_forall hu)
  let g := (fun _ : ℕ → Noise n m => L) - c • Z
  have hgint : Integrable g μ := (integrable_const L).sub (hz.smul c)
  have hw : H.indicator d ≤ H.indicator g := by
    intro ω
    by_cases hH : ω ∈ H
    · have h := hdet (k*T) ω
      by_cases hG : ω ∈ G
      · have hd' : d ω ≤ -(ρ*T) := by simpa [d,X,Nat.add_mul] using h hG hH
        simpa [Set.indicator_of_mem hH,g,Z,Set.indicator_of_mem hG,c] using hd'
      · simpa [Set.indicator_of_mem hH,g,Z,Set.indicator_of_notMem hG] using (abs_le.mp (hu ω)).2
    · simp [Set.indicator_of_notMem hH]
  have hmono := condExp_mono (m := ℱ k) (hd.indicator hmH) (hgint.indicator hmH) (.of_forall hw)
  have hline := condExp_sub (μ := μ) (integrable_const L) (hz.smul c) (ℱ k)
  rw [condExp_const (ℱ.le k)] at hline
  filter_upwards [hmono, condExp_indicator hd hh, condExp_indicator hgint hh, hline,
    condExp_smul (μ := μ) c Z (ℱ k), hp'] with ω hm h₁ h₂ h₃ h₄ hprob
  intro hlarge
  change ω ∈ H at hlarge
  change (μ[d | ℱ k]) ω < _
  rw [h₁,h₂,Set.indicator_of_mem hlarge,Set.indicator_of_mem hlarge] at hm
  change (μ[g | ℱ k]) ω = L - (μ[c • Z | ℱ k]) ω at h₃
  rw [h₃,h₄] at hm
  change 1-η ≤ (μ[Z | ℱ k]) ω at hprob
  change (μ[d | ℱ k]) ω ≤ L - c*(μ[Z | ℱ k]) ω at hm
  have hc : 0 ≤ c := by dsimp [c,L]; positivity
  have heq : c*η = ρ*T/2 := by dsimp [c,L]; linear_combination (T:ℝ)/2 * hηeq
  have hpos : 0 < ρ*(T:ℝ) := by positivity
  dsimp only [c,L] at *
  nlinarith [mul_le_mul_of_nonneg_left hprob hc]
