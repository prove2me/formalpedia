-- Prove2me | solution 1 for InterferenceDecision.theorem_A_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:44:51.902113+00:00
-- url     : https://prove2.me/submissions/aa9a301e-5c56-484d-a3ee-4a77cce5aa53

import Mathlib
import Definitions.hex_99.hex_a6.Def_InterferenceDecision_MarkovAB
import Theorems.hex_a4.hex_1f.Thm_InterferenceDecision_t42_aa_clt
import Theorems.hex_19.hex_a5.Thm_InterferenceDecision_fmc_lln_irred

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal

namespace A3p
open InterferenceDecision

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Path weight of `X₀, …, X_n`. -/
noncomputable def pw (μ : S → ℝ) (T : Matrix S S ℝ) (n : ℕ) (s : Fin (n + 1) → S) : ℝ :=
  μ (s 0) * ∏ j : Fin n, T (s (Fin.castSucc j)) (s (Fin.succ j))

theorem weight_eq (μ : S → ℝ) (T : Matrix S S ℝ) (n : ℕ) (s : Fin (n + 1) → S) :
    ((if h : 0 < n + 1 then μ (s ⟨0, h⟩) else 1) *
      ∏ i : Fin (n + 1), if h : (i : ℕ) + 1 < n + 1 then T (s i) (s ⟨i + 1, h⟩) else 1) =
      pw μ T n s := by
  unfold pw
  rw [dif_pos (Nat.succ_pos n), Fin.prod_univ_castSucc]
  simp only [Fin.val_last, lt_self_iff_false, dite_false, mul_one]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [dif_pos (by simp)]
  rfl

theorem sum_split {n : ℕ} (F : (Fin (n + 2) → S) → ℝ) :
    ∑ s, F s = ∑ s : Fin (n + 1) → S, ∑ x, F (Fin.snoc s x) := by
  rw [← (Fin.snocEquiv (fun _ : Fin (n + 2) => S)).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  rfl

theorem pw_snoc (μ : S → ℝ) (T : Matrix S S ℝ) (n : ℕ) (s : Fin (n + 1) → S) (x : S) :
    pw μ T (n + 1) (Fin.snoc s x) = pw μ T n s * T (s (Fin.last n)) x := by
  unfold pw
  rw [Fin.prod_univ_castSucc]
  have h0 : (Fin.snoc s x : Fin (n + 2) → S) 0 = s 0 := by
    have : (0 : Fin (n + 2)) = Fin.castSucc 0 := rfl
    rw [this, Fin.snoc_castSucc]
  rw [h0]
  simp only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
  have : ∀ j : Fin n, (Fin.snoc s x : Fin (n + 2) → S) (Fin.succ (Fin.castSucc j)) = s (Fin.succ j) := by
    intro j
    rw [← Fin.castSucc_fin_succ, Fin.snoc_castSucc]
  simp only [this]
  ring

theorem pw_sum {μ : S → ℝ} {T : Matrix S S ℝ} (hμ : IsProbVec μ) (hT : IsStochastic T) (n : ℕ) :
    ∑ s, pw μ T n s = 1 := by
  induction n with
  | zero =>
    rw [← hμ.2]
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) S) _ _ (fun s => ?_)
    simp [pw]
  | succ n ih =>
    rw [sum_split]
    simp_rw [pw_snoc, ← Finset.mul_sum, hT.2, mul_one]
    exact ih

/-- The path law of the first `N` states. -/
noncomputable def W (μ : S → ℝ) (T : Matrix S S ℝ) (N : ℕ) (s : Fin N → S) : ℝ :=
  (if h : 0 < N then μ (s ⟨0, h⟩) else 1) *
    ∏ i : Fin N, if h : (i : ℕ) + 1 < N then T (s i) (s ⟨i + 1, h⟩) else 1

theorem W_nonneg {μ : S → ℝ} {T : Matrix S S ℝ} (hμ : IsProbVec μ) (hT : IsStochastic T) (N : ℕ)
    (s : Fin N → S) : 0 ≤ W μ T N s := by
  unfold W
  refine mul_nonneg ?_ (Finset.prod_nonneg fun i _ => ?_)
  · split_ifs
    · exact hμ.1 _
    · exact zero_le_one
  · split_ifs
    · exact hT.1 _ _
    · exact zero_le_one

theorem W_sum {μ : S → ℝ} {T : Matrix S S ℝ} (hμ : IsProbVec μ) (hT : IsStochastic T) (N : ℕ) :
    ∑ s, W μ T N s = 1 := by
  cases N with
  | zero => simp [W]
  | succ n =>
    simp_rw [W, weight_eq]
    exact pw_sum hμ hT n

lemma bernPmf_nonneg (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (b : Bool) : 0 ≤ bernPmf a b := by
  cases b <;> simp [bernPmf] <;> linarith

lemma bernWeight_nonneg (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {N : ℕ} (ζ : Fin N → Bool) :
    0 ≤ bernWeight a ζ :=
  Finset.prod_nonneg fun i _ => bernPmf_nonneg a ha0 ha1 _

lemma bern_sum_one (a : ℝ) {N : ℕ} : ∑ ζ : Fin N → Bool, bernWeight a ζ = 1 := by
  unfold bernWeight
  rw [← Fintype.prod_sum (fun (_ : Fin N) (b : Bool) => bernPmf a b)]
  simp [Fintype.sum_bool, bernPmf]

/-- The trajectory weight of the A/A Markov experiment factorizes. -/
theorem traj_eq (P : Matrix S S ℝ) (g : S → ℝ) (a : ℝ) (μ : S → ℝ) (N : ℕ)
    (ω : MarkovAB.Outcome S N) :
    (MarkovAB.ofAA P g).trajWeight a μ N ω = bernWeight a ω.2 * W μ P N ω.1 := by
  unfold MarkovAB.trajWeight W
  have : ∀ z : Bool, (MarkovAB.ofAA P g).Pz z = P := by
    intro z; cases z <;> rfl
  simp only [this]
  ring

theorem traj_nonneg {P : Matrix S S ℝ} (hP : IsStochastic P) (g : S → ℝ) {a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) {μ : S → ℝ} (hμ : IsProbVec μ) (N : ℕ) (ω : MarkovAB.Outcome S N) :
    0 ≤ (MarkovAB.ofAA P g).trajWeight a μ N ω := by
  rw [traj_eq]
  exact mul_nonneg (bernWeight_nonneg a ha0 ha1 _) (W_nonneg hμ hP N _)

theorem traj_sum {P : Matrix S S ℝ} (hP : IsStochastic P) (g : S → ℝ) (a : ℝ)
    {μ : S → ℝ} (hμ : IsProbVec μ) (N : ℕ) :
    ∑ ω, (MarkovAB.ofAA P g).trajWeight a μ N ω = 1 := by
  simp_rw [traj_eq]
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.sum_mul, bern_sum_one, one_mul]
  exact W_sum hμ hP N

/-! ### Transport along the swap `(x, Z) ↔ (Z, x)` -/

variable {Γ : ℕ → Type*} [∀ N, Fintype (Γ N)]

theorem convInLaw_swap (w : ∀ N, (Fin N → Bool) × Γ N → ℝ)
    (F : ∀ N, (Fin N → Bool) × Γ N → ℝ) (μ : Measure ℝ)
    (H : ConvInLaw (Ω := fun N => (Fin N → Bool) × Γ N) w F μ) :
    ConvInLaw (Ω := fun N => Γ N × (Fin N → Bool)) (fun N ω => w N (ω.2, ω.1))
      (fun N ω => F N (ω.2, ω.1)) μ := by
  intro h
  have := H h
  refine this.congr fun N => ?_
  exact ((Equiv.prodComm (Γ N) (Fin N → Bool)).sum_comp
    (fun ω => w N ω * h (F N ω))).symm

theorem convInProb_swap (w : ∀ N, (Fin N → Bool) × Γ N → ℝ)
    (F : ∀ N, (Fin N → Bool) × Γ N → ℝ) (c : ℝ)
    (H : ConvInProb (Ω := fun N => (Fin N → Bool) × Γ N) w F c) :
    ConvInProb (Ω := fun N => Γ N × (Fin N → Bool)) (fun N ω => w N (ω.2, ω.1))
      (fun N ω => F N (ω.2, ω.1)) c := by
  intro ε hε
  have := H ε hε
  refine this.congr fun N => ?_
  unfold probOf
  exact ((Equiv.prodComm (Γ N) (Fin N → Bool)).sum_comp
    (fun ω => if ε < |F N ω - c| then w N ω else 0)).symm

/-- `V = s − m²`. -/
theorem V_eq [Nonempty S] (P : Matrix S S ℝ) (g : S → ℝ) (hφ : ∑ x, stationaryDist P x = 1) :
    aaMarkovV P g = (∑ x, stationaryDist P x * g x ^ 2) - (∑ x, stationaryDist P x * g x) ^ 2 := by
  unfold aaMarkovV
  set m := ∑ x, stationaryDist P x * g x
  have : ∀ x, stationaryDist P x * (g x - m) ^ 2 =
      stationaryDist P x * g x ^ 2 - 2 * m * (stationaryDist P x * g x) + m ^ 2 * stationaryDist P x := by
    intro x; ring
  simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hφ]
  ring

theorem main [Nonempty S] (P : Matrix S S ℝ) (g : S → ℝ)
    (hP : IsStochastic P) (hirr : IsIrreducible P) (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (μ : S → ℝ) (hμ : IsProbVec μ) :
    ConvInLaw (Ω := fun N => MarkovAB.Outcome S N) (fun N => (MarkovAB.ofAA P g).trajWeight a μ N)
      (fun N ω => Real.sqrt N * (MarkovAB.ofAA P g).gte ω)
      (gaussianReal 0 ((1 / a + 1 / (1 - a)) * aaMarkovV P g).toNNReal) ∧
    ConvInProb (Ω := fun N => MarkovAB.Outcome S N) (fun N => (MarkovAB.ofAA P g).trajWeight a μ N)
      (fun N ω => (N : ℝ) * (MarkovAB.ofAA P g).var ω) ((1 / a + 1 / (1 - a)) * aaMarkovV P g) ∧
    (0 < aaMarkovV P g →
      ConvInLaw (Ω := fun N => MarkovAB.Outcome S N)
        (fun N => (MarkovAB.ofAA P g).trajWeight a μ N)
        (fun _ ω => (MarkovAB.ofAA P g).tstat ω) (gaussianReal 0 1)) := by
  obtain ⟨hstat, -, hm⟩ := fmc_lln_irred P hP hirr μ hμ g
  obtain ⟨-, -, hs⟩ := fmc_lln_irred P hP hirr μ hμ (fun x => g x ^ 2)
  set m := ∑ x, stationaryDist P x * g x
  set s := ∑ x, stationaryDist P x * g x ^ 2
  have hV : aaMarkovV P g = s - m ^ 2 := V_eq P g hstat.2.1
  have hfac : (1 / a + 1 / (1 - a)) * aaMarkovV P g = (s - m ^ 2) / (a * (1 - a)) := by
    have h1 : a ≠ 0 := ha0.ne'
    have h2 : 1 - a ≠ 0 := by linarith
    rw [hV]; field_simp; ring
  have hW0 : ∀ N γ, 0 ≤ W μ P N γ := fun N γ => W_nonneg hμ hP N γ
  have hW1 : ∀ N, ∑ γ, W μ P N γ = 1 := fun N => W_sum hμ hP N
  have hB : ∀ N (γ : Fin N → S) i, |g (γ i)| ≤ ∑ x, |g x| := fun N γ i =>
    Finset.single_le_sum (f := fun x => |g x|) (fun x _ => abs_nonneg _) (Finset.mem_univ _)
  obtain ⟨c1, c2, c3⟩ := t42_aa_clt (Γ := fun N => Fin N → S) (W μ P) hW0 hW1
    (fun N γ i => g (γ i)) (∑ x, |g x|) hB m s hm hs a ha0 ha1
  have hw : (fun N => (MarkovAB.ofAA P g).trajWeight a μ N) =
      fun N (ω : (Fin N → S) × (Fin N → Bool)) => bernWeight a ω.2 * W μ P N ω.1 := by
    funext N ω; exact traj_eq P g a μ N ω
  rw [hw, hfac]
  refine ⟨?_, ?_, ?_⟩
  · exact convInLaw_swap (Γ := fun N => Fin N → S)
      (fun N ω => bernWeight a ω.1 * W μ P N ω.2)
      (fun N ω => Real.sqrt N * gteHat ω.1 (fun i => g (ω.2 i))) _ c1
  · exact convInProb_swap (Γ := fun N => Fin N → S)
      (fun N ω => bernWeight a ω.1 * W μ P N ω.2)
      (fun N ω => (N : ℝ) * varHat ω.1 (fun i => g (ω.2 i))) _ c2
  · intro hpos
    rw [hV] at hpos
    exact convInLaw_swap (Γ := fun N => Fin N → S)
      (fun N ω => bernWeight a ω.1 * W μ P N ω.2)
      (fun _ ω => tStat ω.1 (fun i => g (ω.2 i))) _ (c3 hpos)

end A3p

open InterferenceDecision

theorem solution {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S] (P : Matrix S S ℝ) (g : S → ℝ)
    (hP : IsStochastic P) (hirr : IsIrreducible P) (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (μ : S → ℝ) (hμ : IsProbVec μ) :
    ConvInLaw (Ω := fun N => MarkovAB.Outcome S N) (fun N => (MarkovAB.ofAA P g).trajWeight a μ N)
      (fun N ω => Real.sqrt N * (MarkovAB.ofAA P g).gte ω)
      (gaussianReal 0 ((1 / a + 1 / (1 - a)) * aaMarkovV P g).toNNReal) ∧
    ConvInProb (Ω := fun N => MarkovAB.Outcome S N) (fun N => (MarkovAB.ofAA P g).trajWeight a μ N)
      (fun N ω => (N : ℝ) * (MarkovAB.ofAA P g).var ω) ((1 / a + 1 / (1 - a)) * aaMarkovV P g) ∧
    (0 < aaMarkovV P g →
      ConvInLaw (Ω := fun N => MarkovAB.Outcome S N)
        (fun N => (MarkovAB.ofAA P g).trajWeight a μ N)
        (fun _ ω => (MarkovAB.ofAA P g).tstat ω) (gaussianReal 0 1)) :=
  A3p.main P g hP hirr a ha0 ha1 μ hμ
