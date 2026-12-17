-- Prove2me | solution 1 for PGLandscape.Regularized.cost_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-17T19:19:16.048179+00:00
-- url     : https://prove2.me/submissions/64df10e8-cfcd-4dbb-a7bc-f65c2e3b7bee

import Mathlib
import Definitions.hex_33.hex_de.Def_FoundationsML_ReinforcementLearning_IsTransitionKernel
import Definitions.hex_17.hex_46.Def_FoundationsML_ReinforcementLearning_IsPolicy
import Definitions.hex_de.hex_fc.Def_FoundationsML_ReinforcementLearning_PolicyValue
import Definitions.hex_83.hex_b8.Def_FoundationsML_ReinforcementLearning_QFunction
import Definitions.hex_18.hex_69.Def_PGLandscape_Regularized_Model
set_option autoImplicit false
open FoundationsML.ReinforcementLearning
open scoped ENNReal
namespace PGLandscape.Regularized

lemma occ_prop {S I : Type*} [Fintype S] [DecidableEq S] [Fintype I]
    (P : S → I → S → ℝ) (π : S → I → ℝ) (hπ : IsPolicy π) (hP : IsTransitionKernel P)
    (s0 : S) (t : ℕ) :
    (∀ s, 0 ≤ OccupationDist π P s0 t s) ∧ ∑ s, OccupationDist π P s0 t s = 1 := by
  have hIT : ∀ s s', 0 ≤ InducedTransition π P s s' := fun s s' =>
    Finset.sum_nonneg (fun a _ => mul_nonneg ((hπ s).1 a) ((hP s a).1 s'))
  have hITs : ∀ s, ∑ s', InducedTransition π P s s' = 1 := by
    intro s
    unfold InducedTransition
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (hP s _).2, mul_one]
    exact (hπ s).2
  induction t with
  | zero =>
    refine ⟨fun s => by simp only [OccupationDist]; split_ifs <;> norm_num, ?_⟩
    simp [OccupationDist]
  | succ t ih =>
    refine ⟨fun s' => ?_, ?_⟩
    · simp only [OccupationDist]
      exact Finset.sum_nonneg (fun s _ => mul_nonneg (ih.1 s) (hIT s s'))
    · simp only [OccupationDist]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hITs, mul_one]
      exact ih.2

lemma occ_le_one {S I : Type*} [Fintype S] [DecidableEq S] [Fintype I]
    (P : S → I → S → ℝ) (π : S → I → ℝ) (hπ : IsPolicy π) (hP : IsTransitionKernel P)
    (s0 : S) (t : ℕ) (s : S) : OccupationDist π P s0 t s ≤ 1 := by
  have h := occ_prop P π hπ hP s0 t
  rw [← h.2]
  exact Finset.single_le_sum (f := fun s => OccupationDist π P s0 t s) (fun s _ => h.1 s)
    (Finset.mem_univ s)

lemma occ_summable {S I : Type*} [Fintype S] [DecidableEq S] [Fintype I]
    (P : S → I → S → ℝ) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (π : S → I → ℝ) (hπ : IsPolicy π)
    (hP : IsTransitionKernel P) (s0 s : S) :
    Summable (fun t : ℕ => γ ^ t * OccupationDist π P s0 t s) := by
  refine Summable.of_nonneg_of_le (fun t => mul_nonneg (pow_nonneg hγ0.le t)
    ((occ_prop P π hπ hP s0 t).1 s)) (fun t => ?_) (summable_geometric_of_lt_one hγ0.le hγ1)
  calc γ ^ t * OccupationDist π P s0 t s ≤ γ ^ t * 1 :=
        mul_le_mul_of_nonneg_left (occ_le_one P π hπ hP s0 t s) (pow_nonneg hγ0.le t)
    _ = γ ^ t := mul_one _


lemma stepA {S I : Type*} [Fintype S] [DecidableEq S] [Fintype I]
    (P : S → I → S → ℝ) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (π : S → I → ℝ) (hπ : IsPolicy π)
    (hP : IsTransitionKernel P) (a : S → ℝ≥0∞) (s : S) :
    ∑' t : ℕ, ENNReal.ofReal (γ ^ t) * ∑ s', ENNReal.ofReal (OccupationDist π P s t s') * a s' =
      ∑ s', ENNReal.ofReal (∑' t : ℕ, γ ^ t * OccupationDist π P s t s') * a s' := by
  have key : ∀ s', ENNReal.ofReal (∑' t : ℕ, γ ^ t * OccupationDist π P s t s') =
      ∑' t : ℕ, ENNReal.ofReal (γ ^ t) * ENNReal.ofReal (OccupationDist π P s t s') := by
    intro s'
    rw [ENNReal.ofReal_tsum_of_nonneg (fun t => mul_nonneg (pow_nonneg hγ0.le t)
      ((occ_prop P π hπ hP s t).1 s')) (occ_summable P γ hγ0 hγ1 π hπ hP s s')]
    exact tsum_congr (fun t => ENNReal.ofReal_mul (pow_nonneg hγ0.le t))
  simp_rw [key, ← ENNReal.tsum_mul_right, Finset.mul_sum]
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine Finset.sum_congr rfl (fun s' _ => tsum_congr (fun t => by ring))

lemma part1 {S I : Type*} [Fintype S] [DecidableEq S] [Fintype I]
    (P : S → I → S → ℝ) (gs : S → I → ℝ) (γ : ℝ) (ρ : S → ℝ) (lam : ℝ)
    (hM : IsRegMDP P gs γ ρ) (π : S → I → ℝ) (hπ : IsPolicy π) :
    regLoss P gs γ ρ lam π = ∑ s, ENNReal.ofReal (occFin P γ ρ π s) * regCost gs lam (π s) s := by
  obtain ⟨hP, hg, hγ0, hγ1, hρ, hρ1⟩ := hM
  unfold regLoss
  simp_rw [stepA P γ hγ0 hγ1 π hπ hP]
  have hT : ∀ s s', 0 ≤ ∑' t : ℕ, γ ^ t * OccupationDist π P s t s' := fun s s' =>
    tsum_nonneg (fun t => mul_nonneg (pow_nonneg hγ0.le t) ((occ_prop P π hπ hP s t).1 s'))
  have hocc : ∀ s', ENNReal.ofReal (occFin P γ ρ π s') =
      ENNReal.ofReal (1 - γ) * ∑ s, ENNReal.ofReal (ρ s) *
        ENNReal.ofReal (∑' t : ℕ, γ ^ t * OccupationDist π P s t s') := by
    intro s'
    unfold occFin
    rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_sum_of_nonneg
      (fun s _ => mul_nonneg (hρ s) (hT s s'))]
    simp_rw [ENNReal.ofReal_mul (hρ _)]
  simp_rw [hocc, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  refine Finset.sum_congr rfl (fun s' _ => ?_)
  ring


lemma loss0_eq {S I : Type*} [Fintype S] [DecidableEq S] [Fintype I]
    (P : S → I → S → ℝ) (gs : S → I → ℝ) (γ : ℝ) (ρ : S → ℝ)
    (hM : IsRegMDP P gs γ ρ) (π : S → I → ℝ) (hπ : IsPolicy π) :
    loss0 P gs γ ρ π = ∑ s', occFin P γ ρ π s' * ∑ i, π s' i * gs s' i := by
  obtain ⟨hP, hg, hγ0, hγ1, hρ, hρ1⟩ := hM
  have hPV : ∀ s, PolicyValue π P gs γ s =
      ∑ s', (∑' t : ℕ, γ ^ t * OccupationDist π P s t s') * ∑ i, π s' i * gs s' i := by
    intro s
    unfold PolicyValue InducedReward
    have : ∀ t : ℕ, γ ^ t * ∑ s', OccupationDist π P s t s' * ∑ i, π s' i * gs s' i =
        ∑ s', (γ ^ t * OccupationDist π P s t s') * ∑ i, π s' i * gs s' i := by
      intro t; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
    simp_rw [this]
    rw [Summable.tsum_finsetSum (fun s' _ => (occ_summable P γ hγ0 hγ1 π hπ hP s s').mul_right _)]
    exact Finset.sum_congr rfl (fun s' _ => tsum_mul_right)
  unfold loss0 occFin
  simp_rw [hPV, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun s' _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  refine Finset.sum_congr rfl (fun s _ => ?_)
  ring

theorem main {S I : Type*} [Fintype S] [DecidableEq S] [Fintype I]
    (P : S → I → S → ℝ) (gs : S → I → ℝ) (γ : ℝ) (ρ : S → ℝ) (lam : ℝ)
    (hM : IsRegMDP P gs γ ρ) (hlam : 0 ≤ lam) (π : S → I → ℝ) (hπ : IsPolicy π) :
    regLoss P gs γ ρ lam π = ∑ s, ENNReal.ofReal (occFin P γ ρ π s) * regCost gs lam (π s) s ∧
      regLoss P gs γ ρ lam π = ENNReal.ofReal (loss0 P gs γ ρ π) +
        ENNReal.ofReal lam * ∑ s, ENNReal.ofReal (occFin P γ ρ π s) * klUniform (π s) := by
  have h1 := part1 P gs γ ρ lam hM π hπ
  refine ⟨h1, ?_⟩
  obtain ⟨hP, hg, hγ0, hγ1, hρ, hρ1⟩ := hM
  have hT : ∀ s s', 0 ≤ ∑' t : ℕ, γ ^ t * OccupationDist π P s t s' := fun s s' =>
    tsum_nonneg (fun t => mul_nonneg (pow_nonneg hγ0.le t) ((occ_prop P π hπ hP s t).1 s'))
  have hocc : ∀ s', 0 ≤ occFin P γ ρ π s' := fun s' =>
    mul_nonneg (by linarith) (Finset.sum_nonneg (fun s _ => mul_nonneg (hρ s) (hT s s')))
  have hc : ∀ s', 0 ≤ ∑ i, π s' i * gs s' i := fun s' =>
    Finset.sum_nonneg (fun i _ => mul_nonneg ((hπ s').1 i) (hg s' i))
  have hl0 := loss0_eq P gs γ ρ ⟨hP, hg, hγ0, hγ1, hρ, hρ1⟩ π hπ
  rw [h1, hl0, ENNReal.ofReal_sum_of_nonneg (fun s' _ => mul_nonneg (hocc s') (hc s')),
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun s' _ => ?_)
  unfold regCost
  rw [ENNReal.ofReal_mul (hocc s'), mul_add]
  ring

end PGLandscape.Regularized

set_option maxHeartbeats 400000 in
theorem solution {S I : Type*} [Fintype S] [DecidableEq S] [Fintype I]
    (P : S → I → S → ℝ) (gs : S → I → ℝ) (γ : ℝ) (ρ : S → ℝ) (lam : ℝ)
    (hM : PGLandscape.Regularized.IsRegMDP P gs γ ρ) (hlam : 0 ≤ lam) (π : S → I → ℝ)
    (hπ : FoundationsML.ReinforcementLearning.IsPolicy π) :
    PGLandscape.Regularized.regLoss P gs γ ρ lam π = ∑ s, ENNReal.ofReal (PGLandscape.Regularized.occFin P γ ρ π s) * PGLandscape.Regularized.regCost gs lam (π s) s ∧
      PGLandscape.Regularized.regLoss P gs γ ρ lam π = ENNReal.ofReal (PGLandscape.Regularized.loss0 P gs γ ρ π) +
        ENNReal.ofReal lam * ∑ s, ENNReal.ofReal (PGLandscape.Regularized.occFin P γ ρ π s) * PGLandscape.Regularized.klUniform (π s) :=
  PGLandscape.Regularized.main P gs γ ρ lam hM hlam π hπ
