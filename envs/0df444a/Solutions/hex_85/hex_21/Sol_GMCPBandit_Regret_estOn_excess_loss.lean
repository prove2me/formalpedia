-- Prove2me | solution 1 for GMCPBandit.Regret.estOn_excess_loss
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T09:22:17.972184+00:00
-- url     : https://prove2.me/submissions/5a38adde-6a57-4247-bc60-be75592c40a8

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

private lemma bi_reindex (S : Finset ℕ) (f : ℕ → ℝ) :
    ∑ j : Fin S.card, f (S.orderEmbOfFin rfl j) = ∑ s ∈ S, f s := by
  conv_rhs => rw [← S.map_orderEmbOfFin_univ rfl]
  rw [Finset.sum_map]
  rfl

end GMCPBandit.Regret

open GMCPBandit.Regret

theorem solution {d : ℕ} (g : ℝ → ℝ → ℝ) (Rmax b : ℝ) (sel : WLSelector d)
    (hsel : IsWLSelector g Rmax b sel) (lam a : ℝ) (hlam : 0 ≤ lam) (ha : 0 < a)
    (S : Finset ℕ) (hS : S.Nonempty) (x : ℕ → Fin d → ℝ) (y : ℕ → ℝ)
    (hy : ∀ s ∈ S, y s ∈ Set.Icc (-Rmax) Rmax) (β0 : Fin d → ℝ) (hβ0 : l1 β0 ≤ b) :
    l1 (estOn sel lam a S x y) ≤ b ∧
      ∑ s ∈ S, negLogDens g (y s) (x s ⬝ᵥ estOn sel lam a S x y) -
        ∑ s ∈ S, negLogDens g (y s) (x s ⬝ᵥ β0) ≤ S.card * (lam * l1 β0) := by
  classical
  have hne : S ≠ ∅ := hS.ne_empty
  set n := S.card with hn
  have hn1 : 1 ≤ n := Finset.card_pos.mpr hS
  set D : Fin n → (Fin d → ℝ) × ℝ :=
    fun i => (x (S.orderEmbOfFin rfl i), y (S.orderEmbOfFin rfl i)) with hD
  have hDy : ∀ j, (D j).2 ∈ Set.Icc (-Rmax) Rmax := fun j => hy _ (S.orderEmbOfFin_mem rfl j)
  set β1 := sel n D (fun _ => lam) with hβ1
  set w : Fin d → ℝ := fun j => if β1 j ≠ 0 then mcpDeriv lam a |β1 j| else lam with hw
  have hw0 : ∀ j, 0 ≤ w j := by
    intro j; simp only [hw]; split_ifs
    · exact le_max_left _ _
    · exact hlam
  have hwl : ∀ j, w j ≤ lam := by
    intro j; simp only [hw]; split_ifs
    · exact max_le hlam (by have : 0 ≤ |β1 j| / a := by positivity
                            linarith)
    · exact le_rfl
  have hest : estOn sel lam a S x y = sel n D w := by
    unfold estOn; rw [if_neg hne]; rfl
  obtain ⟨hmem, hopt⟩ := hsel.1 n hn1 D hDy w hw0
  rw [hest]
  refine ⟨hmem, ?_⟩
  have h := hopt β0 hβ0
  unfold wlObjective at h
  have hsum : ∀ β' : Fin d → ℝ, ∑ j, negLogDens g (D j).2 ((D j).1 ⬝ᵥ β') =
      ∑ s ∈ S, negLogDens g (y s) (x s ⬝ᵥ β') := fun β' =>
    bi_reindex S (fun s => negLogDens g (y s) (x s ⬝ᵥ β'))
  rw [hsum, hsum] at h
  have hpen0 : 0 ≤ ∑ i, w i * |sel n D w i| :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (abs_nonneg _)
  have hpen : ∑ i, w i * |β0 i| ≤ lam * l1 β0 := by
    unfold l1; rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hwl i) (abs_nonneg _)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have key : (∑ s ∈ S, negLogDens g (y s) (x s ⬝ᵥ sel n D w) -
      ∑ s ∈ S, negLogDens g (y s) (x s ⬝ᵥ β0)) / n ≤ lam * l1 β0 := by
    rw [sub_div]; linarith
  rw [div_le_iff₀ hnpos] at key
  linarith

