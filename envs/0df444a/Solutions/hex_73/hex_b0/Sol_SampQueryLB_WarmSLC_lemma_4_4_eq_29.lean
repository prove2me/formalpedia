-- Prove2me | solution 1 for SampQueryLB.WarmSLC.lemma_4_4_eq_29
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-04T16:35:26.730064+00:00
-- url     : https://prove2.me/submissions/e2b10bba-7f44-4c2a-a934-f94171cffdf2

import Mathlib
import Definitions.hex_83.hex_a6.Def_LogConcaveQuery
import Definitions.hex_06.hex_46.Def_SampQueryLB_WarmSLC_Model
import Definitions.hex_76.hex_ce.Def_SampQueryLB_WarmSLC_HardFamily

open MeasureTheory OAI.LogConcaveSampling ProbabilityTheory Filter
open scoped ENNReal ContDiff RealInnerProductSpace Topology
namespace SampQueryLB.WarmSLC.Eq29Aux
open SampQueryLB.WarmSLC

/-- Position of slot `r`: if `Σ_{l<j} K^l ≤ r < Σ_{l<j+1} K^l` then `slotLevel K r = j`. -/
theorem slotLevel_eq (K : ℕ) (hK : 1 ≤ K) (r j : ℕ)
    (h1 : ∑ l ∈ Finset.range j, K ^ l ≤ r) (h2 : r < ∑ l ∈ Finset.range (j + 1), K ^ l) :
    slotLevel K r = j := by
  have hT : ∀ k, k ≤ ∑ l ∈ Finset.range k, K ^ l := by
    intro k
    calc k = ∑ _l ∈ Finset.range k, 1 := by simp
      _ ≤ ∑ l ∈ Finset.range k, K ^ l := Finset.sum_le_sum fun l _ => Nat.one_le_pow _ _ hK
  have hmono : ∀ a b, a ≤ b → ∑ l ∈ Finset.range a, K ^ l ≤ ∑ l ∈ Finset.range b, K ^ l := by
    intro a b hab
    exact Finset.sum_le_sum_of_subset (Finset.range_mono hab)
  unfold slotLevel
  have : (Finset.range (r + 1)).filter (fun k => ∑ l ∈ Finset.range (k + 1), K ^ l ≤ r) =
      Finset.range j := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, hk⟩
      by_contra hkj
      have := hmono (j + 1) (k + 1) (by omega)
      omega
    · intro hkj
      have h3 := hmono (k + 1) j (by omega)
      have h4 := hT (k + 1)
      exact ⟨by omega, by omega⟩
  rw [this, Finset.card_range]

/-- Grouping the slots of one copy of `ψ_i` by level. -/
theorem prod_slots (K : ℕ) (hK : 1 ≤ K) (F : ℕ → ℝ) (H : ℕ) :
    ∏ r ∈ Finset.range (∑ k ∈ Finset.range (H + 1), K ^ k), F (slotLevel K r) =
      ∏ k ∈ Finset.range (H + 1), F k ^ (K ^ k) := by
  induction H with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, Finset.prod_singleton,
      pow_one]
    rw [slotLevel_eq K hK 0 0 (by simp) (by simp)]
  | succ H ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_add, ih, Finset.prod_range_succ _ (H + 1)]
    congr 1
    rw [Finset.prod_congr rfl (g := fun _ => F (H + 1))]
    · simp
    · intro x hx
      rw [Finset.mem_range] at hx
      rw [slotLevel_eq K hK _ (H + 1) (by omega) (by rw [Finset.sum_range_succ _ (H + 1)]; omega)]

theorem KK_pos (n : ℕ) : 1 ≤ KK n := by
  unfold KK QQ
  exact Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by norm_num))

theorem inner_dir {n : ℕ} (x y : Point (dn n)) (k : Lvl n) :
    ⟪dir x k, dir y k⟫ = ⟪blk x k, blk y k⟫ / (‖blk x k‖ * ‖blk y k‖) := by
  unfold dir
  rw [real_inner_smul_left, real_inner_smul_right, div_eq_mul_inv, mul_inv]
  ring

end SampQueryLB.WarmSLC.Eq29Aux

open SampQueryLB.WarmSLC SampQueryLB.WarmSLC.Eq29Aux in
theorem solution (n : ℕ) (i : Lvl n) (p : Deg n) (x y : Point (dn n)) :
    ⟪feat i p x, feat i p y⟫ =
      (n : ℝ) * aa n i p ^ 2 * Ccut i x * Ccut i y * Tcorr i x y ^ p.1 := by
  classical
  -- the inner product of two directions along slot `r`
  set g : ℕ → ℝ := fun j =>
    ⟪extendDirs (dir x) ((i : ℕ) + j), extendDirs (dir y) ((i : ℕ) + j)⟫ with hg
  -- step 1: the sum over the block `(i, p)`
  have h1 : ⟪feat i p x, feat i p y⟫ =
      (n : ℝ) * aa n i p ^ 2 * Ccut i x * Ccut i y *
        ∑ ι : Fin (p.1 * S n i) → Fin n, tensorPow i p.1 (dir x) ι * tensorPow i p.1 (dir y) ι := by
    rw [PiLp.inner_apply, Fintype.sum_sigma, Fintype.sum_eq_single (i, p)]
    · simp only [feat, if_true, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ι _ => ?_
      have hn : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
      simp only [RCLike.inner_apply, conj_trivial]
      linear_combination (aa n i p ^ 2 * Ccut i x * Ccut i y *
        tensorPow i p.1 (dir x) ι * tensorPow i p.1 (dir y) ι) * hn
    · intro ip hip
      simp [feat, hip]
  -- step 2: sum of products = product of sums
  have h2 : ∑ ι : Fin (p.1 * S n i) → Fin n, tensorPow i p.1 (dir x) ι * tensorPow i p.1 (dir y) ι =
      ∏ m : Fin (p.1 * S n i), g (slotLevel (KK n) ((m : ℕ) % S n i)) := by
    simp only [tensorPow, ← Finset.prod_mul_distrib]
    have key := Finset.prod_univ_sum (fun _ => Finset.univ)
      (fun (m : Fin (p.1 * S n i)) (a : Fin n) =>
        extendDirs (dir x) ((i : ℕ) + slotLevel (KK n) ((m : ℕ) % S n i)) a *
          extendDirs (dir y) ((i : ℕ) + slotLevel (KK n) ((m : ℕ) % S n i)) a)
    rw [Fintype.piFinset_univ] at key
    rw [← key]
    · refine Finset.prod_congr rfl fun m _ => ?_
      simp only [hg]
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [mul_comm]
  -- step 3: `p` copies
  have h3 : ∏ m : Fin (p.1 * S n i), g (slotLevel (KK n) ((m : ℕ) % S n i)) =
      (∏ r : Fin (S n i), g (slotLevel (KK n) (r : ℕ))) ^ p.1 := by
    rw [← Fintype.prod_equiv finProdFinEquiv
      (fun ab : Fin p.1 × Fin (S n i) => g (slotLevel (KK n) (ab.2 : ℕ))) _
      (fun ab => by
        simp only [finProdFinEquiv_apply_val]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ab.2.2])]
    rw [Fintype.prod_prod_type]
    simp
  -- step 4: group the slots by level
  have h4 : ∏ r : Fin (S n i), g (slotLevel (KK n) (r : ℕ)) = Tcorr i x y := by
    rw [Fin.prod_univ_eq_prod_range (fun r => g (slotLevel (KK n) r)) (S n i)]
    unfold S
    rw [prod_slots (KK n) (KK_pos n) g, Tcorr]
    refine Finset.prod_nbij' (fun j => if h : (i : ℕ) + j < hh n + 1 then ⟨(i : ℕ) + j, h⟩ else i)
      (fun k => (k : ℕ) - i) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      have : (i : ℕ) + j < hh n + 1 := by have := i.2; omega
      rw [dif_pos this]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_iff_val_le_val.mpr (Nat.le_add_right _ _)⟩
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val] at hk
      rw [Finset.mem_range]
      have := k.2
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      have : (i : ℕ) + j < hh n + 1 := by have := i.2; omega
      simp [this]
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val] at hk
      have h : (i : ℕ) + ((k : ℕ) - i) < hh n + 1 := by have := k.2; omega
      rw [dif_pos h]
      exact Fin.ext (Nat.add_sub_cancel' hk)
    · intro j hj
      rw [Finset.mem_range] at hj
      have h : (i : ℕ) + j < hh n + 1 := by have := i.2; omega
      rw [dif_pos h]
      simp only [hg, extendDirs, dif_pos h, inner_dir, Nat.add_sub_cancel_left]
  rw [h1, h2, h3, h4]

