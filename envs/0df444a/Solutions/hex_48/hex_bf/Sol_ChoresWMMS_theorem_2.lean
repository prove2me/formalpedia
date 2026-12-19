-- Prove2me | solution 1 for ChoresWMMS.theorem_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:11:03.939309+00:00
-- url     : https://prove2.me/submissions/c7742fcf-8c58-4e64-8702-d1e42e8261c2
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_d9.hex_4e.Thm_ChoresWMMS_wmms_threshold_ptas_polytime
import Theorems.hex_db.hex_f3.Thm_ChoresWMMS_gap_lp_rounding_polytime
import Theorems.hex_4c.hex_92.Thm_ChoresWMMS_exists_twelve_wmms
import Theorems.hex_02.hex_8c.Thm_CookPvsNP_polyTimeComputable_comp

open Finset ChoresWMMS ChoresWMMS.RatInstance

namespace T2R

theorem wmms_nonneg {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : Instance N M) (hI : I.Valid) (i : N) : 0 ≤ WMMS I i := by
  unfold WMMS
  apply mul_nonneg (le_of_lt (hI.1 i))
  apply Finset.le_inf'
  intro A _
  unfold unfairness
  obtain ⟨j⟩ := (inferInstance : Nonempty N)
  refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ j))
  apply div_nonneg _ (le_of_lt (hI.1 j))
  unfold Instance.cost
  exact Finset.sum_nonneg fun e _ => hI.2 i e

theorem item_le_cost {N M : Type} [Fintype M] [DecidableEq N] (I : Instance N M) (hI : I.Valid)
    (A : M → N) (j : M) : I.v (A j) j ≤ I.cost (A j) (bundle A (A j)) := by
  unfold Instance.cost bundle
  exact Finset.single_le_sum (f := fun e => I.v (A j) e) (fun e _ => hI.2 _ e)
    (by simp)

theorem cost_eq_sum {N M : Type} [Fintype M] [DecidableEq N] (I : Instance N M) (A : M → N)
    (i : N) : ∑ j, I.v i j * (if A j = i then (1 : ℝ) else 0) = I.cost i (bundle A i) := by
  unfold Instance.cost bundle
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _; split_ifs <;> simp

end T2R

open T2R

theorem solution (ϵ : ℝ) (hϵ : 0 < ϵ) :
    ∃ F : List Bool → List Bool, CookPvsNP.PolyTimeComputable F ∧
      ∀ (I : RatInstance) (α : ℚ), I.toInstance.Valid → 1 ≤ α →
        (∃ A : Fin I.m → Fin (I.nPred + 1), IsApproxWMMS I.toInstance (α : ℝ) A) →
        ∃ A : Fin I.m → Fin (I.nPred + 1), F (I.code ++ encRat α) = allocationCode A ∧
          IsApproxWMMS I.toInstance (2 * (α : ℝ) + ϵ) A := by
  obtain ⟨P, hPpoly, hP⟩ := wmms_threshold_ptas_polytime 12 (ϵ / 24) (by norm_num)
    (by positivity)
  obtain ⟨R, hRpoly, hR⟩ := gap_lp_rounding_polytime
  refine ⟨R ∘ P, CookPvsNP.polyTimeComputable_comp P R hPpoly hRpoly, ?_⟩
  intro I α hI hα hex
  obtain ⟨T, hPT, hT⟩ := hP I α hI hα
  set c : ℚ := min α 12 with hc
  -- a `c`-WMMS allocation exists
  have hexc : ∃ A : Fin I.m → Fin (I.nPred + 1), IsApproxWMMS I.toInstance (c : ℝ) A := by
    by_cases hα12 : α ≤ 12
    · rw [hc, min_eq_left hα12]; exact hex
    · rw [hc, min_eq_right (le_of_lt (lt_of_not_ge hα12))]
      obtain ⟨A, hA⟩ := exists_twelve_wmms _ _ I.toInstance hI
      exact ⟨A, by exact_mod_cast hA⟩
  obtain ⟨B, hB⟩ := hexc
  -- the LP with thresholds `T` is feasible
  have hfeas : ∃ x : Fin (I.nPred + 1) → Fin I.m → ℝ, (∀ i j, 0 ≤ x i j) ∧
      (∀ j, ∑ i, x i j = 1) ∧ (∀ i j, 0 < x i j → (I.v i j : ℝ) ≤ T i) ∧
      (∀ i, ∑ j, (I.v i j : ℝ) * x i j ≤ T i) := by
    refine ⟨fun i j => if B j = i then 1 else 0, fun i j => by dsimp only; split_ifs <;> norm_num,
      fun j => by simp, fun i j hx => ?_, fun i => ?_⟩
    · have hij : B j = i := by by_contra h; simp [h] at hx
      subst hij
      have h1 := item_le_cost I.toInstance hI B j
      have h2 := hB (B j)
      have h3 := (hT (B j)).1
      exact le_trans (le_trans h1 h2) h3
    · have := cost_eq_sum I.toInstance B i
      simp only [RatInstance.toInstance] at this ⊢
      rw [this]
      exact le_trans (hB i) (hT i).1
  obtain ⟨A, hRA, hA⟩ := hR I T hI hfeas
  refine ⟨A, by rw [Function.comp_apply, hPT, hRA], fun i => ?_⟩
  have hW := wmms_nonneg I.toInstance hI i
  have hc1 : ((c : ℚ) : ℝ) ≤ α := by exact_mod_cast min_le_left α 12
  have hc2 : ((c : ℚ) : ℝ) ≤ 12 := by exact_mod_cast min_le_right α 12
  have hc0 : (0 : ℝ) ≤ ((c : ℚ) : ℝ) := by
    have : (0 : ℚ) ≤ c := le_min (by linarith) (by norm_num)
    exact_mod_cast this
  calc I.toInstance.cost i (bundle A i) ≤ 2 * T i := hA i
    _ ≤ 2 * (((c : ℚ) : ℝ) * (1 + ϵ / 24) * WMMS I.toInstance i) := by
        have := (hT i).2; linarith
    _ ≤ (2 * (α : ℝ) + ϵ) * WMMS I.toInstance i := by
        have e1 : 2 * (((c : ℚ) : ℝ) * (1 + ϵ / 24) * WMMS I.toInstance i) =
            2 * ((c : ℚ) : ℝ) * WMMS I.toInstance i +
              (((c : ℚ) : ℝ) / 12) * ϵ * WMMS I.toInstance i := by ring
        rw [e1]
        have h1 : 2 * ((c : ℚ) : ℝ) * WMMS I.toInstance i ≤ 2 * α * WMMS I.toInstance i :=
          mul_le_mul_of_nonneg_right (by linarith) hW
        have h2 : (((c : ℚ) : ℝ) / 12) * ϵ * WMMS I.toInstance i ≤ ϵ * WMMS I.toInstance i := by
          apply mul_le_mul_of_nonneg_right _ hW
          have : ((c : ℚ) : ℝ) / 12 ≤ 1 := by rw [div_le_one (by norm_num)]; exact hc2
          nlinarith
        nlinarith
