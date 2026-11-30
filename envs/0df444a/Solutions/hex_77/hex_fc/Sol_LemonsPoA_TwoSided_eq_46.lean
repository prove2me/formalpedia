-- Prove2me | solution 1 for LemonsPoA.TwoSided.eq_46
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-11-27T19:08:39.553807+00:00
-- url     : https://prove2.me/submissions/bbd2a89a-53db-475b-b38c-b774ad4f7266

import Mathlib
import Definitions.hex_18.hex_83.Def_LemonsPoA_TwoSided_Market
import Definitions.hex_a2.hex_4f.Def_LemonsPoA_TwoSided_Regular

open LemonsPoA LemonsPoA.TwoSided

/-! §5.2, Eq. (46): `π⁻ ≤ Pr[Σ_S = σ⁻]` and `π⁻ π⁺ ≤ Pr[Σ_S = σ⁻, Σ_B = σ⁺]`.
Part 1 sums the pointwise bound `π⁻ Pr[Σ_B = b] ≤ Pr[Σ_S = σ⁻, Σ_B = b]` over `b` and uses
`∑_b Pr[Σ_B = b] = 1`; part 2 uses part 1 to get `0 < Pr[Σ_S = σ⁻]`, then Definition 5.2 item 3. -/

variable {Θ : Type*} [MeasurableSpace Θ] {SS SB : Type*} [Fintype SS] [Fintype SB]

namespace P2MHole01_0448bb0a
universe u_3 u_2 u_1
theorem solution {Θ : Type u_1} [inst : MeasurableSpace Θ] {SS : Type u_2} {SB : Type u_3}
  [inst_1 : Fintype SS] [inst_2 : Fintype SB] (M : Market Θ SS SB) : ∑ b : SB, M.probB b = (1 : ℝ) := by
  -- Each column of F is a finite measure, hence `F a b univ < ⊤`, so its `toReal` is honest.
  have h_fin (a : SS) (b : SB) : M.F a b Set.univ < ⊤ := (M.isFiniteMeasure_F a b).measure_univ_lt_top
  have h_ne (a : SS) (b : SB) : M.F a b Set.univ ≠ ⊤ := h_fin a b |>.ne
  -- The inner sum `∑ b, F a b univ` is still not `⊤` (sum of a finite family of non-`⊤` values).
  have h_row (a : SS) : (∑ b : SB, M.F a b Set.univ) ≠ ⊤ := by
    have hrow (b : SB) : M.F a b Set.univ ≠ ⊤ := h_ne a b
    exact ENNReal.sum_ne_top.2 fun b _ => hrow b
  -- Convert each row sum: `(∑ b, F a b univ).toReal = ∑ b, (F a b univ).toReal`.
  have h_toReal_row (a : SS) : (∑ b : SB, M.F a b Set.univ).toReal = ∑ b : SB, (M.F a b Set.univ).toReal := by
    rw [ENNReal.toReal_sum (fun b _ => h_ne a b)]
  -- The full double sum of the masses is 1 (hypothesis of the market).
  have hsum : (∑ a : SS, ∑ b : SB, M.F a b Set.univ : ENNReal) = 1 := M.total_mass
  -- Now convert the whole double sum.
  simp only [Market.probB, Market.jointProb]
  rw [Finset.sum_comm]
  -- ∑ a, ∑ b, (F a b univ).toReal = 1
  -- Push toReal over each row:
  have h_rows : (∑ a : SS, ∑ b : SB, (M.F a b Set.univ).toReal) = ∑ a : SS, (∑ b : SB, M.F a b Set.univ).toReal := by
    rw [Finset.sum_congr rfl (fun a _ => h_toReal_row a |>.symm)]
  rw [h_rows]
  -- ∑ a, (row a).toReal = 1; push toReal over the outer sum:
  have h_toReal_col : (∑ a : SS, ∑ b : SB, M.F a b Set.univ).toReal =
      ∑ a : SS, (∑ b : SB, M.F a b Set.univ).toReal := by
    rw [ENNReal.toReal_sum (fun a _ => h_row a)]
  rw [← h_toReal_col, hsum, ENNReal.toReal_one]
end P2MHole01_0448bb0a

/-- `∑_{b : SB} Pr[Σ_B = b] = 1` (Definition `Market.total_mass`: the finite masses
`F a b univ` sum to `1`, and `toReal` pushes through the finite sums). -/
lemma probB_sum_one (M : Market Θ SS SB) : (∑ b : SB, M.probB b : ℝ) = 1 := by
  (first | exact P2MHole01_0448bb0a.solution M | (apply P2MHole01_0448bb0a.solution <;> assumption))

namespace P2MHole02_7f75fe29
universe u_3 u_2 u_1
theorem solution {Θ : Type u_1} [inst : MeasurableSpace Θ] {SS : Type u_2} {SB : Type u_3}
  [inst_1 : Fintype SS] [inst_2 : Fintype SB] (M : Market Θ SS SB) (σm : SS) (πm : ℝ) (σp : SB) (πp ρ : ℝ)
  (hreg : M.Regular σm σp πm πp ρ) (b : SB) : πm * M.probB b ≤ M.jointProb σm b := by
  have hpos : 0 ≤ M.jointProb σm b := by
    show 0 ≤ (M.F σm b Set.univ).toReal
    exact ENNReal.toReal_nonneg
  by_cases hb : 0 < M.probB b
  · have hc : M.condS σm b = M.jointProb σm b / M.probB b := rfl
    have hr := hreg.rarity_pess b hb
    rw [hc] at hr
    exact (le_div_iff₀ hb).mp hr
  · have hb' : M.probB b ≤ 0 := not_lt.mp hb
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hreg.πm_pos) hb') hpos
end P2MHole02_7f75fe29

-- riskiest
/-- Pointwise pessimism (Def. 5.2 item 2 with `Pr[A ∩ B] = Pr[A | B] Pr[B]`): for every buyer
signal `b`, `π⁻ · Pr[Σ_B = b] ≤ Pr[Σ_S = σm, Σ_B = b]` — via `condS` when `Pr[Σ_B = b] > 0`,
trivially `0 ≤ 0` when it is `0` (each `jointProb` is a `toReal` of a finite measure, hence `≥ 0`). -/
lemma pointwise_pess (M : Market Θ SS SB) (σm : SS) (πm : ℝ) (σp : SB) (πp ρ : ℝ)
    (hreg : M.Regular σm σp πm πp ρ) (b : SB) :
    πm * M.probB b ≤ M.jointProb σm b := by
  (first | exact P2MHole02_7f75fe29.solution M σm πm σp πp ρ hreg b | (apply P2MHole02_7f75fe29.solution <;> assumption))

/-- `Pr[Σ_S = a] > 0` ⇒ `condB(a, b) · Pr[Σ_S = a] = Pr[Σ_S = a, Σ_B = b]`. -/
lemma condB_mul_probS (M : Market Θ SS SB) (a : SS) (b : SB) (h0 : 0 < M.probS a) :
    M.condB a b * M.probS a = M.jointProb a b := by
  rw [Market.condB, div_mul_cancel₀ _ (ne_of_gt h0)]

/-! ## The theorem. -/
theorem solution {Θ : Type*} [MeasurableSpace Θ] {SS SB : Type*} [Fintype SS] [Fintype SB]
    (M : Market Θ SS SB) (hnews : M.NewsOrdered)
    (σm : SS) (σp : SB) (hσm : M.IsPessimistic σm) (hσp : M.IsOptimistic σp)
    (πm πp ρ : ℝ) (hreg : M.Regular σm σp πm πp ρ) :
    πm ≤ M.probS σm ∧ πm * πp ≤ M.jointProb σm σp := by
  have h1 : πm ≤ M.probS σm := by
    calc (πm : ℝ) = πm * 1 := (mul_one πm).symm
      _ = πm * ∑ b : SB, M.probB b := by rw [probB_sum_one M]
      _ = ∑ b : SB, πm * M.probB b := by rw [Finset.mul_sum]
      _ ≤ ∑ b : SB, M.jointProb σm b := Finset.sum_le_sum fun b _ => pointwise_pess M σm πm σp πp ρ hreg b
      _ = M.probS σm := by rw [Market.probS]
  have hpS : 0 < M.probS σm := by linarith [hreg.πm_pos, h1]
  have hpp : πp ≤ M.condB σm σp := hreg.rarity_opt σm hpS
  refine ⟨h1, ?_⟩
  calc (πm * πp : ℝ) ≤ M.probS σm * πp :=
      mul_le_mul_of_nonneg_right h1 (le_of_lt hreg.πp_pos)
    _ ≤ M.probS σm * M.condB σm σp := mul_le_mul_of_nonneg_left hpp hpS.le
    _ = M.jointProb σm σp := by rw [mul_comm, condB_mul_probS M σm σp hpS]
