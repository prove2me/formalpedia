-- Prove2me | solution 1 for SearchNeutrality.ShortTerm.ns_price_order
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-12-05T23:58:15.499588+00:00
-- url     : https://prove2.me/submissions/58407e62-33f8-4e20-b019-436c1ec01779

import Mathlib
import Definitions.hex_5d.hex_4a.Def_SearchNeutrality_ShortTerm_Model

open SearchNeutrality SearchNeutrality.ShortTerm

/-! When `F` is prominent for all consumers, in the region `pF ≤ pT` the kinked demands are on
their flat branch (demand (1)–(2), p. 13): `D_F` is the constant prominent demand and `D_T` is the
non-prominent demand at price `pT`, so neither depends on the first price argument. Hence the
platform's profit is strictly increasing in `pF` there (`D_F > 0`), and an equilibrium cannot have
`pF < pT` (the platform would deviate to `pF := pT`). -/

namespace P2MHole01_028da17c
/-- The two-type sum: a sum over `CType` is the value on type `f` plus the value on type `t`. -/
theorem cty_sum_unfold (f : CType → ℝ) : (∑ k : CType, f k) = f .f + f .t := by
  change (Finset.univ : Finset CType).sum f = f .f + f .t
  rw [show (Finset.univ : Finset CType) = {CType.f, CType.t} from by
      ext x <;> cases x <;> simp]
  rw [Finset.sum_insert]
  · simp
  · simp

/-- When `pF ≤ pT`, the prominent product `F`'s per-type demand is its match probability. -/
theorem typeDemand_F_prom (ρH ρL pF pT : ℝ) (h : pF ≤ pT) (k : CType) :
    typeDemand ρH ρL pF pT k Product.F Product.F = matchProb ρH ρL k Product.F := by
  cases k
  case f =>
    have hne : ¬ pF > pT := by
      intro H
      linarith
    simp [typeDemand, promDemand, price, matchProb, Product.other, hne]
  case t =>
    have hne : ¬ pF > pT := by
      intro H
      linarith
    simp [typeDemand, promDemand, price, matchProb, Product.other, hne]

/-- Total demand for `F` under the all-prominent ranking, when `pF ≤ pT`: `α ρH + (1 − α) ρL`. -/
theorem demand_F_fPrimeAll_le (ρH ρL α pF pT : ℝ) (h : pF ≤ pT) :
    demand ρH ρL α fPrimeAll pF pT Product.F = α * ρH + (1 - α) * ρL := by
  dsimp [demand, fPrimeAll]
  simp [cty_sum_unfold, typeDemand_F_prom ρH ρL pF pT h, matchProb, mass]

theorem solution (ρH ρL α pF pT : ℝ) (hL : (0 : ℝ) < ρL) (hLH : ρL < ρH) (hα0 : (0 : ℝ) ≤ α)
  (hα1 : α ≤ (1 : ℝ)) (h : pF ≤ pT) : (0 : ℝ) < demand ρH ρL α fPrimeAll pF pT Product.F := by
  rw [demand_F_fPrimeAll_le ρH ρL α pF pT h]
  nlinarith [hLH]
end P2MHole01_028da17c

/-- `F`'s demand in the flat branch: `pF ≤ pT` makes it `α·ρH + (1-α)·ρL > 0`. -/
-- riskiest
lemma demandF_pos (ρH ρL α pF pT : ℝ) (hL : 0 < ρL) (hLH : ρL < ρH) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (h : pF ≤ pT) : 0 < demand ρH ρL α fPrimeAll pF pT .F := by
  (first | exact P2MHole01_028da17c.solution ρH ρL α pF pT hL hLH hα0 hα1 h | (apply P2MHole01_028da17c.solution <;> assumption))

namespace P2MHole02_07b098bf
theorem solution (ρH ρL α pF pT q : ℝ) (h : pF ≤ pT) (hq : q ≤ pT) :
  demand ρH ρL α fPrimeAll q pT Product.F = demand ρH ρL α fPrimeAll pF pT Product.F := by
  have Hq : demand ρH ρL α fPrimeAll q pT .F = ∑ k, mass α k * matchProb ρH ρL k .F := by
    simp [demand, fPrimeAll, typeDemand, price, Product.other, promDemand,
      show ¬q > pT from not_lt_of_ge hq]
  have Hf : demand ρH ρL α fPrimeAll pF pT .F = ∑ k, mass α k * matchProb ρH ρL k .F := by
    simp [demand, fPrimeAll, typeDemand, price, Product.other, promDemand,
      show ¬pF > pT from not_lt_of_ge h]
  rw [Hq, Hf]
end P2MHole02_07b098bf

/-- `F`'s demand is flat in its own price on the flat branch: for `q ≤ pT` with `pF ≤ pT`,
`D_F(q, pT) = D_F(pF, pT)`. -/
lemma demandF_flat (ρH ρL α pF pT q : ℝ) (h : pF ≤ pT) (hq : q ≤ pT) :
    demand ρH ρL α fPrimeAll q pT .F = demand ρH ρL α fPrimeAll pF pT .F := by
  (first | exact P2MHole02_07b098bf.solution ρH ρL α pF pT q h hq | (apply P2MHole02_07b098bf.solution <;> assumption))

namespace P2MHole03_6ead79df
theorem solution (ρH ρL α pF pT q : ℝ) (h : pF ≤ pT) (hq : q ≤ pT) :
  demand ρH ρL α fPrimeAll q pT Product.T = demand ρH ρL α fPrimeAll pF pT Product.T := by
  simp [demand, typeDemand, fPrimeAll, nonpromDemand, matchProb, mass, price, Product.other]
  rw [if_neg (by linarith), if_neg (by linarith)]
end P2MHole03_6ead79df

/-- `T`'s (non-prominent) demand is flat in `pF` on the flat branch: for `q ≤ pT` with
`pF ≤ pT`, `D_T(q, pT) = D_T(pF, pT)`. -/
lemma demandT_flat (ρH ρL α pF pT q : ℝ) (h : pF ≤ pT) (hq : q ≤ pT) :
    demand ρH ρL α fPrimeAll q pT .T = demand ρH ρL α fPrimeAll pF pT .T := by
  (first | exact P2MHole03_6ead79df.solution ρH ρL α pF pT q h hq | (apply P2MHole03_6ead79df.solution <;> assumption))

/-- Appendix, p. 42: when product `F` is prominent for all consumers, every equilibrium of the
pricing game has `p_T ≤ p_F`. -/
theorem solution (ρH ρL r : ℝ) (hL : 0 < ρL) (hLH : ρL < ρH) (hH : ρH < 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (pF pT : ℝ)
    (heq : IsPriceEquilibrium ρH ρL r α fPrimeAll pF pT) :
    pT ≤ pF := by
  by_contra h
  push_neg at h
  -- h : pF < pT; show the platform gains by deviating to pF := pT ∈ [0,1]
  have hl : pF ≤ pT := le_of_lt h
  have hpT : pT ∈ Set.Icc (0 : ℝ) 1 := heq.2.1
  have hoptF : ∀ q ∈ Set.Icc (0 : ℝ) 1,
      platformProfit ρH ρL r α fPrimeAll q pT ≤ platformProfit ρH ρL r α fPrimeAll pF pT :=
    heq.2.2.1
  have hdF : demand ρH ρL α fPrimeAll pT pT .F = demand ρH ρL α fPrimeAll pF pT .F :=
    demandF_flat ρH ρL α pF pT pT hl (le_refl pT)
  have hdT : demand ρH ρL α fPrimeAll pT pT .T = demand ρH ρL α fPrimeAll pF pT .T :=
    demandT_flat ρH ρL α pF pT pT hl (le_refl pT)
  have hdpos : 0 < demand ρH ρL α fPrimeAll pF pT .F :=
    demandF_pos ρH ρL α pF pT hL hLH hα0 hα1 hl
  have hstrict : platformProfit ρH ρL r α fPrimeAll pT pT >
      platformProfit ρH ρL r α fPrimeAll pF pT := by
    calc
      platformProfit ρH ρL r α fPrimeAll pT pT
          = pT * demand ρH ρL α fPrimeAll pF pT .F +
            r * pT * demand ρH ρL α fPrimeAll pF pT .T := by
            unfold platformProfit
            rw [hdF, hdT]
      _ > pF * demand ρH ρL α fPrimeAll pF pT .F +
            r * pT * demand ρH ρL α fPrimeAll pF pT .T := by
            have hgap : (pT - pF) * demand ρH ρL α fPrimeAll pF pT .F > 0 :=
              mul_pos (sub_pos.mpr h) hdpos
            nlinarith [hgap]
      _ = platformProfit ρH ρL r α fPrimeAll pF pT := by
            unfold platformProfit
            rfl
  exact (not_le_of_gt hstrict) (hoptF pT hpT)
