-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.population_mesh_discount_band
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T20:47:24.656229+00:00
-- url     : https://prove2.me/submissions/88842d4e-0487-44c6-b984-d8c5af7d1f77

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Theorems.hex_92.hex_8e.Thm_Kyprianou_Ch10_Grey_progeny_mesh_cumulant_band
import Theorems.hex_b3.hex_bb.Thm_Kyprianou_Ch10_Grey_shifted_population_mesh_laplace
import Theorems.hex_44.hex_9c.Thm_Kyprianou_Ch10_Grey_population_cumulant_monotone_from_laplace

set_option autoImplicit false
open MeasureTheory
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.Grey

theorem solution {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (T : Mechanism.Parameters) (hB : HasBranching Y) (hM : HasPathMarkov Y)
    (u : ℝ → Time → ℝ) (hu : Mechanism.HasCumulantODE u T)
    (hL : ∀ x t q : Time, laplace Y x t q = expNegMass (u t q).toNNReal (x : Mass))
    (hk : T.killing = 0) (x q r c a b d : Time) (hq : 0 < q)
    (hr : Mechanism.psi T r = (q : ℝ)) (hca : c < a) (ha : a < r) (hb : r < b) (hbd : b < d) :
    ∃ ε η : Time, 0 < ε ∧ 0 < η ∧ ∀ h s : Time, 0 < h → h < η → s ≤ h → ∀ n : ℕ,
      let V := ∫⁻ w, Immigration.expNegExtended ((↑(q*h) : Mass) *
        ∑ i ∈ Finset.range (n+1), Y.process (s+(i : Time)*h) w) ∂Y.law x
      expNegMass d (x : Mass) ≤ V ∧
        (a ≤ (n : Time)*(ε*h) → V ≤ expNegMass c (x : Mass)) := by
  obtain ⟨ε,η,hε,hη,hBand⟩ := progeny_mesh_cumulant_band T u hu
    (population_cumulant_monotone_from_laplace Y T u hu hL) hk q r c a b d hq hr hca ha hb hbd
  refine ⟨ε,η,hε,hη,?_⟩
  have hm : Antitone (fun z : Time => expNegMass z (x : Mass)) := by
    intro z₁ z₂ hz
    simp only [expNegMass,ENNReal.coe_ne_top,if_false,ENNReal.coe_toReal]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right (by exact_mod_cast hz) x.coe_nonneg)))
  intro h s hh hη' hs n
  dsimp only
  rw [shifted_population_mesh_laplace Y T hB hM u hu hL x h (q*h) s (mul_pos hq hh) n]
  exact ⟨hm (hBand h s hh hη' hs n).1, fun h => hm ((hBand _ _ hh hη' hs n).2 h)⟩
