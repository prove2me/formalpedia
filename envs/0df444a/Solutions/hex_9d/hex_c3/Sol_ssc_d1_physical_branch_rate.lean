-- Prove2me | solution 1 for ssc_d1_physical_branch_rate
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:29:40.832799+00:00
-- url     : https://prove2.me/submissions/d7a69fc2-e0ab-435b-a327-e3db65e2965d

import Definitions.hex_6e.hex_5d.Def_SscVisitDepth
import Theorems.hex_5d.hex_f0.Thm_ssc_d1_stream_cursor_cost
import Theorems.hex_2f.hex_61.Thm_ssc_d1_child_precision
import Theorems.hex_09.hex_df.Thm_ssc_d1_depth_work

open Ssc Ssc.D1

theorem solution (C : ℕ) (density : 0<C) : ∃L₀,∀ s : ℕ,
    let L := Nat.clog 2 s
    2≤s → L₀≤L → L^2≤s → ∀seed depth p M,
    let a := packetLogSize L depth
    let u := phaseWidth L depth
    seed≤C*s → M*8^depth≤C*s → leafThreshold s L<M → TraceHistory.History C s L seed depth p →
    packetCopies M a*4096^a*2^a≤3*M → ∀t : Grid a,activeShift u t →
    let v := nodePrecision u M p t
    let n := NodeDimensions.count M a (gridLevel t) v
    v≤VisitCharges.precision C s → n≤VisitCharges.count C s ∧
      prefixCount (GlobalModeTape.tiers n v) (v-1)≤VisitCharges.prefixes C s (VisitCharges.coefficient C) depth := by
  obtain ⟨L₀,sharp⟩ := ssc_d1_child_precision C density
  refine ⟨L₀,?_⟩
  intro s L hs large sq seed depth p M a u init shrink branch path volume t active v n bits
  obtain ⟨e,z,old,now,atT,prec⟩ := TraceHistory.extend path M t branch shrink
  have width : 0<u := (Nat.zero_le _).trans_lt active.2
  have Lpos : 0<L := Nat.clog_pos (by decide) (by omega)
  have level : gridLevel (z depth)<phaseWidth L depth := atT ▸ active.2
  have cap := sharp s L seed depth e z large sq init old level
  simp only [pathPrecision,now,atT,prec] at cap
  let i : Fin a := ⟨gridLevel t,active.2.trans_le (by
    dsimp only [u,a,packetLogSize]
    rw [Finset.sum_range_succ]
    omega)⟩
  have pos : 0<v := by
    have nz : 0<M := (Nat.zero_le _).trans_lt branch
    have noise : 0<8*M*(a+1) := by positivity
    change 0<_+8*M*(a+1)
    omega
  have rate := ssc_d1_stream_cursor_cost M a u v i pos width volume cap
  have mcap : M≤C*s := (Nat.le_mul_of_pos_right M (by positivity : 0<8^depth)).trans shrink
  have ncap : n≤VisitCharges.count C s := rate.1.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 mcap) bits)
  refine ⟨ncap,Nat.le_floor ?_⟩
  have cost := ssc_d1_depth_work s L depth M C Lpos width shrink
  have logs := VisitCharges.realLog hs
  have ratio : (s:ℝ)/Real.sqrt L≤cspExponent s :=
    div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by linarith : 0<Real.logb 2 (s:ℝ))) (Real.sqrt_le_sqrt logs.2)
  have exponent : VisitCharges.series*(16*(M:ℝ)/Real.sqrt u)≤(VisitCharges.coefficient C*cspExponent s)*VisitCharges.decay depth := by
    calc
      _ = (VisitCharges.series*16)*((M:ℝ)/Real.sqrt u) := by ring
      _ ≤ (VisitCharges.series*16)*((Real.sqrt (2*(taperDenominator:ℝ))*C*((s:ℝ)/Real.sqrt L))*(Real.sqrt 2/8)^depth) :=
        mul_le_mul_of_nonneg_left cost (mul_nonneg VisitCharges.seriesPositive (by norm_num))
      _ ≤ (VisitCharges.series*16)*((Real.sqrt (2*(taperDenominator:ℝ))*C*cspExponent s)*(Real.sqrt 2/8)^depth) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg VisitCharges.seriesPositive (by norm_num))
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left ratio (by positivity)
      _ = _ := by unfold VisitCharges.coefficient VisitCharges.decay; ring
  exact rate.2.2.trans (mul_le_mul (by exact_mod_cast Nat.add_le_add_right ncap 1) (Real.exp_le_exp.mpr exponent)
    (Real.exp_pos _).le (by positivity))
