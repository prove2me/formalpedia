-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.normalized_size_gap_tends_to_neg_one
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T06:15:59.830759+00:00
-- url     : https://prove2.me/submissions/85149cdf-cfd6-44c1-a364-f687569988b9

import Definitions.hex_f7.hex_bc.Def_StudentTeacher976_Adaptivity_InputConversion
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

section
set_option autoImplicit false
open Filter
open scoped Topology
namespace StudentTeacher976.Adaptivity.NormalizedSizeGap

/-- The normalized signed size gap in AppendixA tends to minus one. -/
theorem limit (g : ℕ→ℕ) (ε : ℝ) (hε : 0<ε)
    (hbound : ∀s : ℕ,0<s → (g s : ℝ)≤(s : ℝ)^(1-ε))
    (n : ℕ) (hn : 0<n) :
    Tendsto (fun k : ℕ=>(sizeGap g n k : ℝ)/(k : ℝ)) atTop (𝓝 (-1)) := by
  have hnR : (0 : ℝ)<n := by exact_mod_cast hn
  let F : ℕ→ℝ := fun k=>(g (n*k) : ℝ)/(k : ℝ)
  have hpower : Tendsto (fun k : ℕ=>(k : ℝ)^(-ε)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hε).comp tendsto_natCast_atTop_atTop
  have hupper : Tendsto (fun k : ℕ=>(n : ℝ)^(1-ε)*(k : ℝ)^(-ε)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hpower
  have hnonneg : ∀ᶠk : ℕ in atTop,0≤F k :=
    Eventually.of_forall fun k=>div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hle : ∀ᶠk : ℕ in atTop,F k≤(n : ℝ)^(1-ε)*(k : ℝ)^(-ε) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk' : 0<k := by omega
    have hkR : (0 : ℝ)<k := by exact_mod_cast hk'
    have h := div_le_div_of_nonneg_right (hbound (n*k) (Nat.mul_pos hn hk')) hkR.le
    rw [Nat.cast_mul,Real.mul_rpow hnR.le hkR.le] at h
    have he : (k : ℝ)^(1-ε)/(k : ℝ)=(k : ℝ)^(-ε) := by
      calc
        (k : ℝ)^(1-ε)/(k : ℝ)=(k : ℝ)^(1-ε)/(k : ℝ)^(1 : ℝ) := by rw [Real.rpow_one]
        _=(k : ℝ)^((1-ε)-1) := (Real.rpow_sub hkR _ _).symm
        _=(k : ℝ)^(-ε) := by congr 1;ring
    change (g (n*k) : ℝ)/(k : ℝ)≤_
    calc
      _≤(n : ℝ)^(1-ε)*(k : ℝ)^(1-ε)/(k : ℝ) := h
      _=(n : ℝ)^(1-ε)*(k : ℝ)^(-ε) := by rw [mul_div_assoc,he]
  have hF : Tendsto F atTop (𝓝 0) := squeeze_zero' hnonneg hle hupper
  have hgap : ∀ᶠk : ℕ in atTop,(sizeGap g n k : ℝ)/(k : ℝ)=F k-1 := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hkR : (k : ℝ)≠0 := by exact_mod_cast (show k≠0 by omega)
    simp only [sizeGap,Int.cast_sub,Int.cast_natCast,sub_div,div_self hkR,F]
  have hfinal : Tendsto (fun k=>F k-1) atTop (𝓝 (-1)) := by
    simpa using hF.sub (tendsto_const_nhds (x:=(1 : ℝ)))
  apply hfinal.congr'
  filter_upwards [hgap] with k hk
  exact hk.symm
end StudentTeacher976.Adaptivity.NormalizedSizeGap
end

section
open Filter StudentTeacher976.Adaptivity
open scoped Topology
theorem solution (g : ℕ→ℕ) (ε : ℝ) (hε : 0<ε)
    (hbound : ∀s : ℕ,0<s → (g s : ℝ)≤(s : ℝ)^(1-ε))
    (n : ℕ) (hn : 0<n) :
    Tendsto (fun k : ℕ=>(sizeGap g n k : ℝ)/(k : ℝ)) atTop (𝓝 (-1)) := NormalizedSizeGap.limit g ε hε hbound n hn
end
