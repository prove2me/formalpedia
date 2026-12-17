-- Prove2me | solution 1 for Young.Hybrid.integrable_phiLine
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:19:16.194782+00:00
-- url     : https://prove2.me/submissions/4353f7f4-8a6d-480b-80c7-c042b9fb3d4c

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_35.hex_1b.Def_Young_Hybrid_DeltaSep
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_ce.hex_b9.Def_Young_Hybrid_MellinShift
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_fc.hex_57.Def_Young_Hybrid_Prop53Bound
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_b0.hex_f8.Def_Young_Hybrid_Prop53Expand
import Definitions.hex_5e.hex_7c.Def_Young_Hybrid_Prop53Regroup
import Definitions.hex_15.hex_24.Def_Young_Hybrid_Prop53Sep
import Definitions.hex_7e.hex_d8.Def_Young_Hybrid_Prop53Shift
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_c8.hex_b1.Thm_Young_Hybrid_continuous_phiLine
import Theorems.hex_23.hex_78.Thm_Young_Hybrid_integrable_of_decay
import Theorems.hex_62.hex_24.Thm_Young_Hybrid_norm_phiLine_le
import Mathlib

/-!
# `S_{≤Y}` = residue term + shifted integral (blueprint, Prop. 5.3)

* `smoothSumSmall_split`: `S_{≤Y} = smallPart (main) + smallPart (shift)`, where `smallPart F`
  is the regrouped sum with `F r c g` in place of the evaluated moduli sum. The main term is
  the residue `w̃(1) (Q/rc) P(1) ν_c(1) δ_{kg}^{(c)}(1)`; the shift term is
  `(1/2π) ∫ w̃(ε+iy) (Q/rc)^{ε+iy} Z_{c,kg}(ε+iy) dy`.
* `integrable_phiLine`: `Φ(y) = w̃(ε+iy) ζ(ε+iy) P(ε+iy)` is integrable on `ℝ` for `0 < ε < 1`.
* `smallShift_eq`: the shift term is `(1/2π) ∫ Φ(y) H(y) dy`, where `H(y)` is a finite sum in
  which every factor other than `Φ` is bounded on the line.
-/

open Finset MeasureTheory
open scoped ComplexConjugate

namespace Young.Hybrid











































end Young.Hybrid



open Finset MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid

theorem solution (w : YWeight) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    Integrable (phiLine w ε) := by
  obtain ⟨K, hK⟩ := norm_phiLine_le w hε hε1
  exact integrable_of_decay (continuous_phiLine w hε hε1) (K := K) (p := 2) le_rfl hK
