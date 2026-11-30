-- Prove2me | solution 1 for GlobalTheory.NormSum.Expand.approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:24:14.947185+00:00
-- url     : https://prove2.me/submissions/908fb8c1-9f4e-4bc3-8d8e-17f1b56c803d

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_2f.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPointStatement
import Definitions.hex_8f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLineStatement
import Definitions.hex_43.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumUnderAdelicPairModulusOneStatement
import Definitions.hex_64.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefiniteThetaPairTestVectorExpansion
import Theorems.hex_9d.hex_e0.Thm_GlobalTheory_NormSum_Expand_levC_nat
import Theorems.hex_0f.hex_d2.Thm_GlobalTheory_NormSum_Expand_denom
import Theorems.hex_8e.hex_1a.Thm_Formalism_BranchingDeterminantCap_GoodDualLattice_denom
import Theorems.hex_3d.hex_ad.Thm_Formalism_UG_P_csSpan_approx
import Theorems.hex_25.hex_5a.Thm_Formalism_UG_P_integral_adele_approximation_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.Expand
variable {D : D7}
namespace GlobalTheory.NormSum.Expand
theorem _root_.solution (x : AE D) (M : ℕ) (hM : 0 < M) :
    ∃ e : D.host.E, ∃ w ∈ OhE D, inc D e - x = (M : AE D) * w := by
  obtain ⟨n, hn, h⟩ := denom x
  obtain ⟨y, -, w, hw, e⟩ := Formalism.UG.P.csSpan_approx (F := ℚ) (E := D.host.E) Formalism.UG.P.integral_adele_approximation_holds
    ((n * M : ℕ) : 𝓞 ℚ) (Nat.cast_ne_zero.2 (by positivity)) h
  rw [levC_nat] at e
  refine ⟨y / n, -w, neg_mem hw, ?_⟩
  have hn0 : (n : D.host.E) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hu : IsUnit (n : AE D) := by
    have := (IsUnit.mk0 _ hn0).map (inc D)
    rwa [map_natCast] at this
  apply hu.mul_left_cancel
  have h1 : (n : AE D) * inc D (y / n) = inc D y := by
    rw [← map_natCast (inc D), ← map_mul, mul_div_cancel₀ _ hn0]
  rw [mul_sub, h1, e]
  change inc D y - (inc D y + _) = _
  push_cast
  ring
end GlobalTheory.NormSum.Expand
