-- Prove2me | solution 1 for GlobalTheory.HatNF.BoundedFactors.ptB_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T07:02:51.458636+00:00
-- url     : https://prove2.me/submissions/261cf11c-2e96-4a3b-9690-79604b53b31b

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_c0.hex_22.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormalFormActualOperatorsAlgebraicHypothesesStatement
import Definitions.hex_ae.hex_db.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RadialPairConstantsPointwiseAdjointBoundedStatement
import Definitions.hex_55.hex_19.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PointwiseBoundedRadialOpsClosureAndFunctionsStatement
import Definitions.hex_d4.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RadialRaisingOperatorsPointwiseAdjointPairStatement
import Definitions.hex_4c.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PointwiseBoundedOfMemBoundedFactorsMonoid
import Theorems.hex_67.hex_ac.Thm_GlobalTheory_HatNF_BoundedFactors_hsInner_self_norm
import Theorems.hex_12.hex_4b.Thm_GlobalTheory_HatNF_BoundedFactors_hsInner_norm_le
import Theorems.hex_cf.hex_63.Thm_Formalism_FourierDecayAlt_P_B6_hsInner_norm_le
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.BoundedFactors
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
  {P : M.Par} {Bs : B.RealPlaceData P.k P.r Wp Wq}
namespace GlobalTheory.HatNF.BoundedFactors
theorem _root_.solution (b : RA P Bs) (ha : PtAdj P Bs b) (hb : PtB P Bs b) : PtB P Bs (star b) := by
  obtain ⟨C, hC, h⟩ := hb
  refine ⟨C, hC, fun Ψ x hx => ?_⟩
  have h1 := ha ((star b).1 Ψ) Ψ x hx
  have h2 := h ((star b).1 Ψ) x hx
  have h3 : nv ((star b).1 Ψ) x ^ 2 ≤ nv (b.1 ((star b).1 Ψ)) x * nv Ψ x := by
    unfold nv
    rw [← hsInner_self_norm, ← h1]
    exact hsInner_norm_le _ _
  have h0 : 0 ≤ nv Ψ x := norm_nonneg _
  have h0' : 0 ≤ nv ((star b).1 Ψ) x := norm_nonneg _
  rcases h0'.eq_or_lt with he | hp
  · rw [← he]; exact mul_nonneg hC h0
  · have h4 : nv ((star b).1 Ψ) x * nv ((star b).1 Ψ) x ≤ nv ((star b).1 Ψ) x * (C * nv Ψ x) := by
      nlinarith [mul_le_mul_of_nonneg_right h2 h0]
    exact le_of_mul_le_mul_left h4 hp
end GlobalTheory.HatNF.BoundedFactors
