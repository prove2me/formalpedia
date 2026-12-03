-- Prove2me | solution 1 for GlobalTheory.Glue.Cusp.approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:01:36.699467+00:00
-- url     : https://prove2.me/submissions/52df7d98-ceaa-47d1-b68e-782aaa4ec59c

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_bc.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGaloisInvariantValuationIntegersEqIntegral
import Definitions.hex_c4.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompletedLaurentIsDVRStatement
import Definitions.hex_08.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompletedLaurentQuotPrimeEquivLaurentFp
import Definitions.hex_e2.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEqExpOfRat
import Definitions.hex_01.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraicElementApproximation
import Definitions.hex_d3.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AutomorphismOnExtensionPointwiseStatement
import Definitions.hex_0d.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AutomorphismExtensionUniformStatement
import Definitions.hex_54.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FrobeniusPowerBasisIndependentStatement
import Definitions.hex_32.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FrobeniusPowerReductionCongruenceStatement
import Definitions.hex_ae.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LaurentSeriesAlgebraicConstantStatement
import Definitions.hex_89.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ResidueAlgebraicPolynomialDivisibleStatement
import Definitions.hex_ad.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsCuspInhabited
import Theorems.hex_33.hex_8f.Thm_GlobalTheory_Glue_Cusp_v_aeval_le
import Theorems.hex_20.hex_b3.Thm_GlobalTheory_Glue_Cusp_orth
import Theorems.hex_0a.hex_be.Thm_GlobalTheory_Glue_Cusp_res
import Theorems.hex_7d.hex_22.Thm_GlobalTheory_K5_Basic_charZero_of_isClo
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Glue GlobalTheory.Glue.Cusp
open GlobalTheory.K5 GlobalTheory.KZ Polynomial
open scoped NNReal
variable {p : ℕ} [hp : Fact p.Prime] {Ωl : Type} [Field Ωl] [Algebra (O0 p) Ωl]
  {v : Valuation Ωl ℝ≥0}
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω]
namespace GlobalTheory.Glue.Cusp
theorem _root_.solution (h : IsClo p Ωl) (hv : ∀ x : Ωl, v x ≤ 1 ↔ IsInt p x) (h1 : v (p : Ωl) < 1)
    (T : K5.Tower p Ωl) (n : ℕ) (j : Ω →+* Ωl) (s : Ω ≃ₐ[ℚ] Ω) (hs : ∀ x, v (j x) ≤ 1 → v (j (s x)) ≤ 1)
    (N : ℕ) : ∀ (f : (O0 p)[X]) (a : Ω), f.natDegree < p ^ n → aeval (T.qq n) f = j a →
      v (j (s a - a)) ≤ v (p : Ωl) ^ N := by
  haveI := Basic.charZero_of_isClo h
  haveI : CharZero Ω := algebraRat.charZero Ω
  induction N with
  | zero =>
    intro f a _ ha
    have h2 := v_aeval_le hv T n f
    rw [ha] at h2
    rw [map_sub, pow_zero]
    exact v.map_sub_le (hs a h2) h2
  | succ N ih =>
    intro f a hf ha
    have halg : IsAlgebraic ℤ a :=
      (IsFractionRing.isAlgebraic_iff ℤ ℚ Ω).2 (Algebra.IsAlgebraic.isAlgebraic a)
    obtain ⟨m, hm⟩ := res h hv h1 T n f hf (ha ▸ halg.algHom j.toIntAlgHom)
    have hf' : (f - C (m : O0 p)).natDegree < p ^ n := by rwa [natDegree_sub_C]
    obtain ⟨g, hg⟩ := orth h hv h1 T n _ hf' (by simpa using hm)
    have hp0 : (p : Ω) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    have hpl : (p : Ωl) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    have hpO : (p : O0 p) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    have h3 := ih g ((a - m) / p) (by rwa [hg, natDegree_C_mul hpO] at hf') (by
      have := congrArg (aeval (T.qq n)) hg
      simp only [map_sub, map_mul, aeval_C, map_intCast, map_natCast, ha] at this
      rw [map_div₀, map_sub, map_intCast, map_natCast, this, mul_div_cancel_left₀ _ hpl])
    have h4 : s a - a = p * (s ((a - m) / p) - (a - m) / p) := by
      rw [map_div₀, map_sub, map_intCast, map_natCast]; field_simp; ring
    rw [h4, map_mul, map_mul, map_natCast, pow_succ']
    exact mul_le_mul_right h3 _
end GlobalTheory.Glue.Cusp
