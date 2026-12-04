-- Prove2me | solution 1 for Formalism.L2.Col.fock_norm_extremal_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:25:46.616156+00:00
-- url     : https://prove2.me/submissions/302c4c49-6dd3-44e7-9faf-4e7575277ac4

import Mathlib
import Definitions.hex_e4.hex_bb.Def_Formalism_LocalToGlobal_Columns_CoefficientMapHeightBound
import Definitions.hex_61.hex_fc.Def_Formalism_LocalToGlobal_Columns_FactorialSumLePowMulProd
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_bf.hex_59.Def_Formalism_LocalToGlobal_Columns_MultiFactorialEqTripleProd
import Theorems.hex_dc.hex_cf.Thm_Formalism_L2_Col_fock_norm_rational_eq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_74.hex_7a.Thm_Formalism_L2_Col_map_extremal
import Theorems.hex_d2.hex_57.Thm_Formalism_L2_Col_natural_weight_antitone
import Theorems.hex_bb.hex_a1.Thm_Formalism_L2_DIV_map_extremal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module MvPolynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLatticesTheory Formalism.HN Formalism.L2.Forms
namespace Formalism.L2.Col
theorem _root_.solution (hC : HwNormBound) {κ : ℕ} (lam : DomWeight (κ + 1)) :
    fockN (extremal ℂ (κ + 1) lam) ≤
      (∏ i, ((lam.natW i).factorial : ℝ)) * ((lam.natW 0 : ℝ) + κ + 1) ^ ((κ + 1) * κ / 2) := by
  rw [← Formalism.L2.DIV.map_extremal (algebraMap ℚ ℂ) (κ + 1) lam, fock_norm_rational_eq]
  have h := hC κ lam.natW (natural_weight_antitone lam)
  have h' : ((Formalism.GradedWeylDivisibility.fockQ (extremal ℚ (κ + 1) lam) (extremal ℚ (κ + 1) lam) : ℚ) : ℝ) ≤
      (((((∏ i, (lam.natW i).factorial : ℕ) : ℚ) * ((lam.natW 0 + κ + 1 : ℕ) : ℚ) ^ ((κ + 1) * κ / 2) : ℚ)) : ℝ) := by
    exact_mod_cast h
  refine h'.trans (le_of_eq ?_)
  push_cast
  rfl
end Formalism.L2.Col
