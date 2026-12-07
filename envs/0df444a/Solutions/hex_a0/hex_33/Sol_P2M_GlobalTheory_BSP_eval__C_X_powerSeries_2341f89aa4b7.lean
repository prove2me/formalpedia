-- Prove2me | solution 1 for P2M_GlobalTheory_BSP_eval__C_X_powerSeries_2341f89aa4b7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:44:10.630568+00:00
-- url     : https://prove2.me/submissions/46406575-783c-4cbc-8b49-85e6fb8f9777

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_0f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BezoutEisensteinDerivativePrimePowStatement
import Definitions.hex_71.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMulSubMemOfRootsModPowStatement
import Definitions.hex_8a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinPrismHomsAgreeWittAndModIdealStatement
import Definitions.hex_3c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinApproxRootImageIndep
import Theorems.hex_2b.hex_c0.Thm_GlobalTheory_ExpImage_Lifts_add
import Theorems.hex_67.hex_cd.Thm_GlobalTheory_ExpImage_Solv_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc
open scoped Formalism.Per NNReal
open GlobalTheory GlobalTheory.BSP
namespace GlobalTheory.BSP
theorem _root_.solution {W : Type} [CommRing W] (P : Polynomial W) :
    Polynomial.eval₂ (PowerSeries.C : W →+* W⟦X⟧) X P = (P : W⟦X⟧) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add, hp, hq, Polynomial.coe_add]
  | monomial n a =>
    rw [Polynomial.eval₂_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_pow,
      Polynomial.coe_C, Polynomial.coe_X]
end GlobalTheory.BSP
