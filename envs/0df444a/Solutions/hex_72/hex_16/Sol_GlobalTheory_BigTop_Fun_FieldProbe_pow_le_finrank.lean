-- Prove2me | solution 1 for GlobalTheory.BigTop.Fun.FieldProbe.pow_le_finrank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:39:15.468033+00:00
-- url     : https://prove2.me/submissions/d5b06228-42c7-4c5c-ba95-8436698e7e88

import Mathlib
import Definitions.hex_b7.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwistedPlaceChoiceLiesOverPair
import Definitions.hex_cd.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotLeafMMZero
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_50.hex_e6.Thm_GlobalTheory_GLq_LabelModel_pos
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
open Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
open GlobalTheory GlobalTheory.BigTop GlobalTheory.BigTop.Fun GlobalTheory.BigTop.Fun.FieldProbe
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.BigTop.Fun.FieldProbe
theorem _root_.solution {K : Type} [Field K] [NumberField K] {q e : ℕ} (hq : q.Prime) {z : K}
    (hz : IsPrimitiveRoot z (q ^ (e + 1))) : q ^ e ≤ Module.finrank ℚ K := by
  have h0 : 0 < q ^ (e+1) := pow_pos hq.pos _
  have h1 := (IsPrimitiveRoot.lcm_totient_le_finrank hz hz (by
    rw [Nat.lcm_self]; exact Polynomial.cyclotomic.irreducible_rat h0) : _ ≤ Module.finrank ℚ K)
  rw [Nat.lcm_self, Nat.totient_prime_pow_succ hq] at h1
  have : 1 ≤ q - 1 := by have := hq.two_le; omega
  nlinarith [pow_pos hq.pos e]
end GlobalTheory.BigTop.Fun.FieldProbe
