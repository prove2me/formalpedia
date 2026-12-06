-- Prove2me | solution 1 for GlobalTheory.NL.WCont.prod_dvd
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:25:48.083003+00:00
-- url     : https://prove2.me/submissions/7b3f63cb-0b46-4aa8-9b5d-fa8c6c8d1195

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_98.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicFrobeniusSystemContinuationOpenDisc
import Definitions.hex_22.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasisConvergingOpenDisc
import Definitions.hex_4e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingsCyclotomic
import Definitions.hex_33.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCocycleSolutionConv
import Theorems.hex_e9.hex_52.Thm_GlobalTheory_HWL_InvCont_map_QQ
import Theorems.hex_7f.hex_84.Thm_GlobalTheory_NL_WCont_Bded_mul
import Theorems.hex_75.hex_c5.Thm_GlobalTheory_NL_WCont_bded_C
import Theorems.hex_7d.hex_38.Thm_GlobalTheory_NL_WCont_isUnit_QQ
import Theorems.hex_7e.hex_31.Thm_GlobalTheory_NL_WCont_map_phi_pow
import Theorems.hex_a8.hex_d6.Thm_GlobalTheory_NL_WCont_phi_pow_QQ_dvd
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Cyc PowerSeries
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.WCont
open GlobalTheory.HWL.InvCont GlobalTheory.Cyc.Cont GlobalTheory.Cyc.InvBasis
variable {l : ℕ} [hl : Fact l.Prime] {LL : FinExt l}
theorem solution (s : ℕ) (hs : 1 ≤ s) (τ : (↥LL.1)⟦X⟧) (hτ : XX l ↥LL.1 s * τ = logS LL) (J : Multiset ℕ) :
    IsUnit (PowerSeries.map (algebraMap ↥(OL LL) ↥LL.1)
      (J.map fun j => (phi l ↥(OL LL) ^ j) (QQ l ↥(OL LL) s)).prod) ∧
    ∃ b, Bded b ∧ PowerSeries.map (algebraMap ↥(OL LL) ↥LL.1)
      (J.map fun j => (phi l ↥(OL LL) ^ j) (QQ l ↥(OL LL) s)).prod * b = τ ^ J.card := by
  induction J using Multiset.induction_on with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero, map_one]
    exact ⟨isUnit_one, C 1, bded_C 1, by simp⟩
  | cons j J ih =>
    obtain ⟨hu, b, hb, h⟩ := ih
    obtain ⟨c, hc, h'⟩ := phi_pow_QQ_dvd s hs τ hτ j
    have e := map_phi_pow (LL := LL) j (QQ l ↥(OL LL) s)
    rw [map_QQ] at e
    simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, e, Multiset.card_cons]
    exact ⟨((isUnit_QQ s hs).map _).mul hu, _, hc.mul hb, by rw [mul_mul_mul_comm, h, h', pow_succ']⟩
