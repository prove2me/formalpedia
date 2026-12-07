-- Prove2me | solution 1 for GlobalTheory.SplitCharCond.mem_datum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T21:28:32.696175+00:00
-- url     : https://prove2.me/submissions/7e207f21-fa82-4024-9ba2-26ecbad5eed5

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_33.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StdCharFinitePartRationalEqExpTrace
import Definitions.hex_61.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddCharTrivialIntegralFiniteAdeleMul
import Definitions.hex_ba.hex_10.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SymplecticValTauCompat
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_8a.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceCharacterConductorIntegers
import Theorems.hex_8b.hex_6e.Thm_GlobalTheory_SplitCharCond_trace_tower
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_db.hex_b7.Thm_Formalism_IndefR_Fin_factPrincipalDatum
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl ValuativeRel NumberField
open IsDedekindDomain
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitCharCond
variable {D : D7}
namespace GlobalTheory.SplitCharCond
theorem _root_.solution (a : D.host.F) (h : ∀ r : 𝓞 D.host.F, ∃ n : ℤ, Algebra.trace ℚ D.host.F (a * r) = n) :
    algebraMap D.host.F D.host.E a ∈
      FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 D.host.E)) D.host.xi0 * D.host.AA * D.host.AAbar := by
  have h1 := Formalism.IndefR.Fin.factPrincipalDatum D.R D.host
  rw [eq_inv_of_mul_eq_one_left h1, Host.ddE, coeIdeal_differentIdeal ℤ ℚ D.host.E (𝓞 D.host.E), inv_inv,
    FractionalIdeal.mem_dual (@one_ne_zero (FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E) _ _ _)]
  intro b hb
  obtain ⟨c, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 hb
  obtain ⟨n, hn⟩ := h ⟨Algebra.trace D.host.F D.host.E (c : D.host.E),
      Algebra.isIntegral_trace (show IsIntegral ℤ (c : D.host.E) from c.2)⟩
  refine ⟨n, (eq_intCast (algebraMap ℤ ℚ) _).trans ?_⟩
  rw [← hn, Algebra.traceForm_apply, trace_tower]
  rfl
end GlobalTheory.SplitCharCond
