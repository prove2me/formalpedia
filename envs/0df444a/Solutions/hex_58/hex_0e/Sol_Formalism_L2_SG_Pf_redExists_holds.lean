-- Prove2me | solution 1 for Formalism.L2.SG.Pf.redExists_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:01:23.769055+00:00
-- url     : https://prove2.me/submissions/7563ef80-502e-4119-a601-b84b889f0e56

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_1c.hex_5e.Def_Formalism_SatakeDualWeyl_StatementC
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_d8.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramLoc
import Definitions.hex_1a.hex_ac.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ModuliIntegralCharts
import Definitions.hex_e7.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TypedLoc
import Theorems.hex_fc.hex_e2.Thm_Formalism_UG_P_afsplit_prV_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open TypedLoc Formalism.MainNotions.S
open Formalism.MainNotions.S NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Formalism.BasicNotions Formalism.L2.SG.HidaSetting TypedLoc
open scoped TensorProduct
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
namespace Formalism.L2.SG.Pf
theorem _root_.solution : ∀ v : HeightOneSpectrum (𝓞 X.B.I.F), ((X.B.g : ℕ) : 𝓞 X.B.I.F) ∈ v.asIdeal →
    ∃ r : X.B.I.E ⊗[X.B.I.F] v.adicCompletion X.B.I.F →+* v.adicCompletion X.B.I.F,
      r (Formalism.UG.prV (E := X.B.I.E) v X.ew) = 1 ∧
      (∀ c : v.adicCompletion X.B.I.F, r ((1 : X.B.I.E) ⊗ₜ[X.B.I.F] c) = c) ∧
      (∀ x ∈ Formalism.UG.tensInt (F := X.B.I.F) (v.adicCompletion X.B.I.F) (Formalism.UG.intOE X.B.I.E)
          (v.adicCompletionIntegers X.B.I.F).toSubring, r x ∈ v.adicCompletionIntegers X.B.I.F) ∧
      ∀ x, Formalism.UG.prV (E := X.B.I.E) v X.ew * x = x →
        x = ((1 : X.B.I.E) ⊗ₜ[X.B.I.F] r x) * Formalism.UG.prV (E := X.B.I.E) v X.ew := by
  intro v hv
  refine ⟨TypedLoc.redV X v hv, ?_, fun c => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · show trV X.B.I v (eV X v * eV X v) = 1
    rw [eV_idem]; exact trV_eV X v hv
  · show trV X.B.I v (eV X v * ((1 : X.B.I.E) ⊗ₜ[X.B.I.F] c)) = c
    rw [mul_comm, trV_mul_tmul, trV_eV X v hv, mul_one]
  · show trV X.B.I v (eV X v * x) ∈ _
    exact trV_intV X.B.I v (mul_mem (Formalism.UG.P.afsplit_prV_int v X.ew X.ew_int) hx)
  · exact hx.symm.trans (eV_mul X v hv x)
end Formalism.L2.SG.Pf
