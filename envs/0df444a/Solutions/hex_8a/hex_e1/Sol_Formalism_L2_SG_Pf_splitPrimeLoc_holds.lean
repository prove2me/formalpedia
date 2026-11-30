-- Prove2me | solution 1 for Formalism.L2.SG.Pf.splitPrimeLoc_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:13:58.03406+00:00
-- url     : https://prove2.me/submissions/e8e4f8a8-5494-4b96-8e79-5e90281e786e

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_1c.hex_5e.Def_Formalism_SatakeDualWeyl_StatementC
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_d8.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramLoc
import Definitions.hex_1a.hex_ac.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ModuliIntegralCharts
import Definitions.hex_e7.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TypedLoc
import Theorems.hex_42.hex_26.Thm_Formalism_L2_SG_Pf_TypedLoc_tower_card
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
namespace Formalism.L2.SG.Pf
theorem _root_.solution : Formalism.L2.SG.Pf.SatGramLoc.SplitPrimeLoc := by
  intro F E _ _ _ _ _ p hp h
  refine ⟨fun v hv => ⟨TypedLoc.tower_card F E hp h v hv, ?_⟩, ?_⟩
  · have e : ((p : ℕ) : v.adicCompletion F) = (((p : ℕ) : F) : v.adicCompletion F) := by
      rw [← map_natCast (algebraMap F (v.adicCompletion F))]; rfl
    rw [e, IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    have e2 : ((p : ℕ) : F) = algebraMap (NumberField.RingOfIntegers F) F ((p : ℕ) : NumberField.RingOfIntegers F) := by
      rw [map_natCast]
    rw [e2, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
    exact TypedLoc.tower_val F E hp h v hv
  · classical
    have := TypedLoc.span_p_maximal hp
    have hq0 := TypedLoc.span_p_ne_bot hp
    have hsum := Ideal.sum_ramification_inertia (NumberField.RingOfIntegers F) ℚ F hq0
    have hone : ∀ P ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (NumberField.RingOfIntegers F),
        (Ideal.span {(p : ℤ)}).ramificationIdx' P * (Ideal.span {(p : ℤ)}).inertiaDeg' P = 1 := by
      intro P hP
      rw [IsDedekindDomain.mem_primesOverFinset_iff hq0, TypedLoc.primesOver_eq F hp] at hP
      obtain ⟨v, hv, rfl⟩ := hP
      obtain ⟨h1, h2⟩ := TypedLoc.tower_ef F E hp h v hv
      rw [h1, h2]
    rw [Finset.sum_congr rfl hone, Finset.sum_const, smul_eq_mul, mul_one] at hsum
    rw [← hsum, ← Set.ncard_coe_finset, IsDedekindDomain.coe_primesOverFinset hq0, TypedLoc.primesOver_eq F hp]
    exact (Set.ncard_image_of_injective _ (fun v w hvw => IsDedekindDomain.HeightOneSpectrum.ext hvw)).symm
end Formalism.L2.SG.Pf
