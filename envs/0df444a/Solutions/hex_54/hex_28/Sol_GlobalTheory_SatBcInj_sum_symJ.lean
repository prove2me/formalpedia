-- Prove2me | solution 1 for GlobalTheory.SatBcInj.sum_symJ
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:27:17.198059+00:00
-- url     : https://prove2.me/submissions/6b63e629-d505-4d7e-9190-d6900a4a53f8

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_e7.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineOppositeParabolicUnitaryLeviSectionEq
import Definitions.hex_bc.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BcParamEqOfSatUEq
import Definitions.hex_e8.hex_af.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnramifiedBaseChangeEqOfSatakeEq
import Theorems.hex_f7.hex_f2.Thm_GlobalTheory_SatBcInj_evJ_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SatBcInj
open Formalism.UG GlobalTheory.InertThetaCompare GlobalTheory.LFun.Orbit Formalism.MainNotions.N
open GlobalTheory.IndefiniteRowSideFullHecke.InertPlaceSetting (labInd)
open GlobalTheory.LGrp (WeylConjU bcParam bcParam_of_weylConj)
variable {m : ℕ}
theorem solution {c : (Fin m → ℤ) →₀ ℂ} (hc : ∀ w a, c (coact w a) = c a) (γ : Fin m → ℂ) :
    ∑ a ∈ c.support, c a * symJ a γ = Fintype.card (Sgn m) * evJ c γ := by
  simp only [symJ, Finset.mul_sum]
  have e : ∀ w : Sgn m, ∑ a ∈ c.support, c a * monoJ a (actJ w γ) = evJ c γ := fun w => evJ_act hc w γ
  rw [Finset.sum_comm, Finset.sum_congr rfl fun w _ => e w, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
