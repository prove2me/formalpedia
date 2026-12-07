-- Prove2me | solution 1 for GlobalTheory.HeckeSplitAll.Fin.mem_of_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T21:17:13.71948+00:00
-- url     : https://prove2.me/submissions/a8b7507d-616a-4f78-91be-dd9b526b464c

import Mathlib
import Definitions.hex_e4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitLoc
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_e2.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFinPartOneMulInvMemHeckeSplitCongruence
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
noncomputable section
open GlobalTheory GlobalTheory.HeckeSplitAll GlobalTheory.HeckeSplitAll.Fin
open GlobalTheory.IdemSupport
variable {D : D7} {Φ : AE D →+* FiniteAdeleRing (𝓞 D.host.E) D.host.E}
namespace GlobalTheory.HeckeSplitAll.Fin
theorem _root_.solution {G : Type} [CommGroup G] {H : Subgroup G} {a b x z : G} (ha : a ∈ H) (hb : b ∈ H)
    (h : a * x * b * z ∈ H) : x * z ∈ H := by
  have e : x * z = a⁻¹ * (a * x * b * z) * b⁻¹ := by
    rw [mul_right_comm _ b z, mul_assoc a⁻¹, mul_inv_cancel_right, mul_assoc a, inv_mul_cancel_left]
  rw [e]
  exact mul_mem (mul_mem (inv_mem ha) h) (inv_mem hb)
end GlobalTheory.HeckeSplitAll.Fin
