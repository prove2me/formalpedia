-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cu_NObj.inner_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:27:19.196659+00:00
-- url     : https://prove2.me/submissions/6410b3c3-6ce5-40ce-8931-4e51b063e279

import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_c3.hex_8b.Def_Formalism_FlagUnipotentLattices_KappaAssemblyOf
import Definitions.hex_f0.hex_b0.Def_Formalism_FlagUnipotentLattices_CuspThresholdBound
import Definitions.hex_39.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CuspidalRangeOfReproUnipotent
import Theorems.hex_23.hex_80.Thm_Formalism_MainNotions_LeviCoordinates_cu_NObj_inner_eq
import Theorems.hex_0d.hex_b4.Thm_Formalism_HN_Rerealization_inner_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
attribute [instance] cu_NObj.sN cu_NObj.sNf
open Formalism.MainNotions.LeviCoordinates.cu_NObj
variable {X : CData} (O : cu_NObj X)
namespace Formalism.MainNotions.LeviCoordinates.cu_NObj
theorem _root_.solution {x : X.I.GA} (h : O.PhPZero x) : ∀ᵐ y ∂O.lam, ∫ n, X.φ (x⁻¹ * (n * y)) ∂O.μNA = 0 := by
  obtain ⟨v, hv⟩ := h
  filter_upwards [hv] with y hy
  rw [O.inner_eq, Finset.prod_eq_zero (Finset.mem_univ v) hy, zero_mul]
end Formalism.MainNotions.LeviCoordinates.cu_NObj
