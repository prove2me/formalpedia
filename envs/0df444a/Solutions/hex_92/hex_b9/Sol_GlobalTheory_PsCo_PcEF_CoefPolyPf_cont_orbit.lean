-- Prove2me | solution 1 for GlobalTheory.PsCo.PcEF.CoefPolyPf.cont_orbit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:10:50.005348+00:00
-- url     : https://prove2.me/submissions/e8e851aa-3d60-4a1c-86d7-5c20f76d7a59

import Mathlib
import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_a0.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvConjTransposeMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped Pointwise Matrix
open Formalism.REAL (UJ KG toM toMK muK)
open GlobalTheory.PsCo.Pc1 (Mat Poly ev)
open scoped ComplexConjugate InnerProductSpace
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF GlobalTheory.PsCo.PcEF.CoefPolyPf
variable {n : ℕ} {ε : Fin n → Bool}
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
namespace GlobalTheory.PsCo.PcEF.CoefPolyPf
theorem _root_.solution {T : Mat n → (W →L[ℂ] W)} (hT : Formalism.MainNotions.S.IsURepOn (Formalism.REAL.Kset ε) T) (v : W) :
    Continuous (fun h : KG ε => T (toMK h) v) :=
  (hT.2.2 v).comp_continuous continuous_toMK (fun h => h.2)
end GlobalTheory.PsCo.PcEF.CoefPolyPf
