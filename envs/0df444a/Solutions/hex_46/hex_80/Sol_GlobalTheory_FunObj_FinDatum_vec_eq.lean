-- Prove2me | solution 1 for GlobalTheory.FunObj.FinDatum.vec_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T12:33:02.628227+00:00
-- url     : https://prove2.me/submissions/2b7aa0ac-11f5-4577-9d7d-8e1a550cdc40

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_f9.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BasePlaceNotMemChiGridBadPlaces
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker
open GlobalTheory GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : Type}
variable {L : LevCh D T} {sc : Consts} (G : ChiGrid.GridData L sc)
variable {G} (W : G.Weil)
namespace GlobalTheory.FunObj
namespace FinDatum
theorem _root_.solution {t : T} {p : Pair T} {d : FinDatum G t p} {ΛS ΛT f₀ f} (h : d.IsTheta W ΛS ΛT f₀ f) :
    d.vec W ΛS ΛT f₀ = W.om p (d.z, 1) f := by
  obtain ⟨Tm, hT⟩ := h.1
  rw [FinDatum.vec, (Classical.epsilon_spec (p := d.IsTheta W ΛS ΛT f₀) ⟨f, h⟩).2 Tm hT, h.2 Tm hT]
end FinDatum
end GlobalTheory.FunObj
