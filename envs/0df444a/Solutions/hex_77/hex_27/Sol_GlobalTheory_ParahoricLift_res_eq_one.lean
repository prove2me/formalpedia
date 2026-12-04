-- Prove2me | solution 1 for GlobalTheory.ParahoricLift.res_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:46:09.083154+00:00
-- url     : https://prove2.me/submissions/8cc41c8c-14fa-497f-95ae-05ca4da6d0d3

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_a5.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAdelicUnitarySplitPlaceComponent
import Definitions.hex_bd.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHyperspecialOfSplitPlaceStabilizer
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExist
import Theorems.hex_ae.hex_a7.Thm_GlobalTheory_ParahoricLift_idem_dvd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR
open scoped TensorProduct InnerProductSpace Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ParahoricLift
open GlobalTheory.LevSplit Formalism.L2.NTheta
variable {D : D7}
namespace GlobalTheory.ParahoricLift
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (P : Pl E)
    (p : Formalism.L2.Herm.intAf F E) (hp : p * p = p) (h : ∀ x ∈ P.asIdeal, x ≠ 0 → ∀ s, s * oToS F E x ≠ p) :
    resS F P p = 1 := by
  have := P.isPrime
  have h1 : IsIdempotentElem (resS F P p) := by
    show _ * _ = _
    rw [← RingHom.map_mul, hp]
  refine (IsIdempotentElem.iff_eq_zero_or_one.1 h1).resolve_left fun h0 => ?_
  obtain ⟨x, hx, hx0, s, hs⟩ := idem_dvd P p hp h0
  exact h x hx hx0 s hs
end GlobalTheory.ParahoricLift
