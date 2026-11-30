-- Prove2me | solution 1 for GlobalTheory.SumWCompare.compAt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:58:58.930864+00:00
-- url     : https://prove2.me/submissions/6dd0bb8d-bba5-485c-9a00-23b911c18886

import Mathlib
import Definitions.hex_72.hex_6a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GoodIdempotentBadPlaces
import Definitions.hex_a0.hex_0d.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GoodReductionModelReading
import Definitions.hex_ae.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFundamentalDomain
import Definitions.hex_37.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumWIffGoodFormsOrthSum
import Theorems.hex_9c.hex_a7.Thm_Formalism_L2_DIV_mem_primesOf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta
open Formalism.IndefR Formalism.IndefR.Mult
open Formalism.L2.DIV (Pl kP primesOf IsTypeDatum G0 IsGenericPsi mem_primesOf)
open GlobalTheory.IndefiniteRowSideFullHecke
open scoped TensorProduct
open GlobalTheory GlobalTheory.SumWCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters.factPrime
variable {D : D7}
variable {pb : Fin 2 → 𝓞 D.host.E} (h : IsTypeDatum D.host.g pb) (pl : LevelCuspCharacters.Sq D.host ≃ ↥(GoodIdempotentBadPlaces.typePl pb))
  (red : ∀ v : LevelCuspCharacters.Sq D.host, kP (pl v).1 ≃+* ZMod (D.host.g v.1))
namespace GlobalTheory.SumWCompare
theorem _root_.solution (x : G0 (GoodIdempotentBadPlaces.typePl pb) D.R.r) (v : LevelCuspCharacters.Sq D.host) :
    GoodIdempotentBadPlaces.compAt h x ⟨v.1, plEquiv h pl red v.1 v.2⟩ = GoodReductionModelReading.readG0 pl red rfl x v := by
  have e : GoodIdempotentBadPlaces.resIso h ⟨v.1, plEquiv h pl red v.1 v.2⟩ = (red v).symm := Subsingleton.elim _ _
  rw [reduction_reading_apply, GoodIdempotentBadPlaces.compAt, e]
  rfl
end GlobalTheory.SumWCompare
