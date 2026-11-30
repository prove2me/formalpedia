-- Prove2me | solution 1 for GlobalTheory.SumWCompare.goodTypes_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:02:50.568324+00:00
-- url     : https://prove2.me/submissions/9c719a0b-12b0-4bd8-a72c-f09a95868247

import Mathlib
import Definitions.hex_72.hex_6a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GoodIdempotentBadPlaces
import Definitions.hex_a0.hex_0d.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GoodReductionModelReading
import Definitions.hex_ae.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFundamentalDomain
import Definitions.hex_37.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumWIffGoodFormsOrthSum
import Theorems.hex_62.hex_c0.Thm_GlobalTheory_SumWCompare_goodAt_comp
import Theorems.hex_16.hex_51.Thm_GlobalTheory_SumWCompare_tupleChar_eq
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
theorem _root_.solution (om : ∀ i : Fin 2, (ZMod (D.host.g i))ˣ →* ℂˣ) :
    GoodIdempotentBadPlaces.goodTypes h om D.R.r = (fun τ => τ ∘ groupIso pl red) '' LevelCuspCharacters.goodTypes (H := D.host) om := by
  ext τ
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨_, ⟨_, fun i => ?_, rfl⟩, (tupleChar_eq h pl red s).symm⟩
    exact (goodAt_comp (p := D.host.g i) (K := ℂ) (r := D.R.r) _ _ (plEquiv h pl red i).surjective
      (fun w : GoodIdempotentBadPlaces.PlOf pb i => (s ⟨i, w⟩ : LevelCuspCharacters.SSParam (D.host.g i) ℂ D.R.r))).2 (hs i)
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    refine ⟨fun u => s ⟨u.1, (plEquiv h pl red u.1).symm u.2⟩, fun i => ?_, ?_⟩
    · exact (goodAt_comp (p := D.host.g i) (K := ℂ) (r := D.R.r) _ _ (plEquiv h pl red i).symm.surjective
        (fun w : LevelCuspCharacters.PlOver D.host i => (s ⟨i, w⟩ : LevelCuspCharacters.SSParam (D.host.g i) ℂ D.R.r))).2 (hs i)
    · rw [tupleChar_eq h pl red]
      congr 2
      funext v
      exact congrArg (β := LevelCuspCharacters.SSParam (D.host.g v.1) ℂ D.R.r) (fun w : LevelCuspCharacters.PlOver D.host v.1 => (s ⟨v.1, w⟩ : LevelCuspCharacters.SSParam (D.host.g v.1) ℂ D.R.r))
        ((plEquiv h pl red v.1).symm_apply_apply v.2)
end GlobalTheory.SumWCompare
