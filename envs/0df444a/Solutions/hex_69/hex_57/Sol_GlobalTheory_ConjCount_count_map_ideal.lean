-- Prove2me | solution 1 for GlobalTheory.ConjCount.count_map_ideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T04:04:13.709026+00:00
-- url     : https://prove2.me/submissions/60760e94-c89b-4c07-8ff1-479924ebfd87

import Mathlib
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_40.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EllipticMapUniformizationLine
import Theorems.hex_12.hex_c8.Thm_GlobalTheory_ConjCount_count_coe_mult
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UnrEuler Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped nonZeroDivisors
open Formalism.L2.Host (aboveF)
open GlobalTheory GlobalTheory.ConjCount
variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
namespace GlobalTheory.ConjCount
theorem _root_.solution {f : R →+* R} (hf : Function.Bijective f) (w w' : HeightOneSpectrum R)
    (hw : w'.asIdeal.map f = w.asIdeal) {J : Ideal R} (hJ : J ≠ ⊥) :
    FractionalIdeal.count K w ((J.map f : Ideal R) : FractionalIdeal R⁰ K) =
      FractionalIdeal.count K w' (J : FractionalIdeal R⁰ K) := by
  have hJ' : J.map f ≠ ⊥ := fun h => hJ ((Ideal.map_eq_bot_iff_of_injective hf.1).1 h)
  rw [count_coe_mult w hJ', count_coe_mult w' hJ, ← hw]
  have hb : Function.Bijective (Ideal.mapHom f) := by
    constructor
    · intro A B h
      have h' : A.map f = B.map f := h
      rw [← Ideal.comap_map_of_bijective f hf (I := A), h', Ideal.comap_map_of_bijective f hf]
    · intro A
      exact ⟨A.comap f, Ideal.map_comap_of_surjective f hf.2 A⟩
  have := multiplicity_map_eq (RingEquiv.ofBijective (Ideal.mapHom f) hb) (a := w'.asIdeal) (b := J)
  exact congrArg _ this
end GlobalTheory.ConjCount
