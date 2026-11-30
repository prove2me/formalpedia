-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SaGen.ReflList.exists_qr_list
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:19:24.302124+00:00
-- url     : https://prove2.me/submissions/cc90eeb5-e17b-486c-a440-c1c0be35d8a4

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_5d.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryProductReflections
import Theorems.hex_3e.hex_59.Thm_GlobalTheory_CompanionTheory_SaGen_ReflList_reflection_list_exists
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.ReflList
open Formalism.UG (hform UJ cT)
variable {R : Type} [CommRing R] {M : ℕ} (c : R →+* R) (Jm : Matrix (Fin M) (Fin M) R)
namespace GlobalTheory.CompanionTheory.SaGen.ReflList
theorem _root_.solution {R : Type} [CommRing R] (c : R →+* R) (hc : ∀ x, c (c x) = x) (hN : NormOneGen c) {M : ℕ}
    (Jm : Matrix (Fin M) (Fin M) R) (hJ : ∀ i j, c (Jm j i) = Jm i j) (e : Fin M → Fin M → R)
    (ho : ∀ i j, i ≠ j → Formalism.UG.hform c Jm (e i) (e j) = 0)
    (hu : ∀ i, IsUnit (Formalism.UG.hform c Jm (e i) (e i))) (hdet : IsUnit (Matrix.of e).det)
    (x : GL (Fin M) R) (hx : x ∈ Formalism.UG.UJ c Jm) :
    ∃ l : List (GL (Fin M) R), (∀ y ∈ l, y ∈ Formalism.UG.UJ c Jm ∧ IsQR c Jm (y : Matrix (Fin M) (Fin M) R)) ∧
      l.prod = x :=
  reflection_list_exists c Jm hc hN hJ e ho hu hdet M 0 (by omega) x hx (fun i hi => absurd hi (by omega))
end GlobalTheory.CompanionTheory.SaGen.ReflList
