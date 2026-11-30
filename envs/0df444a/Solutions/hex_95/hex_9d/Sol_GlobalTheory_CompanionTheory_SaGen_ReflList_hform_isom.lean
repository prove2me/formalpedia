-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SaGen.ReflList.hform_isom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:59:29.234985+00:00
-- url     : https://prove2.me/submissions/26fa5eee-1380-4dde-a8bf-30b2ddfc2348

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_5d.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryProductReflections
import Theorems.hex_2e.hex_89.Thm_GlobalTheory_CompanionTheory_SaGen_ReflList_hform_mulVec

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
theorem _root_.solution {x : GL (Fin M) R} (hx : x ∈ UJ c Jm) (u v : Fin M → R) :
    hform c Jm ((x : Matrix (Fin M) (Fin M) R) *ᵥ u) ((x : Matrix (Fin M) (Fin M) R) *ᵥ v) = hform c Jm u v := by
  have h : cT c (x : Matrix (Fin M) (Fin M) R) * Jm * (x : Matrix (Fin M) (Fin M) R) = Jm := hx
  rw [hform_mulVec, h]
end GlobalTheory.CompanionTheory.SaGen.ReflList
