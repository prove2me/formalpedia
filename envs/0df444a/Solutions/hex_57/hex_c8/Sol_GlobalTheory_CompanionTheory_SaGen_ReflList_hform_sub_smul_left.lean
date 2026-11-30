-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SaGen.ReflList.hform_sub_smul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:02:02.339556+00:00
-- url     : https://prove2.me/submissions/7edb2618-2ac3-4fa9-b954-ebc96d324220

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_5d.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryProductReflections
import Theorems.hex_c6.hex_6d.Thm_GlobalTheory_CompanionTheory_SaGen_ReflList_hform_add_left
import Theorems.hex_cc.hex_15.Thm_GlobalTheory_CompanionTheory_SaGen_ReflList_hform_smul_left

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
theorem _root_.solution (s : R) (x y z : Fin M → R) :
    hform c Jm (x - s • y) z = hform c Jm x z - c s * hform c Jm y z := by
  rw [sub_eq_add_neg, ← neg_smul, hform_add_left, hform_smul_left, map_neg]
  ring
end GlobalTheory.CompanionTheory.SaGen.ReflList
