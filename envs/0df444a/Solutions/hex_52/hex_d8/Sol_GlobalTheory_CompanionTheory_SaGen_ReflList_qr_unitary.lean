-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SaGen.ReflList.qr_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:27:09.395177+00:00
-- url     : https://prove2.me/submissions/868df587-f9d5-4557-a562-6550cd35854e

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_5d.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryProductReflections
import Theorems.hex_c6.hex_6d.Thm_GlobalTheory_CompanionTheory_SaGen_ReflList_hform_add_left
import Theorems.hex_a5.hex_a0.Thm_GlobalTheory_CompanionTheory_SaGen_ReflList_hform_add_right
import Theorems.hex_cc.hex_15.Thm_GlobalTheory_CompanionTheory_SaGen_ReflList_hform_smul_left
import Theorems.hex_87.hex_61.Thm_GlobalTheory_CompanionTheory_SaGen_ReflList_hform_smul_right
import Theorems.hex_f1.hex_08.Thm_GlobalTheory_CompanionTheory_SaGen_ReflList_hform_conj
import Theorems.hex_2e.hex_89.Thm_GlobalTheory_CompanionTheory_SaGen_ReflList_hform_mulVec
import Theorems.hex_ea.hex_e3.Thm_GlobalTheory_CompanionTheory_SaGen_ReflList_qr_mulVec
import Theorems.hex_e0.hex_67.Thm_GlobalTheory_CompanionTheory_SaGen_ReflList_mat_ext_hform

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
theorem _root_.solution (hc : ∀ x, c (c x) = x) (hJ : ∀ i j, c (Jm j i) = Jm i j) (a : Fin M → R) (k : R)
    (hk : k + c k + k * c k * hform c Jm a a = 0) :
    cT c (qr c Jm a k) * Jm * qr c Jm a k = Jm := by
  refine mat_ext_hform c fun x y => ?_
  rw [← hform_mulVec, qr_mulVec, qr_mulVec, hform_add_left, hform_add_right, hform_add_right,
    hform_smul_left, hform_smul_left, hform_smul_right, hform_smul_right, map_mul,
    hform_conj c Jm hc hJ a x]
  linear_combination (hform c Jm x a * hform c Jm a y) * hk
end GlobalTheory.CompanionTheory.SaGen.ReflList
