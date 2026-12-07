-- Prove2me | solution 1 for GlobalTheory.FrobRoots.root_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:47:13.430714+00:00
-- url     : https://prove2.me/submissions/d9c9cd57-2cb4-41fd-a2c1-c4ee358db9b2

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_ca.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AwayOfInjective
import Definitions.hex_48.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyLocalPeriodRingsData
import Definitions.hex_07.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaOfTiltCompatibleSequence
import Theorems.hex_2d.hex_74.Thm_GlobalTheory_Decompl_Near_zero
import Theorems.hex_6d.hex_b9.Thm_GlobalTheory_ExpImage_Solv_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.BKReal GlobalTheory.Prism Formalism.BasicNotions.Examples₂.LB GlobalTheory.MemLoc GlobalTheory.AinfK GlobalTheory.AcrisK GlobalTheory.DiscEval GroundTheory.LocalField.FormalGroup
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.FrobRoots
open Ideal
namespace GlobalTheory.FrobRoots
theorem _root_.solution {A : Type} [CommRing A] (φ : A →+* A) (hφ : Function.Injective φ) (c : A) (hc : φ c = c) (q : ℕ)
    (ω : ℕ → A) (hω : ∀ n, φ (ω (n + 1)) = ω n) (h0 : φ (ω 0) = c * ω 0 + ω 0 ^ q) :
    ∀ n, c * ω (n + 1) + ω (n + 1) ^ q = ω n := by
  intro n
  induction n with
  | zero =>
    apply hφ
    rw [map_add, map_mul, map_pow, hc, hω, h0]
  | succ n ih =>
    apply hφ
    rw [map_add, map_mul, map_pow, hc, hω, hω, ih]
end GlobalTheory.FrobRoots
