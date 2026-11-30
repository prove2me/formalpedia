-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh.not_isUnit_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:50:24.628103+00:00
-- url     : https://prove2.me/submissions/1a7aac8f-b13f-443f-8a69-5a8119a3a840

import Mathlib
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenericCentreSpecializes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_e8.hex_74.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LinearIndependentEigProj
import Theorems.hex_7f.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeInh_finrank_Ki
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
open GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh
open HodgeDeterminantLattice
attribute [local instance] cyc
attribute [local instance] cm
namespace GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh
theorem _root_.solution : ¬ IsUnit (2 : 𝓞 Ki) := by
  intro h
  have h1 := h.map (Algebra.norm ℤ)
  rw [show (2 : 𝓞 Ki) = algebraMap ℤ _ 2 by simp, Algebra.norm_algebraMap, RingOfIntegers.rank, finrank_Ki,
    Int.isUnit_iff] at h1
  norm_num at h1
end GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh
