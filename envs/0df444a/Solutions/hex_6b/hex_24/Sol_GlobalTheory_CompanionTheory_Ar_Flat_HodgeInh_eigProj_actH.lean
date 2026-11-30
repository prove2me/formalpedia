-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh.eigProj_actH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:32:10.588835+00:00
-- url     : https://prove2.me/submissions/b6efdf79-a562-465f-9f33-305bd0985412

import Mathlib
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenericCentreSpecializes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_e8.hex_74.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LinearIndependentEigProj
import Theorems.hex_dd.hex_91.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_eigProj_of_eigenSub_ne
import Theorems.hex_fe.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_eigProj_of_mem
import Theorems.hex_29.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_mem_eigSp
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
variable {Ω : Type} [Field Ω] {E : Type} [Field E] [NumberField E]
variable (σ : E →+* Ω) (bar : 𝓞 E ≃+* 𝓞 E) (ω : 𝓞 E)
namespace GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh
theorem _root_.solution (hω : ω - bar ω ≠ 0) (y : Ω × Module.Dual Ω Ω) :
    HT.eigProj (actH σ bar) σ y = (y.1, 0) := by
  have e : y = (y.1, 0) + (0, y.2) := by simp
  conv_lhs => rw [e, map_add]
  rw [HT.LatBasic.eigProj_of_mem (x := (y.1, 0)) (HT.LatBasic.mem_eigSp.2 fun a => by simp [actH_apply, chi]),
    HT.LatBasic.eigProj_of_eigenSub_ne (χ := (chi σ).comp bar.toRingHom) (x := (0, y.2)) ?_
      (GlobalTheory.EigenSplit.mem_eigenSub.2 fun a => by simp [actH_apply]), add_zero]
  intro h
  have := DFunLike.congr_fun h ω
  apply hω
  rw [sub_eq_zero]
  exact RingOfIntegers.coe_injective (σ.injective this)
end GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh
