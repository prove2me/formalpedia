-- Prove2me | solution 1 for OAI.ActualEisensteinCubic.canonical_A5_jone_direct
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T06:46:58.681196+00:00
-- url     : https://prove2.me/submissions/72ed7688-604f-4629-a684-e63651a508c8

import Definitions.hex_10.hex_00.Def_OAI_NumberTheory_DirichletL_GaussSum_ThetaLocalRows
import Definitions.hex_62.hex_33.Def_OAI_NumberTheory_DirichletL_Mellin_LocalNonvanishing
import Theorems.hex_cd.hex_67.Thm_OAI_ActualEisensteinCubic_canonicalSextic_pow_ne_one
import Theorems.hex_41.hex_5c.Thm_OAI_IdealGaussCRT_traceProdChar_mk
import Theorems.hex_61.hex_fc.Thm_OAI_ShortDraftLocal_direct_theta_jone_local_row
attribute [local simp] OAI.IdealGaussCRT.traceProdChar_mk



set_option autoImplicit false
open OAI
noncomputable section
open scoped BigOperators
open MulChar AddChar
open scoped BigOperators
open Filter Asymptotics MeasureTheory
open scoped Topology
open MeasureTheory Real
open scoped FourierTransform SchwartzMap
open Finset Complex
open scoped Classical
open scoped Classical
open Filter Real Asymptotics
open ActualEisensteinCubic
open Filter
open ActualEisensteinCubic RationalPrimeExtraction ShortDraftLatticeCount
open ActualEisensteinCubic ShortDraftLatticeCount
open Filter
open scoped Topology
open EisensteinEmbedding ConcreteTraceCRT ActualEisensteinCubic
open MulChar AddChar
open Filter Asymptotics
open OAI.ActualEisensteinCubic
open AddChar MulChar
namespace OAI.ActualEisensteinCubic
theorem _root_.solution (P : Ideal O) [P.IsMaximal]
    (hgood : lambda ∉ P) (hchar : ringChar (O ⧸ P) ≠ 2)
    (ψ : AddChar (O ⧸ P) ℂ) (σ : (O ⧸ P)ˣ) (ε x : O ⧸ P) :
    let χ := canonicalSextic P hgood
    (Nat.card (O ⧸ P) : ℂ)⁻¹ *
      (∑ h : (O ⧸ P)ˣ,
        (∑ t : O ⧸ P, χ t * ψ (-(h * t))) *
        (χ ^ 2) (σ * h) *
        ψ ((ε * x) * ((h⁻¹ : (O ⧸ P)ˣ) : O ⧸ P))) =
      (χ ^ 2) σ *
      ((Nat.card (O ⧸ P) : ℂ)⁻¹ *
        gaussSum χ (ψ.mulShift (-1)) * gaussSum χ⁻¹ ψ * χ ε) * χ x := by
  let : Field (O ⧸ P) := Ideal.Quotient.field P
  let : Fintype (O ⧸ P) := Fintype.ofFinite _
  have hχ : canonicalSextic P hgood ≠ 1 := by
    simpa only [pow_one] using
      (canonicalSextic_pow_ne_one P hgood hchar
        (j := 1) (by decide) (by decide))
  dsimp
  rw [Nat.card_eq_fintype_card]
  exact ShortDraftLocal.direct_theta_jone_local_row
    (canonicalSextic P hgood) ψ hχ σ ε x
end OAI.ActualEisensteinCubic
