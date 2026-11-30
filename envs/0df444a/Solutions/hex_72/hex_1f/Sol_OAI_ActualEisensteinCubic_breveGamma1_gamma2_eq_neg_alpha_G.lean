-- Prove2me | solution 1 for OAI.ActualEisensteinCubic.breveGamma1_gamma2_eq_neg_alpha_G
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T05:15:33.454486+00:00
-- url     : https://prove2.me/submissions/0b5789e2-29a5-4677-a112-86fbe61b4665

import Definitions.hex_d1.hex_b1.Def_OAI_NumberTheory_DirichletL_GaussSum_CubicNormalization
import Definitions.hex_7c.hex_70.Def_OAI_NumberTheory_DirichletL_GaussSum_SexticNormalization
import Theorems.hex_aa.hex_6d.Thm_OAI_ActualEisensteinCubic_breveGamma1_gamma2_relation
import Theorems.hex_bc.hex_d0.Thm_OAI_ActualEisensteinCubic_breveGamma2_cube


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
open OAI.ActualEisensteinCubic
open EisensteinEmbedding ConcreteTraceCRT PrimitiveTrace
namespace OAI.ActualEisensteinCubic
theorem _root_.solution (P : Ideal O) [P.IsMaximal]
    (hgood : lambda ∉ P) (hchar : ringChar (O ⧸ P) ≠ 2)
    (p : O) (hP : P = Ideal.span {p}) (hp : p ≠ 0)
    (hprimary : lambda ^ 2 ∣ p - 1) :
    breveGamma1 P hgood p hP hp * breveGamma2 P hgood p hP hp =
      (-(eisEmbedding p) / (‖eisEmbedding p‖ : ℂ)) *
        breveLocalG P hgood p hP hp := by
  rw [breveGamma1_gamma2_relation P hgood hchar p hP hp hprimary,
    breveGamma2_cube P hgood p hP hp hprimary]
  unfold breveLocalG
  ring
end OAI.ActualEisensteinCubic
