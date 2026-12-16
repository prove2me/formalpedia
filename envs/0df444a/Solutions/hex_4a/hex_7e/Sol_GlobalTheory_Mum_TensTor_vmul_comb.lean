-- Prove2me | solution 1 for GlobalTheory.Mum.TensTor.vmul_comb
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T07:35:20.486433+00:00
-- url     : https://prove2.me/submissions/403f3d48-83d0-454d-a48c-b551db82bebe

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_e7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensFacts
import Definitions.hex_21.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorTorusValueCorrespondenceMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory.Ex GlobalTheory.Mum.TensTor
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.TensTor
theorem _root_.solution {U : Type} [CommGroup U] (s1 s2 t P1 P2 P Q wc wb wb' wcb wcb' wbb' wcbb' w1 : U)
    (h1 : s1 * wc * wb = P1 * wcb * w1) (h2 : s2 * wc * wb' = P2 * wcb' * w1)
    (h3 : t * wcbb' * wc * wb * wb' = Q * wcb * wcb' * wbb' * w1) (h4 : P * Q = P1 * P2) :
    s1 * s2 / t * wc * wbb' = P * wcbb' * w1 := by
  apply Additive.ofMul.injective
  have e1 := congrArg Additive.ofMul h1
  have e2 := congrArg Additive.ofMul h2
  have e3 := congrArg Additive.ofMul h3
  have e4 := congrArg Additive.ofMul h4
  simp only [ofMul_mul, ofMul_div] at e1 e2 e3 e4 ⊢
  linear_combination (norm := abel) e1 + e2 - e3 - e4
