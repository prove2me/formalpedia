-- Prove2me | solution 1 for DerivativeChainContinuation.normalized_sixth_prefix_nine
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-11-11T14:39:26.344359+00:00
-- url     : https://prove2.me/submissions/0c4f6d59-cfd8-4c81-b12a-b678caa632c5

import Mathlib
import Definitions.hex_00.hex_42.Def_DerivativeChainContinuation_Sixth9CertifiedGraphs
import Definitions.hex_a0.hex_85.Def_DerivativeChainContinuation_SixthPhysicalNormalization
import Definitions.hex_c6.hex_55.Def_DerivativeChainPrivate_SixthOcticErrorDerivative
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
import Theorems.hex_bd.hex_5e.Thm_DerivativeChainContinuation_normalized_sixth_extend_prefix_eight
import Theorems.hex_2b.hex_bf.Thm_DerivativeChainContinuation_normalized_sixth_prefix_eight
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Polynomial DerivativeChainPrivate MeasureTheory Set Filter
namespace DerivativeChainContinuation
end DerivativeChainContinuation
open DerivativeChainContinuation
open scoped Topology BigOperators


theorem solution (β : ℂ) (hR : 0≤β.re) (hI : 0<β.im) :
    ∃ g : Fin 9 → ℂ,
      (∀ i,(derivative^[18-(i.val+1)] ((X^3-C (17/2)*X-136*C β)^6 : Polynomial ℂ)).eval (g i)=0) ∧
      g 0=0 ∧ Monotone (fun i => (g i).re) ∧ Monotone (fun i => (g i).im) ∧
      let v:=(sixthPhysicalScale:ℂ)*g 8
      let Γ:=sixthPhysicalParameter β
      0<v.im ∧ 7/10<v.re^2 ∧
      Γ/v=(sixth9Alpha 0:ℂ)*v^2-(sixth9Slope 0:ℂ)+sixth9Remainder 0 v/v ∧
      0<(sixth9Remainder 0 v).re/v.re ∧ (sixth9Remainder 0 v).re/v.re≤11/100 ∧
      (sixth9Remainder 0 v).im/v.im<0 ∧
      0≤(3*((sixth9Remainder 0 v).re/v.re)-(sixth9Remainder 0 v).im/v.im)/2 ∧
      (3*((sixth9Remainder 0 v).re/v.re)-(sixth9Remainder 0 v).im/v.im)/2≤39/200 ∧
      7/10≤v.re^2-3*v.im^2 := by
  obtain ⟨f,hroot,hzero,hr,hi,him,hX,hinv,hA,hB,hC,hW⟩:=normalized_sixth_prefix_eight β hR hI
  obtain ⟨g,hext,hroots,hg0,hgr,hgi,hphys⟩:=
    normalized_sixth_extend_prefix_eight β hR hI f hroot hzero hr hi him hX hinv
  exact ⟨g,hroots,hg0,hgr,hgi,hphys⟩
