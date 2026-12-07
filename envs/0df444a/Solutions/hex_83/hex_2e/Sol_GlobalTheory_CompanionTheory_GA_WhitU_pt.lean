-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GA.WhitU.pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:10:26.512189+00:00
-- url     : https://prove2.me/submissions/aa00fa76-65ec-4fba-8b41-faf9b7b71be9

import Mathlib
import Definitions.hex_29.hex_53.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_62.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerExpansionUnipotent
import Theorems.hex_33.hex_c6.Thm_GlobalTheory_CompanionTheory_GA_WhitU_dia_dg
import Theorems.hex_79.hex_0f.Thm_GlobalTheory_CompanionTheory_GA_WhitU_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.GA
open GroundTheory.Automorphic.FourierWhittaker (vecDomain vecMeasure pair)
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GA GlobalTheory.CompanionTheory.GA.WhitU
namespace GlobalTheory.CompanionTheory.GA.WhitU
theorem _root_.solution {V : Submodule ℂ (G3 → ℂ)} (hV : WhA V) {W : G3 → ℂ} (hW : W ∈ V) (a : ℚˣ) (g : G3)
    (x : 𝔸[ℚ]) :
    W (dia (dg a 1 1) * (uni x 0 0 * g)) * (adelicChar ℚ (-x) : ℂ) =
      W (dg (idl a) 1 1 * g) * (adelicChar ℚ (algebraMap ℚ 𝔸[ℚ] ((a : ℚ) - 1) * x) : ℂ) := by
  have e : dia (dg a 1 1) * (uni x 0 0 * g) =
      uni (algebraMap ℚ 𝔸[ℚ] a * x) 0 0 * (dg (idl a) 1 1 * g) := by
    rw [dia_dg, ← mul_assoc, conj, mul_assoc]
  have e2 : algebraMap ℚ 𝔸[ℚ] ((a : ℚ) - 1) * x = algebraMap ℚ 𝔸[ℚ] a * x + -x := by
    rw [map_sub, map_one]; ring
  rw [e, hV.psi W hW, e2, add_zero, AddChar.map_add_eq_mul, Circle.coe_mul]
  ring
end GlobalTheory.CompanionTheory.GA.WhitU
