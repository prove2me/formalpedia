-- Prove2me | solution 1 for DirichletTransform.IsRegCarlsonRContinuation.eq_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:13:22.932441+00:00
-- url     : https://prove2.me/submissions/fff6ae62-0ea0-44cd-8797-537136ba02a6

module
public import Definitions.hex_9b.hex_60.Def_Carlson_R_Integral
public import Definitions.hex_48.hex_ae.Def_Carlson_R_Continuation

set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
namespace IsRegCarlsonRContinuation
theorem _root_.solution {t : ℂ} {z : ι → ℂ}
    {G : (ι → ℂ) → ℂ} (hG : IsRegCarlsonRContinuation t z G)
    {b : ι → ℂ} (hb : b ∈ mvBetaConvergent) :
    G b = regCarlsonRIntegral t b z := hG.2 hb
end IsRegCarlsonRContinuation
end DirichletTransform
