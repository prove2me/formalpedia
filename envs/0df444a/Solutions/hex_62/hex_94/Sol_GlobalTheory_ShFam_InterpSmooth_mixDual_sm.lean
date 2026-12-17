-- Prove2me | solution 1 for GlobalTheory.ShFam.InterpSmooth.mixDual_sm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:44:20.66149+00:00
-- url     : https://prove2.me/submissions/7e8e52e6-72c9-4c9e-926c-1f6190ba8d9b

import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_af.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenMetricSmoothOfHodge
import Theorems.hex_d0.hex_ee.Thm_GlobalTheory_ShFam_InterpSmooth_mix_sm
import Theorems.hex_f8.hex_f3.Thm_GlobalTheory_ShFam_InterpSmooth_dual_sm
import Theorems.hex_2c.hex_06.Thm_GlobalTheory_LieMet_dualGram_posDef
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open scoped ContDiff ComplexOrder
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.InterpSmooth
variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {U : Set E'}
variable {n : ℕ}
namespace GlobalTheory.ShFam.InterpSmooth
theorem _root_.solution {s : E' → ℝ} {A B : E' → Matrix (Fin n) (Fin n) ℂ} (hs : ContDiffOn ℝ ∞ s U) (hA : EntSm A U)
    (hB : EntSm B U) (hpA : ∀ v ∈ U, (A v).PosDef) (hpB : ∀ v ∈ U, (B v).PosDef)
    (hs01 : ∀ v ∈ U, s v ∈ Set.Icc (0 : ℝ) 1) : EntSm (fun v => mixDual (s v) (A v) (B v)) U :=
  dual_sm (mix_sm hs (dual_sm hA hpA) (dual_sm hB hpB)) fun v hv =>
    mix_posDef (hs01 v hv) (dualGram_posDef (hpA v hv)) (dualGram_posDef (hpB v hv))
end GlobalTheory.ShFam.InterpSmooth
