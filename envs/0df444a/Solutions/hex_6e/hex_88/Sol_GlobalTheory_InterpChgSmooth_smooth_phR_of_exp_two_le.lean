-- Prove2me | solution 1 for GlobalTheory.InterpChgSmooth.smooth_phR_of_exp_two_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T13:13:28.1906+00:00
-- url     : https://prove2.me/submissions/a9c0794e-849d-44a1-a291-1425110b36cb

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_d0.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPotentialSmooth
import Definitions.hex_14.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothGreenPotentialWeight
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a3.hex_f3.Thm_GlobalTheory_InterpChgSmooth_smooth_phR
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
set_option autoImplicit false
namespace GlobalTheory.InterpChgSmooth
theorem _root_.solution : Hypotheses2 → HypothesesH → OnObj fun _ O _ T _ _ =>
    ∀ c, ∀ R : ℝ, Real.exp 2 ≤ R → ∀ w : Wt O.Y, (T.M c).Smooth ((T.F c).phR R w) := by
  intro h₁ h₂ D O hO hf A T H h c R hR w a
  have h2 : (2 : ℝ) ≤ R := by
    have := Real.add_one_le_exp (2 : ℝ)
    linarith
  exact GlobalTheory.InterpChgSmooth.smooth_phR h₁ h₂ D O hO hf A T H h c w a R h2
end GlobalTheory.InterpChgSmooth
