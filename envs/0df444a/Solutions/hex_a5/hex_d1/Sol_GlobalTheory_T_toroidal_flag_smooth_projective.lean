-- Prove2me | solution 1 for GlobalTheory.T.toroidal_flag_smooth_projective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:23:26.62866+00:00
-- url     : https://prove2.me/submissions/5f07651c-1781-4b7c-86ab-bd7518c08879

import Mathlib
import Definitions.hex_f9.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ToroidalFlagSmoothProjective
import Mathlib
import Definitions.hex_a7.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BarCompSubsetClosure
import Definitions.hex_16.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ToroidalFlagSmoothProjectiveStatement
import Theorems.hex_41.hex_c4.Thm_GlobalTheory_CompanionTheory_FlagSmooth_smooth_proj_flagStr
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.CompHS
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (T : GlobalTheory.CompHS.TorFlag Xo c), ∃ d : ℕ, SmoothOfRelativeDimension d (GlobalTheory.CompHS.flagStr T.X) ∧ IsProjOver (GlobalTheory.CompHS.flagStr T.X) := by
  first | exact @GlobalTheory.CompanionTheory.FlagSmooth.smooth_proj_flagStr | exact GlobalTheory.CompanionTheory.FlagSmooth.smooth_proj_flagStr | (intros; apply GlobalTheory.CompanionTheory.FlagSmooth.smooth_proj_flagStr <;> assumption)
end _root_.GlobalTheory.T
