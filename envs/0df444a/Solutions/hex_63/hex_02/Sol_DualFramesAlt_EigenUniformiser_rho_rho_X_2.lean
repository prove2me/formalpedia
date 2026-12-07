-- Prove2me | solution 2 for DualFramesAlt.EigenUniformiser.rho_rho_X
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:54:40.963978+00:00
-- url     : https://prove2.me/submissions/b21340c0-f321-45ee-8351-a2d535f9353e

import Mathlib
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdOfCoeffSubstXPowNeZero
import Definitions.hex_cf.hex_f2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenUniformiser
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.EigenUniformiser
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] {Δ : Type*} [Group Δ] [Fintype Δ] [IsCyclic Δ]
variable (D : Data O Δ)
theorem solution (δ ε : Δ) : D.ρ δ (D.ρ ε X) = D.ρ (δ * ε) X := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
