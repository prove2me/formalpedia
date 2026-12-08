-- Prove2me | solution 3 for Formalism.MainNotions.FormalGroupSystem.Pf.ea_applyD_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:54:45.313085+00:00
-- url     : https://prove2.me/submissions/4855cae8-154e-47b4-ab5c-941594fc19ce

import Definitions.hex_ed.hex_f0.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaDegreeMapDomain
import Definitions.hex_11.hex_17.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaApplyDScale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
theorem solution {σ τ K : Type} [Field K] (f : MvPowerSeries σ K) :
    applyD (0 : MvPolynomial σ (MvPolynomial τ ℤ)) f = 0 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold MvPolynomial; first | rfl | simp_all | ring | omega | grind | aesop)
