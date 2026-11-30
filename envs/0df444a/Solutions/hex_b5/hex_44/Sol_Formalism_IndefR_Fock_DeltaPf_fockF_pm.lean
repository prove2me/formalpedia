-- Prove2me | solution 1 for Formalism.IndefR.Fock.DeltaPf.fockF_pm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:44:13.827965+00:00
-- url     : https://prove2.me/submissions/017ac0a1-e62b-4891-a05f-ac906205423e

import Definitions.hex_57.hex_06.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_SquareNormIntegralNonneg
import Definitions.hex_f7.hex_f9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HookBound
import Definitions.hex_2d.hex_4c.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_DeltaPf
import Theorems.hex_f4.hex_e6.Thm_Formalism_IndefR_Fock_DeltaPf_fockF_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.DeltaPf
open Formalism.REAL
namespace Formalism.IndefR.Fock.DeltaPf
theorem _root_.solution {σ : Type*} {f g : MvPolynomial σ ℂ} (h : PmEq f g) : fockF f f = fockF g g := by
  unfold PmEq at h
  rcases h with rfl | rfl
  · rfl
  · exact fockF_neg g
end Formalism.IndefR.Fock.DeltaPf
