-- Prove2me | solution 1 for Formalism.IndefR.FWT.rhoOr_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T12:27:41.022544+00:00
-- url     : https://prove2.me/submissions/42723095-7074-46f3-9cb2-6fc30c2a6105

import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module
open Formalism Formalism.IndefR Formalism.IndefR.FWT
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Arith Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.L2.Pj
variable {K L : Type} [Field K] [Field L] [Algebra K L] {C : Type} [AddCommGroup C] [Module K C] {n : ℕ}
  {H : Type} [AddCommGroup H] [Module ℂ H] {X : Type} [AddCommGroup X] [Module ℂ X]
variable {G : Type} [Group G] {WL : Type} [AddCommGroup WL] [Module L WL]
namespace Formalism.IndefR.FWT
theorem _root_.solution {σ : L →+* ℂ} {j : WL →ₛₗ[σ] H} {e : H →ₗ[ℂ] X} {act : G → X →ₗ[ℂ] X} {chi : G →* Lˣ}
    (h : ∃ ρ, RhoIs σ j e act chi ρ) : RhoIs σ j e act chi (rhoOr σ j e act chi) := by
  rw [rhoOr, dif_pos h]
  exact h.choose_spec
end Formalism.IndefR.FWT
