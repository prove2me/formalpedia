-- Prove2me | solution 1 for Formalism.IndefR.Bridge.ClassPres.decC_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:06:58.912157+00:00
-- url     : https://prove2.me/submissions/b59cf85d-6df2-470a-8156-2398a93bb23b

import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_a8.hex_9c.Def_Formalism_LocalToGlobal_IndefiniteReal_BridgeLemmas
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Bridge
open Formalism.L2.DIV
open Formalism.IndefR.Bridge.ClassPres
variable {G Γ : Type} [Group G] [Group Γ] {ι : Γ →* G}
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {S : CSD K} {σ : K →+* ℂ} {ρ : Γ →* Module.End ℂ W} {J : Subgroup G} {χ : J →* ℂˣ}
  (P : ClassPres ι S σ ρ J χ)
namespace Formalism.IndefR.Bridge.ClassPres
theorem _root_.solution (γ : Γ) (c : S.Cl) (k : J) : P.decC (ι γ * P.y c * k) = c := by
  exact (P.reps (ι γ * P.y c * k)).unique (P.reps (ι γ * P.y c * k)).exists.choose_spec ⟨γ, k, rfl⟩
end Formalism.IndefR.Bridge.ClassPres
