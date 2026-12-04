-- Prove2me | solution 1 for Formalism.IndefR.Bridge.ClassPres.isom_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:45:40.330224+00:00
-- url     : https://prove2.me/submissions/3a6bf42f-9472-47eb-97dd-a3a03e7373f3

import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_a8.hex_9c.Def_Formalism_LocalToGlobal_IndefiniteReal_BridgeLemmas
import Theorems.hex_2b.hex_c5.Thm_Formalism_IndefR_Bridge_ClassPres_card_stab
import Theorems.hex_22.hex_de.Thm_Formalism_IndefR_Bridge_ClassPres_ext_rep
import Theorems.hex_47.hex_80.Thm_Formalism_IndefR_Bridge_ClassPres_sigma_csum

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
theorem _root_.solution (P : ClassPres ι S σ ρ J χ) : P.Isom := by
  unfold ClassPres.Isom
  intro f f'
  rw [P.sigma_csum f f']
  unfold adInner
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [P.card_stab c, P.ext_rep f c, P.ext_rep f' c]
end Formalism.IndefR.Bridge.ClassPres
