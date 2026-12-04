-- Prove2me | solution 1 for Formalism.IndefR.Bridge.adInner_ipOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:03:17.448889+00:00
-- url     : https://prove2.me/submissions/8410143e-f9b1-4f5c-b8a3-ec7322c5685c

import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_a8.hex_9c.Def_Formalism_LocalToGlobal_IndefiniteReal_BridgeLemmas
import Theorems.hex_b9.hex_17.Thm_Formalism_IndefR_Bridge_adForms_fd
import Theorems.hex_b1.hex_d6.Thm_Formalism_IndefR_Bridge_adInner_add_left
import Theorems.hex_f3.hex_34.Thm_Formalism_IndefR_Bridge_adInner_smul_left
import Theorems.hex_1e.hex_c8.Thm_Formalism_IndefR_Bridge_adInner_conj
import Theorems.hex_ed.hex_89.Thm_Formalism_IndefR_Bridge_adInner_pos
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add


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
noncomputable section
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Bridge
variable {G Γ : Type} [Group G] [Group Γ] {ι : Γ →* G}
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
variable {ρ : Γ →* Module.End ℂ W} {J : Subgroup G} {χ : J →* ℂˣ}
variable {I : Type} [Fintype I] {y : I → G}
namespace Formalism.IndefR.Bridge
theorem _root_.solution (hy : IsReps ι J y) (hst : ∀ i, Nat.card (stab ι J (y i)) ≠ 0)
    [FiniteDimensional ℂ W] : IPOnG (AdForms ι ρ J χ) (adInner ι J y) where
  fd := adForms_fd hy
  add _ _ _ := adInner_add_left _ _ _
  smul _ _ _ := adInner_smul_left _ _ _
  herm _ _ := adInner_conj _ _
  pos x hx := adInner_pos hy hst x.2 (fun h => hx (Subtype.ext h))
end Formalism.IndefR.Bridge
