-- Prove2me | solution 1 for GlobalTheory.TraceIncl.card_stab
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T12:26:37.215595+00:00
-- url     : https://prove2.me/submissions/9540c680-980f-415a-8653-011fab0c3de7

import Mathlib
import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_0f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassPresBasic
import Definitions.hex_83.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InjAndRatOfLi
import Theorems.hex_bb.hex_78.Thm_Formalism_IndefR_Bridge_card_stab_translate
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
open Formalism.IndefR.Bridge Formalism.L2.DIV NumberField GlobalTheory.PresBasic
open GlobalTheory GlobalTheory.TraceIncl
variable {G Γ W K X : Type} [Group G] [Group Γ] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [Field K]
  [NumberField K] [StarRing K] [AddCommGroup X] [Module ℂ X] {ι : Γ →* G} {S : CSD K} {σ : K →+* ℂ} {ρ : Γ →* Module.End ℂ W}
  {J : Subgroup G} {χ : J →* ℂˣ} (P : ClassPres ι S σ ρ J χ) (k : G → W →ₗ[ℂ] X)
theorem _root_.solution (γ : Γ) (y : G) (j : J) : Nat.card (stab ι J (ι γ * y * j)) = Nat.card (stab ι J y) := by
  first
  | exact (Formalism.IndefR.Bridge.card_stab_translate J y γ j)
  | (intros; exact (Formalism.IndefR.Bridge.card_stab_translate J y γ j))
  | (apply Formalism.IndefR.Bridge.card_stab_translate <;> first | assumption | infer_instance)
