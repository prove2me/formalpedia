-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.projSelf_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:16:26.700333+00:00
-- url     : https://prove2.me/submissions/8aec28d6-1e99-4bb8-8d3c-71e57ae0bb2c

import Definitions.hex_9a.hex_bd.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsCg
import Definitions.hex_21.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsE
import Theorems.hex_b8.hex_83.Thm_Formalism_L2_FormalSeriesBounds_VS_GK_mulG
import Theorems.hex_85.hex_57.Thm_Formalism_L2_FormalSeriesBounds_VS_GK_ind
import Theorems.hex_71.hex_52.Thm_Formalism_L2_FormalSeriesBounds_VS_toAllS_expPtS
import Theorems.hex_e3.hex_84.Thm_Formalism_L2_FormalSeriesBounds_VP_hs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {d : ℕ}
    [NeZero d] {Orb : Type} [Fintype Orb] {I0 : Orb → Type} [∀ o, Fintype (I0 o)]
    (Y : FBChart C V O dd) (p : ∀ o, SelfData Y d (I0 o)) (hG : ∀ o, GmPackSt Y (p o)) : ProjSelfSt Y p := by
  intro hs o g
  choose γ γ' hG using hG
  have h : ∀ col : Fin 2, VS.GK Y p (VS.lamG Y p o col g * VS.ind (o, g)) := fun col =>
    VS.GK.mulG hs hG o col g (VS.GK_ind hs hG (o, g))
  choose P hP hPe using h
  refine ⟨fun x => P x.1 x.2, fun x => (hP x.1).2 x.2, fun x => (hP x.1).1 x.2, fun x => ?_⟩
  obtain ⟨col, i⟩ := x
  rw [VS.toAllS_expPtS]
  exact hPe col i
end Formalism.L2.FormalSeriesBounds
