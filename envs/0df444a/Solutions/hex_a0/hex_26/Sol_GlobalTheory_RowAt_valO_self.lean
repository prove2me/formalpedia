-- Prove2me | solution 1 for GlobalTheory.RowAt.valO_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T14:47:05.548508+00:00
-- url     : https://prove2.me/submissions/d4ce72ea-e9f6-49d0-b053-3d1552e9dc8e

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_77.hex_19.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ValEqSelfStatement
import Definitions.hex_4c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ChartValuesBoundProductsOnPlanes
import Theorems.hex_6a.hex_bb.Thm_Formalism_L2_FormalSeriesBounds_val_self
import Theorems.hex_46.hex_0a.Thm_GlobalTheory_T_valEqSelfSt_of_hyps


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.RowAt
namespace GlobalTheory.RowAt
theorem _root_.solution : ∀ (C : Type) [Field C] [CharZero C] (V : VF C) (O : Type) [CommRing O] [StarRing O] (dd : ℕ) (Y : FBChart C V O dd) (d : ℕ) [NeZero d] (Orb : Type) [Fintype Orb] (I0 : Orb → Type) [∀ o, Fintype (I0 o)] (p : ∀ o, SelfData Y d (I0 o)) (H : ∀ o, (Y.rawSelf (p o)).Hyps V) (Ls : LetSys C dd) (N n : ℕ) (pl : Fin N × Fin 2 ↪ Fin n) (ν : ℝ), SelfSep Y p → (ν : EReal) ≤ Y.nuPlE Ls n → RF.ValO (fun o => (Y.rawSelf (p o)).rowData (H o)) N (imgFamS Y p Ls pl) ν := by
  intro C _ _ V O _ _ dd Y d _ Orb _ I0 _ p H Ls N n pl ν hs hν
  rintro Po ⟨P, hP, hQ⟩ kind hk S t ht gr hg
  have h := hν.trans (val_self Y p H Ls n hs (GlobalTheory.T.valEqSelfSt_of_hyps C V O dd Y d Orb I0 p H Ls n) N pl P hP Po hQ kind hk S t ht gr hg)
  exact WithBot.coe_le_coe.1 h
end GlobalTheory.RowAt
