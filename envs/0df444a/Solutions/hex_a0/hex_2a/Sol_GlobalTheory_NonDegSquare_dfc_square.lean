-- Prove2me | solution 1 for GlobalTheory.NonDegSquare.dfc_square
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:06:33.341381+00:00
-- url     : https://prove2.me/submissions/89fd1a91-349c-4c83-a0c9-9c98b4c20872

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_8f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsIntegralGaugedFormalGroupLawSelfConjugateSquar
import Definitions.hex_bc.hex_22.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NonDegenerateFormalBiextensionSquare
import Theorems.hex_5e.hex_2d.Thm_GlobalTheory_RowLawSquare_col_addP
import Theorems.hex_ab.hex_32.Thm_GlobalTheory_RowLawSquare_hAt_eq
import Theorems.hex_67.hex_8a.Thm_GlobalTheory_RowLawSquare_zc_addP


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
open scoped BigOperators
open MvPowerSeries Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.RowLawSquare ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.NonDegSquare
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
  (Y : FBChart C V O dd) {σ τ : Type}
variable {d : ℕ} {I0 : Type} [Fintype I0] (p : SelfData Y d I0)
namespace GlobalTheory.NonDegSquare
theorem _root_.solution {a b c : Fin 2 × Fin dd → MvPowerSeries τ C} (ha : Zc a) (hb : Zc b) (hc : Zc c) :
    hAt (Y.rawSelf p) a b + hAt (Y.rawSelf p) a c - hAt (Y.rawSelf p) a (addP (Y.rawSelf p) b c) =
      ∑ k, dfc Y (colOf a k) (colOf b k) (colOf c k) := by
  rw [hAt_eq Y p ha hb, hAt_eq Y p ha hc, hAt_eq Y p ha (zc_addP Y p hb hc), col_addP Y p hb hc,
    col_addP Y p hb hc, add_add_add_comm, add_sub_add_comm, Fin.sum_univ_two]
  rfl
end GlobalTheory.NonDegSquare
