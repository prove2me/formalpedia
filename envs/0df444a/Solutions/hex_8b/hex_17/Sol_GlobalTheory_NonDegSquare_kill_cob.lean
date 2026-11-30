-- Prove2me | solution 1 for GlobalTheory.NonDegSquare.kill_cob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:40:11.616516+00:00
-- url     : https://prove2.me/submissions/0ccc31d7-201b-4416-9c81-a1ad12256948

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_8f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsIntegralGaugedFormalGroupLawSelfConjugateSquar
import Definitions.hex_bc.hex_22.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NonDegenerateFormalBiextensionSquare
import Theorems.hex_be.hex_8b.Thm_GlobalTheory_NonDegSquare_kill_subst
import Theorems.hex_81.hex_8e.Thm_GlobalTheory_NonDegSquare_kp_gp
import Theorems.hex_3c.hex_a8.Thm_GlobalTheory_NonDegSquare_ev_inj
import Theorems.hex_a6.hex_39.Thm_GlobalTheory_NonDegSquare_law_zero
import Theorems.hex_da.hex_2c.Thm_GlobalTheory_NonDegSquare_kp_law
import Theorems.hex_8c.hex_8f.Thm_GlobalTheory_NonDegSquare_kp_gp_inj
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_57.hex_28.Thm_GlobalTheory_RowLawSquare_formalAdd_eq
import Theorems.hex_a3.hex_39.Thm_GlobalTheory_RowLawSquare_zc_addOf
import Theorems.hex_67.hex_8a.Thm_GlobalTheory_RowLawSquare_zc_addP
import Theorems.hex_b6.hex_7d.Thm_GlobalTheory_RowLawSquare_zc_col
import Theorems.hex_5e.hex_32.Thm_GlobalTheory_RowLawSquare_zc_gp
import Theorems.hex_a6.hex_7d.Thm_GlobalTheory_RowLawSquare_zc_pt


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
theorem _root_.solution (col : Fin 2) (b : MvPowerSeries (Fin 2 × Fin dd) C) :
    killCompl (emb dd fun _ => col) (cob (Y.rawSelf p) b) =
      ev (n := 2) ![addOf Y.B.G.F (pt C dd 0) (pt C dd 1)] (subst (inj col (pt C dd (0 : Fin 1))) b) -
        ev (n := 2) ![pt C dd 0] (subst (inj col (pt C dd (0 : Fin 1))) b) -
        ev (n := 2) ![pt C dd 1] (subst (inj col (pt C dd (0 : Fin 1))) b) := by
  rw [ev_inj col (zc_addOf Y _ _), ev_inj col (zc_pt _), ev_inj col (zc_pt _), cob, map_sub, map_sub,
    kill_subst _ (zc_addP Y p (zc_gp _) (zc_gp _)), kill_subst _ (zc_gp _), kill_subst _ (zc_gp _),
    ← kp_gp_inj, ← kp_gp_inj]
  congr 3
  funext x
  have e := congrFun (kp_law Y (emb dd fun _ : Fin 2 => col) (zc_col (zc_gp (0 : Fin 2)) x.1)
    (zc_col (zc_gp (1 : Fin 2)) x.1)) x.2
  rw [kp_gp, kp_gp] at e
  rw [formalAdd_eq Y p (zc_gp _) (zc_gp _)]
  refine e.trans ?_
  unfold inj
  split_ifs
  · rfl
  · rw [law_zero]
end GlobalTheory.NonDegSquare
