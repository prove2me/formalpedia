-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.pair_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T09:22:20.045211+00:00
-- url     : https://prove2.me/submissions/292965fd-775b-4bf8-a728-12f6fa89e222

import Definitions.hex_e9.hex_12.Def_Formalism_LocalToGlobal_CharacterGerms_TripleSubstSecondCoordinate
import Definitions.hex_14.hex_22.Def_Formalism_LocalToGlobal_CharacterGerms_ValuationEqPairOfBiadditiveCross
import Theorems.hex_9b.hex_45.Thm_Formalism_L2_FormalSeriesBounds_VP_Aterm_eq
import Theorems.hex_89.hex_a6.Thm_Formalism_L2_FormalSeriesBounds_VP_hRow_eq
import Theorems.hex_d3.hex_e8.Thm_Formalism_BaseCaseIdentities_HasWtG_mul
import Theorems.hex_0a.hex_50.Thm_Formalism_BaseCaseIdentities_HasWtG_pow
import Theorems.hex_48.hex_3f.Thm_Formalism_BaseCaseIdentities_HasWt_mul
import Theorems.hex_70.hex_f1.Thm_Formalism_BaseCaseIdentities_HasWt_pow
import Theorems.hex_db.hex_a2.Thm_Formalism_BaseCaseIdentities_OrdGE_mul
import Theorems.hex_aa.hex_42.Thm_Formalism_BaseCaseIdentities_OrdGE_pow
import Theorems.hex_bb.hex_13.Thm_Formalism_L2_FormalSeriesBounds_EqOn_mul
import Theorems.hex_bb.hex_3a.Thm_Formalism_L2_FormalSeriesBounds_EqOn_mvExp
import Theorems.hex_6d.hex_fa.Thm_Formalism_L2_FormalSeriesBounds_EqOn_pow
import Theorems.hex_1b.hex_11.Thm_Formalism_L2_FormalSeriesBounds_IsIU_mul
import Theorems.hex_d3.hex_c3.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul
import Theorems.hex_66.hex_df.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_pow
import Theorems.hex_2f.hex_8a.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_X
import Theorems.hex_dc.hex_8f.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_actAt
import Theorems.hex_d6.hex_e3.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_hAt
import Theorems.hex_c3.hex_42.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_pull1Pt
import Theorems.hex_66.hex_97.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_smul
import Theorems.hex_6b.hex_98.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_subst_eq
import Theorems.hex_7f.hex_c0.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_toAllS
import Theorems.hex_65.hex_9d.Thm_Formalism_L2_FormalSeriesBounds_VP_constantCoeff_pair_substitution
import Theorems.hex_32.hex_72.Thm_Formalism_L2_FormalSeriesBounds_VP_constantCoeff_triple_substitution
import Theorems.hex_35.hex_74.Thm_Formalism_L2_FormalSeriesBounds_VP_exp_add
import Theorems.hex_05.hex_fd.Thm_Formalism_L2_FormalSeriesBounds_VP_exp_nsmul
import Theorems.hex_e0.hex_5d.Thm_Formalism_L2_FormalSeriesBounds_VP_hAt_subst
import Theorems.hex_f6.hex_93.Thm_Formalism_L2_FormalSeriesBounds_VP_int_actAt
import Theorems.hex_40.hex_cb.Thm_Formalism_L2_FormalSeriesBounds_VP_integral_pair_substitution
import Theorems.hex_bc.hex_7a.Thm_Formalism_L2_FormalSeriesBounds_VP_integral_triple_substitution
import Theorems.hex_e9.hex_ea.Thm_Formalism_L2_FormalSeriesBounds_VP_pair_id
import Theorems.hex_73.hex_81.Thm_Formalism_L2_FormalSeriesBounds_VP_pullback_one_var_mul
import Theorems.hex_9e.hex_44.Thm_Formalism_L2_FormalSeriesBounds_VP_subst_exp
import Theorems.hex_45.hex_aa.Thm_Formalism_L2_FormalSeriesBounds_VP_subst_smul
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_04.hex_23.Thm_P2M_Formalism_L2_FormalSeriesBounds_VP_cc_mvExp__a585da84af78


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
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {d : ℕ} [NeZero d]
  {Orb : Type} [Fintype Orb] {I : Orb → Fin 2 → Type} [∀ o g, Fintype (I o g)]
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution (Y : FBChart C V O dd) (p : ∀ o, PairData Y d (I o)) : PairSt Y p := by
  intro _ π hπ o
  have hX := hπ.cc o 0
  have hZ := hπ.cc o 1
  have hwX := VP.cc_actAt Y Y.w0 hX
  have hwZ := VP.cc_actAt Y Y.w0 hZ
  have hbZ := VP.cc_actAt Y (star Y.w0) hZ
  have hid := VP.pair_id Y hX hZ
  set W : PS C 1 dd := MvPowerSeries.subst (VP.P2 (VP.actAt Y Y.w0 (π o 0)) (π o 1)) Y.B.sy *
    MvPowerSeries.subst (VP.P2 (π o 0) (π o 1)) (Y.B.ad Y.w0) *
    MvPowerSeries.subst (VP.P3 (π o 0) (VP.actAt Y Y.w0 (π o 1)) (VP.actAt Y (star Y.w0) (π o 1))) Y.B.ph2 with hW
  have hWi : IntS V W :=
    ((IntS.subst (VP.constantCoeff_pair_substitution hwX hZ) (VP.integral_pair_substitution (VP.int_actAt Y _ hX (hπ.int o 0)) (hπ.int o 1)) Y.intSy).mul
      (IntS.subst (VP.constantCoeff_pair_substitution hX hZ) (VP.integral_pair_substitution (hπ.int o 0) (hπ.int o 1)) (Y.intAd _))).mul
      (IntS.subst (VP.constantCoeff_triple_substitution hX hwZ hbZ) (VP.integral_triple_substitution (hπ.int o 0) (VP.int_actAt Y _ hZ (hπ.int o 1))
        (VP.int_actAt Y _ hZ (hπ.int o 1))) Y.intPh2)
  have hW1 : MvPowerSeries.constantCoeff W = 1 := by rw [← hid, VP.cc_mvExp']
  refine ⟨W ^ Y.k, ⟨hWi.pow _, by rw [map_pow, hW1, one_pow, V.v.map_one]⟩, ?_⟩
  have c1 := VP.cc_hAt Y hX hwZ
  have c2 := VP.cc_hAt Y hZ hwX
  have c3 := VP.cc_hAt Y hX hZ
  have hprod : Aterm Y π (o, 0) (o, 1) * Aterm Y π (o, 1) (o, 0) =
      W ^ Y.k * mvExp ((Y.k : C) • VP.hAt Y (π o 0) (π o 1)) := by
    rw [VP.Aterm_eq Y π hπ.cc, VP.Aterm_eq Y π hπ.cc, ← VP.exp_add (VP.cc_smul _ c1) (VP.cc_smul _ c2), ← hid,
      ← VP.exp_nsmul (by rw [map_sub, map_add, c1, c2, c3]; simp),
      ← VP.exp_add (VP.cc_smul _ (by rw [map_sub, map_add, c1, c2, c3]; simp)) (VP.cc_smul _ c3)]
    congr 1
    rw [← smul_add, ← smul_add]
    congr 1
    ring
  have hE : ∀ g i, MvPowerSeries.constantCoeff ((Y.raw (p o)).expPt g i) = 0 := fun g i => by
    rw [← VP.cc_toAllS o, ← hπ.pull o g i]
    exact (VP.cc_subst_eq (VP.cc_pull1Pt Y p) _).trans (hπ.cc o g i)
  have hpull : pull1 Y p (mvExp ((Y.k : C) • VP.hAt Y (π o 0) (π o 1))) = toAllS o (mvExp (Y.raw (p o)).hRow) := by
    unfold pull1 toAllS
    rw [VP.subst_exp (VP.cc_pull1Pt Y p) (VP.cc_smul _ c3), VP.subst_smul (VP.cc_pull1Pt Y p),
      VP.hAt_subst Y (VP.cc_pull1Pt Y p) hX hZ, VP.hRow_eq,
      VP.subst_exp (fun _ => VP.cc_X _) (VP.cc_smul _ (VP.cc_hAt Y (hE 0) (hE 1))),
      VP.subst_smul (fun _ => VP.cc_X _), VP.hAt_subst Y (fun _ => VP.cc_X _) (hE 0) (hE 1)]
    congr 3
    · funext i; exact hπ.pull o 0 i
    · funext i; exact hπ.pull o 1 i
  rw [← VP.pullback_one_var_mul, hprod, VP.pullback_one_var_mul, hpull]
end Formalism.L2.FormalSeriesBounds
