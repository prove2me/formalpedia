-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VS.pullback_exp_column
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:06:15.576093+00:00
-- url     : https://prove2.me/submissions/0bd25d62-c276-4283-8797-b876cbed99d2

import Definitions.hex_21.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsE
import Definitions.hex_f6.hex_96.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsU
import Theorems.hex_ff.hex_a4.Thm_Formalism_BaseCaseIdentities_HasWt_zero
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_06.hex_48.Thm_Formalism_BaseCaseIdentities_OrdGE_zero
import Theorems.hex_bb.hex_3a.Thm_Formalism_L2_FormalSeriesBounds_EqOn_mvExp
import Theorems.hex_f4.hex_82.Thm_Formalism_L2_FormalSeriesBounds_InL_zero
import Theorems.hex_56.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_zero
import Theorems.hex_a8.hex_27.Thm_Formalism_L2_FormalSeriesBounds_VP_GoodPt_act
import Theorems.hex_99.hex_6e.Thm_Formalism_L2_FormalSeriesBounds_VP_GoodPt_zero
import Theorems.hex_e6.hex_3a.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_hL
import Theorems.hex_6b.hex_98.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_subst_eq
import Theorems.hex_b8.hex_00.Thm_Formalism_L2_FormalSeriesBounds_VP_eval_two_points_eq_subst
import Theorems.hex_3d.hex_c0.Thm_Formalism_L2_FormalSeriesBounds_VP_expS_eq
import Theorems.hex_e0.hex_5d.Thm_Formalism_L2_FormalSeriesBounds_VP_hAt_subst
import Theorems.hex_f0.hex_57.Thm_Formalism_L2_FormalSeriesBounds_VP_subst_X
import Theorems.hex_9e.hex_44.Thm_Formalism_L2_FormalSeriesBounds_VP_subst_exp
import Theorems.hex_22.hex_7d.Thm_Formalism_L2_FormalSeriesBounds_VS_AA_eq
import Theorems.hex_35.hex_ff.Thm_Formalism_L2_FormalSeriesBounds_VS_GImg_act
import Theorems.hex_de.hex_ef.Thm_Formalism_L2_FormalSeriesBounds_VS_GImg_cc
import Theorems.hex_d3.hex_4a.Thm_Formalism_L2_FormalSeriesBounds_VS_GImg_zero
import Theorems.hex_d5.hex_ec.Thm_Formalism_L2_FormalSeriesBounds_VS_GK_zero
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero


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
open Formalism.L2.FormalSeriesBounds.VS
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {d : ℕ} [NeZero d]
  {Orb : Type} [Fintype Orb] {I0 : Orb → Type} [∀ o, Fintype (I0 o)]
variable (Y : FBChart C V O dd) (p : ∀ o, SelfData Y d (I0 o))
namespace Formalism.L2.FormalSeriesBounds.VS
theorem _root_.solution (col : Fin 2) :
    pull2 Y p (ev (n := 2) ![pt C dd col] (FB.expS C ((Y.k : C) • Y.B.hL C Y.h Y.w0))) =
      mvExp ((Y.k : C) • HK Y p (kCol Y p col) (lamAct Y p Y.w0 * kCol Y p col)) := by
  have hAA0 : ∀ q : Fin 2 × Fin dd, MvPowerSeries.constantCoeff (VP.linPt Y (uS Y p) q) = 0 :=
    fun q => cc_AA Y p q
  have hAA : MvPowerSeries.HasSubst (VP.linPt Y (uS Y p)) := by
    first
      | exact MvPowerSeries.hasSubst_of_constantCoeff_zero hAA0
      | exact MvPowerSeries.HasSubst.of_constantCoeff_nilpotent fun q => by
          rw [(hAA0) q]; exact IsNilpotent.zero
  have hb0 : ∀ q : Fin 1 × Fin dd, MvPowerSeries.constantCoeff (AA Y p (col, q.2)) = 0 :=
    fun q => cc_AA Y p _
  have hb : MvPowerSeries.HasSubst (fun q : Fin 1 × Fin dd => AA Y p (col, q.2)) := by
    first
      | exact MvPowerSeries.hasSubst_of_constantCoeff_zero hb0
      | exact MvPowerSeries.HasSubst.of_constantCoeff_nilpotent fun q => by
          rw [(hb0) q]; exact IsNilpotent.zero
  have hpc0 : ∀ q : Fin 1 × Fin dd,
      MvPowerSeries.constantCoeff ((![pt C dd col] : Fin 1 → Pt C 2 dd) q.1 q.2) = 0 := by
    rintro ⟨j, i⟩
    fin_cases j
    exact MvPowerSeries.constantCoeff_X _
  have hpc : MvPowerSeries.HasSubst
      (fun q : Fin 1 × Fin dd => (![pt C dd col] : Fin 1 → Pt C 2 dd) q.1 q.2) := by
    first
      | exact MvPowerSeries.hasSubst_of_constantCoeff_zero hpc0
      | exact MvPowerSeries.HasSubst.of_constantCoeff_nilpotent fun q => by
          rw [(hpc0) q]; exact IsNilpotent.zero
  have hp00 : ∀ q : Fin 1 × Fin dd,
      MvPowerSeries.constantCoeff ((![pt C dd 0] : Fin 1 → Pt C 1 dd) q.1 q.2) = 0 := by
    rintro ⟨j, i⟩
    fin_cases j
    exact MvPowerSeries.constantCoeff_X _
  have hp0 : MvPowerSeries.HasSubst
      (fun q : Fin 1 × Fin dd => (![pt C dd 0] : Fin 1 → Pt C 1 dd) q.1 q.2) := by
    first
      | exact MvPowerSeries.hasSubst_of_constantCoeff_zero hp00
      | exact MvPowerSeries.HasSubst.of_constantCoeff_nilpotent fun q => by
          rw [(hp00) q]; exact IsNilpotent.zero
  have hbX : ∀ i : Fin dd, MvPowerSeries.subst (fun q : Fin 1 × Fin dd => AA Y p (col, q.2))
      (MvPowerSeries.X ((0 : Fin 1), i) : MvPowerSeries (Fin 1 × Fin dd) C) = EK Y p (kCol Y p col) i := by
    intro i
    rw [MvPowerSeries.subst_X hb]
    exact AA_eq Y p col i
  have hF : MvPowerSeries.constantCoeff ((Y.k : C) • Y.B.hL C Y.h Y.w0) = 0 := by
    rw [MvPowerSeries.smul_eq_C_mul, map_mul, VP.cc_hL, mul_zero]
  have s1 : pull2 Y p (ev (n := 2) ![pt C dd col] (FB.expS C ((Y.k : C) • Y.B.hL C Y.h Y.w0))) =
      MvPowerSeries.subst (fun q : Fin 1 × Fin dd => AA Y p (col, q.2))
        (FB.expS C ((Y.k : C) • Y.B.hL C Y.h Y.w0)) := by
    unfold pull2 VP.linPull ev
    rw [MvPowerSeries.subst_comp_subst_apply hpc hAA]
    congr 1
    funext q
    rcases q with ⟨j, i⟩
    fin_cases j
    show MvPowerSeries.subst (VP.linPt Y (uS Y p)) (MvPowerSeries.X (col, i)) = _
    rw [MvPowerSeries.subst_X hAA]
    rfl
  rw [s1, VP.expS_eq _ hF, VP.subst_exp hb0 hF]
  congr 1
  rw [← MvPowerSeries.coe_substAlgHom hb, map_smul, MvPowerSeries.coe_substAlgHom]
  congr 1
  unfold FB.hL
  rw [VP.eval_two_points_eq_subst _ _ _ rfl]
  change MvPowerSeries.subst _ (VP.hAt Y (pt C dd 0) (comp1 (Y.B.actK C Y.w0) (pt C dd 0))) = _
  rw [VP.hAt_subst (u := pt C dd 0) (v := comp1 (Y.B.actK C Y.w0) (pt C dd 0)) (hA := hb0)
    (hu := fun i => by exact MvPowerSeries.constantCoeff_X _) (hv := fun i => by
    show MvPowerSeries.constantCoeff (MvPowerSeries.subst
      (fun q : Fin 1 × Fin dd => (![pt C dd 0] : Fin 1 → Pt C 1 dd) q.1 q.2) (Y.B.A.act Y.w0 i)) = 0
    rw [VP.cc_subst_eq hp00]
    exact (isEndo_act Y Y.w0).cc i)]
  show VP.hAt Y _ _ = VP.hAt Y (EK Y p (kCol Y p col)) (EK Y p (lamAct Y p Y.w0 * kCol Y p col))
  rw [← EK_act]
  congr 1
  · funext i
    exact hbX i
  · funext i
    show MvPowerSeries.subst (fun q : Fin 1 × Fin dd => AA Y p (col, q.2))
        (ev ![pt C dd 0] (Y.B.actK C Y.w0 i)) =
      MvPowerSeries.subst (fun q : Fin 1 × Fin dd => EK Y p (kCol Y p col) q.2) (Y.B.A.act Y.w0 i)
    unfold ev
    rw [MvPowerSeries.subst_comp_subst_apply hp0 hb]
    have hfun : (fun q : Fin 1 × Fin dd => MvPowerSeries.subst (fun q : Fin 1 × Fin dd => AA Y p (col, q.2))
        ((![pt C dd 0] : Fin 1 → Pt C 1 dd) q.1 q.2)) = fun q => EK Y p (kCol Y p col) q.2 := by
      funext q
      rcases q with ⟨j, i⟩
      fin_cases j
      exact hbX i
    rw [hfun]
    congr 1
end Formalism.L2.FormalSeriesBounds.VS
