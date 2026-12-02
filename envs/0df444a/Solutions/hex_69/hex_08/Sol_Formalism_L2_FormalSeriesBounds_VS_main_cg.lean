-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VS.main_cg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:15:13.716221+00:00
-- url     : https://prove2.me/submissions/0c0c4348-47c5-4f61-9b54-db6c0edbe995

import Definitions.hex_21.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsE
import Definitions.hex_f6.hex_96.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsU
import Theorems.hex_35.hex_0a.Thm_Formalism_L2_FormalSeriesBounds_VS_HK_zeroR
import Theorems.hex_ca.hex_ca.Thm_Formalism_L2_FormalSeriesBounds_VS_HK_sumL
import Theorems.hex_34.hex_72.Thm_Formalism_L2_FormalSeriesBounds_VS_HK_sumR
import Theorems.hex_61.hex_0a.Thm_Formalism_L2_FormalSeriesBounds_VS_HK_pair
import Theorems.hex_d1.hex_86.Thm_Formalism_L2_FormalSeriesBounds_VS_HK_gram
import Theorems.hex_df.hex_bb.Thm_Formalism_BaseCaseIdentities_HasWt_sum
import Theorems.hex_fc.hex_59.Thm_Formalism_BaseCaseIdentities_OrdGE_sum
import Theorems.hex_82.hex_79.Thm_Formalism_L2_FormalSeriesBounds_InL_sum
import Theorems.hex_2c.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_sum
import Theorems.hex_a8.hex_27.Thm_Formalism_L2_FormalSeriesBounds_VP_GoodPt_act
import Theorems.hex_e3.hex_84.Thm_Formalism_L2_FormalSeriesBounds_VP_hs
import Theorems.hex_20.hex_b4.Thm_Formalism_L2_FormalSeriesBounds_VS_Cg_sum
import Theorems.hex_11.hex_fd.Thm_Formalism_L2_FormalSeriesBounds_VS_Cg_symm
import Theorems.hex_84.hex_23.Thm_Formalism_L2_FormalSeriesBounds_VS_Cg_trans
import Theorems.hex_35.hex_ff.Thm_Formalism_L2_FormalSeriesBounds_VS_GImg_act
import Theorems.hex_57.hex_e0.Thm_Formalism_L2_FormalSeriesBounds_VS_GK_col
import Theorems.hex_85.hex_57.Thm_Formalism_L2_FormalSeriesBounds_VS_GK_ind
import Theorems.hex_b8.hex_83.Thm_Formalism_L2_FormalSeriesBounds_VS_GK_mulG
import Theorems.hex_7b.hex_78.Thm_Formalism_L2_FormalSeriesBounds_VS_GK_sum
import Theorems.hex_60.hex_5a.Thm_Formalism_L2_FormalSeriesBounds_VS_kCol_eq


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
variable {Y p} {γ γ' : Orb → Fin 2 → Fin 2 → Pt C 1 dd} (hs : SelfSep Y p) (hG : ∀ o, GmPack Y (p o) (γ o) (γ' o))
include hs hG
namespace Formalism.L2.FormalSeriesBounds.VS
theorem _root_.solution :
    Cg V (AA Y p) (∑ col, HK Y p (kCol Y p col) (lamAct Y p Y.w0 * kCol Y p col))
      (∑ o, ∑ col, HK Y p (lamG Y p o col 0 * ind (o, 0)) (lamG Y p o col 1 * ind (o, 1))) := by
  classical
  have hA := cc_AA Y p
  have ha : ∀ (col : Fin 2) (s : Orb × Fin 2), GK Y p (lamG Y p s.1 col s.2 * ind s) :=
    fun col s => GK.mulG hs hG s.1 col s.2 (GK_ind hs hG s)
  have e1 : ∀ col : Fin 2, Cg V (AA Y p) (HK Y p (kCol Y p col) (lamAct Y p Y.w0 * kCol Y p col))
      (∑ s : Orb × Fin 2, ∑ t : Orb × Fin 2, HK Y p (lamG Y p s.1 col s.2 * ind s)
        (lamG Y p t.1 col t.2 * (lamAct Y p Y.w0 * ind t))) := by
    intro col
    have hK : GK Y p (lamAct Y p Y.w0 * kCol Y p col) := GK.act Y p Y.w0 (GK_col Y p col)
    have hsum := HK_sumL Y p Finset.univ (κ := fun s : Orb × Fin 2 => lamG Y p s.1 col s.2 * ind s)
      (fun s _ => ha col s) hK
    beta_reduce at hsum
    rw [← kCol_eq] at hsum
    refine Cg.trans hA hsum (Cg.sum hA Finset.univ fun s _ => ?_)
    have hR := HK_sumR Y p Finset.univ
      (κ := fun t : Orb × Fin 2 => lamG Y p t.1 col t.2 * (lamAct Y p Y.w0 * ind t))
      (fun t _ => GK.mulG hs hG t.1 col t.2 (GK.act Y p Y.w0 (GK_ind hs hG t))) (ha col s)
    beta_reduce at hR
    have hE : (∑ t : Orb × Fin 2, lamG Y p t.1 col t.2 * (lamAct Y p Y.w0 * ind t)) =
        lamAct Y p Y.w0 * kCol Y p col := by
      rw [kCol_eq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [hE] at hR
    exact hR
  have e2 : Cg V (AA Y p) (∑ col : Fin 2, HK Y p (kCol Y p col) (lamAct Y p Y.w0 * kCol Y p col))
      (∑ s : Orb × Fin 2, ∑ t : Orb × Fin 2,
        HK Y p (ind s) (if t = (s.1, 1 - s.2) then lamAct Y p Y.w0 * ind t else 0)) := by
    refine Cg.trans hA (Cg.sum hA Finset.univ fun col _ => e1 col) ?_
    rw [Finset.sum_comm]
    refine Cg.sum hA Finset.univ fun s _ => ?_
    rw [Finset.sum_comm]
    exact Cg.sum hA Finset.univ fun t _ =>
      HK_gram hs hG s.1 t.1 s.2 t.2 (GK.act Y p Y.w0 (GK_ind hs hG t))
  have e3 : ∀ s : Orb × Fin 2, (∑ t : Orb × Fin 2,
      HK Y p (ind s) (if t = (s.1, 1 - s.2) then lamAct Y p Y.w0 * ind t else 0)) =
      HK Y p (ind s) (lamAct Y p Y.w0 * ind (s.1, 1 - s.2)) := by
    intro s
    simp only [apply_ite (HK Y p (ind s)), HK_zeroR, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have e4 : (∑ s : Orb × Fin 2, HK Y p (ind s) (lamAct Y p Y.w0 * ind (s.1, 1 - s.2))) =
      ∑ o : Orb, (HK Y p (ind (o, 0)) (lamAct Y p Y.w0 * ind (o, 1)) +
        HK Y p (ind (o, 1)) (lamAct Y p Y.w0 * ind (o, 0))) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [Fin.sum_univ_two]
    simp
  have e5 : Cg V (AA Y p) (∑ o : Orb, (HK Y p (ind (o, 0)) (lamAct Y p Y.w0 * ind (o, 1)) +
      HK Y p (ind (o, 1)) (lamAct Y p Y.w0 * ind (o, 0)))) (∑ o : Orb, HK Y p (ind (o, 0)) (ind (o, 1))) :=
    Cg.sum hA Finset.univ fun o _ => HK_pair Y p (GK_ind hs hG (o, 0)) (GK_ind hs hG (o, 1))
  have e6 : Cg V (AA Y p)
      (∑ o, ∑ col, HK Y p (lamG Y p o col 0 * ind (o, 0)) (lamG Y p o col 1 * ind (o, 1)))
      (∑ o : Orb, HK Y p (ind (o, 0)) (ind (o, 1))) := by
    refine Cg.sum hA Finset.univ fun o _ => ?_
    have hμ : GK Y p (1 * ind (o, 1)) := by rw [one_mul]; exact GK_ind hs hG (o, 1)
    have e := HK_gram hs hG o o 0 1 hμ
    have hc : ((o, (1 : Fin 2)) = (o, 1 - 0)) := by simp
    rw [if_pos hc] at e
    simp only [one_mul] at e
    exact e
  have e23 := e2
  simp only [e3] at e23
  rw [e4] at e23
  exact Cg.trans hA e23 (Cg.trans hA e5 (Cg.symm hA e6))
end Formalism.L2.FormalSeriesBounds.VS
