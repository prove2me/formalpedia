-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBB.liftV_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:06:44.99615+00:00
-- url     : https://prove2.me/submissions/ce0a105c-934b-4537-82f5-f950eaa268ec

import Definitions.hex_39.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleWordMemBoundedLetterLists
import Definitions.hex_cd.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBBLiftV
import Theorems.hex_62.hex_34.Thm_Formalism_FourierDecayAlt_P_PBB_block_schur2
import Theorems.hex_0b.hex_68.Thm_Formalism_FourierDecayAlt_P_PBB_lift_block0
import Theorems.hex_3c.hex_ef.Thm_Formalism_FourierDecayAlt_P_PBB_rhs_eval2
import Theorems.hex_82.hex_cb.Thm_Formalism_FourierDecayAlt_P_PBB_pair_sum
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_8e.hex_46.Thm_Formalism_FourierDecayAlt_P_JCx1_needs_ptSize_loc
import Theorems.hex_5a.hex_aa.Thm_Formalism_FourierDecayAlt_P_PBB_blockPSD_pull
import Theorems.hex_8e.hex_48.Thm_Formalism_FourierDecayAlt_P_PBB_isProb_prod
import Theorems.hex_38.hex_42.Thm_Formalism_FourierDecayAlt_P_PBB_len_le_cnt
import Theorems.hex_db.hex_cc.Thm_Formalism_FourierDecayAlt_P_PBB_locProb_single
import Theorems.hex_65.hex_6a.Thm_Formalism_FourierDecayAlt_P_PBB_prod_univ_ite
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBB
open Finset Filter Topology NumberField MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)]
  [∀ x, InnerProductSpace ℂ (Wq x)]
namespace Formalism.FourierDecayAlt.P.PBB
theorem _root_.solution (S : C.HidaSetting E Wp Wq) (Λ : ℕ → ℕ → Fin S.f → ℝ) (hpos : C.ThmPPos S)
    (hL : ∀ v, KB.LiftLoc S v fun b s => Λ b s v) (ε : ℝ) (hε : 0 < ε) (i s : ℕ) (hs1 : 1 ≤ s) (hsi : s ≤ i)
    (hir : i ≤ S.G.r) (w : S.W) (hcnt : S.base.cnt w + C.Kst ≤ S.Ntop) :
    ∃ θ : Finset (Fin S.f) → S.W × S.W → ℝ,
      (∀ A, TB.IsProb (S.base.Wb (S.base.cnt w + C.Kst) ×ˢ S.base.Wb (S.base.cnt w + C.Kst)) (θ A)) ∧
      ∀ (Y : Finset (TB.Pt E)) (κa κw κb : TB.Pt E → TB.Pt E → ℂ),
        (∀ h ∈ Y, TB.level h = i - s) → KB.BlockPSD Y Y κa κw κb →
        ∀ (t t' : Fin S.f → ℂ), (∀ v, t v ≠ 0) → (∀ v, t' v ≠ 0) → ∀ A : Finset (Fin S.f),
          (∏ v ∈ A, ‖(t v)⁻¹ - (t' v)⁻¹‖ ^ C.Kst) * ‖KB.NstV S ε i s w Y κw t t'‖ ≤
            (∏ v ∈ A, Λ (i - s + 1) s v ^ C.Kst) *
              ∑ x ∈ S.base.Wb (S.base.cnt w + C.Kst) ×ˢ S.base.Wb (S.base.cnt w + C.Kst), θ A x *
                (((KB.NstV S ε i s x.1 Y κa t t).re + (KB.NstV S ε i s x.2 Y κb t' t').re) / 2) := by
  have hlen : ∀ v, (w.1 v).length + C.Kst ≤ S.Ntop := fun v => by have := len_le_cnt S w v; omega
  have H := fun v => hL v (i - s + 1) s (by omega) hs1 (by omega) (w.1 v) ⟨w, rfl⟩ (hlen v)
  have hbi : i - s + 1 + s - 1 = i := by omega
  have hb1 : i - s + 1 - 1 = i - s := by omega
  simp only [hbi, hb1] at H
  choose Up θp Um θm hUp hUm hblk using H
  have hwid : ∀ v, (w.1 v).length + C.Kst ≤ S.base.cnt w + C.Kst := fun v => by
    have := len_le_cnt S w v; omega
  have hUp' : ∀ v, KB.LocProb S v (S.base.cnt w + C.Kst) (Up v) (θp v) := fun v =>
    ⟨(hUp v).1, fun a ha => ⟨((hUp v).2 a ha).1, le_trans ((hUp v).2 a ha).2 (hwid v)⟩⟩
  have hUm' : ∀ v, KB.LocProb S v (S.base.cnt w + C.Kst) (Um v) (θm v) := fun v =>
    ⟨(hUm v).1, fun a ha => ⟨((hUm v).2 a ha).1, le_trans ((hUm v).2 a ha).2 (hwid v)⟩⟩
  let U : Bool → Finset (Fin S.f) → Fin S.f → Finset (List C.Letter) := fun sg A v =>
    if v ∈ A then (if sg then Up v else Um v) else {w.1 v}
  let th : Bool → Finset (Fin S.f) → Fin S.f → List C.Letter → ℝ := fun sg A v =>
    if v ∈ A then (if sg then θp v else θm v) else fun a => if a = w.1 v then 1 else 0
  have hU : ∀ sg A v, KB.LocProb S v (S.base.cnt w + C.Kst) (U sg A v) (th sg A v) := by
    intro sg A v
    by_cases hv : v ∈ A
    · cases sg
      · simp only [U, th, hv, if_true, Bool.false_eq_true, if_false]; exact hUm' v
      · simp only [U, th, hv, if_true]; exact hUp' v
    · simp only [U, th, hv, if_false]; exact locProb_single S w v _ (by omega)
  have hP : ∀ sg A, TB.IsProb (S.base.Wb (S.base.cnt w + C.Kst)) (fun w' : S.W => ∏ v, th sg A v (w'.1 v)) :=
    fun sg A => isProb_prod S _ hcnt (U sg A) (th sg A) (hU sg A)
  refine ⟨fun A x => (∏ v, th true A v (x.1.1 v)) * ∏ v, th false A v (x.2.1 v), fun A => ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hP true A
    obtain ⟨g1, g2, g3⟩ := hP false A
    refine ⟨fun x => mul_nonneg (h1 _) (g1 _), fun x hx => ?_, ?_⟩
    · rw [Finset.mem_product, not_and_or] at hx
      rcases hx with hx | hx
      · simp only [h2 _ hx, zero_mul]
      · simp only [g2 _ hx, mul_zero]
    · rw [Finset.sum_product]
      dsimp only at h3 g3 ⊢
      rw [← Finset.sum_mul_sum, h3, g3, one_mul]
  intro Y κa κw κb hY hκ t t' ht ht' A
  have hYv : ∀ v, ∀ h ∈ Y.image (C.loc (S.σ v)), D.ptSize h = i - s := by
    intro v h hh
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hh
    rw [Formalism.FourierDecayAlt.P.JCx1.needs.ptSize_loc]
    exact hY p hp
  let Pt : Fin S.f → TB.Pt E → C.LPt := fun v h => C.loc (S.σ v) h ++ [(s, t v)]
  let Pt' : Fin S.f → TB.Pt E → C.LPt := fun v h => C.loc (S.σ v) h ++ [(s, t' v)]
  let sc : Fin S.f → ℝ := fun v => if v ∈ A then Λ (i - s + 1) s v ^ C.Kst else 1
  let aK : Bool → Fin S.f → C.LPt → C.LPt → ℂ := fun sg v p q =>
    (sc v : ℂ) * ∑ a ∈ U sg A v, (th sg A v a : ℂ) * KB.gN S v ε i a p q
  have haK : ∀ sg v, (aK sg v) = if v ∈ A then (fun p q => ((Λ (i - s + 1) s v ^ C.Kst : ℝ) : ℂ) *
      KB.mix S v ε i (if sg then Up v else Um v) (if sg then θp v else θm v) p q)
      else KB.gN S v ε i (w.1 v) := by
    intro sg v
    funext p q
    by_cases hv : v ∈ A
    · cases sg <;> simp [aK, sc, U, th, hv, KB.mix]
    · simp [aK, sc, U, th, hv]
  have hc : ∀ v, ∃ c : ℂ, ‖c‖ = (if v ∈ A then ‖(t v)⁻¹ - (t' v)⁻¹‖ ^ C.Kst else 1) ∧
      KB.BlockPSD Y Y (fun p q => aK true v (Pt v p) (Pt v q))
        (fun p q => c * KB.gN S v ε i (w.1 v) (Pt v p) (Pt' v q)) (fun p q => aK false v (Pt' v p) (Pt' v q)) := by
    intro v
    by_cases hv : v ∈ A
    · obtain ⟨u, hu, hB⟩ := hblk v ε hε (t v) (t' v) (Y.image (C.loc (S.σ v))) (ht v) (ht' v) (hYv v)
      have hB' := blockPSD_pull Y (C.loc (S.σ v)) _ _ _ hB
      refine ⟨u * ((t v)⁻¹ - (t' v)⁻¹) ^ C.Kst, by simp [hv, hu, norm_pow], ?_⟩
      rw [haK true v, haK false v]
      simp only [hv, if_true, Bool.false_eq_true, if_false]
      exact hB'
    · refine ⟨1, by simp [hv], ?_⟩
      rw [haK true v, haK false v]
      simp only [hv, if_false, one_mul]
      exact lift_block0 S hpos v ε hε i (by omega) w Y (Pt v) (Pt' v)
  choose c hcn hcB using hc
  have hS := block_schur2 Y κa κw κb hκ (fun v p q => aK true v (Pt v p) (Pt v q))
    (fun v p q => c v * KB.gN S v ε i (w.1 v) (Pt v p) (Pt' v q))
    (fun v p q => aK false v (Pt' v p) (Pt' v q)) hcB
  have hsz' : ∏ v, (S.sizeAt v (w.1 v) : ℂ) = (C.Word.size S.P w.1 : ℂ) := by
    simp only [C.Word.size, C.HidaSetting.sizeAt, Complex.ofReal_prod]
  have hLh : ∑ p ∈ Y, ∑ q ∈ Y, κw p q * ∏ v, (c v * KB.gN S v ε i (w.1 v) (Pt v p) (Pt' v q)) =
      (∏ v, c v) * KB.NstV S ε i s w Y κw t t' := by
    unfold KB.NstV KB.gN
    simp only [Finset.prod_mul_distrib, Finset.prod_div_distrib, hsz']
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  have hcp : ‖∏ v, c v‖ = ∏ v ∈ A, ‖(t v)⁻¹ - (t' v)⁻¹‖ ^ C.Kst := by
    rw [norm_prod, Finset.prod_congr rfl (fun v _ => hcn v)]
    convert prod_univ_ite (R := ℝ) A (fun v => ‖(t v)⁻¹ - (t' v)⁻¹‖ ^ C.Kst) using 3
  have hR : ∀ (sg : Bool) (κ : TB.Pt E → TB.Pt E → ℂ) (P : Fin S.f → TB.Pt E → C.LPt),
      (∑ p ∈ Y, ∑ q ∈ Y, κ p q * ∏ v, aK sg v (P v p) (P v q)).re =
      (∏ v ∈ A, Λ (i - s + 1) s v ^ C.Kst) * ∑ w' ∈ S.base.Wb (S.base.cnt w + C.Kst),
        (∏ v, th sg A v (w'.1 v)) *
          ((∑ h ∈ Y, ∑ h' ∈ Y, κ h h' * ∏ v, S.gramLoc v ε i (w'.1 v) (P v h) (P v h')) /
            (C.Word.size S.P w'.1 : ℂ)).re := by
    intro sg κ P
    rw [rhs_eval2 S ε i Y κ _ hcnt (U sg A) (th sg A) (hU sg A) sc P P]
    congr 1
    convert prod_univ_ite (R := ℝ) A (fun v => Λ (i - s + 1) s v ^ C.Kst) using 3
  try dsimp only at hS
  rw [hLh, norm_mul, hcp, hR true κa Pt, hR false κb Pt'] at hS
  refine hS.trans (le_of_eq ?_)
  rw [Finset.sum_product]
  have hps := pair_sum (S.base.Wb (S.base.cnt w + C.Kst)) (fun x => ∏ v, th true A v (x.1 v))
    (fun y => ∏ v, th false A v (y.1 v)) (fun x => (KB.NstV S ε i s x Y κa t t).re)
    (fun y => (KB.NstV S ε i s y Y κb t' t').re) (hP true A).2.2 (hP false A).2.2
  dsimp only at hps ⊢
  rw [hps, ← mul_add, mul_div_assoc]
  rfl
end Formalism.FourierDecayAlt.P.PBB
