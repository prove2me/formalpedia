-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.Comp0.comp_bound_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T18:05:57.429619+00:00
-- url     : https://prove2.me/submissions/87f6d284-d10e-4405-9ae6-83eaa0804327

import Definitions.hex_b3.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSOpR
import Definitions.hex_3c.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFOpOKMulGPf
import Definitions.hex_ff.hex_b6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellVanishingOfCommute
import Definitions.hex_d3.hex_99.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SpectralCompositionZero
import Theorems.hex_70.hex_8f.Thm_Formalism_FourierDecayAlt_P_CutSE_Comp0_dw_clm_loc
import Theorems.hex_9b.hex_0d.Thm_Formalism_FourierDecayAlt_P_CutSE_Comp0_leib_loc
import Theorems.hex_54.hex_20.Thm_Formalism_FourierDecayAlt_P_CutSE_Comp0_gpos_open
import Theorems.hex_af.hex_0a.Thm_CCRuleCW_dLR_eq
import Theorems.hex_67.hex_24.Thm_CCRuleCW_gN_pos
import Theorems.hex_db.hex_59.Thm_Formalism_FourierDecayAlt_P_B4_dLR_eq
import Theorems.hex_41.hex_20.Thm_Formalism_FourierDecayAlt_P_B5_ckOn_clm
import Theorems.hex_a6.hex_85.Thm_Formalism_FourierDecayAlt_P_B6_gN_pos
import Theorems.hex_11.hex_83.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_gN_pos
import Theorems.hex_84.hex_72.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_len_LR
import Theorems.hex_fa.hex_f5.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_lie_LR
import Theorems.hex_96.hex_b3.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_sub_LR
import Theorems.hex_1b.hex_a8.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_unit_lie
import Theorems.hex_3c.hex_d3.Thm_Formalism_FourierDecayAlt_P_CutBP_ckOn_clm
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_96.hex_47.Thm_Formalism_FourierDecayAlt_P_SingleEntryHermitianProducts_hX
import Theorems.hex_a5.hex_59.Thm_Formalism_FourierDecayAlt_P_SmoothnessOrderArithmetic_gN_pos
import Theorems.hex_b0.hex_2e.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_subset
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_3b.hex_27.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_ZOp_comp
import Theorems.hex_53.hex_c3.Thm_PI_PolynomialProperness_GN_gN_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped Matrix ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CutSE.Comp0
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.CutSE.Comp0
theorem _root_.solution (D : B.RealPlaceData k r Wp Wq) {a b : B.Mat k r → ((Wq →L[ℂ] Wp) →L[ℂ] (Wq →L[ℂ] Wp))}
    (ha : B.CkOn ⊤ (B.GPos D) a) (hb : B.CkOn ⊤ (B.GPos D) b) (m : ℕ) {ε : ℝ} (hε : 0 < ε) (Ca Cb da db : ℝ)
    (hCa : ∀ u v : List (B.Mat k r), (∀ X ∈ u, B.unitLie k r X) → (∀ X ∈ v, B.unitLie k r X) →
      u.length + v.length ≤ m → ∀ g ∈ B.GV k r, ε ≤ Gf k r D.z D.z' g → ‖B.dLR u v a g‖ ≤ Ca * B.gN g ^ da)
    (hCb : ∀ u v : List (B.Mat k r), (∀ X ∈ u, B.unitLie k r X) → (∀ X ∈ v, B.unitLie k r X) →
      u.length + v.length ≤ m → ∀ g ∈ B.GV k r, ε ≤ Gf k r D.z D.z' g → ‖B.dLR u v b g‖ ≤ Cb * B.gN g ^ db)
    (u v : List (B.Mat k r)) (hu : ∀ X ∈ u, B.unitLie k r X) (hv : ∀ X ∈ v, B.unitLie k r X)
    (hl : u.length + v.length ≤ m) (g : B.Mat k r) (hg : g ∈ B.GV k r) (hgε : ε ≤ Gf k r D.z D.z' g) :
    ‖B.dLR u v (fun x => (a x).comp (b x)) g‖ ≤
      2 ^ m * ‖CutBP.lcomp (Wp := Wp) (Wq := Wq)‖ * max Ca 0 * max Cb 0 * B.gN g ^ (da + db) := by
  set O : Set (B.Mat k r) := {g : B.Mat k r | 0 < Gf k r D.z D.z' g} with hOdef
  have hO : IsOpen O := gpos_open D
  have hOU : ∀ g ∈ B.GV k r, g ∈ O → g ∈ B.GPos D := fun g hg hgO => ⟨hg, hgO⟩
  have hgO : g ∈ O := lt_of_lt_of_le hε hgε
  have hp : 0 < B.gN g := BetaSesquilinearity.gN_pos hg
  have hlie := BetaSesquilinearity.lie_LR (BetaSesquilinearity.unit_lie hu) (BetaSesquilinearity.unit_lie hv)
  have ha' : B.CkOn ⊤ (B.GPos D) (fun x => CutBP.lcomp (Wp := Wp) (Wq := Wq) (a x)) := CutBP.ckOn_clm CutBP.lcomp ha
  have hap : (fun x => (a x).comp (b x)) = BetaSesquilinearity.ap (fun x => CutBP.lcomp (Wp := Wp) (Wq := Wq) (a x)) b := rfl
  rw [hap, BetaSesquilinearity.dLR_eq]
  have hM : ∀ w₁ w₂ : List (Bool × B.Mat k r), w₁.Sublist (BetaSesquilinearity.wL u ++ BetaSesquilinearity.wR v) → w₂.Sublist (BetaSesquilinearity.wL u ++ BetaSesquilinearity.wR v) →
      w₁.length + w₂.length = (BetaSesquilinearity.wL u ++ BetaSesquilinearity.wR v).length →
      ‖BetaSesquilinearity.Dw w₁ (fun x => CutBP.lcomp (Wp := Wp) (Wq := Wq) (a x)) g‖ * ‖BetaSesquilinearity.Dw w₂ b g‖ ≤
        (‖CutBP.lcomp (Wp := Wp) (Wq := Wq)‖ * (max Ca 0 * B.gN g ^ da)) * (max Cb 0 * B.gN g ^ db) := by
    intro w₁ w₂ h₁ h₂ _
    obtain ⟨u₁, v₁, hu₁, hv₁, rfl⟩ := BetaSesquilinearity.sub_LR h₁
    obtain ⟨u₂, v₂, hu₂, hv₂, rfl⟩ := BetaSesquilinearity.sub_LR h₂
    have hl1 : u₁.length + v₁.length ≤ m := by
      have := hu₁.length_le; have := hv₁.length_le; omega
    have hl2 : u₂.length + v₂.length ≤ m := by
      have := hu₂.length_le; have := hv₂.length_le; omega
    have ea : BetaSesquilinearity.Dw (BetaSesquilinearity.wL u₁ ++ BetaSesquilinearity.wR v₁) (fun x => CutBP.lcomp (Wp := Wp) (Wq := Wq) (a x)) g =
        CutBP.lcomp (BetaSesquilinearity.Dw (BetaSesquilinearity.wL u₁ ++ BetaSesquilinearity.wR v₁) a g) :=
      dw_clm_loc hO hOU CutBP.lcomp _ (BetaSesquilinearity.lie_LR (fun X hX => (hu X (hu₁.subset hX)).1)
        (fun X hX => (hv X (hv₁.subset hX)).1)) ha g hg hgO
    have b1 : ‖BetaSesquilinearity.Dw (BetaSesquilinearity.wL u₁ ++ BetaSesquilinearity.wR v₁) (fun x => CutBP.lcomp (Wp := Wp) (Wq := Wq) (a x)) g‖ ≤
        ‖CutBP.lcomp (Wp := Wp) (Wq := Wq)‖ * (max Ca 0 * B.gN g ^ da) := by
      rw [ea]
      refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [← BetaSesquilinearity.dLR_eq]
      exact (hCa u₁ v₁ (fun X hX => hu X (hu₁.subset hX)) (fun X hX => hv X (hv₁.subset hX)) hl1 g hg hgε).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hp.le _))
    have b2 : ‖BetaSesquilinearity.Dw (BetaSesquilinearity.wL u₂ ++ BetaSesquilinearity.wR v₂) b g‖ ≤ max Cb 0 * B.gN g ^ db := by
      rw [← BetaSesquilinearity.dLR_eq]
      exact (hCb u₂ v₂ (fun X hX => hu X (hu₂.subset hX)) (fun X hX => hv X (hv₂.subset hX)) hl2 g hg hgε).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hp.le _))
    exact mul_le_mul b1 b2 (norm_nonneg _) (by positivity)
  have hbd := leib_loc hO hOU g hg hgO _ (BetaSesquilinearity.wL u ++ BetaSesquilinearity.wR v) _ b hlie ha' hb hM
  have hlen : (BetaSesquilinearity.wL u ++ BetaSesquilinearity.wR v).length ≤ m := by rw [BetaSesquilinearity.len_LR]; exact hl
  have h2 : (2 : ℝ) ^ (BetaSesquilinearity.wL u ++ BetaSesquilinearity.wR v).length ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hlen
  rw [Real.rpow_add hp]
  calc ‖BetaSesquilinearity.Dw (BetaSesquilinearity.wL u ++ BetaSesquilinearity.wR v) (BetaSesquilinearity.ap (fun x => CutBP.lcomp (Wp := Wp) (Wq := Wq) (a x)) b) g‖
      ≤ 2 ^ (BetaSesquilinearity.wL u ++ BetaSesquilinearity.wR v).length *
        ((‖CutBP.lcomp (Wp := Wp) (Wq := Wq)‖ * (max Ca 0 * B.gN g ^ da)) * (max Cb 0 * B.gN g ^ db)) := hbd
    _ ≤ 2 ^ m * ((‖CutBP.lcomp (Wp := Wp) (Wq := Wq)‖ * (max Ca 0 * B.gN g ^ da)) * (max Cb 0 * B.gN g ^ db)) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 2 ^ m * ‖CutBP.lcomp (Wp := Wp) (Wq := Wq)‖ * max Ca 0 * max Cb 0 * (B.gN g ^ da * B.gN g ^ db) := by ring
end Formalism.FourierDecayAlt.P.CutSE.Comp0
