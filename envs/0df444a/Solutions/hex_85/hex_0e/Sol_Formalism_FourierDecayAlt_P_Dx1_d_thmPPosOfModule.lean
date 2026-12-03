-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx1.d_thmPPosOfModule
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:27:49.436475+00:00
-- url     : https://prove2.me/submissions/bd84ce61-7062-4dfe-8dcd-03933aacf3e2

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Theorems.hex_e1.hex_b1.Thm_Formalism_FourierDecayAlt_P_Dx1_psd_scale
import Theorems.hex_bc.hex_ae.Thm_Formalism_FourierDecayAlt_P_Dx1_psd_pull
import Theorems.hex_4e.hex_15.Thm_Formalism_FourierDecayAlt_P_Dx1_sesq_zero_left
import Theorems.hex_aa.hex_06.Thm_Formalism_FourierDecayAlt_P_Dx1_sesq_zero_right
import Theorems.hex_92.hex_18.Thm_Formalism_FourierDecayAlt_P_Dx1_gram_of_sesq
import Theorems.hex_3d.hex_8b.Thm_Formalism_FourierDecayAlt_P_B1_core
import Theorems.hex_e8.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx3_top
import Theorems.hex_82.hex_00.Thm_Formalism_FourierDecayAlt_P_Mx4_top
import Theorems.hex_67.hex_27.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_core
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.D Formalism.REAL Formalism.QuantumDeterminants MeasureTheory Finset NumberField
open scoped ComplexConjugate Matrix ComplexOrder
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx1
noncomputable section
open Classical
namespace Formalism.FourierDecayAlt.P.Dx1
theorem _root_.solution : ThmPPosOfModule := by
  intro E _ _ _ Wp Wq _ _ _ _ _ S T f χ ν' m₀ top A₀ hB hMod hTop v ε hε i hi w Y
  obtain ⟨KK, hPM, hSC⟩ := hMod v
  have hpd := (hB.2 v).1
  set κ := kapG (S.g : ℝ) (S6.rd E) with hκdef
  set Γ := GamLev S.G.k S.G.r κ (deG (S.g : ℝ) (S6.rd E)) i with hΓdef
  have hrd : 0 ≤ S6.rd E := Real.rpow_nonneg (by positivity) _
  have hκ : 0 ≤ κ := div_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) hrd)
  have hde : 0 ≤ deG (S.g : ℝ) (S6.rd E) := div_nonneg (by norm_num) (mul_nonneg hrd (by positivity))
  have hΓ : 0 ≤ Γ := Finset.prod_nonneg fun l _ => div_nonneg (zpow_nonneg hκ _) hde
  set F := cutF (T v).base χ (f v) ε with hF
  set s := M.sgn (parOf S v) (S.l + 1) with hsdef
  set R := RRplace (T v) s (ν' v) (m₀ v) (top v) F i (w.1 v) with hRdef
  have hadm : AdmAt S v (w.1 v) := ⟨w, rfl⟩
  have core : ∀ Z : Finset C.LPt, TB.PSDOn Z R := by
    intro Z
    by_cases hir : i ≤ S.G.r
    · let j : Fin (S.G.r + 1) := ⟨i, by omega⟩
      let U := Submodule.pi Set.univ fun _ : Wd.Ix (Fin (w.1 v).length) => KK j
      let vec : C.LPt → (Wd.Ix (Fin (w.1 v).length) → B.Mat S.G.k (S.G.r - j) → (Wq (S.pl v) →L[ℂ] Wp (S.pl v))) := fun p =>
        if h : IsLocPt p i then (fun a => castF (by simp [j, h.2]) (sliceAt S.G.k S.G.r (T v).base.z (T v).base.z'
          (uwG S.G.k S.G.r (T v).base.z (T v).base.z' F i hir (w.1 v) a) p)) else 0
      have hvec : ∀ p, vec p ∈ U := by
        intro p
        simp only [vec]
        split_ifs with h
        · rw [Submodule.mem_pi]
          intro a _
          exact hSC ε hε i hir (w.1 v) hadm p h a
        · exact U.zero_mem
      obtain ⟨hS, hN⟩ := hPM j (w.1 v) hadm
      have hR : R = fun p q => formLev (T v) s j (w.1 v) (vec p) (vec q) := by
        funext p q
        simp only [hRdef, RRplace]
        by_cases hp : IsLocPt p i <;> by_cases hq : IsLocPt q i
        · rw [dif_pos ⟨hp, hq⟩, dif_pos hir]
          simp only [vec, dif_pos hp, dif_pos hq]
          rfl
        · rw [dif_neg (fun h => hq h.2)]
          have : vec q = 0 := by simp only [vec, dif_neg hq]
          rw [this]
          exact (sesq_zero_right hS (hvec p)).symm
        · rw [dif_neg (fun h => hp h.1)]
          have : vec p = 0 := by simp only [vec, dif_neg hp]
          rw [this]
          exact (sesq_zero_left hS (hvec q)).symm
        · rw [dif_neg (fun h => hp h.1)]
          have : vec p = 0 := by simp only [vec, dif_neg hp]
          rw [this]
          exact (sesq_zero_left hS (hvec q)).symm
      rw [hR]
      exact gram_of_sesq U _ hS hN vec hvec Z
    · have hir1 : i = S.G.r + 1 := by omega
      let ind : C.LPt → ℝ := fun p => if IsLocPt p i then 1 else 0
      let K : C.LPt → C.LPt → ℂ := fun p q => if w.1 v = [] then
        B.hsInner (vecV (T v).base (ν' v) (m₀ v) F p) (vecV (T v).base (ν' v) (m₀ v) F q)
        else top v F (w.1 v) p q
      have hR : R = fun p q => ((ind p * ind q : ℝ) : ℂ) * K p q := by
        funext p q
        simp only [hRdef, RRplace, ind, K]
        by_cases hp : IsLocPt p i <;> by_cases hq : IsLocPt q i
        · rw [dif_pos ⟨hp, hq⟩, dif_neg hir, if_pos hir1, if_pos hp, if_pos hq]
          simp [LevTower.base]
        · rw [dif_neg (fun h => hq h.2), if_neg hq]
          simp
        · rw [dif_neg (fun h => hp h.1), if_neg hp]
          simp
        · rw [dif_neg (fun h => hp h.1), if_neg hp]
          simp
      rw [hR]
      refine psd_scale Z K ?_ ind
      by_cases hw : w.1 v = []
      · have hK : K = fun p q => B.hsInner (vecV (T v).base (ν' v) (m₀ v) F p)
            (vecV (T v).base (ν' v) (m₀ v) F q) := by
          funext p q
          simp [K, hw]
        rw [hK]
        unfold TB.PSDOn
        have hg := (Matrix.posSemidef_gram ℂ (fun p : Z => B.hsVec (vecV (T v).base (ν' v) (m₀ v) F p))).transpose
        convert hg using 1
        all_goals rfl
      · have hK : K = top v F (w.1 v) := by
          funext p q
          simp [K, hw]
        rw [hK]
        exact hTop v ε hε (w.1 v) hadm hw Z
  let c : C.LPt → ℝ := fun p => √(C.nLoc S.G.k S.G.r S.fr (S.pd v).G p) * (bSt κ p)⁻¹ * √(Γ⁻¹)
  have hs : √(Γ⁻¹) * √(Γ⁻¹) = Γ⁻¹ := Real.mul_self_sqrt (inv_nonneg.2 hΓ)
  have hRR : ∀ p q, (S.pd v).RR ε i (w.1 v) p q = (((1 : ℝ) ^ 2 / (bSt κ p * bSt κ q * Γ) : ℝ) : ℂ) *
      R (toStd S.G.r (S.g : ℝ) 1 p) (toStd S.G.r (S.g : ℝ) 1 q) := by
    intro p q
    rw [hpd]
    rfl
  have hfun : S.gramLoc v ε i (w.1 v) = fun p q => ((c p * c q : ℝ) : ℂ) *
      R (toStd S.G.r (S.g : ℝ) 1 p) (toStd S.G.r (S.g : ℝ) 1 q) := by
    funext p q
    unfold C.HidaSetting.gramLoc
    rw [hRR]
    have e : ((1 : ℝ) ^ 2 / (bSt κ p * bSt κ q * Γ)) = (bSt κ p)⁻¹ * (bSt κ q)⁻¹ * Γ⁻¹ := by
      rw [one_pow, one_div, mul_inv, mul_inv]
    have hr : √(C.nLoc S.G.k S.G.r S.fr (S.pd v).G p) * √(C.nLoc S.G.k S.G.r S.fr (S.pd v).G q) *
        ((1 : ℝ) ^ 2 / (bSt κ p * bSt κ q * Γ)) = c p * c q := by
      rw [e]
      simp only [c]
      linear_combination (-(√(C.nLoc S.G.k S.G.r S.fr (S.pd v).G p) * √(C.nLoc S.G.k S.G.r S.fr (S.pd v).G q) *
        (bSt κ p)⁻¹ * (bSt κ q)⁻¹)) * hs
    rw [← hr]
    push_cast
    ring
  rw [hfun]
  exact psd_scale Y _ (psd_pull Y _ R (core _)) c
end Formalism.FourierDecayAlt.P.Dx1
