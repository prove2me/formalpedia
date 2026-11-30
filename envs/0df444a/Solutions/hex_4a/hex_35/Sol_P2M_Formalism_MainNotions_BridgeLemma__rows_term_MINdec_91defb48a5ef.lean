-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rows_term_MINdec_91defb48a5ef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:29:14.9247+00:00
-- url     : https://prove2.me/submissions/0d782090-f97f-4fce-b848-f4bfafde2bd1

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_29.hex_ec.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsTrm
import Theorems.hex_3f.hex_a8.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_one_le_sizeZ_6d1e12115eed
import Theorems.hex_1d.hex_a9.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_sizeV_nonneg_48664b622801
import Theorems.hex_4a.hex_fd.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_prod4_0f1a3583b771
import Theorems.hex_64.hex_e2.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_prod4__f05f1183d411
import Theorems.hex_2e.hex_63.Thm_P2M_Formalism_MainNotions_BridgeLemma__loss_nonneg__12bda542bfcc
import Theorems.hex_8b.hex_8b.Thm_Formalism_MainNotions_BridgeLemma_d_dims
import Theorems.hex_88.hex_89.Thm_Formalism_MainNotions_BridgeLemma_d_hsNormSq_nonneg
import Theorems.hex_9d.hex_4c.Thm_Formalism_MainNotions_BridgeLemma_d_hypTT
import Theorems.hex_6b.hex_54.Thm_Formalism_MainNotions_BridgeLemma_d_nV_eq
import Theorems.hex_e6.hex_ec.Thm_Formalism_MainNotions_BridgeLemma_d_rdE_pos
import Theorems.hex_4a.hex_cf.Thm_Formalism_MainNotions_BridgeLemma_d_size_eq
import Theorems.hex_e9.hex_b6.Thm_Formalism_MainNotions_BridgeLemma_d_two_le_b
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_6a.hex_69.Thm_Formalism_MainNotions_LocalModelPeriodLattices_deg_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution {C' Cl Cg cb Cu cT CT C0 A Cpr C C2 Ch CV δm : ℝ}
    (hH : Cnt.Hyp D large₂ u u' C' Cl Cg cb Cu cT CT C0 A)
    (hDEC : VanishingOnXAndXPlus.adm26 D large₂ C' Cl Cg cb Cu cT CT C0 A C1 Cpr C Ch δm) (ha : VanishingOnXAndXPlus.PlaneWaveLetters D)
    (hb : VanishingOnXAndXPlus.PlaneWaveIsometry D large₂ C' Cl Cg cb Cu cT CT C0)
    (hp : VanishingOnXAndXPlus.L2LossProductBound D large₂ C' Cl Cg cb Cu cT CT C0 A C C2 Ch)
    (hpp : VanishingOnXAndXPlus.AbsoluteLossProductBound D large₂ C' Cl Cg cb Cu cT CT C0 A C C2 Ch)
    (hV : VanishingOnXAndXPlus.TermVolumeSmallCellBound D large₂ X u u' C1 Y C' Cl Cg cb Cu cT CT C0 A CV) (hT : TermPtsTie X Y) (hCh : 0 ≤ Ch)
    (t : D.s.Term u u') (hG : D.s.Gterm t ≠ 0) (hrel : D.s.relevant t) (q : ℕ)
    (hq : (q : ℝ) ≤ Cpr * D.R.k * (D.R.m : ℝ) ^ 2) :
    wordPairGramNorm D u u' (termGramMatrix X t) * aT X t ^ 2 * rows_Kt Y t ^ (2 * D.R.k) * (Tr D u)⁻¹ ^ (D.R.k * D.R.f) /
        dimPi (hc := D.hcW) u ≤
      (HHZ D large₂.sc.b CV (termGramMatrix X t) ^ (CV * (D.R.rS : ℝ) ^ 2)) ^ 2 *
        (GamS D large₂ * sizeZ D large₂.sc.b Ch (termGramMatrix X t) ^ (C2 * (D.R.m : ℝ) ^ 2)) *
        (Real.exp (C2 * (D.R.m : ℝ) ^ 6 * D.R.f * Real.log large₂.sc.b) *
          sizeZ D large₂.sc.b Ch (termGramMatrix X t) ^ (C2 * (D.R.m : ℝ) ^ 4)) ^ 2 *
        (C / D.R.k) ^ (D.R.k * D.R.f) *
        sizeZ D large₂.sc.b Ch (termGramMatrix X t) ^ (-(2 * (q : ℝ) / ((D.R.rS : ℝ) + 1))) := by
  have hrd := d_rdE_pos hH.1
  have hTT := d_hypTT hH.2.1
  have hb2 := d_two_le_b D large₂
  set x : ℝ := 2 * (q : ℝ) / ((D.R.rS : ℝ) + 1) with hx
  have each : ∀ τ, nV D (Tu D u) (Tu D u') (ZhatL (X.fl t) (X.fl' t)) τ *
      hsNormSq ((Y.A τ).J (Y.νR t τ) (Y.γ t τ)) *
      chRatio (Tr D u) (Tr D u') (Y.W τ).z (Y.W τ).z' (Y.γ t τ) ^ (2 * D.R.k) * (Tr D u ^ D.R.k)⁻¹ /
        (Module.finrank ℂ (Y.W τ).Wp : ℝ) ≤
      lossV large₂.sc.b C D.R.m (Y.W τ).z (Y.W τ).z' (Y.γ t τ) (Y.pt t τ) *
        lossP large₂.sc.b C D.R.m (Y.W τ).z (Y.W τ).z' (Y.γ t τ) (Y.pt t τ) ^ 2 * (C / D.R.k) ^ D.R.k *
        sizeV (scalePowQuadraticExponent D large₂ Ch) (Y.W τ).z (Y.W τ).z' (Y.γ t τ) ^ (-x) := by
    intro τ
    obtain ⟨r1, r2, r3⟩ := Y.rel t hG hrel τ
    rw [← d_nV_eq Y hrd t τ]
    exact (hDEC τ u u' hTT Y.θ Y.θ_win (Y.W τ) (Y.goodW τ) (Y.A τ) (Y.goodS τ) (Y.deg_eq τ) (Y.γ t τ) (Y.pt t τ) r1
      (Y.θR t τ) r2 (Y.νR t τ) r3 hH q hq).2.2.2
  have nn : ∀ τ, 0 ≤ nV D (Tu D u) (Tu D u') (ZhatL (X.fl t) (X.fl' t)) τ *
      hsNormSq ((Y.A τ).J (Y.νR t τ) (Y.γ t τ)) *
      chRatio (Tr D u) (Tr D u') (Y.W τ).z (Y.W τ).z' (Y.γ t τ) ^ (2 * D.R.k) * (Tr D u ^ D.R.k)⁻¹ /
        (Module.finrank ℂ (Y.W τ).Wp : ℝ) := by
    intro τ
    have h1 : 0 ≤ nV D (Tu D u) (Tu D u') (ZhatL (X.fl t) (X.fl' t)) τ := by
      unfold nV; exact D.R.k_even.pow_nonneg _
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h1 (d_hsNormSq_nonneg _)) ((even_two_mul _).pow_nonneg _))
      (inv_nonneg.2 (D.R.k_even.pow_nonneg _))) (Nat.cast_nonneg _)
  have P := Finset.prod_le_prod (s := Finset.univ) (fun τ _ => nn τ) (fun τ _ => each τ)
  rw [rows_prod4, rows_prod4', D.what₂.card_Tau, d_dims Y hH.1 ha hb,
    Real.finsetProd_rpow _ _ (fun τ _ => rows_sizeV_nonneg _ _ _ _), d_size_eq Y hrd hCh t] at P
  have e : aT X t ^ 2 = Y.volR t ^ 2 * ∏ τ, hsNormSq ((Y.A τ).J (Y.νR t τ) (Y.γ t τ)) := by
    unfold aT
    rw [Real.sq_sqrt (d_hsNormSq_nonneg _), Y.J_norm t hG hrel]
  have hv : 0 ≤ Y.volR t ^ 2 := by positivity
  have Q := mul_le_mul_of_nonneg_left P hv
  have h2 := hp u u' _ _ _ _ (hT t hG hrel) hH Finset.univ
  have h5 := hpp u u' _ _ _ _ (hT t hG hrel) hH Finset.univ
  rw [d_size_eq Y hrd hCh t] at h2 h5
  have h4 := hV hH t hG hrel
  have v0 := (Y.volR_pos t).le
  have s0 : 0 ≤ sizeZ D large₂.sc.b Ch (ZhatL (X.fl t) (X.fl' t)) := le_trans zero_le_one (rows_one_le_sizeZ _ _ _)
  have L0 : 0 ≤ GamS D large₂ * sizeZ D large₂.sc.b Ch (ZhatL (X.fl t) (X.fl' t)) ^ (C2 * (D.R.m : ℝ) ^ 2) :=
    mul_nonneg (by unfold GamS; exact (Real.exp_pos _).le) (Real.rpow_nonneg s0 _)
  have sx0 : 0 ≤ sizeZ D large₂.sc.b Ch (ZhatL (X.fl t) (X.fl' t)) ^ (-x) := Real.rpow_nonneg s0 _
  have pp0 : 0 ≤ ∏ τ, lossP large₂.sc.b C D.R.m (Y.W τ).z (Y.W τ).z' (Y.γ t τ) (Y.pt t τ) :=
    Finset.prod_nonneg fun τ _ => loss_nonneg₂ (by linarith) _ _ _ _ _ _
  have c0 : 0 ≤ ((C / (D.R.k : ℝ)) ^ D.R.k) ^ D.R.f := pow_nonneg (D.R.k_even.pow_nonneg _) _
  have v2 : Y.volR t ^ 2 ≤ (HHZ D large₂.sc.b CV (ZhatL (X.fl t) (X.fl' t)) ^ (CV * (D.R.rS : ℝ) ^ 2)) ^ 2 :=
    pow_le_pow_left₀ v0 h4 2
  have t1 := (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pp0 h5 2) L0)
  have t2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right t1 c0) sx0
  have t3 := (mul_le_mul_of_nonneg_left t2 hv).trans
    (mul_le_mul_of_nonneg_right v2 (mul_nonneg (mul_nonneg (mul_nonneg L0 (sq_nonneg _)) c0) sx0))
  unfold wordPairGramNorm rows_Kt
  calc _ = Y.volR t ^ 2 * ((∏ τ, nV D (Tu D u) (Tu D u') (ZhatL (X.fl t) (X.fl' t)) τ) *
        (∏ τ, hsNormSq ((Y.A τ).J (Y.νR t τ) (Y.γ t τ))) *
        (∏ τ, chRatio (Tr D u) (Tr D u') (Y.W τ).z (Y.W τ).z' (Y.γ t τ)) ^ (2 * D.R.k) *
        ((Tr D u ^ D.R.k)⁻¹) ^ D.R.f / dimPi (hc := D.hcW) u) := by
          rw [e, pow_mul, inv_pow]; ring
    _ ≤ _ := Q
    _ ≤ _ := t3
    _ = _ := by rw [pow_mul]; ring
end Formalism.MainNotions.BridgeLemma₂
