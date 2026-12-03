-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.NFx3.actualSHypOfParts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:20:32.822152+00:00
-- url     : https://prove2.me/submissions/647081c7-d5ac-411b-a464-4ea73d0134b2

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity
import Theorems.hex_1f.hex_90.Thm_Formalism_FourierDecayAlt_P_NFx3_poly_pad
import Theorems.hex_be.hex_2c.Thm_Formalism_FourierDecayAlt_P_NFx3_spectral
import Theorems.hex_2c.hex_c9.Thm_Formalism_FourierDecayAlt_P_NFx3_smul_mkPair
import Theorems.hex_6f.hex_5b.Thm_Formalism_FourierDecayAlt_P_NFx3_sum_mkPair
import Theorems.hex_aa.hex_db.Thm_Formalism_FourierDecayAlt_P_NFx3_neg_mkPair
import Theorems.hex_8b.hex_45.Thm_Formalism_FourierDecayAlt_P_NFx3_star_mkP
import Theorems.hex_f0.hex_ac.Thm_Formalism_FourierDecayAlt_P_NFx3_comm_inv
import Theorems.hex_2f.hex_4b.Thm_Formalism_FourierDecayAlt_P_NFx3_kapOf_apply
import Theorems.hex_c3.hex_8e.Thm_Formalism_FourierDecayAlt_P_NFx3_sum_comm_of
import Theorems.hex_28.hex_bf.Thm_Formalism_FourierDecayAlt_P_NFx3_fnVal_zero
import Theorems.hex_d7.hex_d1.Thm_Formalism_FourierDecayAlt_P_NFx3_fnVal_two
import Theorems.hex_5c.hex_6f.Thm_Formalism_FourierDecayAlt_P_NFx3_zeta_ids
import Theorems.hex_25.hex_c2.Thm_Formalism_FourierDecayAlt_P_NFx3_rep_of
import Theorems.hex_cf.hex_d0.Thm_Formalism_FourierDecayAlt_P_NFx3_mdim_last
import Theorems.hex_ee.hex_69.Thm_Formalism_FourierDecayAlt_P_NFx3_QQ_apply
import Theorems.hex_61.hex_44.Thm_Formalism_FourierDecayAlt_P_NFx3_neg_fn_pt
import Theorems.hex_3c.hex_b1.Thm_Formalism_FourierDecayAlt_P_NFx3_comm_ops_of
import Theorems.hex_f7.hex_70.Thm_Formalism_FourierDecayAlt_P_NFx3_star_xC
import Theorems.hex_a4.hex_0d.Thm_Formalism_FourierDecayAlt_P_Fr10_comm_inv
import Theorems.hex_00.hex_cc.Thm_Formalism_FourierDecayAlt_P_Fr5_comm_inv
import Theorems.hex_a9.hex_50.Thm_Formalism_FourierDecayAlt_P_Fr5_w1
import Theorems.hex_84.hex_1d.Thm_Formalism_FourierDecayAlt_P_Fr5_w2
import Theorems.hex_d0.hex_c4.Thm_Formalism_FourierDecayAlt_P_Fr7_comm_inv
import Theorems.hex_63.hex_cf.Thm_Formalism_FourierDecayAlt_P_Fr8_comm_inv
import Theorems.hex_81.hex_8e.Thm_Formalism_FourierDecayAlt_P_Fr9_comm_inv
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_ad.hex_af.Thm_Formalism_FourierDecayAlt_P_Mx5_star_xC
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_82.hex_5f.Thm_Formalism_FourierDecayAlt_P_Mx6_star_xC
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_5f.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx5_place_alt_alt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open Matrix Finset Polynomial
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx3
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF Formalism.FourierDecayAlt.P.NFx1
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.NFx3
theorem _root_.solution : ActualSHypOfParts := by
  intro hSt hZ hL h22 hTC hTy Wp Wq _ _ _ _ _ _ P z z' π π' hpl X L0 hL0
  have hz : inWb P.k P.r z := hpl.2.1
  have hz' : inWb P.k P.r z' := hpl.2.2.1
  have hTT := Qx5.place_alt_alt hpl
  have Z := zeta_ids hZ hz hz' X
  have hop : ∀ Y (a b : Fin 2) l i, Commute (X.t Y a b) (X.op l i) :=
    fun Y a b l i => (hTC Wp Wq P z z' π π' hpl X l i).1 Y a b
  obtain ⟨f01, f10, f23, f32, f45, f54⟩ := APL.fn_inv X hTT
  have hfn : ∀ Y j, Commute (X.t Y 1 1) (X.fn j) := by
    intro Y j
    have c0 : Commute (X.t Y 1 1) (X.fn 0) := (Z Y).2.1
    have c2 : Commute (X.t Y 1 1) (X.fn 2) := (Z Y).2.2.2.2.2
    have c4 : Commute (X.t Y 1 1) (X.fn 4) := by
      rw [APL.fn_GG X]
      exact (c0.mul_right c2).sub_right (Algebra.commute_algebraMap_right _ _)
    fin_cases j
    · exact c0
    · exact comm_inv c0 f01 f10
    · exact c2
    · exact comm_inv c2 f23 f32
    · exact c4
    · exact comm_inv c4 f45 f54
  obtain ⟨Pj, hsum, horth, h22', hPop, hPfn⟩ := spectral h22 hTy hpl X (fun Y l i => hop Y 1 1 l i) hfn
  obtain ⟨hp, hpb, hc, hci, hcb, hcbi, hζ, hζi, hζb, hζbi, hG, hGi, hT⟩ := id hL0
  obtain ⟨A, hA⟩ := hL (Wq →L[ℂ] Wp) P.k P.r z z' (Fin.last P.r) hz hz'
  have hmd := mdim_last P.k P.r
  obtain ⟨C00, h00⟩ := rep_of X 0 0 (P.k + 1) 1 (A 0 0) fun Φ c g hx Y => by
    obtain ⟨h1, -, -, -⟩ := hA _ _ (Qx5.Dp_open _ _ _ _) (Qx5.slice_smooth Φ.2 hx.1) g ⟨hx.2.1, hx.2.2⟩ Y
    rw [hmd] at h1
    rw [h1]
    rfl
  obtain ⟨C01, h01⟩ := rep_of X 0 1 P.k (-X.fn 0) (A 0 1) fun Φ c g hx Y => by
    obtain ⟨-, h2, -, -⟩ := hA _ _ (Qx5.Dp_open _ _ _ _) (Qx5.slice_smooth Φ.2 hx.1) g ⟨hx.2.1, hx.2.2⟩ Y
    rw [hmd, Nat.add_sub_cancel] at h2
    rw [h2, neg_fn_pt, fnVal_zero, smul_neg, smul_smul, mul_comm]
  obtain ⟨crystallineComparison, h10⟩ := rep_of X 1 0 P.k (-X.fn 2) (A 1 0) fun Φ c g hx Y => by
    obtain ⟨-, -, h3, -⟩ := hA _ _ (Qx5.Dp_open _ _ _ _) (Qx5.slice_smooth Φ.2 hx.1) g ⟨hx.2.1, hx.2.2⟩ Y
    rw [hmd, Nat.add_sub_cancel] at h3
    rw [h3, neg_fn_pt, fnVal_two, smul_neg, smul_smul, mul_comm]
  obtain ⟨C11, h11⟩ := rep_of X 1 1 P.k 0 (A 1 1) fun Φ c g hx Y => by
    obtain ⟨-, -, -, h4⟩ := hA _ _ (Qx5.Dp_open _ _ _ _) (Qx5.slice_smooth Φ.2 hx.1) g ⟨hx.2.1, hx.2.2⟩ Y
    rw [hmd, Nat.add_sub_cancel] at h4
    rw [h4]
    simp
  have pad : ∀ (a b : Fin 2) (m : ℕ) (ℓ : Module.End ℂ (RadSp P.k P.r z z' π π')) (C : ℕ → Module.End ℂ (RadSp P.k P.r z z' π π')),
      m < P.k + 2 → (∀ Y, X.t Y a b = Y ^ m • ℓ + ∑ j ∈ Finset.range m, Y ^ j • C j) →
      ∀ Y, X.t Y a b = ∑ j ∈ Finset.range (P.k + 2), Y ^ j • padC m ℓ C j :=
    fun a b m ℓ C hm h Y => by rw [h Y]; exact (poly_pad m (P.k + 2) hm ℓ C Y).symm
  set S := sel (padC (P.k + 1) 1 C00) (padC P.k (-X.fn 0) C01) (padC P.k (-X.fn 2) crystallineComparison) (padC P.k 0 C11) with hS
  have hDD : ∀ Y (a b : Fin 2), X.t Y a b = ∑ j ∈ Finset.range (P.k + 2), Y ^ j • S a b j := by
    intro Y a b
    fin_cases a <;> fin_cases b
    · exact pad 0 0 (P.k + 1) 1 C00 (by omega) h00 Y
    · exact pad 0 1 P.k (-X.fn 0) C01 (by omega) h01 Y
    · exact pad 1 0 P.k (-X.fn 2) crystallineComparison (by omega) h10 Y
    · exact pad 1 1 P.k 0 C11 (by omega) h11 Y
  refine ⟨kapOf Pj hsum horth, ?_, ?_, ?_, (hSt Wp Wq P z z' π π' hpl X).1, (hSt Wp Wq P z z' π π' hpl X).2,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hζ, hζb]; rfl
  · rw [hT, Complex.star_def, Complex.conj_ofReal]
  · intro l
    rw [hc, hcb, hci, hcbi, hp, hpb, neg_mkPair, neg_neg]
    exact ⟨rfl, rfl, rfl⟩
  · intro Y
    rw [hG, QQ_apply]
    unfold NF.xA
    rw [kapOf_apply, APL.mkPair_mul_mkPair, APL.mkPair_inj]
    refine ⟨h22' Y, ?_⟩
    rw [h22' (star Y)]
    simp only [star_xC]
    exact (sum_comm_of Pj _ fun ρ => hPfn ρ 4).eq.symm
  · intro f
    rw [kapOf_apply, kapOf_apply, star_mkP]
    simp only [star_star]
  · intro f g hg
    rw [kapOf_apply]
    exact (comm_ops_of X L0 hL0 (fun l i => sum_comm_of Pj _ fun ρ => hPop ρ l i)
      (fun l i => sum_comm_of Pj _ fun ρ => hPop ρ l i)).2 (fun j => sum_comm_of Pj _ fun ρ => hPfn ρ j)
      (fun j => sum_comm_of Pj _ fun ρ => hPfn ρ j) g hg
  · refine ⟨P.k + 2, fun a b j => Q.mkP (S a b j) (S b a j), fun Y a b => ?_, fun Y => ?_⟩
    · rw [QQ_apply, hDD Y a b, hDD (star Y) b a]
      simp only [smul_mkPair, map_pow, starRingEnd_apply]
      rw [sum_mkPair]
    · rw [QQ_apply, hζb, h10 Y, h01 (star Y)]
      simp only [smul_mkPair, map_pow, starRingEnd_apply]
      rw [sum_mkPair, neg_mkPair, APL.mkPair_add_mkPair, APL.mkPair_inj]
      constructor
      · rw [smul_neg]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        simp [hS, sel, padC, Finset.mem_range.1 hj]
      · rw [smul_neg]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        simp [hS, sel, padC, Finset.mem_range.1 hj]
  · intro Y
    obtain ⟨z1, z2, z3, z4, z5, z6⟩ := Z Y
    obtain ⟨w1, w2, w3, w4, w5, w6⟩ := Z (star Y)
    rw [hζ, hζb]
    simp only [QQ_apply]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [APL.mkPair_mul_mkPair, APL.mkPair_mul_mkPair, APL.mkPair_sub_mkPair, APL.mkPair_inj]
      exact ⟨z1, by rw [w4]; abel⟩
    · rw [APL.mkPair_mul_mkPair, APL.mkPair_mul_mkPair, APL.mkPair_inj]
      exact ⟨z2, w6.symm⟩
    · rw [APL.mkPair_mul_mkPair, APL.mkPair_mul_mkPair, APL.mkPair_inj]
      exact ⟨z3, w5.symm⟩
    · rw [APL.mkPair_mul_mkPair, APL.mkPair_mul_mkPair, APL.mkPair_add_mkPair, APL.mkPair_inj]
      exact ⟨z4, by rw [w1]; abel⟩
    · rw [APL.mkPair_mul_mkPair, APL.mkPair_mul_mkPair, APL.mkPair_inj]
      exact ⟨z5, w3.symm⟩
    · rw [APL.mkPair_mul_mkPair, APL.mkPair_mul_mkPair, APL.mkPair_inj]
      exact ⟨z6, w2.symm⟩
  · intro Y a b g hg
    rw [QQ_apply]
    exact (comm_ops_of X L0 hL0 (fun l i => hop Y a b l i) (fun l i => hop (star Y) b a l i)).1 g hg
end Formalism.FourierDecayAlt.P.NFx3
