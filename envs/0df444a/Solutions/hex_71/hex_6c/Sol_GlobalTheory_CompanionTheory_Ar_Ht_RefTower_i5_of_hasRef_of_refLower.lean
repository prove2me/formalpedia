-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Ht.RefTower.i5_of_hasRef_of_refLower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T08:46:01.516613+00:00
-- url     : https://prove2.me/submissions/f01261e8-a259-4df6-99b7-0a890525d242

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_e4.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootHeightDifferenceBoundStatement
import Definitions.hex_01.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineHeightInvariantScalingStatement
import Definitions.hex_12.hex_30.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HeightOfZeroDimVarietyStatement
import Definitions.hex_1f.hex_54.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JoinModelPointsProjectStatement
import Definitions.hex_8f.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominantWeightGapShiftStatement
import Definitions.hex_93.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TowerI5OfReference
import Theorems.hex_e0.hex_e1.Thm_GlobalTheory_CompanionTheory_Ar_Ht_RefTower_l1_le_card_mul_norm
import Theorems.hex_03.hex_b5.Thm_GlobalTheory_CompanionTheory_Ar_Ht_RefTower_point_bound
import Theorems.hex_9a.hex_4f.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FibreCurve_HasDeg_scale
import Theorems.hex_b4.hex_a9.Thm_GlobalTheory_T_dominant_weight_gap_shift
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
import Theorems.hex_a5.hex_de.Thm_P2M_GroundTheory_Heights__Heights_YPlusSupSmall_scale_e8aa871c45ea


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Ht GlobalTheory.CompanionTheory.Ar.Ht.RefTower
variable {Ψ : Type} [Fintype Ψ] {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Ht.RefTower
theorem _root_.solution : ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) (T : RootTower Ψ N) (II : IntersectionSystem)
    (R : T.Comp → RootModel Ψ N), IsIntersectionSystem II → HasRef T R → (∀ c, RefLower (R c)) → T.I5 II := by
  intro Ψ _ _ N T II R hII hRef hLow
  obtain ⟨C, s₀, hs₀, hR⟩ := hRef
  choose Cf hCf1 hCf using hLow
  obtain ⟨C₁, hC₁def⟩ : ∃ C₁ : ℝ, C₁ = ∑ c, Cf c := ⟨_, rfl⟩
  have hCfle : ∀ c, Cf c ≤ C₁ := fun c => by
    rw [hC₁def]
    exact Finset.single_le_sum (f := Cf) (fun c _ => by linarith [hCf1 c]) (Finset.mem_univ c)
  have hC₁1 : 1 ≤ C₁ := le_trans (hCf1 (Classical.arbitrary T.Comp)) (hCfle _)
  intro c₀ hc₀
  obtain ⟨θ₁, hθ₁, -, hθ⟩ := GlobalTheory.T.dominant_weight_gap_shift Ψ N T.j T.nu c₀ T.j_pos T.j_lt hc₀
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ, G = (Fintype.card Ψ * N : ℝ) * 2 := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by rw [hGdef]; positivity
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = C₁ + |C| * (G + 2) + 1 := ⟨_, rfl⟩
  have hCG : 0 ≤ |C| * (G + 2) := mul_nonneg (abs_nonneg C) (by linarith)
  have hD1 : 1 ≤ D := by rw [hDdef]; linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hK : 0 ≤ D * Real.log D + 2 + D := by
    have h1 := mul_nonneg (by linarith : (0 : ℝ) ≤ D) (Real.log_nonneg hD1)
    linarith
  refine ⟨min θ₁ (min 1 s₀), lt_min hθ₁ (lt_min one_pos hs₀),
    2 * D + (D * Real.log D + 2 + D) / Real.log 2, ?_⟩
  intro B hB c lam θ s hrat hlam hθpos hθle hsθ hgap hcg W hW
  have hθ1 : θ ≤ θ₁ := hθle.trans (min_le_left _ _)
  have hθone : θ ≤ 1 := hθle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hθs₀ : θ ≤ s₀ := hθle.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hdom, hnorm, -⟩ := hθ lam θ hlam hθpos hθ1 hgap hcg
  have hspos : (0 : ℝ) < s := by rw [hsθ]; exact pow_pos hθpos 2
  have hs1 : (s : ℝ) ≤ 1 := by rw [hsθ]; exact pow_le_one₀ hθpos.le hθone
  have hss₀ : (s : ℝ) ≤ s₀ := by
    have h1 := mul_le_mul_of_nonneg_right hθone hθpos.le
    rw [hsθ, sq]
    linarith
  have hmu_eq : T.lamS lam s = lam - θ ^ 2 • T.nu := by unfold RootTower.lamS; rw [hsθ]
  have hdom' : Dominant (T.lamS lam s) := hmu_eq ▸ hdom
  have hnorm' : ‖T.lamS lam s‖ ≤ 2 := hmu_eq ▸ hnorm
  obtain ⟨i, u, hClose, hArch⟩ := hR B hB c
  have hA := hArch (T.lamS lam s) s hdom' hnorm' hspos hss₀
  have hl1 : l1 (T.lamS lam s) ≤ G := by
    refine (l1_le_card_mul_norm _).trans ?_
    rw [hGdef]
    exact mul_le_mul_of_nonneg_left hnorm' (by positivity)
  have hB2 : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hlogB : 0 < Real.log B := Real.log_pos (by linarith)
  have hBl : Real.log 2 ≤ Real.log B := Real.log_le_log two_pos hB2
  have hl : Real.log (1 / (s : ℝ)) = -Real.log s := by rw [one_div, Real.log_inv]
  have hlog1s : 0 ≤ Real.log (1 / (s : ℝ)) := by
    rw [hl]; linarith [Real.log_nonpos hspos.le hs1]
  have hRef' : ∀ (L : Type) [Field L] [NumberField L], ∀ w ∈ ptsOver L (R c).P,
      -C₁ ≤ rootHt (R c) 1 0 1 L w ∧
      -(C₁ * Real.log (2 + C₁ + rootHt (R c) 1 0 1 L w)) - C₁ ≤ rootHt (R c) 1 (T.lamS lam s) 0 L w := by
    intro L _ _ w hw
    obtain ⟨h1, h2⟩ := hCf c L w hw
    have h3 := h2 (T.lamS lam s) hdom' hnorm'
    refine ⟨by linarith [hCfle c], ?_⟩
    have hx2 : 0 < 2 + Cf c + rootHt (R c) 1 0 1 L w := by linarith [hCf1 c]
    have hlg1 : 0 ≤ Real.log (2 + Cf c + rootHt (R c) 1 0 1 L w) := Real.log_nonneg (by linarith [hCf1 c])
    have hlg2 : Real.log (2 + Cf c + rootHt (R c) 1 0 1 L w) ≤ Real.log (2 + C₁ + rootHt (R c) 1 0 1 L w) :=
      Real.log_le_log hx2 (by linarith [hCfle c])
    have hm : Cf c * Real.log (2 + Cf c + rootHt (R c) 1 0 1 L w) ≤
        C₁ * Real.log (2 + C₁ + rootHt (R c) 1 0 1 L w) :=
      mul_le_mul (hCfle c) hlg2 hlg1 (by linarith)
    linarith [hCfle c]
  obtain ⟨x, hx, hbound⟩ := point_bound (C := C) (C₁ := C₁) (G := G) (t := scale s) (s := s)
    (b := Real.log B) (l := Real.log (1 / (s : ℝ))) hII (T.M B c) (R c) i u (T.lamS lam s) hC₁1 hG0 hspos hs1
    hlogB.le hlog1s hl1 hRef' hClose hA hW
  rw [← hDdef] at hbound
  unfold RootTower.mbarHt
  refine le_trans ?_ hbound
  have hDC : C₁ + 1 ≤ D := by rw [hDdef]; linarith
  have hy0 : 0 < 2 + D + x := by linarith
  have hDpos : 0 < D := by linarith
  have hz := Real.log_le_sub_one_of_pos (div_pos (mul_pos hspos hy0) hDpos)
  rw [Real.log_div (mul_pos hspos hy0).ne' hDpos.ne', Real.log_mul hspos.ne' hy0.ne'] at hz
  have hyb : D * Real.log (2 + D + x) ≤ (s : ℝ) * x + (s : ℝ) * (2 + D) - D + D * Real.log D
      + D * Real.log (1 / (s : ℝ)) := by
    have e : D * ((s : ℝ) * (2 + D + x) / D - 1) = (s : ℝ) * x + (s : ℝ) * (2 + D) - D := by
      rw [mul_sub, mul_div_assoc', mul_div_cancel_left₀ _ hDpos.ne']
      ring
    have hm := mul_le_mul_of_nonneg_left hz hDpos.le
    rw [e] at hm
    have e2 : D * (Real.log (s : ℝ) + Real.log (2 + D + x) - Real.log D) =
        D * Real.log (s : ℝ) + D * Real.log (2 + D + x) - D * Real.log D := by ring
    have e3 : D * Real.log (1 / (s : ℝ)) = -(D * Real.log (s : ℝ)) := by rw [hl]; ring
    linarith
  have hs2D : (s : ℝ) * (2 + D) ≤ 2 + D := mul_le_of_le_one_left (by linarith) hs1
  have hlogBs : Real.log (B / (s : ℝ)) = Real.log B + Real.log (1 / (s : ℝ)) := by
    rw [Real.log_div (show (0:ℝ) < B by linarith).ne' hspos.ne', hl]
    ring
  rw [hlogBs]
  have hdivge : D * Real.log D + 2 + D ≤
      (D * Real.log D + 2 + D) / Real.log 2 * (Real.log B + Real.log (1 / (s : ℝ))) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    exact mul_le_mul_of_nonneg_left (by linarith) hK
  have e4 : (2 * D + (D * Real.log D + 2 + D) / Real.log 2) * (Real.log B + Real.log (1 / (s : ℝ))) =
      2 * (D * Real.log B) + 2 * (D * Real.log (1 / (s : ℝ))) +
        (D * Real.log D + 2 + D) / Real.log 2 * (Real.log B + Real.log (1 / (s : ℝ))) := by ring
  rw [e4]
  have h5 := mul_nonneg hDpos.le hlogB.le
  have h6 := mul_nonneg hDpos.le hlog1s
  linarith
end GlobalTheory.CompanionTheory.Ar.Ht.RefTower
