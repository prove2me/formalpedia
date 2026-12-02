-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBC.GlobalTheory.dual_to_E
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T09:39:29.077821+00:00
-- url     : https://prove2.me/submissions/169f3778-6781-487e-a193-f26f1c94d9e1

import Definitions.hex_af.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCStmt
import Definitions.hex_b3.hex_19.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstNormRealNonneg
import Definitions.hex_54.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PairingTriangular
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_e2.hex_d1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PsdFormConjRewrite
import Definitions.hex_7b.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelSizesJointMean
import Definitions.hex_97.hex_b2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualCovolumeChangeOfVariables
import Definitions.hex_08.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PoissonJointFirstReduction
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_88.hex_0e.Def_Formalism_LatticeRigidity_HeightMinimum_SqrtAbsNormLeProd
import Definitions.hex_30.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCBlk
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_aa.hex_5b.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_dual
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_6b.hex_2e.Thm_Formalism_FourierDecayAlt_P_S6x6_conj_conj
import Theorems.hex_68.hex_00.Thm_Formalism_FourierDecayAlt_P_trace_dual_alt
import Theorems.hex_ea.hex_f6.Thm_P2M_Formalism_FourierDecayAlt_P_Cx2___or_c4f8023df5f0
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_ab.hex_22.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_inner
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBC Formalism.FourierDecayAlt.P.PBC.GlobalTheory
open Formalism.FourierDecayAlt Finset Filter Topology NumberField MeasureTheory
open scoped ComplexConjugate RealInnerProductSpace
noncomputable section
open Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)]
  [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)]
namespace Formalism.FourierDecayAlt.P.PBC.GlobalTheory
theorem _root_.solution (S : C.HidaSetting E Wp Wq) (hg : 0 < S.g) (L : Submodule ℤ E)
    (hL : ∀ t : E, ∃ n : ℕ, 0 < n ∧ (n : E) * t ∈ L) (σ : crystallineComparison.V S.f)
    (hσ : σ ∈ crystallineComparison.dualSet (PBC.latV S L.toAddSubgroup)) :
    ∃ l ∈ S6.dualLat E S.g L, ∀ v, ((S.g : ℝ) : ℂ) * σ v = S.σ v l := by
  set μ : J.CV E := WithLp.toLp 2 (fun w => if S.σ (S.pl.symm w) = w.embedding then
    2 * conj (σ (S.pl.symm w)) else 2 * σ (S.pl.symm w)) with hμdef
  have hμv : ∀ v, μ (S.pl v) = if S.σ v = (S.pl v).embedding then 2 * conj (σ v) else 2 * σ v := by
    intro v; simp [hμdef]
  have hμ : μ ∈ Formalism.H.dual (J.eLat E L 1) := by
    rw [Formalism.H.dual, LinearMap.BilinForm.mem_dualSubmodule]
    intro y hy
    obtain ⟨t, ht, rfl⟩ := Submodule.mem_map.1 hy
    have hmem : PBC.embV S t ∈ PBC.latV S L.toAddSubgroup :=
      Submodule.mem_map.2 ⟨t, ht, rfl⟩
    have h1 := hσ _ hmem
    rw [Formalism.FourierDecayAlt.P.PairingConjugationLemmas.psi_mul, Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have hpair : Formalism.FourierDecayAlt.P.PairingConjugationLemmas.pair σ (PBC.embV S t) = n := by
      have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have h2 : ((Formalism.FourierDecayAlt.P.PairingConjugationLemmas.pair σ (PBC.embV S t) : ℝ) : ℂ) = ((n : ℝ) : ℂ) := by
        apply mul_left_cancel₀ hne
        rw [hn]; push_cast; ring
      exact_mod_cast h2
    have hinner : inner ℝ μ ((J.semb E 1).toIntLinearMap t) = Formalism.FourierDecayAlt.P.PairingConjugationLemmas.pair σ (PBC.embV S t) := by
      have hs : (J.semb E 1).toIntLinearMap t = J.cemb E t := by simp [J.semb]
      rw [hs, PiLp.inner_apply, ← Equiv.sum_comp S.pl]
      unfold Formalism.FourierDecayAlt.P.PairingConjugationLemmas.pair
      refine Finset.sum_congr rfl fun v _ => ?_
      have hc : (J.cemb E t) (S.pl v) = (S.pl v).embedding t := by simp [J.cemb]
      rw [hμv v, hc]
      simp only [PBC.embV, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      by_cases h : S.σ v = (S.pl v).embedding
      · rw [if_pos h, ← h]
        simp [Complex.inner, Complex.mul_re]
        ring
      · rw [if_neg h]
        have h2 := (Cx2.σ_or S v).resolve_left h
        rw [← h2, ComplexEmbedding.conjugate_coe_eq]
        simp [Complex.inner, Complex.mul_re]
        ring
    rw [Submodule.mem_one]
    refine ⟨n, ?_⟩
    rw [innerₗ_apply_apply, hinner, hpair]
    simp
  obtain ⟨l, hl, hlμ⟩ := (Formalism.FourierDecayAlt.P.trace_dual_alt E L S.g 1 hg one_ne_zero hL μ).1 hμ
  refine ⟨l, hl, fun v => ?_⟩
  have hcoord := congrArg (fun c : J.CV E => c (S.pl v)) hlμ
  simp only [J.dm, hμv v] at hcoord
  have hg' : ((S.g : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.cast_pos.mpr hg).ne'
  by_cases h : S.σ v = (S.pl v).embedding
  · rw [if_pos h, ← h] at hcoord
    have := congrArg conj hcoord
    simp only [map_mul, Complex.conj_conj, map_ofNat] at this
    have h3 : conj (((2 / ((S.g : ℝ) * 1) : ℝ)) : ℂ) = ((2 / (S.g : ℝ) : ℝ) : ℂ) := by
      rw [Complex.conj_ofReal]; simp
    rw [h3] at this
    push_cast at this ⊢
    have hg2 : (S.g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
    calc (S.g : ℂ) * σ v = ((S.g : ℂ) / 2) * (2 * σ v) := by ring
      _ = ((S.g : ℂ) / 2) * (2 / (S.g : ℂ) * S.σ v l) := by rw [this]
      _ = S.σ v l := by field_simp
  · rw [if_neg h] at hcoord
    have h2 := (Cx2.σ_or S v).resolve_left h
    rw [← h2, ComplexEmbedding.conjugate_coe_eq, Complex.conj_conj] at hcoord
    push_cast at hcoord ⊢
    have hg2 : (S.g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
    calc (S.g : ℂ) * σ v = ((S.g : ℂ) / 2) * (2 * σ v) := by ring
      _ = ((S.g : ℂ) / 2) * (2 / (S.g : ℂ) * S.σ v l) := by rw [← hcoord, mul_one]
      _ = S.σ v l := by field_simp
end Formalism.FourierDecayAlt.P.PBC.GlobalTheory
