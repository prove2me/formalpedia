-- Prove2me | solution 1 for GlobalTheory.UnApprox.exists_seq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:31:32.922379+00:00
-- url     : https://prove2.me/submissions/e7b69d82-a642-4f70-bd35-01e0ad09bd15

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_a3.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_StrongApproximationUnitaryCongruence
import Theorems.hex_b8.hex_30.Thm_GlobalTheory_UnApprox_near_unitary
import Theorems.hex_4b.hex_d3.Thm_GlobalTheory_UnApprox_near_tendsto
import Theorems.hex_52.hex_f6.Thm_GlobalTheory_UnApprox_exists_scalar
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.UnApprox
open Filter Topology IsDedekindDomain
noncomputable section
variable {K : Type} [Field K] {r : ℕ}
variable [StarRing K]
namespace GlobalTheory.UnApprox
theorem _root_.solution [CharZero K] {G : Matrix (Fin r) (Fin r) K} (hG : Gᴴ = G) (hd : G.det ≠ 0)
    (A : Matrix (Fin r) (Fin r) K) (e : ℕ → K) :
    ∃ g : ℕ → Matrix (Fin r) (Fin r) K, (∀ k, g k * G * (g k)ᴴ = G) ∧
      ∀ w : AbsoluteValue K ℝ, Tendsto (fun k => w (e k - 1)) atTop (𝓝 0) →
        Tendsto (fun k => w (star (e k))) atTop (𝓝 0) →
        ∀ i j, Tendsto (fun k => w (g k i j - A i j)) atTop (𝓝 0) := by
  obtain ⟨c, hc0, hc1, hdet⟩ := exists_scalar A
  refine ⟨fun k => near G (c • (1 : Matrix (Fin r) (Fin r) K)) (e k) * near G (c⁻¹ • A) (e k), ?_, ?_⟩
  · intro k
    simp only [Matrix.conjTranspose_mul]
    rw [show ∀ U V W X : Matrix (Fin r) (Fin r) K, U * V * G * (W * X) = U * (V * G * W) * X by
        intros; simp only [Matrix.mul_assoc], near_unitary hG hd, near_unitary hG hd]
  · intro w hw1 hw0 i j
    let _ := w.toNormedField
    have h1 : Tendsto e atTop (𝓝 1) := tendsto_iff_norm_sub_tendsto_zero.2 hw1
    have h0 : Tendsto (fun k => star (e k)) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.2 (by simp only [sub_zero]; exact hw0)
    have hs : (1 + c • (1 : Matrix (Fin r) (Fin r) K)).det ≠ 0 := by
      rw [show (1 : Matrix (Fin r) (Fin r) K) + c • 1 = (1 + c) • 1 by rw [add_smul, one_smul],
        Matrix.det_smul, Matrix.det_one, _root_.mul_one]
      exact pow_ne_zero _ hc1
    have hg := (near_tendsto G hs h1 h0).mul (near_tendsto G hdet h1 h0)
    rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc0, one_smul] at hg
    have hij : Tendsto (fun k => (near G (c • (1 : Matrix (Fin r) (Fin r) K)) (e k) *
        near G (c⁻¹ • A) (e k)) i j) atTop (𝓝 (A i j)) :=
      ((continuous_apply j).tendsto _).comp (((continuous_apply i).tendsto _).comp hg)
    exact tendsto_iff_norm_sub_tendsto_zero.1 hij
end GlobalTheory.UnApprox
