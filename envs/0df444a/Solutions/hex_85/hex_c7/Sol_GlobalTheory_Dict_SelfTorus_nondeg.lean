-- Prove2me | solution 1 for GlobalTheory.Dict.SelfTorus.nondeg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:54:50.022372+00:00
-- url     : https://prove2.me/submissions/b1cc3bff-66c0-42c9-9567-fdc3cf6b90ce

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_b3.hex_89.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_FlatMemLatIffStdLat
import Definitions.hex_69.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsotropicCoefficientSplitting
import Definitions.hex_b7.hex_79.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PeriodTorusConstantEqBase
import Definitions.hex_57.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianFormAtFrameLaws
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_cc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsTorusOfSelfD
import Theorems.hex_dc.hex_a4.Thm_GlobalTheory_CMLattice_embAll_apply
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_95.hex_9a.Thm_GlobalTheory_SW_EF_crd
import Theorems.hex_1a.hex_c2.Thm_GlobalTheory_SW_TensLat_EF_swap
import Theorems.hex_4c.hex_23.Thm_GlobalTheory_SW_crd_vecQ
import Theorems.hex_13.hex_48.Thm_GlobalTheory_SW_vecQ_crd
import Theorems.hex_be.hex_e1.Thm_GlobalTheory_SW_vecQ_zero
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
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
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CMLattice.embAll_apply
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.SelfTorus
noncomputable section
open GlobalTheory.PerTorus GlobalTheory.TorusAtAssembly
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g : ℕ} {X : Data E r}
namespace GlobalTheory.Dict.SelfTorus
theorem _root_.solution {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} (hs : IsSympl X bas) :
    LinearMap.BilinForm.Nondegenerate (EFBil X) := by

  have key : ∀ u : Fin r → E, (∀ v, EF X u v = 0) → u = 0 := by
    intro u hu
    have hc : crd X bas u = 0 := by
      funext j
      rcases j with i | i
      · have h := hu (vecQ X bas (Pi.single (Sum.inr i) 1))
        rw [EF_crd hs, crd_vecQ hs] at h
        simpa [Pi.single_apply] using h
      · have h := hu (vecQ X bas (Pi.single (Sum.inl i) 1))
        rw [EF_crd hs, crd_vecQ hs] at h
        simpa [Pi.single_apply] using h
    rw [← vecQ_crd X bas u, hc, vecQ_zero]
  have hB : ∀ u v, EFBil X u v = EF X u v := fun _ _ => rfl
  refine show LinearMap.SeparatingLeft (EFBil X) ∧ LinearMap.SeparatingRight (EFBil X) from
    ⟨fun u hu => key u fun v => ?_, fun v hv => key v fun u => ?_⟩
  · rw [← hB]
    exact hu v
  · have h := hv u
    rw [hB] at h
    rw [TensLat.EF_swap, h, neg_zero]
end GlobalTheory.Dict.SelfTorus
