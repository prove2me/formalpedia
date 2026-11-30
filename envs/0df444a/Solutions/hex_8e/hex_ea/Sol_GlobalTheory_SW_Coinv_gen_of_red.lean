-- Prove2me | solution 1 for GlobalTheory.SW.Coinv.gen_of_red
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:49:05.739148+00:00
-- url     : https://prove2.me/submissions/069e32ea-0c54-4e5c-9e55-6778a077ce6b

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_83.hex_59.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_NeBotOfNorm
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_09.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructurePropertiesStatement
import Definitions.hex_62.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariantStatement
import Definitions.hex_11.hex_82.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaTestFunctionNoCoinvariantsIsotropic
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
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
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical nonZeroDivisors
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.Coinv
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r n g : ℕ} {X : Data E r}
namespace GlobalTheory.SW.Coinv
theorem _root_.solution (D : Level X) {u : Fin r → Fin r → E} {k : GL (Fin r) (𝓞 E ⧸ D.𝔪)}
    (h : D.Red u k) : ∃ s : 𝓞 E, s - 1 ∈ D.𝔪 ∧
      ∀ x ∈ X.Λ, s • x ∈ Submodule.span (𝓞 E) (Set.range u) := by
  obtain ⟨k', hk', hc⟩ := h
  set Q := Submodule.span (𝓞 E) (Set.range u) ⊔ D.𝔪 • X.Λ with hQ
  have hb (i) : ∑ j, k' j i • D.β j ∈ Q := by
    obtain ⟨s, hs, hs'⟩ := hc i
    obtain ⟨a, ha, m, hm, ham⟩ := Ideal.isCoprime_iff_exists.1 hs
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    have hΛ : ∑ j, k' j i • D.β j ∈ X.Λ := Submodule.sum_mem _ fun j _ => X.Λ.smul_mem _ (D.β_mem j)
    generalize ∑ j, k' j i • D.β j = b at hs' hΛ
    have : b = c • (s • u i - s • (u i - b)) + m • b := by
      rw [← smul_sub, sub_sub_cancel, smul_smul, ← add_smul, ham, one_smul]
    rw [this]
    exact Q.add_mem (Q.smul_mem _ (Q.sub_mem (Submodule.mem_sup_left (Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, rfl⟩))) (Submodule.mem_sup_right hs')))
      (Submodule.mem_sup_right (Submodule.smul_mem_smul hm hΛ))
  choose k'' hk'' using fun i j => Ideal.Quotient.mk_surjective
    (((k⁻¹ : GL (Fin r) (𝓞 E ⧸ D.𝔪)) : Matrix (Fin r) (Fin r) (𝓞 E ⧸ D.𝔪)) i j)
  have hone (j l) : ∑ i, k' j i * k'' i l - (1 : Matrix (Fin r) (Fin r) (𝓞 E)) j l ∈ D.𝔪 := by
    rw [← Ideal.Quotient.eq, map_sum]
    have := congrFun (congrFun k.mul_inv j) l
    rw [Matrix.mul_apply, ← hk'] at this
    simp only [map_mul, hk'']
    refine this.trans ?_
    simp [Matrix.one_apply]
  have hβ (l) : D.β l ∈ Q := by
    have : D.β l = ∑ i, k'' i l • ∑ j, k' j i • D.β j -
        ∑ j, (∑ i, k' j i * k'' i l - (1 : Matrix (Fin r) (Fin r) (𝓞 E)) j l) • D.β j := by
      simp only [sub_smul, Finset.sum_sub_distrib, Finset.smul_sum, Finset.sum_smul, smul_smul]
      rw [Finset.sum_comm]
      simp [Matrix.one_apply, mul_comm]
    rw [this]
    exact Q.sub_mem (Q.sum_mem fun i _ => Q.smul_mem _ (hb i)) (Q.sum_mem fun j _ =>
      Submodule.mem_sup_right (Submodule.smul_mem_smul (hone j l) (D.β_mem j)))
  have hle : X.Λ ≤ Q := D.β_span.trans (sup_le (Submodule.span_le.2 (by
    rintro _ ⟨l, rfl⟩; exact hβ l)) le_sup_right)
  obtain ⟨s, hs, hs'⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup X.Λ_fg le_rfl hle
  exact ⟨s, hs, fun x hx => hs' (Submodule.smul_mem_pointwise_smul _ _ _ hx)⟩
end GlobalTheory.SW.Coinv
