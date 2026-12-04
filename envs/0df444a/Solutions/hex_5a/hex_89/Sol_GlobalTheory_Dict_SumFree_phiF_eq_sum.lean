-- Prove2me | solution 1 for GlobalTheory.Dict.SumFree.phiF_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:07:23.292081+00:00
-- url     : https://prove2.me/submissions/eada32f6-dc67-4fad-a3a2-a2a5d22dc387

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_be.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariant
import Definitions.hex_6b.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ProjProjOfGood
import Definitions.hex_52.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SumMovedVacuumTranslatesEqFreeRowTestFunction
import Theorems.hex_e3.hex_b5.Thm_GlobalTheory_Dict_SumFree_datF_congr
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_c5.hex_0b.Thm_GlobalTheory_SW_Lev_cong_symm
import Theorems.hex_f8.hex_c9.Thm_GlobalTheory_SW_Lev_cong_trans
import Theorems.hex_8f.hex_5b.Thm_GlobalTheory_SW_RecSum_cong_of_mem
import Theorems.hex_ad.hex_46.Thm_GlobalTheory_SW_RecSum_cong_symm
import Theorems.hex_c2.hex_87.Thm_GlobalTheory_SW_RecSum_cong_trans
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_SW_RecSum_cop_level
import Theorems.hex_61.hex_08.Thm_GlobalTheory_SW_RecSum_heis_add
import Theorems.hex_e3.hex_86.Thm_GlobalTheory_SW_RecSum_mem_of_cong
import Theorems.hex_56.hex_29.Thm_GlobalTheory_SW_RecSum_near_of_mem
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
open Matrix Complex NumberField GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.Dict
open scoped ComplexConjugate Real Classical
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.SumFree
open GlobalTheory.SW.TensLat GlobalTheory.SW.RecSum
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ} {X : Data E r}
variable {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} (idx : Fin g ≃ X.Ψ × Fin r) (hs : IsSympl X bas)
  (he : Even n)
include idx hs he
namespace GlobalTheory.Dict.SumFree
theorem _root_.solution {D : SW.Level X} {M : ℕ} {Λ : Lt E n} {L : Lt E r} {𝔐 𝔍 : Ideal (𝓞 E)}
    (h𝔪 : D.𝔪 = 𝔐 * 𝔍) (hn : r ≤ n)
    (hM : (M : 𝓞 E) ∈ D.𝔪) (hΛ : Λ ∈ Vset E n M) (hL : L ∈ D.lats) (hS : SelfD X (D.sh L))
    (v₀ : Lt E r → TF n g)
    (hv : IsVac X bas D.w (tens Λ (D.sh L)) (unitv (projA X bas D.w (tens Λ (D.sh L)) (v₀ L))))
    {ι : Type} [Fintype ι] (f : ι → Matrix (Fin n) (Fin r) E)
    (h1 : ∀ i, f i ∈ tens Λ ((Ideal.span {2} * conjI D.𝔪) • L))
    (h2 : ∀ i j, (∀ k, Cong X D.𝔪 (f i k) (f j k)) → i = j)
    (h3 : ∀ y ∈ tens Λ ((Ideal.span {2} * conjI D.𝔪) • L), datF D 𝔐 hn y ≠ 0 →
      ∃ i, ∀ k, Cong X D.𝔪 (y k) (f i k)) :
    phiF bas D 𝔐 hn v₀ L Λ = ∑ i, datF D 𝔐 hn (f i) • heisG X bas (f i)
      (unitv (projA X bas D.w (tens Λ (D.sh L)) (v₀ L))) := by
  unfold phiF
  generalize unitv (projA X bas D.w (tens Λ (D.sh L)) (v₀ L)) = v at hv ⊢
  let q : ι → tens Λ ((Ideal.span {2} * conjI D.𝔪) • L) ⧸
      (tens Λ ((Ideal.span {2} * conjI D.𝔪 * D.𝔪) • L)).addSubgroupOf _ :=
    fun i => QuotientAddGroup.mk ⟨f i, h1 i⟩
  have hq : ∀ c i, c = q i ↔ f i - (c.out : Matrix (Fin n) (Fin r) E) ∈
      tens Λ ((Ideal.span {2} * conjI D.𝔪 * D.𝔪) • L) := fun c i => by
    conv_lhs => rw [← QuotientAddGroup.out_eq' c]
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf, neg_add_eq_sub]
    rfl
  have hc : ∀ i k, Cong X D.𝔪 (f i k) (((q i).out : Matrix (Fin n) (Fin r) E) k) := fun i =>
    cong_of_mem hΛ hM (near_of_mem hL) ((hq _ i).1 rfl)
  have hinj : Function.Injective q := fun i j e =>
    h2 i j fun k => cong_trans (hc i k) (e ▸ cong_symm (hc j k))
  rw [finsum_eq_sum_of_support_subset (s := Finset.univ.image q), Finset.sum_image hinj.injOn]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [datF_congr h𝔪 (hc i), ← heis_add idx hs he D hΛ hL.1 hS hv (q i).out.2 ((hq _ i).1 rfl),
      add_sub_cancel]
  · intro c hc0
    obtain ⟨i, hi⟩ := h3 (c.out : Matrix (Fin n) (Fin r) E) c.out.2
      fun h => hc0 (by simp only [h, zero_smul])
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, Finset.mem_univ _, ((hq c i).2 ?_).symm⟩)
    exact mem_of_cong hΛ hM (near_of_mem hL) (cop_level D) (sub_mem (h1 i) c.out.2)
      fun k => cong_symm (hi k)
end GlobalTheory.Dict.SumFree
