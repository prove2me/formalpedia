-- Prove2me | solution 1 for GlobalTheory.Dict.SumFree.sum_classes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:01:51.898128+00:00
-- url     : https://prove2.me/submissions/43eae8c9-fcd3-4c2b-90e0-7e80f7cf4b0f

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_be.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariant
import Definitions.hex_6b.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ProjProjOfGood
import Definitions.hex_52.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SumMovedVacuumTranslatesEqFreeRowTestFunction
import Theorems.hex_2b.hex_a1.Thm_P2M_GlobalTheory_Dict_SumFree_heisG_sum__94846112b73c
import Theorems.hex_ac.hex_2b.Thm_GlobalTheory_Dict_SumFree_ip_sum
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_e7.hex_18.Thm_GlobalTheory_SW_RecSum_isSB_sum
import Theorems.hex_c2.hex_5b.Thm_GlobalTheory_SW_TensVac_Good_rho_rho
import Theorems.hex_df.hex_ac.Thm_GlobalTheory_SW_TensVac_Good_uniq
import Theorems.hex_ef.hex_c4.Thm_GlobalTheory_SW_TensVac_rho_ip
import Theorems.hex_b9.hex_66.Thm_GlobalTheory_SW_TensVac_rho_sb
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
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
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
theorem _root_.solution {w : E} {A A' : AddSubgroup (Matrix (Fin n) (Fin r) E)}
    (hA : TensVac.Good X w A) {v v' : TF n g} (hv : IsVac X bas w A v) (hv' : IsVac X bas w A' v')
    [Fintype (A ⧸ A'.addSubgroupOf A)] (δ : A ⧸ A'.addSubgroupOf A → A)
    (hδ : ∀ q, QuotientAddGroup.mk (δ q) = q) :
    ∑ q, epsW X w (δ q : Matrix (Fin n) (Fin r) E) • heisG X bas (δ q) v' =
      ((A'.relIndex A : ℕ) * SW.ip v' v) • v := by
  have hsb := fun q => TensVac.rho_sb (w := w) idx hs he (δ q : Matrix (Fin n) (Fin r) E) hv'.1
  have key : ∀ a b : A, (QuotientAddGroup.mk a : A ⧸ A'.addSubgroupOf A) = QuotientAddGroup.mk b →
      epsW X w (b : Matrix (Fin n) (Fin r) E) • heisG X bas b v' =
        epsW X w (a : Matrix (Fin n) (Fin r) E) • heisG X bas a v' := fun a b h => by
    have h1 : ((-a + b : A) : Matrix (Fin n) (Fin r) E) ∈ A' :=
      AddSubgroup.mem_addSubgroupOf.1 (QuotientAddGroup.eq.1 h)
    have h2 := hA.rho_rho idx hs he a.2 (-a + b).2 hv'.1
    rw [hv'.2.2 _ h1] at h2
    rw [h2]
    simp
  rw [hA.uniq hs hv (isSB_sum _ _ hsb), ip_sum _ _ hsb hv.1]
  · congr 1
    rw [Finset.sum_congr rfl (g := fun _ => SW.ip v' v), Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, ← Nat.card_eq_fintype_card]
    · rfl
    · intro q _
      rw [← TensVac.rho_ip (w := w) idx hs he (δ q) hv'.1 hv.1, hv.2.2 _ (δ q).2]
  · intro a ha
    rw [heisG_sum', Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.addLeft (QuotientAddGroup.mk ⟨a, ha⟩)) _ _ fun q => ?_
    rw [hA.rho_rho idx hs he ha (δ q).2 hv'.1]
    have := key (δ (QuotientAddGroup.mk ⟨a, ha⟩ + q)) (⟨a, ha⟩ + δ q)
      (by rw [hδ, QuotientAddGroup.mk_add, hδ])
    rw [AddSubgroup.coe_add] at this
    rw [Equiv.coe_addLeft]
    exact this
end GlobalTheory.Dict.SumFree
