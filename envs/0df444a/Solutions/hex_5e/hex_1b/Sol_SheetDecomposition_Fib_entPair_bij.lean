-- Prove2me | solution 1 for SheetDecomposition.Fib.entPair_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:52:59.104452+00:00
-- url     : https://prove2.me/submissions/f416777a-1b04-46d1-8ee9-a4b545f32f8f

import Definitions.hex_a2.hex_35.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushFibA
import Definitions.hex_18.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PIntNumSymm
import Definitions.hex_9e.hex_20.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushFib
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_5f.hex_07.Thm_SheetDecomposition_vdeg_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply
attribute [local simp] SheetDecomposition.vdeg_zero



set_option autoImplicit false
noncomputable section
open SheetDecomposition
open SheetDecomposition.Fib
variable {Ψ : Type} {p q : ℕ} {K : Type}
namespace SheetDecomposition.Fib
theorem _root_.solution : Function.Bijective (entPair : Ent (rk Ψ p q) → PairIx Ψ p q) := by
  constructor
  · rintro ⟨s, ⟨l, m⟩, h⟩ ⟨s', ⟨l', m'⟩, h'⟩ he
    rcases s with τ | τ <;> rcases s' with τ' | τ'
    · simp only [entPair, Prod.mk.injEq, Subtype.mk.injEq] at he
      obtain ⟨rfl, h1, h2⟩ := he
      have e1' := congrArg Fin.val h1
      have e2' := congrArg Fin.val h2
      change (m : ℕ) = (m' : ℕ) at e1'
      change (l : ℕ) = (l' : ℕ) at e2'
      have e1 : m = m' := Fin.ext e1'
      have e2 : l = l' := Fin.ext e2'
      subst e1 e2
      rfl
    · simp only [entPair, Prod.mk.injEq, Subtype.mk.injEq] at he
      obtain ⟨rfl, h1, h2⟩ := he
      have e : (m : ℕ) = p + (m' : ℕ) := congrArg Fin.val h1
      have hm : (m : ℕ) < p := m.2
      omega
    · simp only [entPair, Prod.mk.injEq, Subtype.mk.injEq] at he
      obtain ⟨rfl, h1, h2⟩ := he
      have e : p + (m : ℕ) = (m' : ℕ) := congrArg Fin.val h1
      have hm : (m' : ℕ) < p := m'.2
      omega
    · simp only [entPair, Prod.mk.injEq, Subtype.mk.injEq] at he
      obtain ⟨rfl, h1, h2⟩ := he
      have e1' : p + (m : ℕ) = p + (m' : ℕ) := congrArg Fin.val h1
      have e2' : p + (l : ℕ) = p + (l' : ℕ) := congrArg Fin.val h2
      have e1 : m = m' := Fin.ext (by omega)
      have e2 : l = l' := Fin.ext (by omega)
      subst e1 e2
      rfl
  · rintro ⟨τ, ⟨a, b⟩, hab, hiff⟩
    by_cases hb : (b : ℕ) < p
    · have ha : (a : ℕ) < p := hiff.2 hb
      refine ⟨⟨Sum.inl τ, ⟨(⟨b, hb⟩, ⟨a, ha⟩), hab⟩⟩, ?_⟩
      simp only [entPair]
      congr 1
    · have ha : ¬ (a : ℕ) < p := fun h => hb (hiff.1 h)
      have hlt : (a : ℕ) < b := hab
      have hb' : (b : ℕ) - p < q := by omega
      have ha' : (a : ℕ) - p < q := by omega
      refine ⟨⟨Sum.inr τ, ⟨(⟨b - p, hb'⟩, ⟨a - p, ha'⟩), show (a : ℕ) - p < b - p by omega⟩⟩, ?_⟩
      simp only [entPair]
      congr 1
      apply Subtype.ext
      simp only [Prod.mk.injEq, Fin.ext_iff, Fin.natAdd]
      omega
end SheetDecomposition.Fib
