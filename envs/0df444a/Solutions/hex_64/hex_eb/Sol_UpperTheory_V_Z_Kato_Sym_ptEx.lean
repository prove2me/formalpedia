-- Prove2me | solution 1 for UpperTheory.V.Z.Kato.Sym.ptEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T23:52:20.441946+00:00
-- url     : https://prove2.me/submissions/bab912e1-57b7-41e8-8bc6-ca19291a0fe1

import Definitions.hex_ff.hex_df.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_SymExOf
import Definitions.hex_5c.hex_9e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_LocallyConstantFinite_FinalTheorems
import Definitions.hex_56.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_LocallyConstantFinite_KaU
import Definitions.hex_c7.hex_7c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_ExistsAlgebraicClosureLift
import Definitions.hex_ae.hex_18.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_CycSpec
import Definitions.hex_ac.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_PtEx
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_ff.hex_a9.Thm_GlobalTheory_KCoh_fam_apply
import Theorems.hex_1b.hex_51.Thm_GlobalTheory_KCoh_ptw_apply
import Theorems.hex_8c.hex_6f.Thm_GlobalTheory_KCoh_pull_apply
import Theorems.hex_c8.hex_06.Thm_GlobalTheory_KCoh_sh_apply
import Theorems.hex_55.hex_ab.Thm_GlobalTheory_KCoh_tw_apply
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
import Theorems.hex_ab.hex_b1.Thm_ReciprocityTheory_Coh_Cx_Hom_H_cls
import Theorems.hex_2d.hex_67.Thm_ReciprocityTheory_Coh_Cx_Hom_Z_apply
import Theorems.hex_3d.hex_fa.Thm_ReciprocityTheory_Coh_Cx_Hom_comp_f
import Theorems.hex_48.hex_80.Thm_ReciprocityTheory_Coh_Cx_Hom_id_H
import Theorems.hex_04.hex_b3.Thm_ReciprocityTheory_Coh_Cx_Hom_id_f
import Theorems.hex_01.hex_47.Thm_ReciprocityTheory_Coh_Cx_cls_add
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_Coh_Cx_cls_d
import Theorems.hex_e0.hex_0a.Thm_ReciprocityTheory_Coh_Cx_cls_eq_zero_iff
import Theorems.hex_a3.hex_f8.Thm_ReciprocityTheory_Coh_Cx_cls_neg
import Theorems.hex_e5.hex_0b.Thm_ReciprocityTheory_Coh_Cx_cls_smul
import Theorems.hex_5c.hex_d8.Thm_ReciprocityTheory_Coh_Cx_cls_sub
import Theorems.hex_72.hex_c2.Thm_ReciprocityTheory_Coh_Cx_cls_zero
import Theorems.hex_3b.hex_50.Thm_ReciprocityTheory_Coh_InflationTransgression_cj_coe
import Theorems.hex_a1.hex_d4.Thm_UpperTheory_V_Z_Kato_Sym_PE_etaEx
import Theorems.hex_be.hex_70.Thm_UpperTheory_V_Z_Kato_Sym_PE_kaU
import Theorems.hex_9c.hex_95.Thm_UpperTheory_V_Z_Kato_Sym_admB
import Theorems.hex_53.hex_fd.Thm_UpperTheory_V_Z_Kato_Sym_lgB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.KCoh.fam_apply
attribute [local simp] GlobalTheory.KCoh.ptw_apply
attribute [local simp] GlobalTheory.KCoh.pull_apply
attribute [local simp] GlobalTheory.KCoh.sh_apply
attribute [local simp] GlobalTheory.KCoh.tw_apply
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.H_cls
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.Z_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.comp_f
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_H
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_f
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_add
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_d
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_eq_zero_iff
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_neg
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_smul
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_sub
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_zero
attribute [local simp] ReciprocityTheory.Coh.InflationTransgression.cj_coe



set_option autoImplicit false
open scoped MatrixGroups Matrix
open GlobalTheory.KZ GlobalTheory.K4 UpperTheory.V.Z.Kato.Sym
namespace UpperTheory.V.Z.Kato.Sym
theorem _root_.solution :
    UpperTheory.V.Z.Kato.Sym.PtEx := by
  intro Ω _ _ _ ε X m hm u v hu hv
  have LG := lgB Ω ε X m hm
  have KU := PE.kaU Ω ε X m hm
  have hu0 : u ≠ 0 := hu.1
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (io X u) hm
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (io X v) hm
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_pow hm.ne'] at ha
    exact hu0 ((map_eq_zero_iff _ (io X).injective).mp ha.symm)
  obtain ⟨η, hη, hlc, hunr⟩ := PE.etaEx Ω ε X m hm u v a b hu hv ha hb
  have hinU : ∀ g, InD X g → PE.InU X u v g := fun g hg => ⟨fun c => hg _, hg _, hg _, hg _⟩
  refine ⟨⟨a, b, η⟩, ⟨hu, hv, ha, hb, fun g h hg hh => hη g h (hinU g hg) (hinU h hh), hlc, hunr⟩, ?_⟩
  intro γ hu' hv'
  obtain ⟨σ, hσ⟩ := (admB Ω ε X).2.2.2.2.2.2.1 (slR X (ofSL γ))
  have hfix : ∀ f, X.sl (ofSL γ) f = f → σ (io X f) = io X f := fun f hf => by
    rw [hσ f]
    exact congrArg _ hf
  have hσU : PE.InU X u v σ :=
    ⟨fun c => hfix _ ((X.sl (ofSL γ)).commutes c), hfix _ (X.j_inv γ), hfix _ hu', hfix _ hv'⟩
  have hinv : ∀ x, σ x = x → σ⁻¹ x = x := fun x hx => by
    conv_lhs => rw [← hx]
    exact σ.symm_apply_apply x
  have hσiU : PE.InU X u v σ⁻¹ :=
    ⟨fun c => hinv _ (hσU.1 c), hinv _ hσU.2.1, hinv _ hσU.2.2.1, hinv _ hσU.2.2.2⟩
  have hz : ∀ g, PE.InU X u v g → g (zt X m) = zt X m := fun g hg => by
    unfold zt
    exact hg.1 _
  have hka1 : ka X m a 1 = 0 := by
    show lg X m a a = 0
    exact LG.2.2.1 a a 0 ha0 (by simp)
  have hk1 : ∀ g : RingAut (Kb X), ka X m 1 g = 0 := fun g => by
    show lg X m (g 1) 1 = 0
    rw [map_one]
    exact LG.2.2.1 1 1 0 one_ne_zero (by simp)
  have hcyc : cyc (Ω := Ω) m 1 = 1 := (LG.2.2.2.2.2.2 1 1).2.1
  have hη1 : η 1 = 0 := by
    have := hη 1 1 (hinU 1 (fun _ => rfl)) (hinU 1 (fun _ => rfl))
    rw [mul_one, hka1] at this
    linear_combination -this
  unfold Mv
  refine ⟨σ, hσ, ?_⟩
  simp only [IsKum, dif, Pt.mv]
  refine ⟨1, by simp, fun h hh => ?_⟩
  have hhU := hinU h hh
  have E1 := hη σ⁻¹ (h * σ) hσiU ⟨fun c => by show h (σ _) = _; rw [hσU.1 c, hhU.1 c], by show h (σ _) = _; rw [hσU.2.1, hhU.2.1], by show h (σ _) = _; rw [hσU.2.2.1, hhU.2.2.1], by show h (σ _) = _; rw [hσU.2.2.2, hhU.2.2.2]⟩
  have E2 := hη h σ hhU hσU
  have E3 := hη σ⁻¹ σ hσiU hσU
  rw [inv_mul_cancel, hη1] at E3
  have K1 := (KU b (by rintro rfl; rw [zero_pow hm.ne'] at hb; exact hv.1 ((map_eq_zero_iff _ (io X).injective).mp hb.symm)) h σ (hz h hhU) (hz σ hσU) (by rw [hb]; exact hhU.2.2.2) (by rw [hb]; exact hσU.2.2.2)).1
  have K2 := (KU a ha0 σ⁻¹ σ (hz _ hσiU) (hz σ hσU) (by rw [ha]; exact hσiU.2.2.1) (by rw [ha]; exact hσU.2.2.1)).1
  rw [inv_mul_cancel, hka1] at K2
  rw [hk1, hcyc, mul_assoc]
  show 0 = 1 ^ 2 * η (σ⁻¹ * (h * σ)) - η h + ka X m a h * ka X m b σ - ka X m a σ * ka X m b h
  linear_combination (-1 : ZMod m) * E1 - E2 + E3 + ka X m a σ⁻¹ * K1 - ka X m b h * K2
end UpperTheory.V.Z.Kato.Sym
