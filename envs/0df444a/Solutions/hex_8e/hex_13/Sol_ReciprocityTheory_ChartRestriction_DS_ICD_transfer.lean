-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.ICD.transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:29:38.939326+00:00
-- url     : https://prove2.me/submissions/b0f2d798-c7d9-4b3a-adbc-acb69dd0700a

import Definitions.hex_36.hex_9d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfChar
import Definitions.hex_eb.hex_77.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigLamEquivData
import Definitions.hex_ff.hex_4d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfCharDataA
import Definitions.hex_0c.hex_26.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfCharData
import Theorems.hex_0b.hex_6e.Thm_ReciprocityTheory_ChartRestriction_DS_data_equiv_derived
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_21.hex_a7.Thm_ReciprocityTheory_ChartRestriction_DS_ICD_ext_apply
import Theorems.hex_f2.hex_e8.Thm_ReciprocityTheory_ChartRestriction_DS_ICD_ext_inj
import Theorems.hex_e2.hex_3b.Thm_ReciprocityTheory_ChartRestriction_DS_ICD_ext_intertw
import Theorems.hex_a2.hex_3a.Thm_ReciprocityTheory_ChartRestriction_DS_ICD_gen_stable
import Theorems.hex_72.hex_f1.Thm_ReciprocityTheory_ChartRestriction_DS_ICD_map_E
import Theorems.hex_74.hex_f8.Thm_ReciprocityTheory_ChartRestriction_DS_ICD_mem_closGen
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_DS_UnitaryGroupOfForm_mem_closGen
import Theorems.hex_36.hex_e3.Thm_ReciprocityTheory_ChartRestriction_DS_closGen_stable
import Theorems.hex_4e.hex_de.Thm_ReciprocityTheory_ChartRestriction_DS_datumV_casimir
import Theorems.hex_9a.hex_a5.Thm_ReciprocityTheory_ChartRestriction_DS_datumV_isKIrrHW
import Theorems.hex_9d.hex_88.Thm_ReciprocityTheory_ChartRestriction_DS_datumV_kStable
import Theorems.hex_1d.hex_d7.Thm_ReciprocityTheory_ChartRestriction_DS_isDerivedOn_smE
import Theorems.hex_20.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_rreg_isURepOn
import Theorems.hex_e0.hex_24.Thm_ReciprocityTheory_ChartRestriction_DS_sigLam_coe
import Theorems.hex_d2.hex_84.Thm_ReciprocityTheory_ChartRestriction_DS_sigLam_equiv_data
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {ε : Fin n → Bool} {lam : Fin n → ℝ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H}
  {E : Fin n → Fin n → Module.End ℂ D} {V : Submodule ℂ D}
  {T : S7.KType ε (lowK ε lam)} {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)}
namespace ReciprocityTheory.ChartRestriction.DS
namespace ICD
theorem _root_.solution (hgap : StdGap ε lam) (hσ : IsURepOn (UJset ε) σ) (hD : IsDerivedOn ε σ D E)
    (hV : IsKIrrHW ε E (lowK ε lam) V) (hc : ∀ v ∈ V, casimir E v = (casVal lam : ℂ) • v)
    (hVK : ∀ k ∈ Kset ε, ∀ v ∈ V, ∃ w ∈ V, (w : H) = σ k v) (hV0 : V ≠ ⊥) (hP : IsPsiFor ε lam T Ψ)
    {p₁ : Module.End ℂ D} {p₂ : Module.End ℂ (smD ε (rreg ε))}
    (hp : (p₁, p₂) ∈ Algebra.adjoin ℂ (Set.range fun ab : Fin n × Fin n => (E ab.1 ab.2, smE ε (rreg ε) ab.1 ab.2)))
    (c : ℂ) (hc2 : ∀ v₀ : T.V, v₀ ≠ 0 → ∀ y ∈ genSub (smE ε (rreg ε)) (datumV ε Ψ v₀), p₂ y = c • y)
    (x : D) (hx : x ∈ genSub E V) : p₁ x = c • x := by
  classical
  have hv₀ : T.w ≠ 0 := by
    intro h
    have := T.w_norm
    rw [h, norm_zero] at this
    exact zero_ne_one this
  obtain ⟨U, hU⟩ := sigLam_equiv_data hgap hP hv₀ hσ hD hV hc hVK hV0
  have hσ₂ := rreg_isURepOn ε
  have hD₂ := isDerivedOn_smE hσ₂
  have hU' : ∀ g ∈ UJset ε, ∀ x y : closGen E V,
      (x : H) = σ g (y : H) → ((U.symm x : Hlam ε Ψ T.w) : L2 ε) = rreg ε g ((U.symm y : Hlam ε Ψ T.w) : L2 ε) := by
    intro g hg x y hxy
    have h1 := hU g hg (U.symm y)
    rw [U.apply_symm_apply] at h1
    have : x = U (sigLam ε Ψ T.w g (U.symm y)) := Subtype.ext (hxy.trans h1.symm)
    rw [this, U.symm_apply_apply, sigLam_coe hgap hP hv₀ hg]
  have hst := closGen_stable hgap hσ hD hV hc hVK
  have hint : ∀ g ∈ UJset ε, ∀ z ∈ closGen E V, ICD.ext U.symm (σ g z) = rreg ε g (ICD.ext U.symm z) :=
    fun g hg z hz => ICD.ext_intertw U.symm hU' hst hg hz
  let R : D → smD ε (rreg ε) → Prop := fun x y =>
    x ∈ genSub E V ∧ y ∈ genSub (smE ε (rreg ε)) (datumV ε Ψ T.w) ∧ ICD.ext U.symm (x : H) = (y : L2 ε)
  let S := ICD.relAlg R
    (fun x y x' y' ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩ => ⟨add_mem h1 h1', add_mem h2 h2', by simp [h3, h3']⟩)
    (fun c x y ⟨h1, h2, h3⟩ => ⟨Submodule.smul_mem _ c h1, Submodule.smul_mem _ c h2, by simp [h3]⟩)
  have hgen : Algebra.adjoin ℂ (Set.range fun ab : Fin n × Fin n => (E ab.1 ab.2, smE ε (rreg ε) ab.1 ab.2)) ≤ S := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨⟨a, b⟩, rfl⟩
    show ∀ x y, R x y → R (E a b x) (smE ε (rreg ε) a b y)
    rintro x y ⟨h1, h2, h3⟩
    exact ⟨ICD.gen_stable h1 a b, ICD.gen_stable h2 a b,
      ICD.map_E hD hD₂ (ICD.ext U.symm) (closGen E V) hint x (ICD.mem_closGen h1) y h3 a b⟩
  obtain ⟨y, hy, hxy, -⟩ := data_equiv_derived hgap hσ hD hV hc hVK hσ₂ hD₂ (datumV_isKIrrHW hP hv₀)
    (datumV_casimir hP T.w) (datumV_kStable hP T.w) U.symm hU' x hx ⟨x, ICD.mem_closGen hx⟩ rfl
  have hR : R x y := ⟨hx, hy, by rw [ICD.ext_apply U.symm _ (ICD.mem_closGen hx)]; exact hxy⟩
  have hpS : ∀ x y, R x y → R (p₁ x) (p₂ y) := hgen hp
  obtain ⟨h1, -, h3⟩ := hpS x y hR
  refine Subtype.ext (ICD.ext_inj U.symm (ICD.mem_closGen h1)
    (ICD.mem_closGen (Submodule.smul_mem _ c hx)) ?_)
  rw [h3, hc2 T.w hv₀ y hy, Submodule.coe_smul, Submodule.coe_smul, map_smul, hR.2.2]
end ICD
end ReciprocityTheory.ChartRestriction.DS
