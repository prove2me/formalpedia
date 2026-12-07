-- Prove2me | solution 1 for PositivityTheory.RgUd.Prod.Asm.nd_of_irr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:33:48.937099+00:00
-- url     : https://prove2.me/submissions/7742f8f5-bf8a-4b7a-90dc-ef1cb0308d8e

import Mathlib
import Definitions.hex_9d.hex_92.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_UnitarisableHypotheses_IsUnitarisableCast
import Definitions.hex_21.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_UnitarisableHypotheses_IrrSub
import Definitions.hex_fd.hex_9e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_AdmissibleParabolicInduction_AddChar
import Definitions.hex_8c.hex_3d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_AdmissibleParabolicInduction_IrrAdm
import Definitions.hex_87.hex_e0.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_AdmissibleParabolicInduction_AdmProd
import Definitions.hex_95.hex_92.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_UnitaryAdmissibleComplements_UnitaryAdmissibleComplementHolds
import Definitions.hex_bc.hex_ca.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_UnitaryAdmissibleComplements_IsIrreducibleIffFinrank
import Definitions.hex_b9.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothIterPhi
import Definitions.hex_9d.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactOpenSubgroupsBasisStatement
import Definitions.hex_a7.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HighestDerivativeOfProduct
import Definitions.hex_e3.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CellFunctorNonscalarOffdiag
import Definitions.hex_d0.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocallyConstantModulus
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_69.hex_7e.Def_GroundTheory_AutomorphicForms_SmoothRepSchur
import Definitions.hex_70.hex_12.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_EqZeroOfCompAt
import Definitions.hex_03.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_UnitarisableHypotheses_NormEqOneOfUnitarisable
import Theorems.hex_b7.hex_d9.Thm_PositivityTheory_RgUd_Prod_Asm_isUnitarisable_sub
import Theorems.hex_f8.hex_cd.Thm_PositivityTheory_RgUd_Prod_Asm_DM_subIncl_injective
import Theorems.hex_7d.hex_f7.Thm_PositivityTheory_RgUd_Prod_Asm_exists_top
import Theorems.hex_1a.hex_51.Thm_PositivityTheory_RgUd_Prod_Asm_exists_nd_pos
import Theorems.hex_f7.hex_86.Thm_PositivityTheory_RgUd_Prod_Asm_exists_eig_top
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_99.hex_17.Thm_Formalism_L2_Theta_ThetaTied_nontrivial
import Theorems.hex_7c.hex_c1.Thm_GlobalTheory_CompanionTheory_CellOff_exists_nabs_lt
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_Automorphic_IsSubquotient_trans
import Theorems.hex_29.hex_8a.Thm_GroundTheory_Automorphic_Parabolic_Refines_trans
import Theorems.hex_ce.hex_af.Thm_PositivityTheory_PfBern_Assembly_eq_bot_or_eq_top_of_equiv_twist
import Theorems.hex_aa.hex_92.Thm_PositivityTheory_PfBern_Assembly_isSmooth_sub
import Theorems.hex_e6.hex_b9.Thm_PositivityTheory_PfBern_Assembly_range_ne_bot_ne_top
import Theorems.hex_40.hex_6c.Thm_PositivityTheory_PfBern_Assembly_subProj_subIncl_left
import Theorems.hex_9e.hex_fe.Thm_PositivityTheory_PfBern_Assembly_subProj_subIncl_right
import Theorems.hex_96.hex_92.Thm_PositivityTheory_RgUd_Prod_Asm_DM_comm
import Theorems.hex_17.hex_f7.Thm_PositivityTheory_RgUd_Prod_Asm_isIrreducible_cast
import Theorems.hex_89.hex_f5.Thm_PositivityTheory_RgUd_Prod_Asm_isSmooth_cast
import Theorems.hex_b9.hex_ab.Thm_PositivityTheory_RgUd_Prod_Asm_isTopD_iff
import Theorems.hex_4e.hex_52.Thm_PositivityTheory_RgUd_Prod_Asm_isUnitarisable_cast
import Theorems.hex_1f.hex_10.Thm_PositivityTheory_RgUd_Prod_Asm_le_of_nd
import Theorems.hex_ed.hex_11.Thm_PositivityTheory_RgUd_Prod_Asm_nd_iff
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Prod PositivityTheory.RgUd.Prod.Asm
open PositivityTheory.PfBern.Assembly (subIncl subProj subProj_subIncl_left subProj_subIncl_right isSmooth_sub
  eq_bot_or_eq_top_of_equiv_twist range_ne_bot_ne_top)
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.Prod.Asm
theorem _root_.solution (hT : DerivTop k) (hP : PosProdD k) (ψ : AddChar k Circle) (hψc : Continuous ψ) (hψ1 : ψ ≠ 1)
    {r t : ℕ} (π₁ : GRep k r) (π₂ : GRep k t) (s₁ : IsSmooth π₁.ρ) (i₁ : π₁.ρ.IsIrreducible)
    (u₁ : IsUnitarisable π₁.ρ) (s₂ : IsSmooth π₂.ρ) (i₂ : π₂.ρ.IsIrreducible) (u₂ : IsUnitarisable π₂.ρ)
    {n h : ℕ} (e : r + t = n + h) (htop : Prod.IsTopD ψ ((π₁.prod π₂).cast e)) (hsm : IsSmooth (π₁.prod π₂).ρ)
    (hun : IsUnitarisable (π₁.prod π₂).ρ)
    (hcompl : ∀ S : Subrepresentation (π₁.prod π₂).ρ, ∃ T : Subrepresentation (π₁.prod π₂).ρ,
      IsCompl S.toSubmodule T.toSubmodule)
    (S₀ : Subrepresentation (π₁.prod π₂).ρ) (hS₀ : S₀ ≠ ⊥) (hirr : S₀.toRepresentation.IsIrreducible) :
    ND ψ (subG S₀) h := by
  have hS₀nt : Nontrivial (subG S₀).V :=
    Submodule.nontrivial_iff_ne_bot.2 (fun h0 => hS₀ (Subrepresentation.toSubmodule_injective h0))
  rcases Nat.eq_zero_or_pos h with rfl | hpos
  · exact ⟨r + t, rfl, hS₀nt⟩
  have htop' := (isTopD_iff ψ _ e).1 htop
  have hN : 0 < r + t := by have := le_of_nd ψ _ htop'.1; omega
  obtain ⟨j₀, hj₀, hnd₀⟩ := exists_nd_pos ψ hψc hψ1 (subG S₀) hN (isSmooth_sub hsm S₀) hS₀nt
  obtain ⟨j, hjj, hndj, hgreat⟩ := exists_top ψ (subG S₀) hnd₀
  obtain ⟨T₀, hc⟩ := hcompl S₀
  have hjN := le_of_nd ψ _ hndj
  have ej : r + t = (r + t - j) + j := by omega
  have hinj := DM_subIncl_injective ψ j ej S₀ T₀ hc.symm
  rcases lt_trichotomy j h with hlt | heq | hgt
  · exfalso
    have htopS : Prod.IsTopD ψ ((subG S₀).cast ej) := (isTopD_iff ψ (subG S₀) ej).2 ⟨hndj, hgreat⟩
    obtain ⟨x, hx⟩ := GlobalTheory.CompanionTheory.CellOff.exists_nabs_lt k
    obtain ⟨v, c, hv0, hv, hc'⟩ := exists_eig_top ψ hψc hψ1 hT ((subG S₀).cast ej) (by omega)
      ((isSmooth_cast ej _).2 (isSmooth_sub hsm S₀)) ((isIrreducible_cast ej _).2 hirr)
      ((isUnitarisable_cast ej _).2 (isUnitarisable_sub hun S₀)) htopS x
    have hne : DM ψ j ej (X := subG S₀) (Y := π₁.prod π₂) (subIncl S₀) v ≠ 0 := fun h0 =>
      hv0 (hinj (h0.trans (map_zero _).symm))
    have hev : (derivB ψ j ((π₁.prod π₂).cast ej)).ρ (Prod.sc (r + t - j) x)
        (DM ψ j ej (X := subG S₀) (Y := π₁.prod π₂) (subIncl S₀) v) =
        c • DM ψ j ej (X := subG S₀) (Y := π₁.prod π₂) (subIncl S₀) v := by
      rw [← DM_comm ψ j ej (subIncl S₀) (Prod.sc (r + t - j) x) v, hv, map_smul]
    have hlt' := hP ψ hψc hψ1 r t π₁ π₂ s₁ i₁ u₁ s₂ i₂ u₂ n h e htop (r + t - j) j ej hlt x hx _ c hne hev
    linarith
  · exact heq ▸ hndj
  · exfalso
    have : Nontrivial (derivB ψ j ((subG S₀).cast ej)).V := (nd_iff ψ _ ej).1 hndj
    exact htop'.2 j hgt ⟨_, ej, hinj.nontrivial⟩
end PositivityTheory.RgUd.Prod.Asm
