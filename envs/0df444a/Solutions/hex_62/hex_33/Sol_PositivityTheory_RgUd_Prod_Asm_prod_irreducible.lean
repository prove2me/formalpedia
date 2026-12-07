-- Prove2me | solution 1 for PositivityTheory.RgUd.Prod.Asm.prod_irreducible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:04:02.647326+00:00
-- url     : https://prove2.me/submissions/d34b38f8-1402-4ac5-919d-250f9a8efa9f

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
import Theorems.hex_55.hex_26.Thm_PositivityTheory_RgUd_Prod_Asm_isUnitarisable_of_equiv
import Theorems.hex_72.hex_d1.Thm_PositivityTheory_RgUd_Prod_Asm_nontrivial_of_nd
import Theorems.hex_f8.hex_60.Thm_PositivityTheory_RgUd_Prod_Asm_nd_mono
import Theorems.hex_28.hex_e1.Thm_PositivityTheory_RgUd_Prod_Asm_irreducible_of_top
import Theorems.hex_72.hex_f7.Thm_PositivityTheory_RgUd_Prod_Asm_nd_of_irr
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_57.hex_06.Thm_GlobalTheory_CompanionTheory_HighestDeriv_nonempty_prod2_equiv
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_29.hex_b2.Thm_GlobalTheory_GenericUnitary_isUnitarisable_of_equiv
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_5c.hex_cd.Thm_GlobalTheory_NormSum_Pair_eqv
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_ed.hex_f7.Thm_GlobalTheory_SmGL_MultiIrr_isIrreducible_iff_of_equiv
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_32.hex_3f.Thm_GlobalTheory_T_compact_open_subgroups_basis
import Theorems.hex_7f.hex_20.Thm_P2M_GlobalTheory_SmGL_UnitInd_isUnitarisable_prod__fef3f07bee29
import Theorems.hex_ce.hex_af.Thm_PositivityTheory_PfBern_Assembly_eq_bot_or_eq_top_of_equiv_twist
import Theorems.hex_aa.hex_92.Thm_PositivityTheory_PfBern_Assembly_isSmooth_sub
import Theorems.hex_e6.hex_b9.Thm_PositivityTheory_PfBern_Assembly_range_ne_bot_ne_top
import Theorems.hex_40.hex_6c.Thm_PositivityTheory_PfBern_Assembly_subProj_subIncl_left
import Theorems.hex_9e.hex_fe.Thm_PositivityTheory_PfBern_Assembly_subProj_subIncl_right
import Theorems.hex_f7.hex_a5.Thm_PositivityTheory_PfBern_Props1_admissibleProd_holds
import Theorems.hex_c0.hex_2c.Thm_PositivityTheory_PfBern_Props1_irrSmoothAdmissible_holds
import Theorems.hex_12.hex_0f.Thm_PositivityTheory_PfBern_Props1_isAdmissible_of_equiv
import Theorems.hex_50.hex_21.Thm_PositivityTheory_PfBern_Props2_prodGL0Irreducible_at
import Theorems.hex_90.hex_9f.Thm_PositivityTheory_PfBern_Props2_unitaryAdmissibleComplement_at
import Theorems.hex_c4.hex_9e.Thm_PositivityTheory_RgUd_Prod_Asm_exists_irreducible_le
import Theorems.hex_17.hex_f7.Thm_PositivityTheory_RgUd_Prod_Asm_isIrreducible_cast
import Theorems.hex_b9.hex_ab.Thm_PositivityTheory_RgUd_Prod_Asm_isTopD_iff
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
theorem _root_.solution (hT : DerivTop k) (hP : PosProdD k) (hTop : TopProdD k) (ψ : AddChar k Circle)
    (hψc : Continuous ψ) (hψ1 : ψ ≠ 1) : ∀ (N r t : ℕ), r + t = N → ∀ (π₁ : GRep k r) (π₂ : GRep k t),
      IsSmooth π₁.ρ → π₁.ρ.IsIrreducible → IsUnitarisable π₁.ρ → IsSmooth π₂.ρ → π₂.ρ.IsIrreducible →
      IsUnitarisable π₂.ρ → (π₁.prod π₂).ρ.IsIrreducible := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N IH =>
  intro r t hN π₁ π₂ s₁ i₁ u₁ s₂ i₂ u₂
  obtain ⟨E⟩ := GlobalTheory.CompanionTheory.HighestDeriv.nonempty_prod2_equiv π₁.ρ π₂.ρ
  rcases Nat.eq_zero_or_pos N with hN0 | hpos
  · subst hN0
    obtain ⟨rfl, rfl⟩ : r = 0 ∧ t = 0 := ⟨by omega, by omega⟩
    exact (GlobalTheory.SmGL.MultiIrr.isIrreducible_iff_of_equiv E).2
      (PositivityTheory.PfBern.Props2.prodGL0Irreducible_at _ _ π₁.ρ π₂.ρ i₁ i₂)
  obtain ⟨n, h, e, hh, htop, r', t', e₂, σ₁, σ₂, χ, sm1, ir1, un1, sm2, ir2, un2, ⟨eqv⟩⟩ :=
    hTop ψ hψc hψ1 r t π₁ π₂ s₁ i₁ u₁ s₂ i₂ u₂ (by omega)
  have hY := IH n (by omega) r' t' e₂ σ₁ σ₂ sm1 ir1 un1 sm2 ir2 un2
  have hadm : IsAdmissible (π₁.prod π₂).ρ := PositivityTheory.PfBern.Props1.isAdmissible_of_equiv E
    (PositivityTheory.PfBern.Props1.admissibleProd_holds k r t π₁.V π₂.V π₁.ρ π₂.ρ
      (PositivityTheory.PfBern.Props1.irrSmoothAdmissible_holds k r π₁.V π₁.ρ s₁ i₁)
      (PositivityTheory.PfBern.Props1.irrSmoothAdmissible_holds k t π₂.V π₂.ρ s₂ i₂))
  have hun : IsUnitarisable (π₁.prod π₂).ρ :=
    isUnitarisable_of_equiv E (GlobalTheory.SmGL.UnitInd.isUnitarisable_prod₂ u₁ u₂)
  have hcompl := PositivityTheory.PfBern.Props2.unitaryAdmissibleComplement_at (r + t) _ (π₁.prod π₂).ρ hadm hun
  have : Nontrivial (π₁.prod π₂).V := nontrivial_of_nd ψ _ ((isTopD_iff ψ _ e).1 htop).1
  refine irreducible_of_top ψ (π₁.prod π₂) e hcompl (fun S hS => ?_) _ ((isIrreducible_cast e₂ _).2 hY) χ eqv
  obtain ⟨S₀, hS₀, hle, hirr⟩ := exists_irreducible_le (π₁.prod π₂).ρ (GlobalTheory.T.compact_open_subgroups_basis k (r + t)) hadm hcompl S hS
  obtain ⟨T₀, hc⟩ := hcompl S₀
  exact nd_mono ψ S₀ S T₀ hle hc.symm
    (nd_of_irr hT hP ψ hψc hψ1 π₁ π₂ s₁ i₁ u₁ s₂ i₂ u₂ e htop hadm.1 hun hcompl S₀ hS₀ hirr)
end PositivityTheory.RgUd.Prod.Asm
