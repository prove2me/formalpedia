-- Prove2me | solution 1 for GlobalTheory.PartDims.dimParts
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:19:55.017188+00:00
-- url     : https://prove2.me/submissions/361259a5-4c3e-4d5d-bca9-51c779917211

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_03.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitDetOfSplitDetermines
import Definitions.hex_ad.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemNotMem
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_1a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteGroupLiftsToParahoricLevelStatement
import Definitions.hex_62.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesModelOfDualParameterStatement
import Definitions.hex_51.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleAdmissibleDecomposableCompEquivStatement
import Definitions.hex_1f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemOfCoeffRealStatement
import Definitions.hex_8b.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamilyPolynomialDegreeLeRankStatement
import Definitions.hex_0a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualPolynomialCoefficientsEqStatement
import Definitions.hex_25.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodFormsEqKilledByGroupAlgebraStatement
import Definitions.hex_f5.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelTypeHeckeKilledCorrespondMatchingIsoStatement
import Definitions.hex_64.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometryMatchesParahoricLevelsStatement
import Definitions.hex_2f.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypePlacesNotPairwiseConjugateStatement
import Definitions.hex_67.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateModelsMultiplicityEqualStatement
import Definitions.hex_9c.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankKilledEqOfEqualMultiplicitiesStatement
import Definitions.hex_b1.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeEigenvalueAtBaseFrameStatement
import Definitions.hex_30.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCompatFiniteIsometryStatement
import Definitions.hex_0c.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicIsometryMatchingFramesStatement
import Definitions.hex_5d.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyMulRight
import Definitions.hex_13.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SignAtBasePlaceEqEmbedding
import Theorems.hex_f3.hex_e8.Thm_Formalism_IndefR_Mult_dualPar_dualPar
import Theorems.hex_87.hex_3a.Thm_Formalism_IndefR_Mult_ipM_spec
import Theorems.hex_f8.hex_fa.Thm_Formalism_L2_DIV_parLev_UA
import Theorems.hex_2d.hex_cb.Thm_Formalism_L2_DIV_redFn_frGL
import Theorems.hex_3b.hex_13.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_topGroupHA
import Theorems.hex_f5.hex_4d.Thm_GlobalTheory_AdelicPointsUnimod_isMulRightInvariant_of_isHaarMeasure
import Theorems.hex_56.hex_e1.Thm_GlobalTheory_DoubleCosetAdjoint_eigenvalue_inv_eq_star
import Theorems.hex_ed.hex_1d.Thm_GlobalTheory_FinIsoExists_exists_isometry
import Theorems.hex_93.hex_9a.Thm_GlobalTheory_FinIsoExists_restrictedBlock_self_apply
import Theorems.hex_6c.hex_47.Thm_GlobalTheory_GardingVec_sm_ne_bot
import Theorems.hex_dd.hex_4c.Thm_GlobalTheory_HeckeUnitary_isDC_central
import Theorems.hex_7c.hex_6a.Thm_GlobalTheory_HeckeUnitary_isDC_mul_central
import Theorems.hex_b1.hex_15.Thm_GlobalTheory_MemberAdelicTop_locallyCompact_secondCountable_t2
import Theorems.hex_d0.hex_b9.Thm_GlobalTheory_MultMem_mem_mult_iff
import Theorems.hex_24.hex_e5.Thm_GlobalTheory_PartDims_exists_conjModel
import Theorems.hex_2c.hex_27.Thm_GlobalTheory_PartDims_finrank_comap
import Theorems.hex_53.hex_a6.Thm_GlobalTheory_PartDims_finrank_twSub
import Theorems.hex_f0.hex_3f.Thm_GlobalTheory_PartDims_gaL_star
import Theorems.hex_de.hex_aa.Thm_GlobalTheory_PartDims_goodPart_le_flag
import Theorems.hex_d7.hex_16.Thm_GlobalTheory_PartDims_homInto_comp
import Theorems.hex_a3.hex_41.Thm_GlobalTheory_PartDims_isGoodRep_of_killed
import Theorems.hex_f9.hex_ae.Thm_GlobalTheory_PartDims_isOpen_stab
import Theorems.hex_98.hex_d8.Thm_GlobalTheory_PartDims_liftsW
import Theorems.hex_41.hex_60.Thm_GlobalTheory_PartDims_liftsY
import Theorems.hex_e6.hex_57.Thm_GlobalTheory_PartDims_mem_hPart
import Theorems.hex_41.hex_c6.Thm_GlobalTheory_PartDims_mem_levi_flag_of_mem_parabolic
import Theorems.hex_47.hex_6d.Thm_GlobalTheory_PartDims_mult_le
import Theorems.hex_3a.hex_7a.Thm_GlobalTheory_PartDims_places
import Theorems.hex_db.hex_92.Thm_GlobalTheory_PartDims_range_w0C
import Theorems.hex_db.hex_d7.Thm_GlobalTheory_PartDims_rank_weight_component_eq
import Theorems.hex_92.hex_e6.Thm_GlobalTheory_PartDims_rank_zeroth_component_eq
import Theorems.hex_62.hex_19.Thm_GlobalTheory_PartDims_sign_at_base_place_eq_embedding
import Theorems.hex_f5.hex_84.Thm_GlobalTheory_PartDims_star_levChi
import Theorems.hex_50.hex_3f.Thm_GlobalTheory_PartsCompare_polE_coeff_zero
import Theorems.hex_7e.hex_da.Thm_GlobalTheory_PartsCompare_polW_eq
import Theorems.hex_8a.hex_47.Thm_GlobalTheory_PartsCompare_q_ne_zero
import Theorems.hex_eb.hex_b1.Thm_GlobalTheory_RationalCountable_discrete_countable_GQ
import Theorems.hex_6e.hex_13.Thm_GlobalTheory_T_central_hecke_element_exists
import Theorems.hex_04.hex_7b.Thm_GlobalTheory_T_conjugate_models_multiplicity_equal
import Theorems.hex_c9.hex_81.Thm_GlobalTheory_T_dual_polynomial_coefficients_eq
import Theorems.hex_56.hex_bd.Thm_GlobalTheory_T_exists_finiteAdelicUnitaryGroup_iso
import Theorems.hex_e0.hex_78.Thm_GlobalTheory_T_exists_integral_change_baseFrame_orthonormal
import Theorems.hex_7e.hex_06.Thm_GlobalTheory_T_family_polynomial_degree_le_rank
import Theorems.hex_dd.hex_60.Thm_GlobalTheory_T_finite_group_lifts_to_parahoric_level
import Theorems.hex_96.hex_74.Thm_GlobalTheory_T_finrank_killed_eq_of_equal_multiplicities
import Theorems.hex_79.hex_b8.Thm_GlobalTheory_T_goodForms_eq_killed_by_groupAlgebra
import Theorems.hex_70.hex_65.Thm_GlobalTheory_T_hecke_compat_finite_isometry
import Theorems.hex_b9.hex_0b.Thm_GlobalTheory_T_irreducibleAdmissibleDecomposable_comp_equiv
import Theorems.hex_5d.hex_38.Thm_GlobalTheory_T_isometry_matches_parahoric_levels
import Theorems.hex_e1.hex_e2.Thm_GlobalTheory_T_levelTypeHecke_killed_correspond_matching_iso
import Theorems.hex_0b.hex_38.Thm_GlobalTheory_T_star_idemOf_coeff_eq_self
import Theorems.hex_63.hex_7c.Thm_GlobalTheory_T_typePlaces_not_pairwise_conjugate
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
namespace Formalism.IndefR.Links
attribute [local instance] HMod.nH HMod.iH HMod.fH
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
attribute [local instance] CoefA.nW CoefA.iW CoefA.fW
section Spaces
open Formalism.IndefR.Lev
end Spaces
end Formalism.IndefR.Links
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
namespace Formalism.IndefR.Links
attribute [local instance] HMod.nH HMod.iH HMod.fH
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
attribute [local instance] CoefA.nW CoefA.iW CoefA.fW
section Spaces
open Formalism.IndefR.Lev
end Spaces
end Formalism.IndefR.Links
end
end
section
noncomputable section
namespace Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
section Lev
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
  {LL : Type} [CommRing LL]
variable {hc : CMData F E} {J : Matrix (Fin n) (Fin n) E} {β : GL (Fin n) (E ⊗[F] Af F)} {D : LevDat E LL n}
end Lev
end Formalism.L2.DIV
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Polynomial
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.CuspMult
namespace GlobalTheory.FinIsoExists
theorem exists_isFinIso : ∀ {D : D7} (V V' : HSp D) (β : GL (Fin V.rank) (EAf D)) (Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)) (N : ℕ) (β' : GL (Fin V'.rank) (EAf D)) (Λ' : Submodule (𝓞 D.host.E) (Fin V'.rank → D.host.E)) (N' : ℕ) (Pg : Finset (Pl D.host.E)), V.rank = V'.rank → IsBaseFrame V β Λ N → IsBaseFrame V' β' Λ' N' → (∀ PP ∈ Pg, ∀ PP' ∈ Pg, ¬ IsConjPl PP PP') → ∃ j Φ, IsFinIso V V' β β' Pg j Φ := by
  intro D V V' β Λ N β' Λ' N' Pg h hβ hβ' hPg
  obtain ⟨u, hu⟩ := GlobalTheory.T.exists_integral_change_baseFrame_orthonormal V β Λ N hβ
  obtain ⟨u', hu'⟩ := GlobalTheory.T.exists_integral_change_baseFrame_orthonormal V' β' Λ' N' hβ'
  obtain ⟨u₀, hu₀⟩ := exists_isometry (Formalism.L2.Herm.intAf D.host.F D.host.E).subtype
    (Formalism.UG.sigR D.sp.cm.sig (Formalism.L2.Herm.Af D.host.F)) h _ _ β β' u u' hu hu'
  have hL := GlobalTheory.T.finite_group_lifts_to_parahoric_level V' β' (datW V'.rank Pg (LevelP.triv Pg V'.rank ℂ) Frm.B) Λ' N' hβ' rfl hPg
  obtain ⟨κ, -, hκ, hred⟩ := hL (fun PP => (Formalism.UG.bc (resS D.host.F PP.1) u₀)⁻¹)
  obtain ⟨y, hy⟩ := parLev_St hκ
  have hU : β' * Formalism.UG.bc (Formalism.L2.Herm.intAf D.host.F D.host.E).subtype y * β'⁻¹ ∈
      UA D.sp.cm V'.gram := by
    have h1 := parLev_UA hκ
    rw [← hy] at h1
    exact h1
  obtain ⟨j, j', h1, h2, h3, h4⟩ := hu₀ y hU
  obtain ⟨Φ, hΦ⟩ := GlobalTheory.T.exists_finiteAdelicUnitaryGroup_iso V V' j j' h1 h2 h3
  refine ⟨j, Φ, h3, hΦ, h, y * u₀, h4, fun PP hPP => ?_⟩
  have h5 : upperLeftBlock le_rfl (redFn β' PP (finE V' κ)) = (Formalism.UG.bc (resS D.host.F PP) u₀)⁻¹ := congrFun hred ⟨PP, hPP⟩
  have h6 : redFn β' PP (finE V' κ) = Formalism.UG.bc (resS D.host.F PP) y :=
    (congrArg (redFn β' PP) hy).symm.trans (redFn_frGL β' PP y)
  have h7 : Formalism.UG.bc (resS D.host.F PP) y = (Formalism.UG.bc (resS D.host.F PP) u₀)⁻¹ :=
    h6.symm.trans ((restrictedBlock_self_apply _ _).symm.trans h5)
  exact (map_mul _ y u₀).trans (mul_eq_one_iff_eq_inv.2 h7)
end GlobalTheory.FinIsoExists
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Polynomial
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.CuspMult
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.exists_finiteAdelic_isometry_matching_frames : ∀ {D : D7} (V V' : HSp D) (β : GL (Fin V.rank) (EAf D)) (Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)) (N : ℕ) (β' : GL (Fin V'.rank) (EAf D)) (Λ' : Submodule (𝓞 D.host.E) (Fin V'.rank → D.host.E)) (N' : ℕ) (Pg : Finset (Pl D.host.E)), V.rank = V'.rank → IsBaseFrame V β Λ N → IsBaseFrame V' β' Λ' N' → (∀ PP ∈ Pg, ∀ PP' ∈ Pg, ¬ IsConjPl PP PP') → ∃ j Φ, IsFinIso V V' β β' Pg j Φ := by
  first | exact @GlobalTheory.FinIsoExists.exists_isFinIso | exact GlobalTheory.FinIsoExists.exists_isFinIso | (intros; apply GlobalTheory.FinIsoExists.exists_isFinIso <;> assumption)
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Polynomial
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.CuspMult
namespace GlobalTheory.PartDims
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {F : Face D A}
theorem finrank_eq_of_multEq (h : R.Char F) (hD : CuspDecomp D) (hM : MultEq R) (i : Fin D.R.m)
    (M₀ : DSModel (Yc D 0) (parA (Ptw D) 0)) (P : LevelP R.Pg D.R.r ℂ) (Sg : Pl0 → ℂ[X])
    (f1 : FiniteDimensional ℂ (goodPart R.θ M₀ (levS _ (R.βY 0) (R.dat0 P)) (levChi _ (R.βY 0) (R.dat0 P)) R.e0 ⊓
      hPart M₀ (levG _ (R.βY 0) (R.dat0 R.triv)) (A.ok A.μ0) R.pl A.q Sg : Submodule ℂ (MMap M₀)))
    (f2 : FiniteDimensional ℂ (R.Wat i (sg0 D A) P ⊓
      hPart (R.MW i (sg0 D A)) (levG _ (R.βW i) (R.datWp i R.triv)) (A.ok A.μ0) R.pl A.q Sg :
        Submodule ℂ (MMap (R.MW i (sg0 D A))))) :
    Module.finrank ℂ (goodPart R.θ M₀ (levS _ (R.βY 0) (R.dat0 P)) (levChi _ (R.βY 0) (R.dat0 P)) R.e0 ⊓
      hPart M₀ (levG _ (R.βY 0) (R.dat0 R.triv)) (A.ok A.μ0) R.pl A.q Sg : Submodule ℂ (MMap M₀)) =
    Module.finrank ℂ (R.Wat i (sg0 D A) P ⊓
      hPart (R.MW i (sg0 D A)) (levG _ (R.βW i) (R.datWp i R.triv)) (A.ok A.μ0) R.pl A.q Sg :
        Submodule ℂ (MMap (R.MW i (sg0 D A)))) := by
  obtain ⟨c, hc⟩ := h.lev.βY 0 (lt_of_lt_of_le two_pos D.R.two_le_m)
  obtain ⟨c', hc'⟩ := h.lev.βW i
  have hrk : (Yc D 0).rank = (Wc D i).rank := rank_zeroth_component_eq.trans (rank_weight_component_eq i).symm
  obtain ⟨j, Φ, hΦ⟩ := GlobalTheory.T.exists_finiteAdelic_isometry_matching_frames (Yc D 0) (Wc D i) (R.βY 0) (R.ΛY 0) _ (R.βW i) (R.ΛW i) _ R.Pg hrk hc hc'
    (GlobalTheory.T.typePlaces_not_pairwise_conjugate R.C.P R.Pg h.lev.Pg)
  have e1 : (goodPart R.θ M₀ (levS _ (R.βY 0) (R.dat0 P)) (levChi _ (R.βY 0) (R.dat0 P)) R.e0 ⊓
      hPart M₀ (levG _ (R.βY 0) (R.dat0 R.triv)) (A.ok A.μ0) R.pl A.q Sg : Submodule ℂ (MMap M₀)) =
      allMaps R.θ M₀ ⊓ killed (finRep M₀) (eqSet (Yc D 0) (R.βY 0) (R.dat0 R.triv) R.eG
        (RealDat.eC (A := A) D.what₂.embLL) P (A.ok A.μ0) R.pl A.q Sg) :=
    GlobalTheory.T.goodForms_eq_killed_by_groupAlgebra R.θ M₀ (R.βY 0) (R.dat0 R.triv) R.eG _ P (A.ok A.μ0) R.pl A.q Sg rfl rfl (liftsY h)
  have e2 : (R.Wat i (sg0 D A) P ⊓
      hPart (R.MW i (sg0 D A)) (levG _ (R.βW i) (R.datWp i R.triv)) (A.ok A.μ0) R.pl A.q Sg :
        Submodule ℂ (MMap (R.MW i (sg0 D A)))) =
      allMaps R.θ (R.MW i (sg0 D A)) ⊓ killed (finRep (R.MW i (sg0 D A))) (eqSet (Wc D i) (R.βW i) (R.datWp i R.triv) R.eG
        (RealDat.eC (A := A) (sg0 D A)) P (A.ok A.μ0) R.pl A.q Sg) :=
    GlobalTheory.T.goodForms_eq_killed_by_groupAlgebra R.θ (R.MW i (sg0 D A)) (R.βW i) (R.datWp i R.triv) R.eG _ P (A.ok A.μ0) R.pl A.q Sg rfl rfl (liftsW h i)
  have e3 : RealDat.eC (A := A) (sg0 D A) = RealDat.eC (A := A) D.what₂.embLL := by rw [sign_at_base_place_eq_embedding R]
  have hl := GlobalTheory.T.isometry_matches_parahoric_levels (Yc D 0) (Wc D i) (R.βY 0) (R.βW i) D.R.r D.R.t (r_le_Y 0) (r_le_rank_Wc i) R.Pg R.chi
    (fun _ _ => 1) j Φ hΦ
  have e4 : killed ((finRep (R.MW i (sg0 D A))).comp Φ.toMulEquiv.toMonoidHom : Representation ℂ (GfC (Yc D 0)) _)
        (eqSet (Yc D 0) (R.βY 0) (R.dat0 R.triv) R.eG (RealDat.eC (A := A) D.what₂.embLL) P (A.ok A.μ0) R.pl A.q Sg) =
      killed (finRep (R.MW i (sg0 D A))) (eqSet (Wc D i) (R.βW i) (R.datWp i R.triv) R.eG
        (RealDat.eC (A := A) D.what₂.embLL) P (A.ok A.μ0) R.pl A.q Sg) :=
    GlobalTheory.T.levelTypeHecke_killed_correspond_matching_iso (Yc D 0) (Wc D i) (R.βY 0) (R.βW i) D.R.r D.R.t (r_le_Y 0) (r_le_rank_Wc i) R.Pg R.chi (fun _ _ => 1) Φ R.eG _ P
      (A.ok A.μ0) R.pl A.q Sg _ _ hrk (fun κ => (hl κ).1) (fun κ => (hl κ).2)
      (fun P0 hP0 => GlobalTheory.T.hecke_compat_finite_isometry (Yc D 0) (Wc D i) (R.βY 0) (R.ΛY 0) _ (R.βW i) (R.ΛW i) _ R.Pg j Φ (R.pl P0) hΦ hc hc'
        ((places h hP0).1 c) ((places h hP0).2.1 c'))
  rw [e1] at f1 ⊢
  rw [e2, e3, ← e4] at f2 ⊢
  refine GlobalTheory.T.finrank_killed_eq_of_equal_multiplicities _ _ _ (finRep M₀) _ _ _ _ (hD R.θ h.models.inf _ _ M₀)
    (GlobalTheory.T.irreducibleAdmissibleDecomposable_comp_equiv _ _ _ _ _ Φ (hD R.θ h.models.inf _ _ (R.MW i (sg0 D A)))) ?_
    (fun x hx => isOpen_stab rfl rfl hx) (fun x hx => isOpen_stab rfl rfl hx) f1 f2
  intro W _ _ σ h1 h2 h3
  rw [homInto_comp]
  exact hM i M₀ j Φ hΦ W σ h1 h2 (isGoodRep_of_killed rfl rfl (liftsY h) h3)
end GlobalTheory.PartDims
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Polynomial
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.CuspMult
namespace GlobalTheory.HeckeUnitary
theorem star_eigenvalue_mul : ∀ {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (M : DSModel V S) (β : GL (Fin V.rank) (EAf D)) (Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)) (N : ℕ) (L : LevDat D.host.E ℂ V.rank) (PP : Pl D.host.E) (μ : Measure (GA D V)) (𝓕 : Set (GA D V)) (c : ℕ → ℂ) (T : MMap M), μ.IsHaarMeasure → IsFundamentalDomain (GQ V) 𝓕 μ → IsBaseFrame V β Λ N → ((N : ℕ) : 𝓞 D.host.E) ∉ PP.asIdeal → (∀ P', P' ∈ L.Pg ∨ P' ∈ L.Q → P' ≠ PP ∧ ¬ IsConjPl P' PP) → Bridge.SplitOff PP ∅ → T ∈ Mult θ M (levG V β L : Set (GA D V)) (fun _ => 1) → ipM M μ 𝓕 T T ≠ 0 → (∀ k ≤ V.rank, ∀ α R, IsHeckeAt V PP k α → Bridge.IsDC (levG V β L) α⁻¹ R → heckeOn M R T = c k • T) → c V.rank ≠ 0 ∧ ∀ k ≤ V.rank, star (c k) * c V.rank = c (V.rank - k) := by
  intro D V S θ M β Λ N L PP μ 𝓕 c T hμ h𝓕 hβ hN hL hsp hT hip hc
  classical
  have : IsTopologicalGroup (GA D V) := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.topGroupHA _ _
  have : BorelSpace (GA D V) := ⟨rfl⟩
  have : SecondCountableTopology (GA D V) := (GlobalTheory.MemberAdelicTop.locallyCompact_secondCountable_t2 D V).2.1
  have : Countable (GQ V) := (GlobalTheory.RationalCountable.discrete_countable_GQ D V).2
  have : μ.IsMulRightInvariant := GlobalTheory.AdelicPointsUnimod.isMulRightInvariant_of_isHaarMeasure D V μ hμ
  have hT' := (GlobalTheory.MultMem.mem_mult_iff D θ V S M _ _ T).1 hT
  have hex : ∃ a, IsMultIP M μ 𝓕 T T a := by
    by_contra hne
    exact hip (by unfold ipM; rw [dif_neg hne])
  have hIP := ipM_spec M μ 𝓕 T T hex
  choose v hv hv0 using fun τ => (Submodule.ne_bot_iff _).1 (GlobalTheory.GardingVec.sm_ne_bot D V S M τ)
  let w : M.Vec := fun τ => ⟨v τ, hv τ⟩
  obtain ⟨hint, hval⟩ := hIP w w
  have hne : ∫ g in 𝓕, star (T w g) * T w g ∂μ ≠ 0 := by
    rw [hval]
    exact mul_ne_zero hip (Finset.prod_ne_zero_iff.2 fun τ _ => inner_self_ne_zero.2 (hv0 τ))
  obtain ⟨g₀, hg₀⟩ : ∃ g, T w g ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hne (by simp [h0])
  have hc' : ∀ k ≤ V.rank, ∀ α R, IsHeckeAt V PP k α → Bridge.IsDC (levG V β L) α⁻¹ R →
      ∀ g, ∑ γ ∈ R, T w (g * γ) = c k * T w g := fun k hk α R h1 h2 g =>
    congrArg (fun T' : MMap M => T' w g) (hc k hk α R h1 h2)
  obtain ⟨z, hz, hzn, hk⟩ := GlobalTheory.T.central_hecke_element_exists V β Λ N L PP hβ hN hL hsp
  have hz' : ∀ g, Commute z⁻¹ g := fun g => (hz g).inv_left
  have hcen : ∀ g, T w (g * z⁻¹) = c V.rank * T w g := fun g => by
    simpa using hc' V.rank le_rfl z {z⁻¹} hzn (isDC_central _ hz') g
  have hn : c V.rank ≠ 0 := fun h0 => hg₀ (by simpa [h0] using hcen (g₀ * z))
  refine ⟨hn, fun k hkn => ?_⟩
  obtain ⟨α, R, R', h1, h2, h3, h4, h5⟩ := hk k hkn
  have h6 : ∀ g, ∑ γ ∈ R', T w (g * γ) = c (V.rank - k) / c V.rank * T w g := fun g => by
    have := hc' (V.rank - k) (Nat.sub_le _ _) (z * α⁻¹) (R'.image (· * z⁻¹)) h2
      (by rw [mul_inv_rev, inv_inv]; exact isDC_mul_central _ hz' h4) g
    rw [Finset.sum_image (fun a _ b _ hab => mul_right_cancel hab)] at this
    simp only [← mul_assoc, hcen, ← Finset.mul_sum] at this
    rw [div_mul_eq_mul_div, ← this, mul_div_cancel_left₀ _ hn]
  have h7 := GlobalTheory.DoubleCosetAdjoint.eigenvalue_inv_eq_star μ (GQ V) (levG V β L) 𝓕 (T w) α⁻¹ R R' (c k)
    (c (V.rank - k) / c V.rank) h𝓕 (hT'.aut w).cont (hT'.aut w).left
    (fun k hk g => by simpa using hT'.lev w k hk g) hint hne h3 (by rwa [inv_inv]) h5
    (hc' k hkn α R h1 h3) h6
  rw [h7, div_mul_cancel₀ _ hn]
end GlobalTheory.HeckeUnitary
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Polynomial
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.CuspMult
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.hecke_eigenvalue_at_base_frame : ∀ {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (M : DSModel V S) (β : GL (Fin V.rank) (EAf D)) (Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)) (N : ℕ) (L : LevDat D.host.E ℂ V.rank) (PP : Pl D.host.E) (μ : Measure (GA D V)) (𝓕 : Set (GA D V)) (c : ℕ → ℂ) (T : MMap M), μ.IsHaarMeasure → IsFundamentalDomain (GQ V) 𝓕 μ → IsBaseFrame V β Λ N → ((N : ℕ) : 𝓞 D.host.E) ∉ PP.asIdeal → (∀ P', P' ∈ L.Pg ∨ P' ∈ L.Q → P' ≠ PP ∧ ¬ IsConjPl P' PP) → Bridge.SplitOff PP ∅ → T ∈ Mult θ M (levG V β L : Set (GA D V)) (fun _ => 1) → ipM M μ 𝓕 T T ≠ 0 → (∀ k ≤ V.rank, ∀ α R, IsHeckeAt V PP k α → Bridge.IsDC (levG V β L) α⁻¹ R → heckeOn M R T = c k • T) → c V.rank ≠ 0 ∧ ∀ k ≤ V.rank, star (c k) * c V.rank = c (V.rank - k) := by
  first | exact @GlobalTheory.HeckeUnitary.star_eigenvalue_mul | exact GlobalTheory.HeckeUnitary.star_eigenvalue_mul | (intros; apply GlobalTheory.HeckeUnitary.star_eigenvalue_mul <;> assumption)
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Polynomial
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.CuspMult
namespace GlobalTheory.PartDims
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {F : Face D A}
theorem unitary_rel (h : R.Char F) (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ) {Sg : Pl0 → ℂ[X]} {x : MMap (R.MW i σ)}
    (hx : x ∈ R.Wall i σ) (h0 : x ≠ 0)
    (hh : x ∈ hPart (R.MW i σ) (levG _ (R.βW i) (R.datWp i R.triv)) (A.ok A.μ0) R.pl A.q Sg) {P : Pl0} (hP : P ∈ A.ok A.μ0)
    (a : ℕ → ℂ) (ha : ∀ k, a k = (Sg P).coeff k / ((-1) ^ k * (A.q P : ℂ) ^ (k * (k - 1) / 2))) :
    a D.R.r ≠ 0 ∧ ∀ k ≤ D.R.r, star (a k) * a D.R.r = a (D.R.r - k) := by
  obtain ⟨c, hc⟩ := h.lev.βW i
  obtain ⟨-, p2, p3, p4⟩ := places h hP
  obtain ⟨hinj, hr, hip⟩ := h.models.HW i σ
  obtain ⟨y, rfl⟩ : x ∈ LinearMap.range (R.HW i σ).e := hr.symm ▸ hx
  have hy : y ≠ 0 := fun e => h0 (by rw [e, map_zero])
  have hne : ipM (R.MW i σ) (R.νW i) (R.fdW i) ((R.HW i σ).e y) ((R.HW i σ).e y) ≠ 0 := by
    intro e
    have := hip y y
    unfold ipAt at this
    rw [e, mul_zero, inner_self_eq_zero] at this
    exact hy this
  have hm : (R.HW i σ).e y ∈ Mult R.θ (R.MW i σ) (levG _ (R.βW i) (R.datWp i R.triv) : Set (GA D (Wc D i))) (fun _ => 1) :=
    mult_le R.θ _ (fun k hk => ⟨hk, (mem_levi_flag_of_mem_parabolic (L := R.datWp i R.triv) rfl rfl R.triv hk).2.2⟩) hx
  have := GlobalTheory.T.hecke_eigenvalue_at_base_frame R.θ (R.MW i σ) (R.βW i) (R.ΛW i) _ (R.datWp i R.triv) (R.pl P) (R.νW i) (R.fdW i) a _
    (h.models.νW i).1.1 (h.models.νW i).2 hc (p2 c)
    (fun P' hP' => p3 P' (hP'.resolve_right (Finset.notMem_empty _))) p4 hm hne
    (fun k hk α Rs h1 h2 => by rw [ha]; exact mem_hPart.1 hh P hP k hk α Rs h1 h2)
  rwa [rank_weight_component_eq] at this
end GlobalTheory.PartDims
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Polynomial
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.CuspMult
namespace GlobalTheory.PartDims
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {F : Face D A}
theorem part_conj_eq {s : ℕ} (hs : A.fam.Ok s) (h : R.Char F) (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ) (p : A.fam.base.Ix)
    {U : Submodule ℂ (MMap (R.MW i σ))} (hU : U ≤ R.Wall i σ) :
    U ⊓ hPart (R.MW i σ) (levG _ (R.βW i) (R.datWp i R.triv)) (A.ok A.μ0) R.pl A.q
        (fun P => (RealDat.polE (A := A) p.1 P).map (starRingEnd ℂ)) =
      U ⊓ hPart (R.MW i σ) (levG _ (R.βW i) (R.datWp i R.triv)) (A.ok A.μ0) R.pl A.q (RealDat.polW (A := A) p.1) := by
  ext x
  refine and_congr_right fun hx => ?_
  by_cases h0 : x = 0
  · subst h0
    exact ⟨fun _ => Submodule.zero_mem _, fun _ => Submodule.zero_mem _⟩
  have key : ∀ P ∈ A.ok A.μ0,
      (x ∈ hPart (R.MW i σ) (levG _ (R.βW i) (R.datWp i R.triv)) (A.ok A.μ0) R.pl A.q
        (fun P => (RealDat.polE (A := A) p.1 P).map (starRingEnd ℂ)) ∨
      x ∈ hPart (R.MW i σ) (levG _ (R.βW i) (R.datWp i R.triv)) (A.ok A.μ0) R.pl A.q (RealDat.polW (A := A) p.1)) →
      ∀ k ≤ (Wc D i).rank,
        ((RealDat.polE (A := A) p.1 P).map (starRingEnd ℂ)).coeff k / ((-1) ^ k * (A.q P : ℂ) ^ (k * (k - 1) / 2)) =
        (RealDat.polW (A := A) p.1 P).coeff k / ((-1) ^ k * (A.q P : ℂ) ^ (k * (k - 1) / 2)) := by
    intro P hP hor k hk
    have hq := GlobalTheory.PartsCompare.q_ne_zero hs hP
    rw [rank_weight_component_eq] at hk
    refine GlobalTheory.T.dual_polynomial_coefficients_eq (A.q P) D.R.r (RealDat.polE (A := A) p.1 P) _ _ hq (GlobalTheory.PartsCompare.polE_coeff_zero h p P)
      (GlobalTheory.T.family_polynomial_degree_le_rank R F hs h p P hP) (fun _ => rfl) (fun _ => by rw [← GlobalTheory.PartsCompare.polW_eq _ hq]) ?_ k hk
    exact hor.imp (fun e => unitary_rel h i σ (hU hx) h0 e hP _ fun _ => rfl)
      (fun e => unitary_rel h i σ (hU hx) h0 e hP _ fun _ => rfl)
  constructor
  · intro e
    refine mem_hPart.2 fun P hP k hk α Rs h1 h2 => ?_
    rw [← key P hP (Or.inl e) k hk]
    exact mem_hPart.1 e P hP k hk α Rs h1 h2
  · intro e
    refine mem_hPart.2 fun P hP k hk α Rs h1 h2 => ?_
    rw [key P hP (Or.inr e) k hk]
    exact mem_hPart.1 e P hP k hk α Rs h1 h2
end GlobalTheory.PartDims
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Polynomial
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.CuspMult
namespace GlobalTheory.PartDims
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {F : Face D A}
theorem finrank_parts {s : ℕ} (hs : A.fam.Ok s) (h : R.Char F) (hX : GoodStable A.X) (hD : CuspDecomp D) (hM : MultEq R)
    (b : Bool) (i : Fin D.R.m) (p : A.fam.base.Ix) :
    Module.finrank ℂ (R.Wat i (sg0 D A) (R.levL F b (sg0 D A)) ⊓
      hPart (R.MW i (sg0 D A)) (levG _ (R.βW i) (R.datWp i R.triv)) (A.ok A.μ0) R.pl A.q (RealDat.polW (A := A) p.1) :
        Submodule ℂ (MMap (R.MW i (sg0 D A)))) =
    Module.finrank ℂ (R.EEat (R.levR F b) ⊓
      hPart (R.MY 0) (levG _ (R.βY 0) (R.dat0 R.triv)) (A.ok A.μ0) R.pl A.q (RealDat.polE (A := A) p.1) :
        Submodule ℂ (MMap (R.MY 0))) := by
  obtain ⟨M₀, c, hc⟩ := exists_conjModel (S' := parA (Ptw D) 0)
    (fun τ => by rw [Nat.zero_min]; exact (dualPar_dualPar _).symm) (R.MY 0)
  have hW : R.Wat i (sg0 D A) (R.levL F b (sg0 D A)) ≤ R.Wall i (sg0 D A) :=
    (goodPart_le_flag (L := R.datWp i R.triv) R.θ _ rfl rfl _ _).trans inf_le_left
  have hE : R.EEat (R.levR F b) ≤ R.EEat R.triv := goodPart_le_flag (L := R.dat0 R.triv) R.θ _ rfl rfl _ _
  have hr := GlobalTheory.T.conjugate_models_multiplicity_equal R.θ (R.MY 0) M₀ c hc (levS _ (R.βY 0) (R.dat0 (R.levR F b))) (levChi _ (R.βY 0) (R.dat0 (R.levR F b)))
    (levChi _ (R.βY 0) (R.dat0 (R.levL F b D.what₂.embLL))) R.e0 R.e0 (levG _ (R.βY 0) (R.dat0 R.triv)) (A.ok A.μ0) R.pl A.q
    (RealDat.polE (A := A) p.1) (fun k hk => star_levChi b hk)
    (gaL_star (L := R.dat0 R.triv) R.eG _ rfl rfl (GlobalTheory.T.star_idemOf_coeff_eq_self D.what₂.embLL A.X hs.irr hX))
  have fE := (finrank_comap h.models.HE (U := R.EEat (R.levR F b) ⊓
      hPart (R.MY 0) (levG _ (R.βY 0) (R.dat0 R.triv)) (A.ok A.μ0) R.pl A.q (RealDat.polE (A := A) p.1))
      (inf_le_left.trans hE)).2
  have hl : R.levL F b (sg0 D A) = R.levL F b D.what₂.embLL := by rw [sign_at_base_place_eq_embedding R]
  rw [← part_conj_eq hs h i _ p hW]
  rw [hl] at hW ⊢
  have f1 : FiniteDimensional ℂ (goodPart R.θ M₀ (levS _ (R.βY 0) (R.dat0 (R.levL F b D.what₂.embLL)))
      (levChi _ (R.βY 0) (R.dat0 (R.levL F b D.what₂.embLL))) R.e0 ⊓
      hPart M₀ (levG _ (R.βY 0) (R.dat0 R.triv)) (A.ok A.μ0) R.pl A.q
        (fun P => (RealDat.polE (A := A) p.1 P).map (starRingEnd ℂ)) : Submodule ℂ (MMap M₀)) :=
    Module.rank_lt_aleph0_iff.1 (lt_of_eq_of_lt hr.symm (Module.rank_lt_aleph0_iff.2 fE))
  rw [← finrank_eq_of_multEq h hD hM i M₀ _ _ f1 (finrank_comap (h.models.HW i _) (inf_le_left.trans hW)).2]
  exact congrArg Cardinal.toNat hr.symm
end GlobalTheory.PartDims
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Polynomial
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.CuspMult
namespace GlobalTheory.PartDims
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {F : Face D A}
theorem dimParts_level (R : RealDat D A Ks) (F : Face D A) {s : ℕ} (hs : A.fam.Ok s) (h : R.Char F) (hX : GoodStable A.X)
    (hL : R.LLevelW F) (hD : CuspDecomp D) (hM : MultEq R) (b : Bool) : (R.toCx F).DimParts b := by
  intro i p
  have hW : R.Wat i (sg0 D A) (R.levL F b (sg0 D A)) ≤ R.Wat i (sg0 D A) R.triv :=
    goodPart_le_flag (L := R.datWp i R.triv) R.θ _ rfl rfl _ _
  have hE : R.EEat (R.levR F b) ≤ R.EEat R.triv := goodPart_le_flag (L := R.dat0 R.triv) R.θ _ rfl rfl _ _
  have e1 : (R.toCx F).Wp i p ⊓ LinearMap.range ((R.toCx F).w0C b i) = Tw.sub (twAt D.what₂.embLL A.v0)
      ((R.Wat i (sg0 D A) (R.levL F b (sg0 D A)) ⊓
        hPart (R.MW i (sg0 D A)) (levG _ (R.βW i) (R.datWp i R.triv)) (A.ok A.μ0) R.pl A.q
          (RealDat.polW (A := A) p.1)).comap (R.HW i (sg0 D A)).e) := by
    rw [range_w0C, hL b i (sg0 D A)]
    ext x
    exact ⟨fun hx => ⟨hx.2, hx.1.2⟩, fun hx => ⟨⟨hW hx.1, hx.2⟩, hx.1⟩⟩
  have e2 : (R.toCx F).EEp p ⊓ (R.toCx F).EEl b = Tw.sub (twAt D.what₂.embLL A.v0)
      ((R.EEat (R.levR F b) ⊓
        hPart (R.MY 0) (levG _ (R.βY 0) (R.dat0 R.triv)) (A.ok A.μ0) R.pl A.q (RealDat.polE (A := A) p.1)).comap R.HE.e) := by
    ext x
    exact ⟨fun hx => ⟨hx.2, hx.1⟩, fun hx => ⟨hx.2, hx.1⟩⟩
  rw [e1, e2]
  exact (finrank_twSub (E := (R.HW i (sg0 D A)).H) _ _).trans
    ((finrank_comap (h.models.HW i (sg0 D A)) (inf_le_left.trans (hW.trans inf_le_left))).1.trans
      ((finrank_parts hs h hX hD hM b i p).trans
        ((finrank_comap h.models.HE (inf_le_left.trans hE)).1.symm.trans (finrank_twSub (E := R.HE.H) _ _).symm)))
end GlobalTheory.PartDims
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Polynomial
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.CuspMult
open GlobalTheory GlobalTheory.PartDims
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {F : Face D A}
theorem solution (R : RealDat D A Ks) (F : Face D A) {s : ℕ} (hs : A.fam.Ok s) (h : R.Char F) (hX : GoodStable A.X)
    (hL : R.LLevelW F) (hD : CuspDecomp D) (hM : MultEq R) : (R.toCx F).DimParts false := by
  exact dimParts_level R F hs h hX hL hD hM false
