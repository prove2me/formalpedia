-- Prove2me | solution 1 for GlobalTheory.KapIsot.exists_mem_isotL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:44:53.866856+00:00
-- url     : https://prove2.me/submissions/5c8bcc8e-9bd6-4ba0-a265-91445b9fef02

import Mathlib
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
import Definitions.hex_c6.hex_62.Def_Formalism_LocalToGlobal_IndefiniteReal_NormalDecomposition_LiftHeckeOperators
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_93.hex_c7.Def_Formalism_LocalToGlobal_IndefiniteReal_IsMultMapUnivZero
import Definitions.hex_5c.hex_27.Def_Formalism_LocalToGlobal_IndefiniteReal_PartsRow
import Definitions.hex_7f.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InstCMHostS
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_e7.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodFixedVectorOfTypeOccurringInRows
import Definitions.hex_a5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankWEigenpartEqRowsFullHecke
import Definitions.hex_fa.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalFixed
import Definitions.hex_8c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreClausesOfWeakCharacterisation
import Definitions.hex_75.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicIsometryMatchingFrames
import Definitions.hex_17.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBaseLevelVectorOfPrincipalLevelFixed
import Definitions.hex_0d.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StarRowsLevelCharacterEqLiftsLevelCharacter
import Definitions.hex_dc.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateModelsMultiplicityEqual
import Definitions.hex_7d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCompatFiniteIsometry
import Definitions.hex_99.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ComplexConjugationMapsMultiplicitySpaceStatement
import Definitions.hex_c0.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlockFrameConjugationIdentity
import Theorems.hex_5e.hex_0d.Thm_GlobalTheory_KapIsot_frames_inner
import Theorems.hex_c1.hex_d6.Thm_GlobalTheory_KapIsot_exists_conj_map
import Theorems.hex_f4.hex_f5.Thm_GlobalTheory_KapIsot_exists_good_vec
import Theorems.hex_9d.hex_2c.Thm_GlobalTheory_KapIsot_injective_of
import Theorems.hex_5a.hex_fa.Thm_GlobalTheory_KapIsot_isIrreducible_of
import Theorems.hex_fd.hex_a9.Thm_GlobalTheory_KapIsot_killed_map
import Theorems.hex_65.hex_bd.Thm_GlobalTheory_KapIsot_isAdmissible_of
import Theorems.hex_96.hex_98.Thm_GlobalTheory_KapIsot_odd_r
import Theorems.hex_99.hex_11.Thm_Formalism_BasicNotions_DGamMink_smooth
import Theorems.hex_e9.hex_ff.Thm_Formalism_FrobeniusOrbits_Cond_aut
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_a3.hex_05.Thm_Formalism_IndefR_Cx_CxCore_stable
import Theorems.hex_1a.hex_f1.Thm_Formalism_IndefR_principalLevelFrame_actM_apply
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_c3.hex_9b.Thm_Formalism_L2_NTheta_odd_r
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_CongTop_isOpen_stab
import Theorems.hex_7b.hex_6a.Thm_GlobalTheory_CuspDec_finiteDimensional_fixed
import Theorems.hex_76.hex_4b.Thm_GlobalTheory_CuspMult_mem_killed
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_1a.hex_23.Thm_GlobalTheory_FinIsoExists_exists_isFinIso
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_05.hex_89.Thm_GlobalTheory_Mass_IsFinProj_surjective
import Theorems.hex_d9.hex_f5.Thm_GlobalTheory_Mem_VolExists_isOpen_stab
import Theorems.hex_d0.hex_b9.Thm_GlobalTheory_MultMem_mem_mult_iff
import Theorems.hex_e5.hex_4f.Thm_GlobalTheory_OccRowVec_finRep_irr
import Theorems.hex_d7.hex_16.Thm_GlobalTheory_PartDims_homInto_comp
import Theorems.hex_a3.hex_41.Thm_GlobalTheory_PartDims_isGoodRep_of_killed
import Theorems.hex_f9.hex_ae.Thm_GlobalTheory_PartDims_isOpen_stab
import Theorems.hex_85.hex_99.Thm_GlobalTheory_PartDims_isTopologicalGroup_GA
import Theorems.hex_db.hex_d7.Thm_GlobalTheory_PartDims_rank_weight_component_eq
import Theorems.hex_92.hex_e6.Thm_GlobalTheory_PartDims_rank_zeroth_component_eq
import Theorems.hex_62.hex_19.Thm_GlobalTheory_PartDims_sign_at_base_place_eq_embedding
import Theorems.hex_a5.hex_a8.Thm_GlobalTheory_SemisimpleCount_mem_killed
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_06.hex_f0.Thm_GlobalTheory_SmVec_GelfScalar_LinAdjOn_comp
import Theorems.hex_79.hex_b8.Thm_GlobalTheory_T_goodForms_eq_killed_by_groupAlgebra
import Theorems.hex_5d.hex_38.Thm_GlobalTheory_T_isometry_matches_parahoric_levels
import Theorems.hex_e1.hex_e2.Thm_GlobalTheory_T_levelTypeHecke_killed_correspond_matching_iso
import Theorems.hex_63.hex_7c.Thm_GlobalTheory_T_typePlaces_not_pairwise_conjugate
import Theorems.hex_ba.hex_f8.Thm_P2M_GlobalTheory_DimFull_liftsW__adbc47573609
import Theorems.hex_f4.hex_7e.Thm_P2M_GlobalTheory_DimFull_liftsY__a6d8b6ec9a88
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_05.hex_d6.Thm_UpperTheory_MU_aut


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.LiftRows
attribute [local instance] Formalism.IndefR.principalLevelFrame.instCMHostI
open GlobalTheory.CuspMult
noncomputable section
open GlobalTheory GlobalTheory.KapIsot
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
namespace GlobalTheory.KapIsot
theorem _root_.solution (hP : GlobalTheory.Published.HarishChandraFinite) {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A) {s : ℕ} (hOk : A.fam.Ok s) (hC : GlobalTheory.Hk3.Core R F) (hM : MultEq R) (hX : Formalism.L2.DIV.GoodStable A.X) (hgen : ∀ χ ∈ A.X, chiIdem χ * lvlIdem F.P0 F.ψ0 ≠ 0) {n : ℕ} (hF : D.host.F = maximalRealSubfield D.host.E) (PY : principalLevelFrame.RowPsi (Yc D 0) n) (i : Fin D.R.m) (PW : principalLevelFrame.RowPsi (Wc D i) n) (hPY : GlobalTheory.StdFrame.StdPsi hF PY) (hPW : GlobalTheory.StdFrame.StdPsi hF PW) (π : Formalism.L2.NG.FinTyp D.host.E n) (hπ : π ∈ principalLevelFrame.OccRows R.θ PY (R.MY 0) (fun b => (levS _ (R.βY 0) (R.dat0 (R.levR F b)))) (fun b => (levChi _ (R.βY 0) (R.dat0 (R.levR F b)))) (fun _ => R.e0)) :
    ∃ w ∈ principalLevelFrame.isotL R.θ PW (R.MW i (sg0 D A))
      (levS _ (R.βW i) (R.datWp i (R.levL F false (sg0 D A))))
      (levChi _ (R.βW i) (R.datWp i (R.levL F false (sg0 D A))))
      (RealDat.eWf R i (sg0 D A)) π, w ≠ 0 := by
  classical
  obtain ⟨y, hyS, hy0, hyT, hyG⟩ := exists_good_vec R F hOk hC hX hgen PY π hπ
  obtain ⟨M₀, f, hf0, hfe, hfa⟩ := exists_conj_map R F PY π hπ
  obtain ⟨c, hc⟩ := hC.lev.βY 0 (lt_of_lt_of_le two_pos D.R.two_le_m)
  obtain ⟨c', hc'⟩ := hC.lev.βW i
  have hrk : (Yc D 0).rank = (Wc D i).rank := GlobalTheory.PartDims.rank_zeroth_component_eq.trans (GlobalTheory.PartDims.rank_weight_component_eq i).symm
  obtain ⟨j, Φ, hΦ⟩ := GlobalTheory.FinIsoExists.exists_isFinIso (Yc D 0) (Wc D i) (R.βY 0) (R.ΛY 0) _ (R.βW i) (R.ΛW i) _ R.Pg hrk hc hc'
    (GlobalTheory.T.typePlaces_not_pairwise_conjugate R.C.P R.Pg hC.lev.Pg)
  obtain ⟨h, hh⟩ := frames_inner (Yc D 0) (Wc D i) hF PY PW hPY hPW (by rw [GlobalTheory.PartDims.rank_zeroth_component_eq]; exact odd_r D.R) _ _ _ j Φ hΦ
  set P := R.levL F false (sg0 D A) with hPdef
  let e := eqv PY
  let σ : Representation ℂ (GfC (Yc D 0)) π.S := (GlobalTheory.OccRowVec.finRep π).comp e.symm.toMonoidHom
  have hσ : ∀ κ (x : π.S), σ (e κ) x = GlobalTheory.OccRowVec.finRep π κ x := fun κ x => by
    show GlobalTheory.OccRowVec.finRep π (e.symm (e κ)) x = _
    rw [MulEquiv.symm_apply_apply]
  have hirr : ∀ U : Submodule ℂ π.S, (∀ g, ∀ x ∈ U, σ g x ∈ U) → U = ⊥ ∨ U = ⊤ := fun U hU =>
    GlobalTheory.OccRowVec.finRep_irr π U fun g x hx => by rw [← hσ]; exact hU _ x hx
  have hy0' : (⟨y, hyS⟩ : π.S) ≠ 0 := fun h0 => hy0 (congrArg Subtype.val h0)
  haveI : Nontrivial π.S := ⟨⟨_, _, hy0'⟩⟩
  have hkill : (⟨y, hyS⟩ : π.S) ∈ killed σ (eqSet (Yc D 0) (R.βY 0) (R.dat0 R.triv) R.eG (RealDat.eC (A := A) D.what₂.embLL) P
      (∅ : Set Empty) Empty.elim Empty.elim Empty.elim) := by
    rw [mem_killed]
    rintro x ((⟨k, hk, rfl⟩ | ⟨κ, hκ, rfl⟩) | ⟨P0, -, -⟩)
    · obtain ⟨κ, rfl⟩ := e.surjective k
      rw [map_sub, Representation.asAlgebraHom_single, Representation.asAlgebraHom_single, LinearMap.sub_apply, one_smul, hσ,
        map_one, sub_eq_zero]
      exact Subtype.ext (hyT κ hk)
    · have := hyG (fun g => e.symm (κ g)) (fun g => by
        have e1 : PY.ψ (e.symm (κ g)) = (κ g : GA D (Yc D 0)) := congrArg Subtype.val (e.apply_symm_apply (κ g))
        rw [e1]; exact hκ g)
      rw [map_sub, map_sum, LinearMap.sub_apply, LinearMap.sum_apply, Representation.asAlgebraHom_single, map_one, one_smul, Module.End.one_apply, sub_eq_zero]
      apply Subtype.ext
      rw [Submodule.coe_sum]
      refine Eq.trans (Finset.sum_congr rfl fun g _ => ?_) this
      rw [Representation.asAlgebraHom_single]
      rfl
    · exact P0.elim
  have hfm : f ∈ homInto σ (finRep M₀) (allMaps R.θ M₀) := by
    refine ⟨hfa, fun g x => ?_⟩
    obtain ⟨κ, rfl⟩ := e.surjective g
    rw [hσ]
    exact hfe κ x
  haveI := GlobalTheory.PartDims.isTopologicalGroup_GA (Yc D 0)
  have hadm : GlobalTheory.PRep.IsAdmissible σ :=
    isAdmissible_of hirr hy0' (GlobalTheory.PartDims.isOpen_stab rfl rfl hkill) hfm hf0
      (fun K hK => GlobalTheory.CuspDec.finiteDimensional_fixed hP hC.models.inf K hK)
  have hgood := GlobalTheory.PartDims.isGoodRep_of_killed (ρ := σ) rfl rfl (GlobalTheory.DimFull.liftsY' hC)
    ((Submodule.ne_bot_iff _).2 ⟨_, hkill, hy0'⟩)
  have hmult := hM i M₀ j Φ hΦ π.S σ (isIrreducible_of hirr) hadm hgood
  obtain ⟨f', hf', hf0'⟩ : ∃ f' ∈ homInto σ ((finRep (R.MW i (sg0 D A))).comp Φ.toMulEquiv.toMonoidHom : Representation ℂ (GfC (Yc D 0)) _)
      (allMaps R.θ (R.MW i (sg0 D A))), f' ≠ 0 := by
    rw [← Submodule.ne_bot_iff, GlobalTheory.PartDims.homInto_comp]
    intro hb
    have h1 : cuspMult R.θ (R.MW i (sg0 D A)) (σ.comp Φ.symm.toMulEquiv.toMonoidHom) = 0 := by
      unfold cuspMult
      exact (Submodule.rank_eq_zero).2 hb
    rw [← hmult] at h1
    unfold cuspMult at h1
    rw [Submodule.rank_eq_zero] at h1
    rw [h1] at hfm
    exact hf0 hfm
  have hl := GlobalTheory.T.isometry_matches_parahoric_levels (Yc D 0) (Wc D i) (R.βY 0) (R.βW i) D.R.r D.R.t (r_le_Y 0) (r_le_rank_Wc i) R.Pg R.chi
    (fun _ _ => 1) j Φ hΦ
  have e4 : killed ((finRep (R.MW i (sg0 D A))).comp Φ.toMulEquiv.toMonoidHom : Representation ℂ (GfC (Yc D 0)) _)
        (eqSet (Yc D 0) (R.βY 0) (R.dat0 R.triv) R.eG (RealDat.eC (A := A) D.what₂.embLL) P (∅ : Set Empty) Empty.elim Empty.elim Empty.elim) =
      killed (finRep (R.MW i (sg0 D A))) (eqSet (Wc D i) (R.βW i) (R.datWp i R.triv) R.eG
        (RealDat.eC (A := A) D.what₂.embLL) P (∅ : Set Empty) Empty.elim Empty.elim Empty.elim) :=
    GlobalTheory.T.levelTypeHecke_killed_correspond_matching_iso (Yc D 0) (Wc D i) (R.βY 0) (R.βW i) D.R.r D.R.t (r_le_Y 0) (r_le_rank_Wc i) R.Pg R.chi (fun _ _ => 1) Φ R.eG _ P
      (∅ : Set Empty) Empty.elim Empty.elim Empty.elim _ _ hrk (fun κ => (hl κ).1) (fun κ => (hl κ).2) (fun P0 => P0.elim)
  have e2 : (R.Wat i (sg0 D A) P ⊓
      hPart (R.MW i (sg0 D A)) (levG _ (R.βW i) (R.datWp i R.triv)) (∅ : Set Empty) Empty.elim Empty.elim Empty.elim :
        Submodule ℂ (MMap (R.MW i (sg0 D A)))) =
      allMaps R.θ (R.MW i (sg0 D A)) ⊓ killed (finRep (R.MW i (sg0 D A))) (eqSet (Wc D i) (R.βW i) (R.datWp i R.triv) R.eG
        (RealDat.eC (A := A) (sg0 D A)) P (∅ : Set Empty) Empty.elim Empty.elim Empty.elim) :=
    GlobalTheory.T.goodForms_eq_killed_by_groupAlgebra R.θ (R.MW i (sg0 D A)) (R.βW i) (R.datWp i R.triv) R.eG _ P (∅ : Set Empty) Empty.elim Empty.elim Empty.elim rfl rfl
      (GlobalTheory.DimFull.liftsW' hC i)
  have e3 : RealDat.eC (A := A) (sg0 D A) = RealDat.eC (A := A) D.what₂.embLL := by rw [GlobalTheory.PartDims.sign_at_base_place_eq_embedding R]
  have hw : f' ⟨y, hyS⟩ ∈ R.Wat i (sg0 D A) P := by
    have h1 := killed_map hf'.2 hkill
    rw [e4, ← e3] at h1
    exact (e2.ge ⟨hf'.1 _, h1⟩).1
  let Ψ : π.S →ₗ[ℂ] MMap (R.MW i (sg0 D A)) := f' ∘ₗ GlobalTheory.OccRowVec.finRep π h⁻¹
  have hΨe : principalLevelFrame.IsEqvA (principalLevelFrame.actM PW (R.MW i (sg0 D A))) π Ψ := by
    intro κ x
    have h1 := hf'.2 (e (h⁻¹ * κ * h)) (GlobalTheory.OccRowVec.finRep π h⁻¹ x)
    rw [hσ, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_right, map_mul, Module.End.mul_apply] at h1
    refine Eq.trans h1 ?_
    have h2 := hh (h⁻¹ * κ * h)
    rw [show h * (h⁻¹ * κ * h) * h⁻¹ = κ by group] at h2
    refine MultilinearMap.ext fun v => funext fun g => ?_
    rw [principalLevelFrame.actM_apply, ← h2]
    rfl
  have hΨr : LinearMap.range Ψ ≤ principalLevelFrame.Minf R.θ PW (R.MW i (sg0 D A)) := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨N, hN, hfix⟩ := π.smooth x x.2
    obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    refine Submodule.mem_iSup_of_mem N (Submodule.subset_span ?_)
    have h1 := (GlobalTheory.MultMem.mem_mult_iff ..).1 (hf'.1 (GlobalTheory.OccRowVec.finRep π h⁻¹ x))
    refine ⟨h1.aut, h1.cusp, ?_, h1.equiv, h1.cont⟩
    rintro v _ ⟨κ, hκ, rfl⟩ g
    have h2 := hΨe κ x
    rw [show (⟨Formalism.L2.NG.rt D.host.E n κ x, π.stable κ x x.2⟩ : π.S) = x from Subtype.ext (hfix κ hκ)] at h2
    rw [one_mul]
    exact (congrArg (fun T : MMap (R.MW i (sg0 D A)) => T v g) h2).symm
  refine ⟨f' ⟨y, hyS⟩, ⟨hw, ?_⟩, fun h0 => hy0' (injective_of hirr hf'.2 hf0' (h0.trans (map_zero _).symm))⟩
  refine Submodule.mem_iSup_of_mem Ψ (Submodule.mem_iSup_of_mem ⟨hΨe, hΨr⟩ ⟨GlobalTheory.OccRowVec.finRep π h ⟨y, hyS⟩, ?_⟩)
  show f' (GlobalTheory.OccRowVec.finRep π h⁻¹ (GlobalTheory.OccRowVec.finRep π h ⟨y, hyS⟩)) = _
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
end GlobalTheory.KapIsot
