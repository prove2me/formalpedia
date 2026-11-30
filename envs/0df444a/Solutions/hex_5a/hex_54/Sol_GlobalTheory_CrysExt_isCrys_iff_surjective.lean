-- Prove2me | solution 1 for GlobalTheory.CrysExt.isCrys_iff_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:42:03.773436+00:00
-- url     : https://prove2.me/submissions/888cfe30-938f-4fa1-882b-8c37f2629495

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_98.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MkMemAdmissibleAtIffCocycle
import Definitions.hex_1b.hex_b7.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_CrystallineExtensions
import Definitions.hex_af.hex_1c.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_JumpMultiplicityDual
import Definitions.hex_8c.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PeriodDataDeRhamAdmissible
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_4c.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralOfNormLeOne
import Definitions.hex_24.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodCoefficientRingPadicIntegersFinExt
import Definitions.hex_e7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsOpenOfFgOfSpanEqTop
import Definitions.hex_9f.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrystallineIffMemH1f
import Theorems.hex_e0.hex_71.Thm_GlobalTheory_CrysExt_incl_tmul
import Theorems.hex_e0.hex_a0.Thm_GlobalTheory_CrysExt_finrank_dcris_trivial
import Theorems.hex_9b.hex_1c.Thm_GlobalTheory_CrysExt_finite_dcris
import Theorems.hex_41.hex_59.Thm_GlobalTheory_CrysExt_finrank_ext
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_95.hex_ef.Thm_GlobalTheory_CrysSub_exact_Dmap
import Theorems.hex_fc.hex_f7.Thm_GlobalTheory_CrysSub_finrank_le_of_ker_le
import Theorems.hex_8a.hex_81.Thm_GlobalTheory_CrysSub_rTensor_eq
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
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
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


attribute [local simp] GlobalTheory.CrysExt.incl_tmul

set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CrysExt
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.N TensorProduct Module GlobalTheory.IndefiniteRowSideFullHecke.CrystallineExtensions
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL : Type} [Field LL] [Algebra Qp LL]
variable {V W : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
  [AddCommGroup W] [Module LL W] [Module Qp W] [IsScalarTower Qp LL W]
  {ρ : Representation LL G V} {ρ' : Representation LL G W} {i : V →ₗ[LL] W} {p : W →ₗ[LL] LL}
namespace GlobalTheory.CrysExt
theorem _root_.solution [FiniteDimensional Qp LL] [FiniteDimensional LL V] (hV : IsCrys PD ρ)
    (h : IsExt ρ ρ' i p) : IsCrys PD ρ' ↔
      Function.Surjective (GlobalTheory.CrysSub.Dmap PD ρ' (Representation.trivial LL G LL) p h.2.2.2.2) := by
  haveI := PD.finK₀
  haveI := finite_dcris PD hV
  have hT := finrank_dcris_trivial PD (LL := LL)
  haveI : Module.Finite LL ↥(Dcris PD (Representation.trivial LL G LL)) :=
    Module.finite_of_finrank_pos (by rw [hT]; exact finrank_pos)
  set f := GlobalTheory.CrysSub.Dmap PD ρ ρ' i h.2.2.2.1 with hf
  set q := GlobalTheory.CrysSub.Dmap PD ρ' (Representation.trivial LL G LL) p h.2.2.2.2 with hq
  have hle : LinearMap.ker q ≤ LinearMap.range f :=
    GlobalTheory.CrysSub.exact_Dmap PD ρ ρ' _ i p _ _ h.1 h.2.1 h.2.2.1
  have hk : LinearMap.ker q = LinearMap.range f := by
    refine le_antisymm hle ?_
    rintro _ ⟨x, rfl⟩
    refine Subtype.ext ?_
    have h0 := (rTensor_exact B (f := i.restrictScalars Qp) (g := p.restrictScalars Qp) h.2.1
      h.2.2.1).apply_apply_eq_zero (x : V ⊗[Qp] B)
    rwa [← GlobalTheory.CrysSub.rTensor_eq, ← GlobalTheory.CrysSub.rTensor_eq] at h0
  have hinj : Function.Injective f := fun x y hxy => Subtype.ext <|
    Module.Flat.rTensor_preserves_injective_linearMap (M := B) (i.restrictScalars Qp) h.1
      (by rw [← GlobalTheory.CrysSub.rTensor_eq, ← GlobalTheory.CrysSub.rTensor_eq]; exact congrArg Subtype.val hxy)
  haveI := (GlobalTheory.CrysSub.finrank_le_of_ker_le f q hle).1
  have h1 := q.finrank_range_add_finrank_ker
  rw [hk, LinearMap.finrank_range_of_inj hinj, hV] at h1
  rw [IsCrys, (finrank_ext h).2, ← h1, mul_add, mul_one, add_comm, Nat.add_right_inj, ← hT,
    ← LinearMap.range_eq_top]
  exact ⟨Submodule.eq_top_of_finrank_eq, fun h => by rw [h, finrank_top]⟩
end GlobalTheory.CrysExt
