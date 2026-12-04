-- Prove2me | solution 1 for GlobalTheory.WachTensor.tensorFor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:41:56.417803+00:00
-- url     : https://prove2.me/submissions/306885d4-46c5-4f3d-b0b4-23f59f147286

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_13.hex_27.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_UnitDualParts
import Definitions.hex_02.hex_98.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_GammaStableInverse
import Definitions.hex_c0.hex_41.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_WachLettersFree
import Definitions.hex_e9.hex_0e.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_CrystallineSubrepresentation
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTopOfSpanImage
import Definitions.hex_35.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IoEquivariant
import Definitions.hex_6b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBasisDD
import Definitions.hex_35.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBasisMul
import Theorems.hex_81.hex_57.Thm_GlobalTheory_WachTensor_exists_bases
import Theorems.hex_36.hex_7f.Thm_GlobalTheory_WachTensor_isCrys_tensor
import Theorems.hex_d0.hex_32.Thm_GlobalTheory_WachTensor_exists_mul
import Theorems.hex_7c.hex_88.Thm_GlobalTheory_WachTensor_exists_basis_mul
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ef.hex_1e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GammaStableInverse_invSub_le
import Theorems.hex_37.hex_7d.Thm_GlobalTheory_WachTensor_map_mulL
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WachTensor
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.UnitDualParts GlobalTheory.EtaleExact
open GlobalTheory.IndefiniteRowSideFullHecke.CrystallineSubrepresentation (QuotCrys TensorCrys DualCrys)
open GlobalTheory.IndefiniteRowSideFullHecke.GammaStableInverse GlobalTheory.IndefiniteRowSideFullHecke.WachLettersFreeness
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {W : LocWach PD LL O v n} {RA RW : Type} [CommRing RA] [CommRing RW] [Algebra O RA]
    [Algebra O RW] {inclR : RA →ₐ[O] RW} {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)} {πA : RA}
    (E : EtTie W RA RW inclR φR gR πA)
namespace GlobalTheory.WachTensor
theorem _root_.solution [IsFractionRing O LL]
    (hm : ∀ m : Ideal W.EE, m.IsMaximal → m.map E.ioE.toRingHom ≠ ⊤)
    (hφ : Function.Surjective φR) (hd : Descends E) (hq : QuotCrys PD LL) (ht : TensorCrys PD LL)
    (hU : WachUniqueAt W) (hF : ∀ T : LocLat G Qp LL O, IsCrys PD T.ρ → FreeLetters W T) :
    TensorFor E := by
  classical
  intro T T' T'' hT hT' m hmt
  obtain ⟨μ, hμ⟩ := exists_mul E hm hφ hd m hmt
  obtain ⟨⟨b₀, hb₀⟩, -⟩ := hF T hT
  obtain ⟨⟨b₀', hb₀'⟩, -⟩ := hF T' hT'
  obtain ⟨e, b, heb⟩ := exists_bases hb₀
  obtain ⟨e', b', heb'⟩ := exists_bases hb₀'
  obtain ⟨e'', he''⟩ := exists_basis_mul E hm m μ hμ e e'
  have hφμ : ∀ x y, W.φD T'' (μ x y) = μ (W.φD T x) (W.φD T' y) := fun x y => by
    apply E.jD_inj
    rw [E.jD_φ, hμ, hμ, E.jD_φ, E.jD_φ]
    exact map_mulL RW m.toLinearMap φR LinearMap.id LinearMap.id LinearMap.id (fun _ _ => rfl) _ _
  have hγμ : ∀ (g : W.Gam) x y, W.γD T'' g (μ x y) = μ (W.γD T g x) (W.γD T' g y) := fun g x y => by
    obtain ⟨g, rfl⟩ := W.resΓ_onto g
    apply E.jD_inj
    rw [E.jD_act, hμ, hμ, E.jD_act, E.jD_act]
    exact map_mulL RW m.toLinearMap (gR g) (T.actT g) (T'.actT g) (T''.actT g) (hmt g) _ _
  have hA₁ : ∀ (a : LetA O n) x y, μ (a • x) y = a • μ x y := fun a x y => by
    rw [← algebraMap_smul W.EE a x, map_smul, LinearMap.smul_apply, algebraMap_smul]
  have hA₂ : ∀ (a : LetA O n) x y, μ x (a • y) = a • μ x y := fun a x y => by
    rw [← algebraMap_smul W.EE a y, map_smul, algebraMap_smul]
  let ν₀ : ↥(W.N T) ⊗[LetA O n] ↥(W.N T') →ₗ[LetA O n] W.DD T'' :=
    TensorProduct.lift (LinearMap.mk₂ (LetA O n) (fun x y => μ (x : W.DD T) (y : W.DD T'))
      (fun x x' y => by simp) (fun a x y => hA₁ a x y) (fun x y y' => by simp)
      (fun a x y => hA₂ a x y))
  have hν₀ : ∀ x y, ν₀ (x ⊗ₜ y) = μ (x : W.DD T) (y : W.DD T') := fun x y => rfl
  have hνb : ∀ p, ν₀ (b.tensorProduct b' p) = e'' p := fun p => by
    rw [Module.Basis.tensorProduct_apply', hν₀, he'', heb, heb']
  have hinj : Function.Injective ν₀ := by
    have h1 : LinearIndependent (LetA O n) e'' := e''.linearIndependent.restrict_scalars (by
      simpa [Algebra.smul_def] using W.EE_inj)
    have h2 : ν₀ = (b.tensorProduct b').constr (LetA O n) e'' :=
      (b.tensorProduct b').ext fun p => by rw [hνb, Module.Basis.constr_basis]
    rw [h2]
    exact (b.tensorProduct b').injective_constr_of_linearIndependent h1
  have hmem : ∀ x ∈ W.N T, ∀ y ∈ W.N T', μ x y ∈ LinearMap.range ν₀ :=
    fun x hx y hy => ⟨(⟨x, hx⟩ : ↥(W.N T)) ⊗ₜ (⟨y, hy⟩ : ↥(W.N T')), rfl⟩
  have hγmem : ∀ (g : W.Gam), ∀ z ∈ LinearMap.range ν₀, W.γD T'' g z ∈ LinearMap.range ν₀ := by
    rintro g _ ⟨w, rfl⟩
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add]; exact Submodule.add_mem _ hx hy
    | tmul x y => rw [hν₀, hγμ]; exact hmem _ (W.N_Γ T g x x.2) _ (W.N_Γ T' g y y.2)
  have hN : LinearMap.range ν₀ = W.N T'' := by
    refine hU T'' (isCrys_tensor hq ht hT hT' m hmt) _ ?_ ?_ ?_ ?_
    · exact ⟨_, (b.tensorProduct b').map (LinearEquiv.ofInjective ν₀ hinj), e'',
        fun p => (hνb p).symm⟩
    · apply Set.Subset.antisymm
      · rintro _ ⟨x, hx, rfl⟩
        exact hγmem W.gam x hx
      · intro x hx
        refine ⟨W.γD T'' W.gam⁻¹ x, hγmem _ x hx, ?_⟩
        change W.γD T'' W.gam (W.γD T'' W.gam⁻¹ x) = x
        rw [← W.γD_mul, mul_inv_cancel, W.γD_one]
    · rintro _ ⟨w, rfl⟩
      induction w using TensorProduct.induction_on with
      | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
      | add x y hx hy =>
        obtain ⟨u, hu, hu'⟩ := hx
        obtain ⟨u', hv, hv'⟩ := hy
        refine ⟨u + u', Submodule.add_mem _ hu hv, ?_⟩
        rw [map_add, map_add, smul_add, ← hu', ← hv']
        abel
      | tmul x y =>
        obtain ⟨x', hx', h1⟩ := W.N_π T W.gam x x.2
        obtain ⟨y', hy', h2⟩ := W.N_π T' W.gam y y.2
        refine ⟨μ x' (W.γD T' W.gam y) + μ x y',
          Submodule.add_mem _ (hmem _ hx' _ (W.N_Γ T' _ y y.2)) (hmem _ x.2 _ hy'), ?_⟩
        rw [hν₀, smul_add, ← hA₁, ← hA₂, ← h1, ← h2, LocWach.γ, hγμ]
        simp only [map_sub, LinearMap.sub_apply]
        abel
    · apply le_antisymm
      · apply invSub_le
        apply Submodule.span_le.mpr
        rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
        induction w using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => rw [map_add, map_add]; exact Submodule.add_mem _ hx hy
        | tmul x y =>
          obtain ⟨k, hk⟩ := W.N_φ T x x.2
          obtain ⟨k', hk'⟩ := W.N_φ T' y y.2
          refine ⟨k + k', ?_⟩
          rw [hν₀, hφμ, pow_add, mul_smul, ← hA₂, ← hA₁]
          exact hmem _ hk _ hk'
      · apply invSub_le
        rintro _ ⟨w, rfl⟩
        induction w using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
        | tmul x y =>
          obtain ⟨k, hk⟩ := W.N_φinv T x x.2
          obtain ⟨k', hk'⟩ := W.N_φinv T' y y.2
          refine ⟨k + k', ?_⟩
          rw [hν₀, pow_add, mul_smul, ← hA₂, ← hA₁]
          have key : ∀ u ∈ Submodule.span (LetA O n) (W.φD T '' (W.N T : Set (W.DD T))),
              ∀ u' ∈ Submodule.span (LetA O n) (W.φD T' '' (W.N T' : Set (W.DD T'))),
              μ u u' ∈ phiSpan W T'' (LinearMap.range ν₀) := by
            intro u hu u' hu'
            induction hu using Submodule.span_induction with
            | zero => simp
            | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ hx hy
            | smul a x _ hx => rw [hA₁]; exact Submodule.smul_mem _ _ hx
            | mem u hu =>
              induction hu' using Submodule.span_induction with
              | zero => simp
              | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
              | smul a x _ hx => rw [hA₂]; exact Submodule.smul_mem _ _ hx
              | mem u' hu' =>
                obtain ⟨x, hx, rfl⟩ := hu
                obtain ⟨y, hy, rfl⟩ := hu'
                exact Submodule.subset_span ⟨μ x y, hmem _ hx _ hy, hφμ x y⟩
          exact key _ hk _ hk'
  refine ⟨μ, hμ, ?_, hφμ, hγμ,
    (LinearEquiv.ofInjective ν₀ hinj).trans (LinearEquiv.ofEq _ _ hN), fun x y => rfl⟩
  have : TensorProduct.lift μ = ((e.tensorProduct e').equiv e'' (Equiv.refl _)).toLinearMap :=
    (e.tensorProduct e').ext fun p => by
      rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, Module.Basis.tensorProduct_apply',
        TensorProduct.lift.tmul, Equiv.refl_apply, he'']
  rw [this]
  exact LinearEquiv.bijective _
end GlobalTheory.WachTensor
