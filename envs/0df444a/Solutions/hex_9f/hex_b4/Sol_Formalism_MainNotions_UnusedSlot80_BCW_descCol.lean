-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.BCW.descCol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:14:55.634426+00:00
-- url     : https://prove2.me/submissions/165bd0c6-d869-40ea-b8de-dd29d45b4e1b

import Definitions.hex_f9.hex_be.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangeMapMemLattice
import Definitions.hex_e2.hex_00.Def_Formalism_SharpRestriction_LevelLetterCocycles_LengthRestrictNat
import Theorems.hex_28.hex_16.Thm_Formalism_MainNotions_UnusedSlot80_BCW_length_restrict_nat
import Theorems.hex_9c.hex_c1.Thm_Formalism_MainNotions_UnusedSlot80_BCW_length_quot_free
import Theorems.hex_1c.hex_fc.Thm_Formalism_MainNotions_UnusedSlot80_BCW_col_arith
import Theorems.hex_8b.hex_21.Thm_Formalism_MainNotions_UnusedSlot80_BCW_jp_mem
import Theorems.hex_b4.hex_3b.Thm_Formalism_MainNotions_UnusedSlot80_BCW_core
import Theorems.hex_30.hex_fb.Thm_Formalism_MainNotions_UnusedSlot80_BCW_jp_smul
import Theorems.hex_7b.hex_bd.Thm_Formalism_MainNotions_UnusedSlot80_BCW_index_nonempty_of
import Theorems.hex_35.hex_2c.Thm_Formalism_MainNotions_UnusedSlot80_BCW_jp_ImF
import Theorems.hex_e1.hex_e7.Thm_Formalism_MainNotions_UnusedSlot80_BCW_jp_add
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open Classical TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.BCW
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL LL' O O' : Type} [Field LL] [Field LL']
    [Algebra Qp LL] [Algebra Qp LL'] [Algebra LL LL'] [IsScalarTower Qp LL LL']
    [TopologicalSpace LL] [TopologicalSpace LL'] [IsTopologicalRing LL'] [CommRing O] [IsDomain O]
    [Algebra O LL] [IsFractionRing O LL] [CommRing O'] [Algebra O' LL'] [Algebra O O'] [Algebra O LL']
    [IsScalarTower O O' LL'] [IsScalarTower O LL LL']
variable (hc : Continuous (algebraMap LL LL')) (hO' : Function.Injective (algebraMap O' LL'))
    {ι : Type} [Fintype ι] (bO : Module.Basis ι O O') (bL : Module.Basis ι LL LL')
    (hb : ∀ i, bL i = algebraMap O' LL' (bO i)) (hlin : ∀ φ : LL' →ₗ[LL] LL, Continuous φ)
include hb hlin
namespace Formalism.MainNotions.UnusedSlot80.BCW
theorem _root_.solution [IsLocalRing O'] (hk : lenOl PD (O := O) ≠ ⊤) (T₁ T₂ : LocLat G Qp LL O)
    (F : LatHom T₁.L T₂.L) (x : ℝ) (h : Formalism.MainNotions.TruncatedSeriesCountingBounds.ColLeR PD (bHom (O' := O') hc hO' F) x) :
    Formalism.MainNotions.TruncatedSeriesCountingBounds.ColLeR PD F x := by
  obtain ⟨mm', k', hcol', hk', hx⟩ := h
  let Z := latticeFiniteCocycles PD T₂.L
  let Z' := latticeFiniteCocycles PD (bLoc (O' := O') hc hO' T₂).L
  let N := (F.ImF PD).comap Z.subtype
  let N' := ((bHom (O' := O') hc hO' F).ImF PD).comap Z'.subtype
  letI : Module O (Z' ⧸ N') := Module.compHom _ (algebraMap O O')
  haveI : IsScalarTower O O' (Z' ⧸ N') := ⟨fun a b q => by
    show (a • b) • q = algebraMap O O' a • (b • q)
    rw [Algebra.smul_def, mul_smul]⟩
  have hjZ : ∀ z : Z, jp (O' := O') hc hO' T₂ z ∈ Z' := fun z => jp_mem PD hc hO' T₂ z z.2
  let jZ : Z →ₗ[O] (Z' ⧸ N') :=
    { toFun := fun z => N'.mkQ ⟨jp (O' := O') hc hO' T₂ z, hjZ z⟩
      map_add' := fun a b => by
        rw [← map_add]
        congr 1
        ext1
        exact jp_add hc hO' T₂ a b
      map_smul' := fun a z => by
        show N'.mkQ ⟨_, hjZ (a • z)⟩ = algebraMap O O' a • N'.mkQ ⟨_, hjZ z⟩
        rw [← map_smul]
        congr 1
        ext1
        exact jp_smul hc hO' T₂ a z }
  let ψ : (ι → Z) →ₗ[O] (Z' ⧸ N') :=
    { toFun := fun q => ∑ i, bO i • jZ (q i)
      map_add' := fun q r => by
        simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
      map_smul' := fun a q => by
        simp only [Pi.smul_apply, map_smul, RingHom.id_apply]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        show bO i • (algebraMap O O' a • jZ (q i)) = algebraMap O O' a • (bO i • jZ (q i))
        rw [smul_smul, smul_smul, mul_comm] }
  have hψ : ∀ q, ψ q = N'.mkQ (∑ i, bO i • (⟨jp (O' := O') hc hO' T₂ (q i), hjZ (q i)⟩ : Z')) := by
    intro q
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    rfl
  have hker : LinearMap.ker ψ = Submodule.pi Set.univ fun _ => N := by
    ext q
    simp only [LinearMap.mem_ker, Submodule.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro h0 k
      rw [hψ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
      have h1 : (∑ i, bO i • jp (O' := O') hc hO' T₂ (q i)) ∈ (bHom (O' := O') hc hO' F).ImF PD := by
        have := h0
        simp only [N', Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_sum,
          Submodule.coe_smul] at this
        exact this
      exact core PD hc hO' bO bL hb hlin T₁ T₂ F (fun i => (q i : G → T₂.V)) h1 k
    · intro hq
      rw [hψ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      exact jp_ImF PD hc hO' bO bL hb hlin T₁ T₂ F _ (hq i)
  have e0 : ((ι → Z) ⧸ LinearMap.ker ψ) ≃ₗ[O] ((ι → Z) ⧸ Submodule.pi Set.univ fun _ => N) :=
    Submodule.quotEquivOfEq _ _ hker
  have e2 : ((ι → Z) ⧸ Submodule.pi Set.univ fun _ => N) ≃ₗ[O] (ι → Z ⧸ N) := Submodule.quotientPi _
  have hA1 : Module.length O (ι → Z ⧸ N) = Module.length O (LinearMap.range ψ) :=
    ((e2.symm.trans e0.symm).trans ψ.quotKerEquivRange).length_eq
  have hA2 := Module.length_le_of_injective (LinearMap.range ψ).subtype Subtype.val_injective
  rw [← hA1, Module.length_pi, ENat.card_eq_coe_fintype_card] at hA2
  have hA3 : Module.length O (Z' ⧸ N') =
      Module.length O (O' ⧸ IsLocalRing.maximalIdeal O') * mm' :=
    length_restrict_nat (O := O) mm' (Z' ⧸ N') hcol'
  have hB1 : Module.length O (O' ⧸ Ideal.span {((PD.p : ℕ) : O')}) =
      Module.length O (O' ⧸ IsLocalRing.maximalIdeal O') * k' :=
    length_restrict_nat (O := O) k' _ hk'
  have hB2 := length_quot_free (O' := O') bO ((PD.p : ℕ) : O)
  rw [map_natCast] at hB2
  rw [hB2] at hB1
  rw [hA3] at hA2
  obtain ⟨mm, k, h1, h2, h3⟩ := col_arith (Fintype.card ι) mm' k'
    (Module.length O (O' ⧸ IsLocalRing.maximalIdeal O')) (Module.length O (Z ⧸ N))
    (lenOl PD (O := O)) x (Fintype.card_pos_iff.2 (index_nonempty_of (LL' := LL') bO hO')) hk hA2
    hB1.symm hx
  exact ⟨mm, k, h1, h2, h3⟩
end Formalism.MainNotions.UnusedSlot80.BCW
