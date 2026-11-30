-- Prove2me | solution 1 for Formalism.MainNotions.CrystallineLiftingInputs.Tools.inPN_one_of_gamma_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:39:11.026606+00:00
-- url     : https://prove2.me/submissions/57741081-b49a-4d4a-9f89-5ec437bed04e

import Mathlib
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Definitions.hex_7a.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachFrobeniusLatticeUnramifiedFunctor
import Definitions.hex_c8.hex_3e.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusIterateUniformizerUnitProducts
import Definitions.hex_36.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationUnramifiedOfRingCondition
import Definitions.hex_cf.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkFilLetter
import Definitions.hex_eb.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HodgeFontaineExactness_OneNotMemFilOne
import Definitions.hex_fa.hex_a2.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalClauseOfFrobeniusHyps
import Theorems.hex_5e.hex_e2.Thm_P2M_Formalism_MainNotions_CrystallineLiftingInputs_Tools__A_let__0d21747e85dd
import Theorems.hex_18.hex_fd.Thm_P2M_Formalism_MainNotions_CrystallineLiftingInputs_Tools_cc____1abd48df3b5c
import Theorems.hex_1b.hex_58.Thm_P2M_Formalism_MainNotions_CrystallineLiftingInputs_Tools_div__f0622120c545
import Theorems.hex_6d.hex_30.Thm_P2M_Formalism_MainNotions_CrystallineLiftingInputs_Tools_mem____of_const_495017215d5b
import Theorems.hex_48.hex_f2.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_e2
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_61.hex_33.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_pow
import Theorems.hex_21.hex_b0.Thm_Formalism_MainNotions_UnusedSlot80_SatW_isUnit_EE_of_UPi
import Theorems.hex_44.hex_e1.Thm_Formalism_MainNotions_UnusedSlot80_SatW_ring_clauses
import Theorems.hex_64.hex_a1.Thm_Formalism_MainNotions_UnusedSlot80_SatW_smul_cancel
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_84.hex_4c.Thm_Formalism_MainNotions_WachCoordinates_Br_Inv1_pow
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_0e.hex_87.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatW_UPi____8407c50ce5f6
import Theorems.hex_23.hex_98.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
import Theorems.hex_5f.hex_a6.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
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
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_sub
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_toDV
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_cuts
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_ell
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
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
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs Formalism.MainNotions.CrystallineLiftingInputs.Tools
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
open Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.SatW Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice Formalism.MainNotions.WachCoordinates.Br
namespace Formalism.MainNotions.CrystallineLiftingInputs.Tools
theorem _root_.solution [IsDomain O] (hR : RingA W) {T : LocLat G Qp LL O} (hmod : Formalism.MainNotions.DeltaInvariantLattices.wachModuleOverLetters W T W.π₀)
    (hp : Nat.Prime PD.p) (hl2 : PD.p ≠ 2)
    (hχ : ∀ N : ℕ, 0 < N → (((W.χΓ W.gam) ^ N : Oˣ) : O) ≠ 1)
    (k : ℕ) (hk : 1 ≤ k) (x : W.DD T) (hx : x ∈ W.NΔ T)
    (hγ : InPN W T (k + 1) (W.γ T (W.π₀ ^ k • x) - W.π₀ ^ k • x)) : InPN W T 1 x := by
  obtain ⟨w', hw'⟩ := hR.2.2.1
  obtain ⟨u', hu'⟩ := γA_letπ (W := W) W.gam
  obtain ⟨U, hUdef⟩ : ∃ U : LetA O n, U = W.γA W.gam (w' : LetA O n) *
      ((w'⁻¹ : (LetA O n)ˣ) : LetA O n) * (u' : LetA O n) ^ (PD.p - 1) := ⟨_, rfl⟩
  have hww : (w' : LetA O n) * ((w'⁻¹ : (LetA O n)ˣ) : LetA O n) = 1 := Units.mul_inv w'
  have hU : W.γA W.gam W.π₀ = W.π₀ * U := by
    rw [hw', map_mul, map_pow, hu', mul_pow, hUdef]
    linear_combination (-(W.γA W.gam (w' : LetA O n) * (u' : LetA O n) ^ (PD.p - 1) *
      letπ ^ (PD.p - 1))) * hww
  obtain ⟨x', hx', hxe⟩ := hmod.2 x hx
  obtain ⟨y, hy, -, hye⟩ := hγ
  have h1 : W.γ T (W.π₀ ^ k • x) = W.π₀ ^ k • (U ^ k • x) + W.π₀ ^ k • (U ^ k • (W.π₀ • x')) := by
    have hgx : W.γ T x = x + W.π₀ • x' := by rw [← hxe]; abel
    show W.γD T W.gam (W.π₀ ^ k • x) = _
    rw [γD_smulA, map_pow, hU, mul_pow, mul_smul]
    show W.π₀ ^ k • (U ^ k • W.γ T x) = _
    rw [hgx, smul_add, smul_add]
  have e1 : W.π₀ ^ k • ((U ^ k - 1) • x) = W.π₀ ^ k • (W.π₀ • (y - U ^ k • x')) := by
    have h2 : W.π₀ ^ k • (U ^ k • (W.π₀ • x')) = W.π₀ ^ (k + 1) • (U ^ k • x') := by
      rw [smul_comm (U ^ k) W.π₀ x', smul_smul, ← pow_succ]
    have h3 : W.π₀ ^ k • (W.π₀ • (y - U ^ k • x')) = W.π₀ ^ (k + 1) • y - W.π₀ ^ (k + 1) • (U ^ k • x') := by
      rw [smul_smul, ← pow_succ, smul_sub]
    rw [h3, ← hye, h1, h2, sub_smul, one_smul, smul_sub]
    abel
  have e2 : (U ^ k - 1) • x = W.π₀ • (y - U ^ k • x') :=
    smul_cancel W T (isUnit_EE_of_UPi W ((UPi_π₀ W (ring_clauses W hR).1).pow k)) e1
  have hcu : ∀ i, PowerSeries.constantCoeff ((u' : LetA O n) i) = ((W.χΓ W.gam : Oˣ) : O) := by
    intro i
    have h2 := congrFun hu' i
    have h3 : (W.γA W.gam letπ) i = W.γ₀ W.gam PowerSeries.X := rfl
    rw [h3] at h2
    have := (W.γ₀_X W.gam).2
    rw [h2, Pi.mul_apply] at this
    simpa [letπ, PowerSeries.coeff_succ_mul_X] using this
  have hcU : ∀ i, PowerSeries.constantCoeff ((U ^ k) i) = ((W.χΓ W.gam : Oˣ) : O) ^ ((PD.p - 1) * k) := by
    intro i
    have hwi : PowerSeries.constantCoeff ((w' : LetA O n) i) *
        PowerSeries.constantCoeff (((w'⁻¹ : (LetA O n)ˣ) : LetA O n) i) = 1 := by
      rw [← map_mul, ← Pi.mul_apply, hww]; simp
    have hγw : (W.γA W.gam (w' : LetA O n)) i = W.γ₀ W.gam ((w' : LetA O n) i) := rfl
    rw [Pi.pow_apply, map_pow, hUdef, Pi.mul_apply, Pi.mul_apply, Pi.pow_apply, map_mul, map_mul, map_pow,
      hγw, cc_γ₀, hwi, one_mul, hcu, ← pow_mul]
  obtain ⟨c, hcdef⟩ : ∃ c : O, c = ((W.χΓ W.gam : Oˣ) : O) ^ ((PD.p - 1) * k) - 1 := ⟨_, rfl⟩
  have hpos : 0 < (PD.p - 1) * k := Nat.mul_pos (by have := hp.two_le; omega) hk
  have hc : c ≠ 0 := by
    have := hχ _ hpos
    rw [Units.val_pow_eq_pow_val] at this
    rw [hcdef]
    exact sub_ne_zero.2 this
  obtain ⟨r, hr⟩ := divπ (U ^ k - 1 - algebraMap O (LetA O n) c) fun i => by
    rw [Pi.sub_apply, Pi.sub_apply, map_sub, map_sub, hcU i, hcdef]
    simp
  have hev : Even (PD.p - 1) := hp.even_sub_one hl2
  have hsub : algebraMap O (LetA O n) c - -(letπ * r) = U ^ k - 1 := by
    rw [sub_neg_eq_add, ← hr]; ring
  obtain ⟨S, hS⟩ : ∃ S : LetA O n, S = ∑ i ∈ Finset.range (PD.p - 1),
      algebraMap O (LetA O n) c ^ i * (-(letπ * r)) ^ (PD.p - 1 - 1 - i) := ⟨_, rfl⟩
  have hgeom := geom_sum₂_mul (algebraMap O (LetA O n) c) (-(letπ * r)) (PD.p - 1)
  rw [← hS, hsub, hev.neg_pow] at hgeom
  have hkey : algebraMap O (LetA O n) (c ^ (PD.p - 1)) =
      S * (U ^ k - 1) + letπ ^ (PD.p - 1) * r ^ (PD.p - 1) := by
    rw [map_pow, ← mul_pow]
    linear_combination (-1 : LetA O n) * hgeom
  have hπm : (letπ : LetA O n) ^ (PD.p - 1) = ((w'⁻¹ : (LetA O n)ˣ) : LetA O n) * W.π₀ := by
    rw [hw', ← mul_assoc, mul_comm ((w'⁻¹ : (LetA O n)ˣ) : LetA O n), hww, one_mul]
  have hcx : algebraMap O (LetA O n) (c ^ (PD.p - 1)) • x =
      W.π₀ • (S • (y - U ^ k • x') + (((w'⁻¹ : (LetA O n)ˣ) : LetA O n) * r ^ (PD.p - 1)) • x) := by
    rw [hkey, add_smul, mul_smul, e2, smul_add]
    congr 1
    · exact smul_comm S W.π₀ _
    · rw [smul_smul, hπm]
      congr 1
      ring
  have hz : S • (y - U ^ k • x') + (((w'⁻¹ : (LetA O n)ˣ) : LetA O n) * r ^ (PD.p - 1)) • x ∈ W.N T :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.sub_mem _ hy
      (Submodule.smul_mem _ _ hx'.1))) (Submodule.smul_mem _ _ hx.1)
  obtain ⟨x₁, hx₁, hx₁e⟩ := mem_π₀_of_const hR hmod hx.1 (pow_ne_zero (PD.p - 1) hc) hz hcx
  refine ⟨x₁, hx₁, fun δ hδ => ?_, by rw [pow_one]; exact hx₁e⟩
  apply smul_cancel W T (isUnit_EE_of_UPi W (UPi_π₀ W (ring_clauses W hR).1))
  have := hx.2 δ hδ
  rw [hx₁e, γD_smulA, hR.1 δ hδ] at this
  exact this
end Formalism.MainNotions.CrystallineLiftingInputs.Tools
