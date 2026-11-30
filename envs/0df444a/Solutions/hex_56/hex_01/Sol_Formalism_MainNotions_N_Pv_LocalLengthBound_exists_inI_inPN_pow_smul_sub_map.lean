-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.exists_inI_inPN_pow_smul_sub_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:44:29.322315+00:00
-- url     : https://prove2.me/submissions/bb2672c7-09ab-4b88-a2d9-a4e341196ae8

import Definitions.hex_9f.hex_4e.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_PchainDNAlt
import Definitions.hex_49.hex_67.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ExistsInIInPNPowSmulSubMap
import Theorems.hex_70.hex_5a.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_inI_qpphi
import Theorems.hex_a7.hex_c9.Thm_Formalism_CL_CSharpG_key
import Theorems.hex_8e.hex_24.Thm_Formalism_CL_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c1.hex_78.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_NDl_DL
import Theorems.hex_02.hex_32.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_cmpD_add
import Theorems.hex_a2.hex_7b.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_cmpD_osmul
import Theorems.hex_33.hex_55.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_cmp_qpphi
import Theorems.hex_95.hex_8c.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_ker_NDl
import Theorems.hex_d2.hex_ac.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PStep_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b2.hex_e6.Thm_Formalism_MainNotions_UnusedSlot80_ArcC_map_smulA
import Theorems.hex_d1.hex_03.Thm_Formalism_MainNotions_UnusedSlot80_ArcC_map_smulO
import Theorems.hex_37.hex_69.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_cmpD_of_mem
import Theorems.hex_96.hex_c8.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_p_ne_zero
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_a9.hex_ed.Thm_Formalism_MainNotions_WachCoordinates_Br_map_smulA
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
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
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc PowerSeries TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
theorem _root_.solution [IsDomain O] (hs : W.s = 1) (hR : Formalism.MainNotions.UnusedSlot80.ToolsR.RingP W)
    {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L)
    (h3₁ : Formalism.MainNotions.DeltaInvariantLattices.p3 W T₁) (h3₂ : Formalism.MainNotions.DeltaInvariantLattices.p3 W T₂)
    (hmod₁ : Formalism.MainNotions.DeltaInvariantLattices.wachModuleOverLetters W T₁ W.π₀) (hmod₂ : Formalism.MainNotions.DeltaInvariantLattices.wachModuleOverLetters W T₂ W.π₀)
    {c : ZMod n} {kB : ℕ}
    (hM₁ : ∀ z ∈ W.Nl T₁ (c - 1), W.Q ^ kB • W.φD T₁ z ∈ W.N T₁)
    (hM₂ : ∀ z ∈ W.Nl T₂ (c - 1), W.Q ^ kB • W.φD T₂ z ∈ W.N T₂)
    {y : W.DD T₂} (hy : y ∈ Formalism.MainNotions.RamifiedCoefficientChains.S9.NDl W T₂ c) {d1 d2 d3 : T₂.V ⊗[Qp] B}
    {s₁ s₂ bb hh e pad : ℕ} {k : ℤ}
    (h1 : (PD.p : LL) ^ s₁ • Formalism.MainNotions.ArcLiftingSetup.cmpD W T₂ y =
      (PD.p : LL) ^ kB • φVB PD (LL := LL) (V := T₂.V) d1)
    (h2 : (PD.p : LL) ^ bb • d1 = φVB PD (LL := LL) (V := T₂.V) d2)
    (h3 : (PD.p : LL) ^ s₂ • d2 = (PD.p : LL) ^ hh • φVB PD (LL := LL) (V := T₂.V) d3)
    (hG : (PD.p : LL) ^ k • φVB PD (LL := LL) (V := T₂.V) (φVB PD (LL := LL) (V := T₂.V) d3) ∈
      Formalism.MainNotions.CrystallineLiftingInputs.DlatImg W F (c - 1))
    (hexp : (e : ℤ) + hh = pad + k + bb) :
    ∃ x : W.DD T₁, Formalism.MainNotions.CrystallineLiftingInputs.InI W T₁ c x ∧
      Formalism.MainNotions.CrystallineLiftingInputs.InPN W T₂ 1 (((PD.p : O) ^ (e + s₁ + s₂)) • y - W.map F x) := by
  have hp : (PD.p : LL) ≠ 0 := Formalism.MainNotions.UnusedSlot80.ArcF.p_ne_zero W
  obtain ⟨n', hn'N, hmN, hn'D, hcmp⟩ := hG
  set x := ((PD.p : O) ^ pad) • (Formalism.MainNotions.LiftingTheory.qp W ^ kB • W.φD T₁ n') with hxdef
  refine ⟨x, inI_qpphi W hs hR T₁ h3₁ hmod₁ hM₁ hn'N hn'D pad, ?_⟩
  have hyN : y ∈ W.N T₂ := NDl_N W T₂ hy
  have hyl : Formalism.MainNotions.CrystallineLiftingInputs.DL W T₂ c y := NDl_DL W T₂ hy

  have hml : (letE (c - 1) : LetA O n) • W.map F n' = W.map F n' := by
    rw [← Formalism.MainNotions.UnusedSlot80.ArcC.map_smulA, hn'D.1]
  obtain ⟨hqN, hqc⟩ := cmp_qpphi W T₂ hs hR h3₂ hM₂ hmN hml
  have hFx : W.map F x = ((PD.p : O) ^ pad) • (Formalism.MainNotions.LiftingTheory.qp W ^ kB • W.φD T₂ (W.map F n')) := by
    rw [hxdef, Formalism.MainNotions.UnusedSlot80.ArcC.map_smulO, Formalism.MainNotions.UnusedSlot80.ArcC.map_smulA, W.map_φ]
  have hFxN : W.map F x ∈ W.N T₂ := by
    rw [hFx, ← algebraMap_smul (LetA O n)]; exact (W.N T₂).smul_mem _ hqN
  have hxI := inI_qpphi W hs hR T₁ h3₁ hmod₁ hM₁ hn'N hn'D pad
  have hFxD : Formalism.MainNotions.CrystallineLiftingInputs.DL W T₂ c (W.map F x) := by
    refine ⟨by rw [← Formalism.MainNotions.UnusedSlot80.ArcC.map_smulA, hxI.1.1], fun δ hδ => ?_⟩
    rw [← W.map_γ, hxI.1.2 δ hδ]
  have hpyN : ((PD.p : O) ^ (e + s₁ + s₂)) • y ∈ W.N T₂ := by
    rw [← algebraMap_smul (LetA O n)]; exact (W.N T₂).smul_mem _ hyN
  have hzmem : ((PD.p : O) ^ (e + s₁ + s₂)) • y - W.map F x ∈ Formalism.MainNotions.RamifiedCoefficientChains.S9.NDl W T₂ c :=
    (Formalism.MainNotions.RamifiedCoefficientChains.S9.NDl W T₂ c).sub_mem ((Formalism.MainNotions.RamifiedCoefficientChains.S9.NDl W T₂ c).smul_mem _ hy) ⟨hFxN, hFxD⟩
  refine ker_NDl W T₂ c h3₂ hmod₂ hR hzmem ?_

  have hsub : Formalism.MainNotions.ArcLiftingSetup.cmpD W T₂ (((PD.p : O) ^ (e + s₁ + s₂)) • y - W.map F x) =
      Formalism.MainNotions.ArcLiftingSetup.cmpD W T₂ (((PD.p : O) ^ (e + s₁ + s₂)) • y) - Formalism.MainNotions.ArcLiftingSetup.cmpD W T₂ (W.map F x) := by
    have := cmpD_add W T₂ ((W.N T₂).sub_mem hpyN hFxN) hFxN
    rw [sub_add_cancel] at this
    rw [this, add_sub_cancel_right]
  rw [hsub, sub_eq_zero, cmpD_osmul W T₂ _ hyN, hFx, cmpD_osmul W T₂ _ hqN, hqc,
    Formalism.MainNotions.UnusedSlot80.ArcF.cmpD_of_mem W T₂ hmN, ← hcmp, map_pow, map_pow, map_natCast]

  have hsc : (PD.p : LL) ^ e * (PD.p : LL) ^ hh = (PD.p : LL) ^ bb * ((PD.p : LL) ^ pad * (PD.p : LL) ^ k) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hp,
      ← zpow_add₀ hp, ← zpow_add₀ hp]
    congr 1
    omega
  have key : (PD.p : LL) ^ (e + s₂) • d1 = ((PD.p : LL) ^ pad * (PD.p : LL) ^ k) •
      φVB PD (LL := LL) (V := T₂.V) (φVB PD (LL := LL) (V := T₂.V) d3) := by
    apply smul_right_injective _ (pow_ne_zero bb hp)
    simp only
    rw [smul_comm, h2, pow_add, mul_smul, ← map_smul, h3, map_smul, smul_smul, smul_smul, hsc]
  rw [pow_add, pow_add, mul_smul, mul_smul, smul_comm ((PD.p : LL) ^ s₁), h1, ← mul_smul,
    ← pow_add, smul_comm, ← map_smul, key, map_smul, map_smul, smul_smul]
  simp only [smul_smul]
  congr 1
  ring
end Formalism.MainNotions.N.Pv.LocalLengthBound
