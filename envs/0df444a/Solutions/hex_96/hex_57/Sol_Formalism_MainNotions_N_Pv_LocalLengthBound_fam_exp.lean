-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.fam_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:22:37.580605+00:00
-- url     : https://prove2.me/submissions/0da3e8ba-7a8c-418d-9c24-475caa61a33c

import Definitions.hex_30.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_MemOfExp
import Definitions.hex_6d.hex_79.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_PchainDN
import Definitions.hex_cc.hex_60.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_NDlCoords
import Definitions.hex_a4.hex_02.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_LevNOsmul
import Theorems.hex_63.hex_6e.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_levN_osmul
import Theorems.hex_48.hex_f2.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_e2
import Theorems.hex_2d.hex_c8.Thm_Formalism_ExponentWindows_exists_fixed_add_of_sub_mem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_99.hex_fe.Thm_Formalism_KernelCokernelLengths_exists_fixed_add_of_sub_mem
import Theorems.hex_ef.hex_0e.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_LB_add
import Theorems.hex_51.hex_a5.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_LB_mono
import Theorems.hex_42.hex_f4.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_LB_smul
import Theorems.hex_36.hex_e8.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_smulS_add
import Theorems.hex_5f.hex_37.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_smulS_smul
import Theorems.hex_77.hex_b3.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_div_unique
import Theorems.hex_81.hex_bd.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_gamma_levels_expansion
import Theorems.hex_22.hex_eb.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_osmul_comm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_a4.Thm_Formalism_MainNotions_UnusedSlot80_LevR_filLev_anti
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc PowerSeries Formalism.MainNotions.N.Pv.LocalLengthBound.Ser TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
theorem _root_.solution [IsDomain O] {A : Type} [AddCommGroup A] [Module O A] (hs : W.s = 1)
    (c : ZMod n) (ζ₀ : LL)
    (hLv : ∀ (x : ↥(W.N T)) (k : ℤ), W.levN T c ζ₀ x k ∈ Formalism.MainNotions.WachCoordinates.FilLev W T c 0 (-k))
    (χ : LL) (hχ0 : χ ≠ 0) (hχ : ∀ i : ℤ, i ≠ 0 → χ ^ i ≠ 1)
    (hγN : ∀ (x : W.DD T) (hx : x ∈ W.N T) (hγx : W.γ T x ∈ W.N T) (k : ℤ),
      W.levN T c ζ₀ ⟨W.γ T x, hγx⟩ k = χ ^ k • W.levN T c ζ₀ ⟨x, hx⟩ k)
    (hγA : ∀ f : LetA O n, W.lev c ζ₀ (W.γA W.gam f) = PowerSeries.rescale χ (W.lev c ζ₀ f))
    (u₀ : PowerSeries LL) (hu₀ : W.lev c ζ₀ W.q = X * u₀) (hu0 : constantCoeff u₀ ≠ 0)
    (K : ℕ) (w : A →ₗ[O] W.DD T) (hK : ∀ f, W.Q ^ K • w f ∈ W.N T)
    (hγw : ∀ f, W.γ T (w f) - w f ∈ W.N T) :
    ∃ dd : A → ℤ → T.V ⊗[Qp] BdR, (∀ f, ∃ m, LB m (dd f)) ∧
      (∀ f, W.levN T c ζ₀ ⟨W.Q ^ K • w f, hK f⟩ = smulS ((X * u₀) ^ K) (dd f)) ∧
      (∀ f (i : ℤ), i ≠ 0 → dd f i ∈ Formalism.MainNotions.WachCoordinates.FilLev W T c 0 (-i)) ∧
      (∀ f g, dd (f + g) = dd f + dd g) ∧ (∀ (o : O) f, dd (o • f) = algebraMap O LL o • dd f) := by
  have ex : ∀ f, ∃ d : ℤ → T.V ⊗[Qp] BdR, (∃ m, LB m d) ∧
      W.levN T c ζ₀ ⟨W.Q ^ K • w f, hK f⟩ = smulS ((X * u₀) ^ K) d ∧
      ∀ i : ℤ, (χ ^ i - 1) • d i ∈ Formalism.MainNotions.WachCoordinates.FilLev W T c 0 (-i) :=
    fun f => gamma_levels_expansion W T hs c ζ₀ hLv χ hχ0 hγN hγA u₀ hu₀ hu0 (hK f) (hγw f)
  choose dd hdLB hde hdγ using ex
  have hanti := Formalism.MainNotions.UnusedSlot80.LevR.filLev_anti W T c 0
  refine ⟨dd, hdLB, hde, fun f i hi => ?_, fun f g => ?_, fun o f => ?_⟩
  · have h := Formalism.KernelCokernelLengths.exists_fixed_add_of_sub_mem LL (T.V ⊗[Qp] BdR) (fun a => Formalism.MainNotions.WachCoordinates.FilLev W T c 0 a)
      hanti χ hχ 0 0 (dd f) (fun j h1 h2 => by omega) (hdγ f)
    exact h.1 i hi
  · obtain ⟨m1, h1⟩ := hdLB (f + g)
    obtain ⟨m2, h2⟩ := hdLB f
    obtain ⟨m3, h3⟩ := hdLB g
    have e1 : (⟨W.Q ^ K • w (f + g), hK (f + g)⟩ : ↥(W.N T)) =
        ⟨W.Q ^ K • w f, hK f⟩ + ⟨W.Q ^ K • w g, hK g⟩ := Subtype.ext (by simp [smul_add])
    have e2 := hde (f + g)
    rw [e1, map_add, hde f, hde g, ← smulS_add (LB_mono h2 (min_le_left m2 m3))
      (LB_mono h3 (min_le_right m2 m3))] at e2
    exact div_unique (m := min m1 (min m2 m3)) (LB_mono h1 (min_le_left _ _))
      (LB_mono (LB_add (LB_mono h2 (min_le_left m2 m3)) (LB_mono h3 (min_le_right m2 m3)))
        (min_le_right _ _)) u₀ hu0 K e2.symm
  · obtain ⟨m1, h1⟩ := hdLB (o • f)
    obtain ⟨m2, h2⟩ := hdLB f
    have e1 : (⟨W.Q ^ K • w (o • f), hK (o • f)⟩ : ↥(W.N T)) = o • ⟨W.Q ^ K • w f, hK f⟩ :=
      Subtype.ext (by simp [osmul_comm W T])
    have e2 := hde (o • f)
    rw [e1, levN_osmul W T c ζ₀ o, hde f, ← smulS_smul h2] at e2
    exact div_unique (m := min m1 m2) (LB_mono h1 (min_le_left _ _))
      (LB_mono (LB_smul h2 _) (min_le_right _ _)) u₀ hu0 K e2.symm
end Formalism.MainNotions.N.Pv.LocalLengthBound
