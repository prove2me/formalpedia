-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.UnivF.univSec_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:21:30.541068+00:00
-- url     : https://prove2.me/submissions/bb9bf318-fbc1-46dd-8d6d-9a4fcc8f0f9f

import Mathlib
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_32.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeMembershipPolynomialGamma
import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Definitions.hex_4f.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsobaricMultiplicityOne
import Definitions.hex_77.hex_09.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniversalGeneralOfRestriction
import Theorems.hex_07.hex_00.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_repVV_smul
import Theorems.hex_e6.hex_ce.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_repVV_sub
import Theorems.hex_52.hex_fb.Thm_P2M_Formalism_MainNotions_UnusedSlot80_UnivF_repVV___ec0b8dfd78ec
import Theorems.hex_c0.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_lam_unit
import Theorems.hex_92.hex_40.Thm_P2M_Formalism_MainNotions_UnusedSlot80_UnivF_lam___8772b922594e
import Theorems.hex_f9.hex_2d.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_jj_lam
import Theorems.hex_90.hex_13.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_sec_zero
import Theorems.hex_c7.hex_c5.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_inNL_lam
import Theorems.hex_0e.hex_fc.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_letter_of_inFr
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_40.hex_61.Thm_Formalism_MainNotions_LiftingTheory_coreTr_of
import Theorems.hex_00.hex_89.Thm_Formalism_MainNotions_LiftingTheory_frame_p9A
import Theorems.hex_52.hex_d8.Thm_Formalism_MainNotions_LocalSituation_TBeAt_len
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d4.hex_9a.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_add_p
import Theorems.hex_0c.hex_87.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_mul
import Theorems.hex_1a.hex_55.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_unit
import Theorems.hex_21.hex_b0.Thm_Formalism_MainNotions_UnusedSlot80_SatW_isUnit_EE_of_UPi
import Theorems.hex_44.hex_e1.Thm_Formalism_MainNotions_UnusedSlot80_SatW_ring_clauses
import Theorems.hex_f6.hex_6a.Thm_Formalism_MainNotions_UnusedSlot80_UnivC_inNL_add
import Theorems.hex_91.hex_62.Thm_Formalism_MainNotions_UnusedSlot80_UnivC_uniformizer_mem_delta_invariants
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_70.hex_b2.Thm_Formalism_MainNotions_WachCoordinates_Br_Inv1_mul
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_d0.hex_6e.Thm_P2M_Formalism_MainNotions_LiftingTheory_frame__A_letE_7f4f26d01b36
import Theorems.hex_32.hex_53.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2___lsmul_4ceb4910f2ae
import Theorems.hex_4d.hex_5b.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatW_Eat____f9f0fd1a668c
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
open Module Submodule
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.UnivF
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module TensorProduct Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.WachCoordinates.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable {PD : PeriodData G Qp K₀ K B BdR} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.UnusedSlot80.UnivF
theorem _root_.solution [IsDomain O] [Fintype (K →ₐ[Qp] LL)] (hinj : Function.Injective (algebraMap O LL))
    (hO2 : ∀ x : LL, 0 ≤ v x → ∃ o : O, algebraMap O LL o = x) (hArc : ArcCore W)
    (hR : Formalism.MainNotions.DeltaInvariantLattices.wachRingRelations W 1 (PD.p - 1) W.π₀
      (fun _ => Polynomial.X + Polynomial.C ((PD.p : ℕ) : O)))
    (hS : Formalism.MainNotions.UnusedSlot80.KL.PsStable W)
    (hP : ∀ g : W.Gam, ∃ u ∈ W.AΔ, W.γA g W.π₀ = W.π₀ * u) (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9W W)
    (hH : Formalism.MainNotions.LiftingTheory.coreH W) (hRest : SecRestCore PD W) :
    Formalism.MainNotions.UnusedSlot80.UnivC.UnivSecCore PD W := by
  intro A m T₂ c hsit d b sol Rst hFO w hwI hwP hwPole
  obtain ⟨hCA, h5, hA, hT, hlow, hc⟩ := hsit
  have hjL : A.j ≤ A.len c := hA.2.2.2.1 c hc
  have hπ := Formalism.MainNotions.UnusedSlot80.UnivC.uniformizer_mem_delta_invariants W
  have hcrys : IsCrys PD T₂.ρ := hT.1
  have hTr : Formalism.MainNotions.LiftingTheory.coreTr W := Formalism.MainNotions.LiftingTheory.coreTr_of W (fun _ => hR) hO2
  have hcc : c - ((A.len c : ℕ) : ZMod n) + ((A.len c : ℕ) : ZMod n) = c := sub_add_cancel _ _
  have hAC := (hArc hCA h5 A hA c hc (A.len c) hjL le_rfl).2 T₂ hT
  simp only [hcc] at hAC
  obtain ⟨-, -, -, hF⟩ := hAC
  have hhor := hFO.1
  obtain ⟨-, hsec, -, hNsec, -, -, -⟩ := hF d b sol hhor
  obtain ⟨f, hfF, hfR⟩ := hsec w hwP

  have hinv : InvNL W T₂ c (A.len c) (abelian₂ W A c (A.len c)) b f := by
    obtain ⟨-, -, y₀, hy₀N, hy₀c, hγw⟩ := hwI
    have hyN : InFNc W T₂ c 1 y₀ := ⟨y₀, hy₀N, hy₀c, (one_smul _ _).symm⟩
    obtain ⟨g, hgNL, hgR⟩ := hNsec y₀ hyN
    obtain ⟨w₁, hw₁, w', hw', hww, hγΛ⟩ := lam_γ W hS A c (A.len c)
    obtain ⟨u0, hu0, hγπ⟩ := hP W.gam
    have hπΛ : ∃ t, W.γA W.gam (W.π₀ * abelian₂ W A c (A.len c) ^ 2) =
        t * (W.π₀ * abelian₂ W A c (A.len c) ^ 2) ∧ t ∈ W.AΔ :=
      ⟨u0 * w₁ ^ 2, by rw [map_mul, map_pow, hγπ, hγΛ]; ring,
        W.AΔ.mul_mem hu0 (W.AΔ.pow_mem hw₁ _)⟩
    have hJJ : ∀ x', Formalism.MainNotions.LiftingTheory.InNΔi W T₂ (c - ((A.len c : ℕ) : ZMod n)) x' →
        InFP W T₂ (c - ((A.len c : ℕ) : ZMod n)) (A.len c) (W.π₀ * abelian₂ W A c (A.len c) ^ 2)
          (((W.φD T₂) ^ A.len c) (W.π₀ ^ A.M PD.p • x')) :=
      fun x' hx' => jj_lam W hR h5 A hA c (A.len c) T₂ _ hx'
    have hsol : ∀ k, Formalism.MainNotions.LiftingTheory.IsSol W T₂ (c - ((A.len c : ℕ) : ZMod n)) b 0 (sol k) :=
      fun k => (hhor.2 k).1
    have hγ := repVV_γ W hsol hJJ hw₁ hw' hww hγΛ hπΛ hfR
    have hπy := repVV_smul W hgR hπ
    have hz := repVV_sub W hinj (repVV_sub W hinj hγ hfR) hπy
    have h0 : W.γ T₂ (lA W ^ A.σ PD.p • w) - lA W ^ A.σ PD.p • w -
        W.π₀ • (lA W ^ A.σ PD.p • y₀) = 0 := by
      rw [Relay2.γ_lsmul, ← smul_sub, hγw, smul_comm, sub_self]
    rw [h0] at hz
    have hq : IsUnit (algebraMap (LetA O n) W.EE W.q) := by
      obtain ⟨h3, -⟩ := Formalism.MainNotions.UnusedSlot80.SatW.ring_clauses W hR
      obtain ⟨w, hw⟩ := hR.2.2.2.2.1
      rw [hw, Formalism.MainNotions.UnusedSlot80.SatW.Eat_π₀]
      exact Formalism.MainNotions.UnusedSlot80.SatW.isUnit_EE_of_UPi W ((Formalism.MainNotions.UnusedSlot80.SatW.UPi.unit _ w).mul
        (Formalism.MainNotions.UnusedSlot80.SatW.UPi_π₀ W h3).add_p)
    have hmod := (Formalism.MainNotions.LiftingTheory.frame_p9A W h9 hCA T₂ hcrys).2
    have hz0 := sec_zero W hinj hO2 hR hTr hH hCA h5 A hA (c - ((A.len c : ℕ) : ZMod n)) (A.len c) hjL
      T₂ hcrys hmod hq b sol hhor hcc hz
    choose t ht hzt using hz0
    obtain ⟨U, hU⟩ := lam_unit W hR A c (A.len c)
    let g' : Fin d → W.EE := fun k =>
      algebraMap (LetA O n) W.EE (letE c * abelian₂ W A c (A.len c) * t k)
    have hg'NL := inNL_lam W A hA c hc T₂ hT hCA b (fun m => hhor.1.1 m) t ht
    refine ⟨g + g', Formalism.MainNotions.UnusedSlot80.UnivC.inNL_add W T₂ A c (A.len c) b hgNL hg'NL, fun k => ?_⟩

    have hLf := letter_of_inFr W hR A c (A.len c) (hfF k)
    have hLg := letter_of_inFr W hR A c (A.len c) (hgNL.1 k)
    have hLγ : algebraMap (LetA O n) W.EE (letE c) * W.γE W.gam (f k) = W.γE W.gam (f k) := by
      have := congrArg (W.γE W.gam) hLf
      rw [map_mul, W.γE_ext] at this
      rw [← this]
      congr 2
      exact (Formalism.MainNotions.LiftingTheory.frame_γA_letE W W.gam c).symm
    have hk := hzt k
    simp only [Pi.sub_apply] at hk
    have hLh : algebraMap (LetA O n) W.EE (letE c) *
        (algebraMap (LetA O n) W.EE (abelian₂ W A c (A.len c)) *
          (W.γE W.gam (f k) - f k - algebraMap (LetA O n) W.EE W.π₀ * g k)) =
        algebraMap (LetA O n) W.EE (abelian₂ W A c (A.len c)) *
          (W.γE W.gam (f k) - f k - algebraMap (LetA O n) W.EE W.π₀ * g k) := by
      have e1 : algebraMap (LetA O n) W.EE (letE c) *
          (W.γE W.gam (f k) - f k - algebraMap (LetA O n) W.EE W.π₀ * g k) =
          W.γE W.gam (f k) - f k - algebraMap (LetA O n) W.EE W.π₀ * g k := by
        rw [mul_sub, mul_sub, hLγ, hLf, mul_left_comm, hLg]
      rw [mul_left_comm, e1]
    rw [hLh] at hk
    have hcan : (U : W.EE) * (W.γE W.gam (f k) - f k) =
        (U : W.EE) * (algebraMap (LetA O n) W.EE W.π₀ * (g + g') k) := by
      rw [hU]
      simp only [Pi.add_apply, g']
      have : algebraMap (LetA O n) W.EE (abelian₂ W A c (A.len c)) * (W.γE W.gam (f k) - f k) =
          algebraMap (LetA O n) W.EE (abelian₂ W A c (A.len c)) *
            (W.γE W.gam (f k) - f k - algebraMap (LetA O n) W.EE W.π₀ * g k) +
          algebraMap (LetA O n) W.EE (abelian₂ W A c (A.len c)) *
            (algebraMap (LetA O n) W.EE W.π₀ * g k) := by ring
      rw [this, hk]
      simp only [map_mul, map_pow]
      ring
    have := congrArg (fun z => ((U⁻¹ : W.EEˣ) : W.EE) * z) hcan
    simpa [← mul_assoc] using this
  exact ⟨f, hfF, hfR, hRest A m T₂ c ⟨hCA, h5, hA, hT, hlow, hc⟩ d b sol Rst hFO w hwI hwP hwPole
    f hfF hfR hinv, hinv⟩
end Formalism.MainNotions.UnusedSlot80.UnivF
