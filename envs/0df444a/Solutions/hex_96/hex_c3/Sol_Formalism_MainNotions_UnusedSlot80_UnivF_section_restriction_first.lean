-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.UnivF.section_restriction_first
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:03:21.847357+00:00
-- url     : https://prove2.me/submissions/58332629-551c-492b-8c11-7e3f32b919d5

import Mathlib
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_32.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeMembershipPolynomialGamma
import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Definitions.hex_4f.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsobaricMultiplicityOne
import Definitions.hex_77.hex_09.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniversalGeneralOfRestriction
import Theorems.hex_84.hex_81.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_lA_mem
import Theorems.hex_07.hex_00.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_repVV_smul
import Theorems.hex_e6.hex_ce.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_repVV_sub
import Theorems.hex_d5.hex_77.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_lam_mem
import Theorems.hex_90.hex_13.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_sec_zero
import Theorems.hex_0e.hex_fc.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_letter_of_inFr
import Theorems.hex_f9.hex_72.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_coord_zero
import Theorems.hex_d6.hex_24.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_mmDen_eq
import Theorems.hex_50.hex_90.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_inId_bound
import Theorems.hex_fa.hex_5f.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_qQ_def
import Theorems.hex_f4.hex_cb.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_lam_split
import Theorems.hex_85.hex_a2.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_prod_mem
import Theorems.hex_2b.hex_57.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_unit_prod
import Theorems.hex_56.hex_41.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_cancel_unit
import Theorems.hex_f1.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_sat_frac
import Theorems.hex_83.hex_41.Thm_Formalism_ExponentWindows_TwoDown_lam_split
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
import Theorems.hex_18.hex_4b.Thm_Formalism_MainNotions_UnusedSlot80_KL_lA_mem
import Theorems.hex_27.hex_c7.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_lA_mem
import Theorems.hex_d4.hex_9a.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_add_p
import Theorems.hex_0c.hex_87.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_mul
import Theorems.hex_1a.hex_55.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_unit
import Theorems.hex_21.hex_b0.Thm_Formalism_MainNotions_UnusedSlot80_SatW_isUnit_EE_of_UPi
import Theorems.hex_44.hex_e1.Thm_Formalism_MainNotions_UnusedSlot80_SatW_ring_clauses
import Theorems.hex_91.hex_62.Thm_Formalism_MainNotions_UnusedSlot80_UnivC_uniformizer_mem_delta_invariants
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_70.hex_b2.Thm_Formalism_MainNotions_WachCoordinates_Br_Inv1_mul
import Theorems.hex_78.hex_7d.Thm_Formalism_MainNotions_WachCoordinates_Br_letE_mul_self
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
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
local notation "ιE" => algebraMap (LetA O n) W.EE
namespace Formalism.MainNotions.UnusedSlot80.UnivF
theorem _root_.solution [IsDomain O] [Fintype (K →ₐ[Qp] LL)] (hinj : Function.Injective (algebraMap O LL))
    (hO2 : ∀ x : LL, 0 ≤ v x → ∃ o : O, algebraMap O LL o = x) (hArc : ArcCore W)
    (hR : Formalism.MainNotions.DeltaInvariantLattices.wachRingRelations W 1 (PD.p - 1) W.π₀
      (fun _ => Polynomial.X + Polynomial.C ((PD.p : ℕ) : O)))
    (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9W W) (hH : Formalism.MainNotions.LiftingTheory.coreH W)
    (A : ArcP n) (m : ℕ) (T₂ : LocLat G Qp LL O) (c : ZMod n)
    (hsit : Formalism.MainNotions.UnusedSlot80.UnivC.Situ PD W A m T₂ c) (d : ℕ) (b : Fin d → W.DD T₂)
    (sol : Fin d → ℕ → Fin d → LL) (Rst : Finset (Fin d))
    (hFO : Formalism.MainNotions.UnusedSlot80.UnivC.FrameOK W A m T₂ c b sol Rst) (w : W.DD T₂)
    (hwPole : PoleOK W A T₂ c b sol w) (f : Fin d → W.EE)
    (hfF : ∀ k, InFr W c 1 (abelian₂ W A c (A.len c)) (f k))
    (hfR : RepVV W T₂ (c - ((A.len c : ℕ) : ZMod n)) (A.len c) (A.M PD.p) (abelian₂ W A c (A.len c)) b sol
      (lA W ^ A.σ PD.p • w) f) :
    ∀ k ∉ Rst, InFr W c 1 (mmDen W A c) (f k) := by
  obtain ⟨hCA, h5, hA, hT, hlow, hc⟩ := hsit
  have hjL : A.j ≤ A.len c := hA.2.2.2.1 c hc
  have hcrys : IsCrys PD T₂.ρ := hT.1
  have hTr : Formalism.MainNotions.LiftingTheory.coreTr W := Formalism.MainNotions.LiftingTheory.coreTr_of W (fun _ => hR) hO2
  have hcc : c - ((A.len c : ℕ) : ZMod n) + ((A.len c : ℕ) : ZMod n) = c := sub_add_cancel _ _
  have hAC := (hArc hCA h5 A hA c hc (A.len c) hjL le_rfl).2 T₂ hT
  simp only [hcc] at hAC
  obtain ⟨-, -, -, hF⟩ := hAC
  obtain ⟨⟨hLI, -⟩, -⟩ := hF d b sol hFO.1
  obtain ⟨κ, fp, hfpR, hfpS⟩ := hwPole
  have h1 := repVV_smul W hfpR (W.AΔ.pow_mem (lA_mem W) (A.σ PD.p))
  have h2 := repVV_smul W hfR (W.AΔ.pow_mem (lA_mem W) κ)
  have h3 := repVV_sub W hinj h2 h1
  rw [smul_comm (lA W ^ κ) (lA W ^ A.σ PD.p) w, sub_self] at h3
  have hq : IsUnit (ιE W.q) := by
    obtain ⟨h3', -⟩ := Formalism.MainNotions.UnusedSlot80.SatW.ring_clauses W hR
    obtain ⟨u, hu⟩ := hR.2.2.2.2.1
    rw [hu, Formalism.MainNotions.UnusedSlot80.SatW.Eat_π₀]
    exact Formalism.MainNotions.UnusedSlot80.SatW.isUnit_EE_of_UPi W ((Formalism.MainNotions.UnusedSlot80.SatW.UPi.unit _ u).mul
      (Formalism.MainNotions.UnusedSlot80.SatW.UPi_π₀ W h3').add_p)
  have hmod := (Formalism.MainNotions.LiftingTheory.frame_p9A W h9 hCA T₂ hcrys).2
  have hz := sec_zero W hinj hO2 hR hTr hH hCA h5 A hA _ (A.len c) hjL T₂ hcrys hmod hq b sol
    hFO.1 hcc h3
  obtain ⟨I, g, c₀, α, hgi, hfpk⟩ := hfpS
  intro k hk
  obtain ⟨t, ht, hkt⟩ := hz k

  have hterm : ∀ i, ∃ z ∈ W.AΔ, ιE (mmDen W A c) * (g i * algebraMap O W.EE (c₀ i k)) =
      ιE (letE c * z) := by
    intro i
    by_cases hc0 : c₀ i k = 0
    · exact ⟨0, W.AΔ.zero_mem, by simp [hc0]⟩
    · have hb : ∀ s < A.len c, -((eMM A (A.ty (c - (s : ZMod n))) : ℕ) : ℤ) ≤ α i s := by
        intro s hs
        have hp := (hgi i).2 s hs
        rcases hty : A.ty (c - (s : ZMod n)) with _ | bs | bs
        · simp only [hty] at hp; simpa [eMM] using hp
        · simp only [hty] at hp; simp only [eMM]; push_cast; linarith
        · simp only [hty] at hp
          rcases hp with hp | hp
          · simp only [eMM]; push_cast; linarith
          · exact absurd (coord_zero W T₂ (A.len c) b hLI hinj Rst (c₀ i)
              (hFO.2.2.2 s hs bs hty hp) k hk) hc0
      obtain ⟨z, hzm, hgz⟩ := inId_bound W c (A.len c) (α i) (fun s => eMM A (A.ty (c - (s : ZMod n))))
        hb (hgi i).1
      refine ⟨(∏ s ∈ Finset.range (A.len c), ps W s ^ (α i s + (eMM A (A.ty (c - (s : ZMod n))) : ℤ)).toNat)
        * z * algebraMap O (LetA O n) (c₀ i k), W.AΔ.mul_mem (W.AΔ.mul_mem (prod_mem W _ _) hzm)
          (W.AΔ.algebraMap_mem _), ?_⟩
      rw [mmDen_eq, ← mul_assoc, hgz, IsScalarTower.algebraMap_apply O (LetA O n) W.EE, ← map_mul]
      congr 1
      ring
  choose zz hzzm hzz using hterm
  have hfpm : ιE (mmDen W A c) * fp k = ιE (letE c) * ιE (∑ i, zz i) := by
    rw [hfpk k, Finset.mul_sum, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hzz i, map_mul]
  have hL := letter_of_inFr W hR A c (A.len c) (hfF k)
  have hLQ' : ιE (abelian₂ W A c (A.len c)) = ιE (qQ W A c) * ιE (mmDen W A c) := by
    rw [lam_split W A hA c hc, map_mul]
  have hLL' : ιE (letE c) * ιE (letE c) = ιE (letE c) := by rw [← map_mul, letE_mul_self]
  simp only [Pi.sub_apply, map_mul, map_pow] at hkt
  unfold lA at hkt
  have hzm : ((PD.p : ℕ) : LetA O n) ^ A.σ PD.p * (∑ i, zz i) + W.π₀ * abelian₂ W A c (A.len c) *
      mmDen W A c * t ∈ W.AΔ :=
    W.AΔ.add_mem (W.AΔ.mul_mem (W.AΔ.pow_mem (W.AΔ.natCast_mem _) _) (W.AΔ.sum_mem fun i _ => hzzm i))
      (W.AΔ.mul_mem (W.AΔ.mul_mem (W.AΔ.mul_mem (Formalism.MainNotions.UnusedSlot80.UnivC.uniformizer_mem_delta_invariants W)
        (lam_mem W A c (A.len c))) (by rw [mmDen_eq]; exact prod_mem W _ _)) ht)
  have hEq : ιE ((PD.p : ℕ) : LetA O n) ^ κ * (ιE (mmDen W A c) * f k) =
      ιE (letE c * (∏ s ∈ Finset.range (A.len c), ps W s ^ (0 : ℕ)) *
        (((PD.p : ℕ) : LetA O n) ^ A.σ PD.p * (∑ i, zz i) + W.π₀ * abelian₂ W A c (A.len c) *
          mmDen W A c * t)) := by
    apply cancel_unit W (unit_prod W hR (A.len c)
      (fun s => A.Hs c (A.len c) s - eMM A (A.ty (c - (s : ZMod n)))))
    rw [← qQ_def]
    simp only [pow_zero, Finset.prod_const_one, mul_one, map_mul, map_add, map_pow]
    linear_combination (-(ιE ((PD.p : ℕ) : LetA O n)) ^ κ * f k +
        ιE (letE c) * ιE ((PD.p : ℕ) : LetA O n) ^ A.σ PD.p * fp k +
        ιE (letE c) * ιE W.π₀ * ιE (abelian₂ W A c (A.len c)) * ιE t) * hLQ' -
      ιE ((PD.p : ℕ) : LetA O n) ^ κ * ιE (abelian₂ W A c (A.len c)) * hL + hkt +
      ιE (qQ W A c) * ιE ((PD.p : ℕ) : LetA O n) ^ A.σ PD.p * ιE (∑ i, zz i) * hLL' +
      ιE (letE c) * ιE (qQ W A c) * ιE ((PD.p : ℕ) : LetA O n) ^ A.σ PD.p * hfpm
  obtain ⟨Z', hZ', hZe⟩ := sat_frac W hinj hR A hA c hc (fun _ => 0) (hfF k) κ hzm hEq
  refine ⟨Z', hZ', ?_⟩
  simpa using hZe
end Formalism.MainNotions.UnusedSlot80.UnivF
