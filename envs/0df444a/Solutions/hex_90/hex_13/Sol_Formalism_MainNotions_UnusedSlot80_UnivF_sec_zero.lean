-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.UnivF.sec_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:20:49.888417+00:00
-- url     : https://prove2.me/submissions/3af2ba93-8141-4752-a385-d20679469679

import Mathlib
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_32.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeMembershipPolynomialGamma
import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Definitions.hex_4f.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsobaricMultiplicityOne
import Definitions.hex_77.hex_09.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniversalGeneralOfRestriction
import Theorems.hex_ae.hex_87.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_frame_inv_poly2
import Theorems.hex_3b.hex_96.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_frame_indep
import Theorems.hex_01.hex_08.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_upi_D
import Theorems.hex_48.hex_f2.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_e2
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f7.hex_36.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_Pp_repr
import Theorems.hex_cd.hex_48.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_phi_trunc
import Theorems.hex_82.hex_96.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_yM_mem
import Theorems.hex_62.hex_6c.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_Ex_mono
import Theorems.hex_83.hex_ad.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_int_of_bd
import Theorems.hex_b6.hex_8e.Thm_Formalism_MainNotions_UnusedSlot80_SatW_dvd_of_UPi
import Theorems.hex_72.hex_4e.Thm_Formalism_MainNotions_UnusedSlot80_SatW_p_nzd_O
import Theorems.hex_ae.hex_fa.Thm_Formalism_MainNotions_UnusedSlot80_SatW_p_pow_cancel
import Theorems.hex_44.hex_b0.Thm_Formalism_MainNotions_UnusedSlot80_ToolsR_two_le
import Theorems.hex_91.hex_62.Thm_Formalism_MainNotions_UnusedSlot80_UnivC_uniformizer_mem_delta_invariants
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_78.hex_7d.Thm_Formalism_MainNotions_WachCoordinates_Br_letE_mul_self
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_a0.hex_ff.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ArcF_aeval_mem_A__a8d8613f7e9a
import Theorems.hex_e0.hex_21.Thm_P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers__A_pow_mem_A__f49f42c0b392
import Theorems.hex_91.hex_a9.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatPW_letE_mem_A__2af2124665f3
import Theorems.hex_8a.hex_97.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatW_mem_A__of_p_pow_667f548a2de6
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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.UnivF
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module TensorProduct Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.WachCoordinates.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.UnusedSlot80.UnivF
theorem _root_.solution [IsDomain O] (hinj : Function.Injective (algebraMap O LL))
    (hO2 : ∀ x : LL, 0 ≤ v x → ∃ o : O, algebraMap O LL o = x)
    (hR : Formalism.MainNotions.LiftingTheory.UniformizerRingClause W) (hTr : Formalism.MainNotions.LiftingTheory.coreTr W) (hH : Formalism.MainNotions.LiftingTheory.coreH W)
    (hCA : Formalism.MainNotions.LiftingTheory.CaseA W) (h5 : 5 ≤ PD.p) (A : ArcP n) (hA : A.OK) (c' : ZMod n) (e : ℕ)
    (hje : A.j ≤ e) (T : LocLat G Qp LL O) (hT : IsCrys PD T.ρ)
    (hmod : Formalism.MainNotions.DeltaInvariantLattices.wachModuleOverLetters W T W.π₀) (hq : IsUnit (algebraMap (LetA O n) W.EE W.q))
    {d : ℕ} (b : Fin d → W.DD T) (sol : Fin d → ℕ → Fin d → LL) (hb : IsHor W T c' b sol)
    {h : Fin d → W.EE} {a₀ : ZMod n} (ha₀ : c' + (e : ZMod n) = a₀)
    (hz : RepVV W T c' e (A.M PD.p) (abelian₂ W A a₀ e) b sol 0 h) :
    ∀ k, ∃ t ∈ W.AΔ, algebraMap (LetA O n) W.EE (letE a₀) *
      (algebraMap (LetA O n) W.EE (abelian₂ W A a₀ e) * h k) =
      algebraMap (LetA O n) W.EE (letE a₀ * (W.π₀ * abelian₂ W A a₀ e ^ 2) * t) := by
  subst ha₀
  set a' : ZMod n := c' + (e : ZMod n) with ha'
  set Λ := abelian₂ W A a' e with hΛ
  set D := W.π₀ * Λ ^ 2 with hDdef
  have hO := Formalism.MainNotions.UnusedSlot80.SatW.p_nzd_O W hinj
  have hl : 2 ≤ PD.p := PD.hp.two_le
  have hLe : (letE a' : LetA O n) ∈ W.AΔ := Formalism.MainNotions.UnusedSlot80.SatPW.letE_mem_AΔ W a'
  have hpA : ∀ t : ℕ, ((PD.p : ℕ) : LetA O n) ^ t ∈ W.AΔ := fun t => W.AΔ.pow_mem (W.AΔ.natCast_mem _) t
  obtain ⟨κ, κ', Hh, a, hHh, ha, hD⟩ := hz
  obtain ⟨y, hy, hyD⟩ := hD
  obtain ⟨β, hβ, hyβ⟩ := Formalism.MainNotions.UnusedSlot80.ArcF.Pp_repr W T c' e b hb.1 y hy
  choose yy hyy hHhy using hHh
  set Y : LetA O n := (W.φA ^ e) W.π₀ with hYdef
  have hY : Y ∈ W.AΔ := Formalism.MainNotions.UnusedSlot80.PhiPowers.φA_pow_mem_AΔ W (Formalism.MainNotions.UnusedSlot80.UnivC.uniformizer_mem_delta_invariants W) e
  let HY : Fin d → Fin d → LetA O n := fun k m =>
    ∑ r ∈ Finset.range (A.M PD.p), algebraMap O (LetA O n) (yy k r m) * Y ^ r
  have hφHh : ∀ k, ((W.φD T) ^ e) (Hh k) = ∑ m, HY k m • ((W.φD T) ^ e) (b m) := by
    intro k
    rw [hHhy k, Formalism.MainNotions.UnusedSlot80.ArcF.phi_trunc]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    exact Finset.sum_congr rfl fun r _ => mul_comm _ _

  have hS1 : lA W ^ κ' • ∑ k, a k • ((W.φD T) ^ e) (Hh k) =
      ∑ m, (lA W ^ κ' * ∑ k, a k * HY k m) • ((W.φD T) ^ e) (b m) := by
    simp only [hφHh, Finset.smul_sum, smul_smul, Finset.mul_sum, Finset.sum_smul]
    rw [Finset.sum_comm]
  have hS2 : D • y = ∑ m, (D * β m) • ((W.φD T) ^ e) (b m) := by
    rw [hyβ, Finset.smul_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [smul_smul]
  have hrel : ∑ m, (lA W ^ κ' * ∑ k, a k * HY k m + D * β m) • ((W.φD T) ^ e) (b m) = 0 := by
    simp only [add_smul, Finset.sum_add_distrib]
    rw [← hS1, ← hS2, ← hyD]
    simp only [smul_zero, zero_sub, smul_neg]
    abel
  have hm := frame_indep W T hT hCA.2.1 hmod hq c' b hb.1 e _ hrel
  rw [← ha'] at hm

  have hHc := hH hCA T hT c'
  have hH5 := hHc.2.2.2.2 d b hb.1 sol hb.2
  have h4 := hHc.2.2.2.1
  choose g' hg' using fun r k m => Formalism.MainNotions.UnusedSlot80.Relay2.int_of_bd W hO2 r (h4 r) _ (hH5.2 k m r)
  let κ₂ : ℕ := Formalism.MainNotions.UnusedSlot80.Relay2.Ex PD.p (A.M PD.p)
  let zz : ℕ → Fin d → Fin d → O := fun r k m =>
    ((PD.p : ℕ) : O) ^ (κ₂ - Formalism.MainNotions.UnusedSlot80.Relay2.Ex PD.p r) * g' r k m
  have hzz : ∀ r < A.M PD.p, ∀ k m, algebraMap O LL (zz r k m) = (PD.p : LL) ^ κ₂ *
      PowerSeries.coeff r ((Matrix.of fun m' k' => PowerSeries.mk fun r' => sol k' r' m' :
        Matrix (Fin d) (Fin d) (PowerSeries LL))⁻¹ k m) := by
    intro r hr k m
    have hle := Formalism.MainNotions.UnusedSlot80.Relay2.Ex_mono PD.p hl hr.le
    simp only [zz, map_mul, map_pow, map_natCast, hg']
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
  let GZ : Fin d → Fin d → LetA O n := fun k m =>
    ∑ r ∈ Finset.range (A.M PD.p), algebraMap O (LetA O n) (zz r k m) * Y ^ r
  have hGZ : ∀ k m, GZ k m ∈ W.AΔ := fun k m => W.AΔ.sum_mem fun r _ =>
    W.AΔ.mul_mem (W.AΔ.algebraMap_mem _) (W.AΔ.pow_mem hY r)
  obtain ⟨ν, hν, hYM⟩ := Formalism.MainNotions.UnusedSlot80.ArcF.yM_mem W hR hTr hCA h5 A hA a' e hje
  intro k0
  choose ρ hρ using fun k => frame_inv_poly2 PD.p hinj sol (fun k => (hb.2 k).2) (A.M PD.p) κ κ₂
    yy hyy zz hzz Y k0 k

  let N : ℕ := κ' + (κ + κ₂)
  let t0 : LetA O n := -(((PD.p : ℕ) : LetA O n) ^ κ' * ν * (∑ k, a k * Polynomial.aeval Y (ρ k)) *
    letE a' + (∑ m, GZ k0 m * β m) * letE a')
  have ht0 : t0 ∈ W.AΔ := by
    refine W.AΔ.neg_mem (W.AΔ.add_mem (W.AΔ.mul_mem (W.AΔ.mul_mem (W.AΔ.mul_mem (hpA _) hν)
      (W.AΔ.sum_mem fun k _ => W.AΔ.mul_mem (ha k).1
        (Formalism.MainNotions.UnusedSlot80.ArcF.aeval_mem_AΔ W hY _))) hLe)
      (W.AΔ.mul_mem (W.AΔ.sum_mem fun m _ => W.AΔ.mul_mem (hGZ k0 m) (hβ m)) hLe))
  have hkey : ((PD.p : ℕ) : LetA O n) ^ N * (a k0 * letE a') = D * t0 := by
    have e0 : ∑ m, GZ k0 m * ((lA W ^ κ' * ∑ k, a k * HY k m + D * β m) * letE a') = 0 := by
      simp [hm]
    have e1 : ∑ m, GZ k0 m * ((lA W ^ κ' * ∑ k, a k * HY k m + D * β m) * letE a') =
        lA W ^ κ' * (∑ k, a k * ∑ m, GZ k0 m * HY k m) * letE a' +
          D * (∑ m, GZ k0 m * β m) * letE a' := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_add, add_mul, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
        ring
      · refine Finset.sum_congr rfl fun m _ => ?_
        ring
    have e2 : ∑ k, a k * ∑ m, GZ k0 m * HY k m = ((PD.p : ℕ) : LetA O n) ^ (κ + κ₂) * a k0 +
        Y ^ A.M PD.p * ∑ k, a k * Polynomial.aeval Y (ρ k) := by
      have hρ' : ∀ k, ∑ m, GZ k0 m * HY k m = algebraMap O (LetA O n)
          (((PD.p : ℕ) : O) ^ (κ + κ₂) * if k0 = k then 1 else 0) +
          Y ^ A.M PD.p * Polynomial.aeval Y (ρ k) := fun k => hρ k
      simp only [hρ', mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single k0 (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
        simp only [map_mul, map_pow, map_natCast, ite_true, map_one, mul_one]
        ring
      · rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    rw [e1, e2, hYM] at e0
    simp only [t0, N]
    unfold lA at e0
    linear_combination e0
  obtain ⟨t', ht'⟩ := Formalism.MainNotions.UnusedSlot80.SatW.dvd_of_UPi hO (upi_D W hR A a' e) N t0 (a k0 * letE a') hkey
  have ht'Δ : t' ∈ W.AΔ := Formalism.MainNotions.UnusedSlot80.SatW.mem_AΔ_of_p_pow W hO N (ht' ▸ ht0)
  have heq : a k0 * letE a' = D * t' := by
    apply Formalism.MainNotions.UnusedSlot80.SatW.p_pow_cancel hO N
    rw [hkey, ht']
    ring
  refine ⟨letE a' * t', W.AΔ.mul_mem hLe ht'Δ, ?_⟩
  rw [(ha k0).2, ← map_mul]
  congr 1
  have hLL := letE_mul_self (O := O) a'
  linear_combination ((letE a' : LetA O n) ^ 2) * heq - (a k0) * ((letE a' : LetA O n) + 1) * hLL
end Formalism.MainNotions.UnusedSlot80.UnivF
