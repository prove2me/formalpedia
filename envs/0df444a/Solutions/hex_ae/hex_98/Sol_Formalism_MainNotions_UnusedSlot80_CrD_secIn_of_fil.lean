-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.CrD.secIn_of_fil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:44:50.534378+00:00
-- url     : https://prove2.me/submissions/b00f4f94-e95e-49fe-87a0-0f3054e297b0

import Definitions.hex_83.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineFiltrationAntitone
import Definitions.hex_ae.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoeffAlgMul
import Theorems.hex_76.hex_34.Thm_Formalism_MainNotions_UnusedSlot80_CrD_coeff_alg_mul
import Theorems.hex_71.hex_38.Thm_P2M_Formalism_MainNotions_UnusedSlot80_CrD_dv_smul__24901f5d08e2
import Theorems.hex_48.hex_f2.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_e2
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_96.hex_c8.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_p_ne_zero
import Theorems.hex_44.hex_6e.Thm_Formalism_MainNotions_UnusedSlot80_CrA_adapted
import Theorems.hex_90.hex_25.Thm_Formalism_MainNotions_UnusedSlot80_CrD_X_pow_dvd_of_unit
import Theorems.hex_53.hex_3d.Thm_Formalism_MainNotions_UnusedSlot80_CrD_cc_lev_piLamUp
import Theorems.hex_e5.hex_9d.Thm_Formalism_MainNotions_UnusedSlot80_CrD_crystalline_filtration_antitone
import Theorems.hex_de.hex_99.Thm_Formalism_MainNotions_UnusedSlot80_CrD_dvL_apply
import Theorems.hex_87.hex_31.Thm_Formalism_MainNotions_UnusedSlot80_CrD_exists_lpow_fin
import Theorems.hex_36.hex_68.Thm_Formalism_MainNotions_UnusedSlot80_CrD_lamUp_eq
import Theorems.hex_60.hex_bf.Thm_Formalism_MainNotions_UnusedSlot80_DivLevR_divLev_of
import Theorems.hex_88.hex_ab.Thm_Formalism_MainNotions_UnusedSlot80_DivLevR_letE_idem
import Theorems.hex_c6.hex_9e.Thm_Formalism_MainNotions_UnusedSlot80_LevC_dvO_filLow
import Theorems.hex_fa.hex_dc.Thm_Formalism_MainNotions_UnusedSlot80_LevC_ps_unitE
import Theorems.hex_61.hex_33.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_pow
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_84.hex_4c.Thm_Formalism_MainNotions_WachCoordinates_Br_Inv1_pow
import Theorems.hex_f6.hex_4c.Thm_Formalism_MainNotions_WachCoordinates_Br_not_isUnit_p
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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.CrD
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.ArcLiftingSetup PowerSeries TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
variable [IsDomain O] [NeZero n] [IsAdicComplete (Ideal.span {((PD.p : ℕ) : O)}) O]
namespace Formalism.MainNotions.UnusedSlot80.CrD
theorem _root_.solution (C : Formalism.MainNotions.UnusedSlot80.LevC.Ctx W) (A : ArcP n) (hA : A.OK) (c' : ZMod n)
    (hc' : c' ∈ A.cuts) (T : LocLat G Qp LL O) (hT : Win W A T) {d : ℕ} (b : Fin d → W.DD T)
    (hb : Formalism.MainNotions.LiftingTheory.IsFrameΔ W T c' b) (e : ℕ) (ζ : LL) (hζ : IsPrimitiveRoot ζ PD.p)
    (f : Fin d → W.EE) (u : Fin d → LetA O n) (hu : ∀ m, u m ∈ W.AΔ)
    (hf : ∀ m, algebraMap (LetA O n) W.EE (ps W 0 ^ A.Hs (c' + ((e + 1 : ℕ) : ZMod n)) (e + 1) 0) * f m =
      algebraMap (LetA O n) W.EE (letE (c' + ((e + 1 : ℕ) : ZMod n)) *
        (W.π₀ * Formalism.MainNotions.UnusedSlot80.LevC.LamUp W A c' e) * u m))
    (hfil : ∀ j : ℕ, (j : ℤ) < 2 * (A.Hs (c' + ((e + 1 : ℕ) : ZMod n)) (e + 1) 0 : ℤ) →
      dv W T (e + 1) b (fun m => coeff j (W.lev (c' + ((e + 1 : ℕ) : ZMod n)) ζ
        (W.π₀ * Formalism.MainNotions.UnusedSlot80.LevC.LamUp W A c' e * u m))) ∈
        FilS W T (c' + ((e + 1 : ℕ) : ZMod n)) 0
          ((A.Hs (c' + ((e + 1 : ℕ) : ZMod n)) (e + 1) 0 : ℤ) - j)) :
    ∃ κ : ℕ, SecIn W (c' + ((e + 1 : ℕ) : ZMod n)) (e + 1)
      (condNN W T (c' + ((e + 1 : ℕ) : ZMod n)) (e + 1) b) fun m => lE W κ * f m := by
  set a : ZMod n := c' + ((e + 1 : ℕ) : ZMod n) with ha
  set H : ℕ := A.Hs a (e + 1) 0 with hH
  set LU := Formalism.MainNotions.UnusedSlot80.LevC.LamUp W A c' e with hLU
  have hinj := C.hinj
  have hp : (PD.p : LL) ≠ 0 := Formalism.MainNotions.UnusedSlot80.ArcF.p_ne_zero W

  let Gf : ℤ → Submodule LL (Fin d → LL) := fun w => (FilS W T a 0 w).comap (dvL W T (e + 1) b)
  have hGa : Antitone Gf := fun _ _ h => Submodule.comap_mono (crystalline_filtration_antitone W T a h)
  have hlow : ∀ c₀ : Fin d → O, dvO W T (e + 1) b c₀ ∈ FilS W T a 0 (-(H : ℤ)) := fun c₀ =>
    Formalism.MainNotions.UnusedSlot80.LevC.dvO_filLow W C.hbij A hA c' hc' T hT b hb (e + 1) 0 (by omega) c₀
  have hGtop : Gf (-(H : ℤ)) = ⊤ := by
    rw [eq_top_iff]
    intro c _
    show dv W T (e + 1) b c ∈ FilS W T a 0 (-(H : ℤ))
    have hc : c = ∑ m, c m • (Pi.single m (1 : LL) : Fin d → LL) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    rw [hc, ← dvL_apply, map_sum]
    refine Submodule.sum_mem _ fun m _ => ?_
    rw [map_smul, dvL_apply]
    refine Submodule.smul_mem _ _ ?_
    have h1 := hlow (Pi.single m 1)
    have h2 : dvO W T (e + 1) b (Pi.single m 1) = dv W T (e + 1) b (Pi.single m 1) := by
      unfold dvO; congr 1; funext k; by_cases hk : k = m
      · subst hk; simp
      · simp [Pi.single_apply, hk]
    rwa [h2] at h1
  obtain ⟨I, P, Q, h, hPQ, hPG, hlev, hvan⟩ :=
    Formalism.MainNotions.UnusedSlot80.CrA.adapted Gf hGa (-(H : ℤ)) (H : ℤ) (by omega) hGtop
  obtain ⟨κ1, hP1⟩ := exists_lpow_fin W.v_l C.hO2 (fun im : Fin I × Fin d => P im.1 im.2)
  obtain ⟨κ2, hQ1⟩ := exists_lpow_fin W.v_l C.hO2 (fun im : Fin I × Fin d => Q im.1 im.2)
  choose P' hP' using hP1
  choose Q' hQ' using hQ1

  let k : Fin I → ℕ := fun i => ((H : ℤ) - h i).toNat
  let Vp : Fin I → LetA O n := fun i => ∑ m, algebraMap O (LetA O n) (Q' (i, m)) * u m
  let g : Fin I → W.EE := fun i => ∑ m, algebraMap O W.EE (Q' (i, m)) * f m
  let c₀ : Fin I → Fin d → O := fun i m => P' (i, m)
  let α : Fin I → ℕ → ℤ := fun i s => if s = 0 then (k i : ℤ) - H else (A.Hs a (e + 1) s : ℤ)
  have hVpA : ∀ i, Vp i ∈ W.AΔ := fun i =>
    Subalgebra.sum_mem _ fun m _ => Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (hu m)

  have hvan' : ∀ i, ∀ j < k i, coeff j (W.lev a ζ (Vp i)) = 0 := by
    intro i
    apply X_pow_dvd_of_unit (cc_lev_piLamUp W C.hR A c' e a ζ hζ)
    intro j hj
    have hjH : (j : ℤ) < (H : ℤ) - h i := Int.lt_toNat.mp hj
    have hk2 : (j : ℤ) < 2 * (H : ℤ) := by
      have := (hlev i).1
      omega
    have hmem : (fun m => coeff j (W.lev a ζ (W.π₀ * LU * u m))) ∈ Gf ((H : ℤ) - j) := hfil j hk2
    have hz := hvan ((H : ℤ) - j) (by omega) _ hmem i (by omega)
    rw [← map_mul]
    have e1 : W.π₀ * LU * Vp i = ∑ m, algebraMap O (LetA O n) (Q' (i, m)) * (W.π₀ * LU * u m) := by
      simp only [Vp, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    have e2 : ∀ m, coeff j (W.lev a ζ (algebraMap O (LetA O n) (Q' (i, m)) * (W.π₀ * LU * u m))) =
        (PD.p : LL) ^ κ2 * (Q i m * coeff j (W.lev a ζ (W.π₀ * LU * u m))) := by
      intro m
      rw [map_mul, AlgHom.commutes, coeff_alg_mul, hQ']
      ring
    rw [e1, map_sum, map_sum, Finset.sum_congr rfl (fun m _ => e2 m), ← Finset.mul_sum, hz, mul_zero]

  have hdiv : ∀ i, ∃ h' ∈ W.AΔ, letE a * Vp i = ps W 0 ^ k i * h' := fun i =>
    Formalism.MainNotions.UnusedSlot80.DivLevR.divLev_of (W := W) C.hR (not_isUnit_p W C.hV) C.hinj a ζ hζ (Vp i) (hVpA i)
      (k i) (hvan' i)
  choose h' hh'A hh' using hdiv

  have hgV : ∀ i, algebraMap (LetA O n) W.EE (ps W 0 ^ H) * g i =
      algebraMap (LetA O n) W.EE (letE a * (W.π₀ * LU) * Vp i) := by
    intro i
    simp only [g, Vp, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [IsScalarTower.algebraMap_apply O (LetA O n) W.EE, mul_left_comm, hf m, ← map_mul]
    congr 1; ring
  have hunit : IsUnit (algebraMap (LetA O n) W.EE (ps W 0)) := Formalism.MainNotions.UnusedSlot80.LevC.ps_unitE W C.hR 0
  refine ⟨κ1 + κ2, I, g, c₀, α, fun i => ⟨?_, ?_⟩, fun m => ?_⟩
  ·
    have hnum : ∏ s ∈ Finset.range (e + 1), ps W s ^ (α i s).toNat =
        LU * ps W 0 ^ ((k i : ℤ) - H).toNat := by
      rw [Finset.prod_range_succ', hLU, lamUp_eq]
      congr 1
      all_goals (try (refine Finset.prod_congr rfl fun s _ => ?_; simp only [α, if_neg (Nat.succ_ne_zero s), Int.toNat_natCast]))
    have hden : ∏ s ∈ Finset.range (e + 1), ps W s ^ (-(α i s)).toNat =
        ps W 0 ^ ((H : ℤ) - k i).toNat := by
      rw [Finset.prod_range_succ']
      have h1 : ∏ s ∈ Finset.range e, ps W (s + 1) ^ (-(α i (s + 1))).toNat = 1 :=
        Finset.prod_eq_one fun s _ => by
          simp only [α, if_neg (Nat.succ_ne_zero s)]
          rw [Int.toNat_eq_zero.2 (by omega), pow_zero]
      rw [h1, one_mul]
      simp only [α, if_pos rfl, neg_sub]
    refine ⟨W.π₀ * h' i, W.AΔ.mul_mem C.hR.1 (hh'A i), ?_⟩
    rw [hnum, hden]
    have hk : ((H : ℤ) - k i).toNat + k i = H + ((k i : ℤ) - H).toNat := by omega
    have hl2 : letE a * Vp i = letE a * (ps W 0 ^ k i * h' i) := by
      rw [← hh' i, ← mul_assoc, Formalism.MainNotions.UnusedSlot80.DivLevR.letE_idem]
    apply (hunit.pow (k i)).mul_left_cancel
    rw [← map_pow, ← mul_assoc, ← map_mul, ← pow_add, add_comm, hk, pow_add, map_mul, mul_comm
      (algebraMap (LetA O n) W.EE (ps W 0 ^ H)), mul_assoc, hgV i, ← map_mul, ← map_mul]
    congr 1
    have e3 : letE a * (W.π₀ * LU) * Vp i = (W.π₀ * LU) * (letE a * Vp i) := by ring
    rw [e3, hl2]
    ring
  ·
    intro s hs
    rcases Nat.eq_zero_or_pos s with rfl | hs1
    · have e1 : -(α i 0) = (H : ℤ) - k i := by simp only [α, if_pos rfl]; ring
      rw [e1]
      have e2 : dvO W T (e + 1) b (c₀ i) = ((PD.p : LL) ^ κ1) • dv W T (e + 1) b (P i) := by
        unfold dvO
        rw [← dv_smul']
        congr 1; funext m; simp [c₀, hP', smul_eq_mul]
      rw [e2]
      refine Submodule.smul_mem _ _ (crystalline_filtration_antitone W T a ?_ (hPG i))
      have := (hlev i).1
      show (H : ℤ) - ((H : ℤ) - h i).toNat ≤ h i
      omega
    · have e1 : α i s = (A.Hs a (e + 1) s : ℤ) := by simp only [α, if_neg (by omega : s ≠ 0)]
      rw [e1]
      exact Formalism.MainNotions.UnusedSlot80.LevC.dvO_filLow W C.hbij A hA c' hc' T hT b hb (e + 1) s hs (c₀ i)
  ·
    have hδ : ∀ m', ∑ i, Q' (i, m') * P' (i, m) =
        if m = m' then ((PD.p : ℕ) : O) ^ (κ1 + κ2) else 0 := by
      intro m'
      apply hinj
      have h1 := congrFun (hPQ (Pi.single m' 1)) m
      have h2 : ∀ i, ∑ m'', Q i m'' * (Pi.single m' (1 : LL) : Fin d → LL) m'' = Q i m' := by
        intro i; simp [Pi.single_apply]
      simp only [h2, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
      rw [map_sum]
      simp_rw [map_mul, hQ', hP']
      have h3 : ∑ i, (PD.p : LL) ^ κ2 * Q i m' * ((PD.p : LL) ^ κ1 * P i m) =
          (PD.p : LL) ^ (κ1 + κ2) * ∑ i, Q i m' * P i m := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [h3, ← h1]
      by_cases hmm : m = m'
      · subst hmm; simp
      · simp [hmm, Pi.single_apply, Ne.symm hmm]
    show lE W (κ1 + κ2) * f m = ∑ i, g i * algebraMap O W.EE (c₀ i m)
    simp only [g, c₀, Finset.sum_mul]
    rw [Finset.sum_comm]
    have h4 : ∀ m', ∑ i, algebraMap O W.EE (Q' (i, m')) * f m' * algebraMap O W.EE (P' (i, m)) =
        f m' * algebraMap O W.EE (∑ i, Q' (i, m') * P' (i, m)) := by
      intro m'
      rw [map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul]; ring
    simp_rw [h4, hδ]
    rw [Finset.sum_eq_single m]
    · simp [lE, mul_comm]
    · intro m' _ hm'; simp [Ne.symm hm']
    · intro h0; exact absurd (Finset.mem_univ m) h0
end Formalism.MainNotions.UnusedSlot80.CrD
