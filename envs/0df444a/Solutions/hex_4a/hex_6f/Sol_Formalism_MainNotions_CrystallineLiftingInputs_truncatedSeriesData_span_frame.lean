-- Prove2me | solution 1 for Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData.span_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:38:30.295885+00:00
-- url     : https://prove2.me/submissions/288c9d23-66c4-433c-aa0b-ee468353eb20

import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Definitions.hex_71.hex_85.Def_Formalism_SharpRestriction_LevelLetterCocycles_CompleteOfPow
import Definitions.hex_70.hex_3d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntegerSpanGenerators
import Definitions.hex_3e.hex_62.Def_Formalism_SharpRestriction_LevelLetterCocycles_HermFlagUnipotentAnisotropicVectorSubMem
import Theorems.hex_7e.hex_57.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_l_ne
import Theorems.hex_b8.hex_cb.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_s_mem__b8cb39
import Theorems.hex_8f.hex_6d.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_rem_mem
import Theorems.hex_79.hex_e8.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_f_mem
import Theorems.hex_a7.hex_2f.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_g_mem
import Theorems.hex_d2.hex_81.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_sat
import Theorems.hex_ac.hex_e5.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_HM_inv
import Theorems.hex_9c.hex_95.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_poly_cong
import Theorems.hex_4e.hex_7b.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_ser_hor
import Theorems.hex_aa.hex_3c.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_InI_of
import Theorems.hex_7e.hex_d3.Thm_P2M_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_aeval_mem_A__ddce3e41588a
import Theorems.hex_d8.hex_0e.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_phiK
import Theorems.hex_b3.hex_2e.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_zterm
import Theorems.hex_19.hex_ff.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_zs_rel
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_8f.hex_6e.Thm_Formalism_KernelCokernelLengths_TorsionKernelSumLemmas_single
import Theorems.hex_00.hex_89.Thm_Formalism_MainNotions_LiftingTheory_frame_p9A
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_62.hex_6c.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_Ex_mono
import Theorems.hex_ab.hex_3d.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_Pp_gen
import Theorems.hex_b6.hex_16.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_frame_exists
import Theorems.hex_9a.hex_0f.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_inMultiple_of_mem
import Theorems.hex_e9.hex_8f.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_inMultiple_sub
import Theorems.hex_83.hex_ad.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_int_of_bd
import Theorems.hex_ef.hex_18.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_lsmul_eq
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_e0.hex_21.Thm_P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers__A_pow_mem_A__f49f42c0b392
import Theorems.hex_b5.hex_56.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InN_i_zero_9fd084a92673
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
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_cuts
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_ell
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.UnusedSlot80.Relay2
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
theorem _root_.solution [NeZero n] [IsDomain O] (hinj : Function.Injective (algebraMap O LL))
    (hO2 : ∀ x : LL, 0 ≤ v x → ∃ o : O, algebraMap O LL o = x) (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9W W)
    (hH : Formalism.MainNotions.LiftingTheory.coreH W) (hR : Formalism.MainNotions.LiftingTheory.lifta_Ring W) (hsp : Formalism.MainNotions.ArcLiftingSetup.SATPcore W)
    (hA : Formalism.MainNotions.LiftingTheory.CaseA W)
    (h2 : ∀ j r : ℕ, ∃ u ∈ W.AΔ, ∃ u' ∈ W.AΔ, u * u' = 1 ∧
      ((W.φA ^ j) W.π₀) ^ r = u * W.π₀ ^ r * ∏ k ∈ Finset.range j, Formalism.MainNotions.LiftingTheory.pk W k ^ ((PD.p - 1) * r))
    (T : LocLat G Qp LL O) (hT : IsCrys PD T.ρ) (i : ZMod n) {j M X σ : ℕ} (hj : 1 ≤ j)
    (r s : ℕ → LetA O n)
    (hrs : ∀ y, Formalism.MainNotions.CrystallineLiftingInputs.IsRem W j M X y (r y) ∧
      ((PD.p : ℕ) : LetA O n) ^ Formalism.MainNotions.CrystallineLiftingInputs.eY PD.p y * s y = ((PD.p : ℕ) : LetA O n) ^ σ * r y) :
    ∃ (d : ℕ) (b : Fin d → W.DD T), Formalism.MainNotions.LiftingTheory.IsFrameΔ W T i b ∧ ∀ m, ∃ p' ∈ Formalism.MainNotions.ArcLiftingSetup.Pp W T i j,
      ((PD.p : ℕ) : O) ^ (2 * σ) • ((W.φD T) ^ j) (b m) - Formalism.MainNotions.CrystallineLiftingInputs.fMX W M X • p' ∈
        Zspan W T i j M X σ := by
  have hl : 2 ≤ PD.p := PD.hp.two_le
  set K0 := max M X + 1 with hK0
  set E := Formalism.MainNotions.CrystallineLiftingInputs.eY PD.p K0
  set L : LetA O n := ((PD.p : ℕ) : LetA O n)
  set f := Formalism.MainNotions.CrystallineLiftingInputs.fMX W M X
  set Φ := (W.φA ^ j) W.π₀
  have hπ := hR.πΔ
  have hΦ : Φ ∈ W.AΔ := Formalism.MainNotions.UnusedSlot80.PhiPowers.φA_pow_mem_AΔ W hπ j
  have hLA : ∀ t, L ^ t ∈ W.AΔ := fun t => W.AΔ.pow_mem (W.AΔ.natCast_mem _) _
  obtain ⟨d, b, hb⟩ := frame_exists W T i (Formalism.MainNotions.LiftingTheory.frame_p9A W h9 hA T hT).2
  have esol := fun k : Fin d => ((hH hA T hT i).2.2.1 d b hb 0 ⟨0, InNΔi_zero W T i, (smul_zero _).symm⟩
    (Pi.single k 1)).1
  choose sol hsol hsol0 using esol
  have hs0 : ∀ k, sol k 0 = Pi.single k 1 := by
    intro k; funext m; rw [hsol0]
    by_cases h : m = k
    · subst h; simp
    · simp [h]
  have hbd := (hH hA T hT i).2.2.2.2 d b hb sol (fun k => ⟨hsol k, hs0 k⟩)
  have hHH := HM_inv sol hs0
  have h4 := (hH hA T hT i).2.2.2.1
  have esh : ∀ k y m', ∃ o : O, algebraMap O LL o = (PD.p : LL) ^ Ex PD.p y * sol k y m' :=
    fun k y m' => int_of_bd W hO2 y (h4 y) _ (hbd.1 k y m')
  choose sh hsh using esh
  have eiv : ∀ k m y, ∃ o : O, algebraMap O LL o =
      (PD.p : LL) ^ Ex PD.p y * PowerSeries.coeff y ((HM sol)⁻¹ k m) :=
    fun k m y => int_of_bd W hO2 y (h4 y) _ (hbd.2 k m y)
  choose iv hiv using eiv
  have hsh0 : ∀ k, sh k 0 = Pi.single k 1 := by
    intro k; funext m; apply hinj
    rw [hsh, hs0]
    by_cases h : m = k
    · subst h; simp [Ex]
    · simp [h]

  set zs : Fin d → W.DD T := fun k => ((PD.p : ℕ) : O) ^ σ • ((W.φD T) ^ j) (b k) -
    ∑ y ∈ Finset.range K0, s y • ((W.φD T) ^ j) (cH W T b (sh k) y)
  have hzs : ∀ k, zs k ∈ Zspan W T i j M X σ := fun k => Submodule.subset_span
    ⟨b k, (hb.1 k).1.1, InI_of W h9 hA T hT i (hb.1 k),
      cH W T b (sh k), r, s, ser_hor W hinj hl T i hb k (hsol k) (hs0 k) (sh k) (hsh k), hrs, rfl⟩
  have hsA : ∀ y, s y ∈ W.AΔ := fun y => s_mem W (l_ne W) (rem_mem W hπ (hrs y).1) (hrs y).2
  set Z : Fin d → Fin d → LetA O n := fun k m' => ∑ y ∈ Finset.range K0, s y * algebraMap O (LetA O n) (sh k y m')
  set Z' : Fin d → Fin d → LetA O n := fun k m => ∑ y ∈ Finset.range K0, s y * algebraMap O (LetA O n) (iv k m y)
  have hZA : ∀ k m', Z k m' ∈ W.AΔ := fun k m' =>
    W.AΔ.sum_mem fun y _ => W.AΔ.mul_mem (hsA y) (W.AΔ.algebraMap_mem _)
  have hZ'A : ∀ k m, Z' k m ∈ W.AΔ := fun k m =>
    W.AΔ.sum_mem fun y _ => W.AΔ.mul_mem (hsA y) (W.AΔ.algebraMap_mem _)
  have hrel : ∀ k, zs k = (L ^ σ - s 0) • ((W.φD T) ^ j) (b k) + ∑ m', Z k m' • ((W.φD T) ^ j) (b m') :=
    fun k => zs_rel W T b k j K0 σ s (sh k) (hsh0 k) (by omega)
  obtain ⟨g0, hg0A, hg0⟩ := g_mem W hR (hrs 0).1
  have hs00 : L ^ σ - s 0 = f * (L ^ σ * g0) := by
    have h0 := (hrs 0).2
    simp only [Formalism.MainNotions.CrystallineLiftingInputs.eY, Nat.cast_zero, zero_mul, zero_div, Nat.ceil_zero, pow_zero, one_mul] at h0
    rw [pow_zero] at hg0
    rw [h0]
    linear_combination (L ^ σ) * hg0

  have eg := fun y => g_mem W hR (hrs y).1
  choose g hgA hg using eg
  have hEy : ∀ y ∈ Finset.range K0, Ex PD.p y ≤ E := fun y hy =>
    Ex_mono PD.p hl (le_of_lt (Finset.mem_range.1 hy))
  set P : Fin d → Fin d → LetA O n := fun k m' => ∑ y ∈ Finset.range K0,
    algebraMap O (LetA O n) (((PD.p : ℕ) : O) ^ (E - Ex PD.p y) * sh k y m') * Φ ^ y
  set P' : Fin d → Fin d → LetA O n := fun k m => ∑ y ∈ Finset.range K0,
    algebraMap O (LetA O n) (((PD.p : ℕ) : O) ^ (E - Ex PD.p y) * iv k m y) * Φ ^ y
  set U : Fin d → Fin d → LetA O n := fun k m' => ∑ y ∈ Finset.range K0,
    L ^ (E - Ex PD.p y) * L ^ σ * g y * algebraMap O (LetA O n) (sh k y m')
  set U' : Fin d → Fin d → LetA O n := fun k m => ∑ y ∈ Finset.range K0,
    L ^ (E - Ex PD.p y) * L ^ σ * g y * algebraMap O (LetA O n) (iv k m y)
  have hZ : ∀ k m', L ^ E * Z k m' = L ^ σ * P k m' - f * U k m' := by
    intro k m'
    simp only [Z, P, U, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [zterm L f (Φ ^ y) (r y) (s y) (g y) _ (hEy y hy) (hrs y).2 (show Φ ^ y - r y = f * g y from hg y),
      map_mul, map_pow, map_natCast]
  have hZ' : ∀ k m, L ^ E * Z' k m = L ^ σ * P' k m - f * U' k m := by
    intro k m
    simp only [Z', P', U', Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [zterm L f (Φ ^ y) (r y) (s y) (g y) _ (hEy y hy) (hrs y).2 (show Φ ^ y - r y = f * g y from hg y),
      map_mul, map_pow, map_natCast]
  have hPA : ∀ k m', P k m' ∈ W.AΔ := fun k m' =>
    W.AΔ.sum_mem fun y _ => W.AΔ.mul_mem (W.AΔ.algebraMap_mem _) (W.AΔ.pow_mem hΦ _)
  have hP'A : ∀ k m, P' k m ∈ W.AΔ := fun k m =>
    W.AΔ.sum_mem fun y _ => W.AΔ.mul_mem (W.AΔ.algebraMap_mem _) (W.AΔ.pow_mem hΦ _)
  have hUA : ∀ k m', U k m' ∈ W.AΔ := fun k m' => W.AΔ.sum_mem fun y _ =>
    W.AΔ.mul_mem (W.AΔ.mul_mem (W.AΔ.mul_mem (hLA _) (hLA _)) (hgA y)) (W.AΔ.algebraMap_mem _)
  have hU'A : ∀ k m, U' k m ∈ W.AΔ := fun k m => W.AΔ.sum_mem fun y _ =>
    W.AΔ.mul_mem (W.AΔ.mul_mem (W.AΔ.mul_mem (hLA _) (hLA _)) (hgA y)) (W.AΔ.algebraMap_mem _)
  obtain ⟨eK, heKA, heK⟩ := phiK W hπ h2 hj M X
  have hcong : ∀ m m', ∃ β ∈ W.AΔ, L ^ (2 * E) * ((if m' = m then L ^ (2 * σ) else 0) -
      ∑ k, Z' k m * Z k m') = f * β := by
    intro m m'
    obtain ⟨R0, hR0⟩ := poly_cong hinj PD.p K0 E sol hHH (fun y k m => ((PD.p : ℕ) : O) ^ (E - Ex PD.p y) * iv k m y)
      (fun y k m' => ((PD.p : ℕ) : O) ^ (E - Ex PD.p y) * sh k y m')
      (fun y hy k m => by
        rw [map_mul, map_pow, map_natCast, hiv, ← mul_assoc, ← pow_add,
          Nat.sub_add_cancel (hEy y (Finset.mem_range.2 hy))])
      (fun y hy k m' => by
        rw [map_mul, map_pow, map_natCast, hsh, ← mul_assoc, ← pow_add,
          Nat.sub_add_cancel (hEy y (Finset.mem_range.2 hy))])
      Φ m m'
    have hR0' : ∑ k, P k m' * P' k m = (if m' = m then L ^ (2 * E) else 0) +
        f * (eK * Polynomial.aeval Φ R0) := by
      have heK' : Φ ^ K0 = f * eK := heK
      rw [hR0, heK', mul_assoc]
      congr 1
      split_ifs <;> simp [L]
    have hsum : L ^ (2 * E) * ∑ k, Z' k m * Z k m' = L ^ (2 * σ) * ∑ k, P k m' * P' k m -
        f * ∑ k, (L ^ σ * P' k m * U k m' + L ^ σ * U' k m * P k m' - f * U' k m * U k m') := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      linear_combination (L ^ E * Z k m') * hZ' k m + (L ^ σ * P' k m - f * U' k m) * hZ k m'
    refine ⟨-(L ^ (2 * σ) * (eK * Polynomial.aeval Φ R0)) +
        ∑ k, (L ^ σ * P' k m * U k m' + L ^ σ * U' k m * P k m' - f * U' k m * U k m'), ?_, ?_⟩
    · refine W.AΔ.add_mem (W.AΔ.neg_mem (W.AΔ.mul_mem (hLA _) (W.AΔ.mul_mem heKA (aeval_mem_AΔ W R0 hΦ))))
        (W.AΔ.sum_mem fun k _ => W.AΔ.sub_mem (W.AΔ.add_mem
          (W.AΔ.mul_mem (W.AΔ.mul_mem (hLA _) (hP'A k m)) (hUA k m'))
          (W.AΔ.mul_mem (W.AΔ.mul_mem (hLA _) (hU'A k m)) (hPA k m')))
          (W.AΔ.mul_mem (W.AΔ.mul_mem (f_mem W hπ M X) (hU'A k m)) (hUA k m')))
    · rw [mul_sub, hsum, hR0']
      split_ifs
      · ring
      · ring
  refine ⟨d, b, hb, fun m => ?_⟩

  set D : Fin d → LetA O n := fun m' => (if m' = m then L ^ (2 * σ) else 0) - ∑ k, Z' k m * Z k m'
  have hDA : ∀ m', D m' ∈ W.AΔ := fun m' => W.AΔ.sub_mem (by split_ifs; exact hLA _; exact W.AΔ.zero_mem)
    (W.AΔ.sum_mem fun k _ => W.AΔ.mul_mem (hZ'A k m) (hZA k m'))
  set W1 := ∑ m', D m' • ((W.φD T) ^ j) (b m')
  have hW1 : W1 ∈ Formalism.MainNotions.ArcLiftingSetup.Pp W T i j :=
    (Formalism.MainNotions.ArcLiftingSetup.Pp W T i j).sum_mem fun m' _ => Pp_gen W T i j (hDA m') (hb.1 m')
  have hW1f : Formalism.MainNotions.ArcLiftingSetup.InFP W T i j f W1 := by
    refine sat W hsp hA T hT i j M X hW1 (2 * E) ?_
    choose β hβA hβ using hcong m
    refine ⟨∑ m', β m' • ((W.φD T) ^ j) (b m'),
      (Formalism.MainNotions.ArcLiftingSetup.Pp W T i j).sum_mem fun m' _ => Pp_gen W T i j (hβA m') (hb.1 m'), ?_⟩
    rw [lsmul_eq, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [smul_smul, smul_smul]
    congr 1
    exact hβ m'
  set G0 := ∑ k, (Z' k m * (L ^ σ * g0)) • ((W.φD T) ^ j) (b k)
  have hG0 : G0 ∈ Formalism.MainNotions.ArcLiftingSetup.Pp W T i j := (Formalism.MainNotions.ArcLiftingSetup.Pp W T i j).sum_mem fun k _ =>
    Pp_gen W T i j (W.AΔ.mul_mem (hZ'A k m) (W.AΔ.mul_mem (hLA _) hg0A)) (hb.1 k)
  have hV : ((PD.p : ℕ) : O) ^ (2 * σ) • ((W.φD T) ^ j) (b m) - ∑ k, Z' k m • zs k = W1 - f • G0 := by
    have e1 : ((PD.p : ℕ) : O) ^ (2 * σ) • ((W.φD T) ^ j) (b m) =
        ∑ m', (if m' = m then L ^ (2 * σ) else 0) • ((W.φD T) ^ j) (b m') := by
      rw [lsmul_eq]
      simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rfl
    have e2 : ∑ k, Z' k m • zs k = f • G0 + ∑ m', (∑ k, Z' k m * Z k m') • ((W.φD T) ^ j) (b m') := by
      simp only [hrel, smul_add, Finset.sum_add_distrib, hs00, G0, Finset.smul_sum, smul_smul, Finset.sum_smul]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_
        congr 1; ring
      · rw [Finset.sum_comm]
    rw [e1, e2]
    simp only [W1, D, sub_smul, Finset.sum_sub_distrib]
    abel
  obtain ⟨p', hp', hVp⟩ := inMultiple_sub W T i j f hW1f (inMultiple_of_mem W T i j f hG0)
  refine ⟨p', hp', ?_⟩
  have : ((PD.p : ℕ) : O) ^ (2 * σ) • ((W.φD T) ^ j) (b m) - f • p' = ∑ k, Z' k m • zs k := by
    rw [← hVp, ← hV]; abel
  rw [this]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hzs k)
end Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
