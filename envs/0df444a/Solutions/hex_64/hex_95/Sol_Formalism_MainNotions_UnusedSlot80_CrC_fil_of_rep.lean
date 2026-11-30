-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.CrC.fil_of_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:36:16.344881+00:00
-- url     : https://prove2.me/submissions/f81eb8ef-71b6-4cea-b3e6-dc9681742011

import Definitions.hex_62.hex_2a.Def_Formalism_SharpRestriction_LevelLetterCocycles_VanishOfXU
import Definitions.hex_2b.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowerZeroEqQ
import Theorems.hex_1f.hex_ee.Thm_P2M_Formalism_MainNotions_UnusedSlot80_CrC__D_smulA__23446fd21a52
import Theorems.hex_14.hex_c6.Thm_Formalism_MainNotions_UnusedSlot80_CrC_lA_eq
import Theorems.hex_7e.hex_71.Thm_Formalism_MainNotions_UnusedSlot80_CrC_frobenius_power_zero_eq_q
import Theorems.hex_a7.hex_c9.Thm_Formalism_CL_CSharpG_key
import Theorems.hex_8e.hex_24.Thm_Formalism_CL_key
import Theorems.hex_48.hex_f2.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_e2
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_71.hex_20.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_Dg_smulS
import Theorems.hex_51.hex_a5.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_LB_mono
import Theorems.hex_41.hex_54.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_LB_smulS
import Theorems.hex_5e.hex_e1.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_LB_sub
import Theorems.hex_dc.hex_dc.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_smulS_mul
import Theorems.hex_0f.hex_d2.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_smulS_sub
import Theorems.hex_39.hex_96.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_lev_q_simple
import Theorems.hex_d2.hex_ac.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PStep_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_3e.hex_b5.Thm_Formalism_MainNotions_UnusedSlot80_ArcC_arc_up
import Theorems.hex_96.hex_c8.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_p_ne_zero
import Theorems.hex_5e.hex_6b.Thm_Formalism_MainNotions_UnusedSlot80_CrC_LB_delta
import Theorems.hex_5f.hex_4c.Thm_Formalism_MainNotions_UnusedSlot80_CrC_LB_fsum
import Theorems.hex_1f.hex_3e.Thm_Formalism_MainNotions_UnusedSlot80_CrC_smulS_delta
import Theorems.hex_fd.hex_37.Thm_Formalism_MainNotions_UnusedSlot80_CrC_smulS_fsum
import Theorems.hex_d3.hex_8c.Thm_Formalism_MainNotions_UnusedSlot80_CrC_smulS_shift
import Theorems.hex_7a.hex_de.Thm_Formalism_MainNotions_UnusedSlot80_CrC_vanish_of_XU
import Theorems.hex_53.hex_3d.Thm_Formalism_MainNotions_UnusedSlot80_CrD_cc_lev_piLamUp
import Theorems.hex_76.hex_34.Thm_Formalism_MainNotions_UnusedSlot80_CrD_coeff_alg_mul
import Theorems.hex_e5.hex_9d.Thm_Formalism_MainNotions_UnusedSlot80_CrD_crystalline_filtration_antitone
import Theorems.hex_fa.hex_44.Thm_Formalism_MainNotions_UnusedSlot80_DivLevR_lev_letE_mul
import Theorems.hex_89.hex_6f.Thm_Formalism_MainNotions_UnusedSlot80_DivLevR_lev_qP_X
import Theorems.hex_ca.hex_e5.Thm_Formalism_MainNotions_UnusedSlot80_LevC_lam_succ
import Theorems.hex_d3.hex_60.Thm_Formalism_MainNotions_UnusedSlot80_LevE_hor_mem
import Theorems.hex_24.hex_92.Thm_Formalism_MainNotions_UnusedSlot80_LevE_levB_smul
import Theorems.hex_94.hex_29.Thm_Formalism_MainNotions_UnusedSlot80_LevE_smulS_congr_lt
import Theorems.hex_e0.hex_cd.Thm_Formalism_MainNotions_UnusedSlot80_PhiPowers_pow_apply_succ
import Theorems.hex_ab.hex_3d.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_Pp_gen
import Theorems.hex_64.hex_6b.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_Pp_ind
import Theorems.hex_25.hex_52.Thm_Formalism_MainNotions_UnusedSlot80_ToolsR_eat_qP
import Theorems.hex_44.hex_b0.Thm_Formalism_MainNotions_UnusedSlot80_ToolsR_two_le
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_fe.hex_3e.Thm_P2M_Formalism_MainNotions_UnusedSlot80_LevR_mem_of_map__V_6a02f97ad8fd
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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.CrC
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.ArcLiftingSetup PowerSeries TensorProduct
  Formalism.MainNotions.N.Pv.LocalLengthBound.Ser
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
    (levB : ∀ T : LocLat G Qp LL O, ZMod n → LL → ↥(W.N T) →+ (ℤ → T.V ⊗[Qp] B))
variable [IsDomain O] [NeZero n]
namespace Formalism.MainNotions.UnusedSlot80.CrC
theorem _root_.solution (C : Formalism.MainNotions.UnusedSlot80.LevC.Ctx W) (Ti : Formalism.MainNotions.UnusedSlot80.LevE.Comparison₂ W levB)
    (E1 : Formalism.MainNotions.UnusedSlot80.LevE.ExpFrame0 W levB) (E2 : Formalism.MainNotions.UnusedSlot80.LevE.ExpNoNeg0 W levB)
    (h4 : Formalism.MainNotions.WachCoordinates.LevelMapHodgeFiltration W) (A : ArcP n) (hA : A.OK) (c' : ZMod n) (hc' : c' ∈ A.cuts)
    (T : LocLat G Qp LL O) (hT : Win W A T) {d : ℕ} (b : Fin d → W.DD T) (sol : Fin d → ℕ → Fin d → LL)
    (hb : IsHor W T c' b sol) (e : ℕ) (ζ : LL) (hζ : IsPrimitiveRoot ζ PD.p)
    (x : W.DD T) (k : ℕ) (f : Fin d → W.EE) (u : Fin d → LetA O n)
    (hf : ∀ m, algebraMap (LetA O n) W.EE (ps W 0 ^ A.Hs (c' + ((e + 1 : ℕ) : ZMod n)) (e + 1) 0) * f m =
      algebraMap (LetA O n) W.EE (letE (c' + ((e + 1 : ℕ) : ZMod n)) *
        (W.π₀ * Formalism.MainNotions.UnusedSlot80.LevC.LamUp W A c' e) * u m))
    (hr : RepVV W T c' (e + 1) (A.M PD.p) (abelian₂ W A (c' + ((e + 1 : ℕ) : ZMod n)) (e + 1)) b sol
      (lA W ^ k • x) f)
    (hx : InFNc W T (c' + ((e + 1 : ℕ) : ZMod n)) 1 x) :
    ∀ j : ℕ, (j : ℤ) < 2 * (A.Hs (c' + ((e + 1 : ℕ) : ZMod n)) (e + 1) 0 : ℤ) →
      dv W T (e + 1) b (fun m => coeff j (W.lev (c' + ((e + 1 : ℕ) : ZMod n)) ζ
        (W.π₀ * Formalism.MainNotions.UnusedSlot80.LevC.LamUp W A c' e * u m))) ∈
        FilS W T (c' + ((e + 1 : ℕ) : ZMod n)) 0
          ((A.Hs (c' + ((e + 1 : ℕ) : ZMod n)) (e + 1) 0 : ℤ) - j) := by
  set a : ZMod n := c' + ((e + 1 : ℕ) : ZMod n) with ha
  set H : ℕ := A.Hs a (e + 1) 0 with hH
  set LU := Formalism.MainNotions.UnusedSlot80.LevC.LamUp W A c' e with hLU
  set Λe := abelian₂ W A (c' + (e : ZMod n)) e with hΛe
  have hp : (PD.p : LL) ≠ 0 := Formalism.MainNotions.UnusedSlot80.ArcF.p_ne_zero W
  obtain ⟨κ, κ', Hh, a', hHh, ha', hP⟩ := hr
  obtain ⟨y, hyP, hyeq⟩ := hP
  obtain ⟨x0, hx0, -, hxx⟩ := hx
  have hxN : x ∈ W.N T := by rw [hxx, one_smul]; exact hx0.1
  have hΛ : abelian₂ W A a (e + 1) = ps W 0 ^ H * LU := Formalism.MainNotions.UnusedSlot80.LevC.lam_succ W A c' e
  let U : Fin d → LetA O n := fun m => letE a * (W.π₀ * LU) * u m
  have ha'U : ∀ m, a' m = LU * U m := by
    intro m
    apply W.EE_inj
    rw [← (ha' m).2, hΛ, map_mul, map_mul, mul_comm (algebraMap (LetA O n) W.EE (ps W 0 ^ H)), mul_assoc,
      hf m]
  obtain ⟨w, hw⟩ := C.hR.2.2.2.2.1
  rw [Formalism.MainNotions.UnusedSlot80.ToolsR.eat_qP] at hw
  have hq : W.q = (w : LetA O n) * ps W 0 := by rw [hw, frobenius_power_zero_eq_q]
  have hφ : ∀ z, W.φD T (Λe • ((W.φD T) ^ e) z) = LU • ((W.φD T) ^ (e + 1)) z := by
    intro z
    rw [φD_smulA', Formalism.MainNotions.UnusedSlot80.PhiPowers.pow_apply_succ]
    rfl
  have hZmem : ∀ z, Formalism.MainNotions.LiftingTheory.InNΔi W T c' z → W.q ^ H • W.φD T (Λe • ((W.φD T) ^ e) z) ∈ W.N T := by
    intro z hz
    have hin := Formalism.MainNotions.UnusedSlot80.ArcC.arc_up W C.hs C.hR C.h5 A hA c' hc' (e + 1) T hT
      (((W.φD T) ^ (e + 1)) z) (by simpa using Formalism.MainNotions.UnusedSlot80.Relay2.Pp_gen W T c' (e + 1) W.AΔ.one_mem hz)
    obtain ⟨y1, hy1, -, hy1e⟩ := hin
    have e1 : W.q ^ H • W.φD T (Λe • ((W.φD T) ^ e) z) =
        ((w : LetA O n) ^ H) • (abelian₂ W A a (e + 1) • ((W.φD T) ^ (e + 1)) z) := by
      rw [hφ, hq, hΛ, smul_smul, smul_smul, mul_pow]; congr 1; ring
    rw [e1, hy1e, one_smul]
    exact (W.N T).smul_mem _ hy1.1
  set μ : LetA O n := W.q ^ H * LU with hμ
  have hμφ : ∀ z, μ • ((W.φD T) ^ (e + 1)) z = W.q ^ H • W.φD T (Λe • ((W.φD T) ^ e) z) := by
    intro z; rw [hφ, hμ, smul_smul]

  have hPy : ∀ z ∈ Pp W T c' (e + 1), ∃ hN : μ • z ∈ W.N T, ∀ r : ℤ, r < H →
      levB T a ζ ⟨μ • z, hN⟩ r = 0 := by
    refine Formalism.MainNotions.UnusedSlot80.Relay2.Pp_ind W T c' (e + 1) _ ?_ ?_ ?_ ?_
    · refine ⟨by rw [smul_zero]; exact (W.N T).zero_mem, fun r _ => ?_⟩
      have : (⟨μ • (0 : W.DD T), by rw [smul_zero]; exact (W.N T).zero_mem⟩ : ↥(W.N T)) = 0 :=
        Subtype.ext (by simp)
      rw [this, map_zero]; rfl
    · rintro x1 y1 ⟨h1, v1⟩ ⟨h2, v2⟩
      refine ⟨by rw [smul_add]; exact (W.N T).add_mem h1 h2, fun r hr => ?_⟩
      have : (⟨μ • (x1 + y1), by rw [smul_add]; exact (W.N T).add_mem h1 h2⟩ : ↥(W.N T)) =
          ⟨μ • x1, h1⟩ + ⟨μ • y1, h2⟩ := Subtype.ext (by simp [smul_add])
      rw [this, map_add, Pi.add_apply, v1 r hr, v2 r hr, add_zero]
    · rintro x1 ⟨h1, v1⟩
      refine ⟨by rw [smul_neg]; exact (W.N T).neg_mem h1, fun r hr => ?_⟩
      have : (⟨μ • (-x1), by rw [smul_neg]; exact (W.N T).neg_mem h1⟩ : ↥(W.N T)) =
          -⟨μ • x1, h1⟩ := Subtype.ext (by simp [smul_neg])
      rw [this, map_neg, Pi.neg_apply, v1 r hr, neg_zero]
    · intro a0 ha0 z hz
      have hZ := hZmem z hz
      have e1 : μ • (a0 • ((W.φD T) ^ (e + 1)) z) = a0 • (W.q ^ H • W.φD T (Λe • ((W.φD T) ^ e) z)) := by
        rw [← hμφ, smul_comm]
      have hN : μ • (a0 • ((W.φD T) ^ (e + 1)) z) ∈ W.N T := by rw [e1]; exact (W.N T).smul_mem _ hZ
      refine ⟨hN, fun r hr => ?_⟩
      have e2 : (⟨μ • (a0 • ((W.φD T) ^ (e + 1)) z), hN⟩ : ↥(W.N T)) = a0 • ⟨_, hZ⟩ :=
        Subtype.ext e1
      rw [e2, Formalism.MainNotions.UnusedSlot80.LevE.levB_smul W levB Ti.hEq Ti.hsupp]
      have hLB : LB (H : ℤ) (levB T a ζ ⟨_, hZ⟩) := fun r' hr' =>
        E2 A hA c' hc' T hT e ζ hζ z hz H hZ r' hr'
      exact LB_smulS hLB _ r hr
  have hHhN : ∀ m, Formalism.MainNotions.LiftingTheory.InNΔi W T c' (Hh m) := fun m =>
    Formalism.MainNotions.UnusedSlot80.LevE.hor_mem (W := W) T c' b hb.1 sol C.hR.1 (A.M PD.p) κ m (hHh m)
  have hZ : ∀ m, W.q ^ H • W.φD T (Λe • ((W.φD T) ^ e) (Hh m)) ∈ W.N T := fun m => hZmem _ (hHhN m)
  obtain ⟨hYN, hYv⟩ := hPy y hyP

  have key : (μ * LU * (lA W ^ (κ' + κ + k) * ps W 0 ^ H)) • (⟨x, hxN⟩ : ↥(W.N T)) =
      ∑ m, (lA W ^ κ' * LU * U m) • (⟨_, hZ m⟩ : ↥(W.N T)) +
        (W.π₀ * abelian₂ W A a (e + 1) ^ 2) • (⟨μ • y, hYN⟩ : ↥(W.N T)) := by
    apply Subtype.ext
    simp only [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sum]
    simp_rw [← hμφ]
    have hsum : ∑ m, (lA W ^ κ' * LU * U m) • (μ • ((W.φD T) ^ (e + 1)) (Hh m)) =
        (lA W ^ κ' * μ) • ∑ m, a' m • ((W.φD T) ^ (e + 1)) (Hh m) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [ha'U m, smul_smul, smul_smul]; congr 1; ring
    rw [hsum]
    rw [hΛ] at hyeq ⊢
    have h1 : lA W ^ κ' • ∑ m, a' m • ((W.φD T) ^ (e + 1)) (Hh m) =
        lA W ^ κ' • (lA W ^ κ • (ps W 0 ^ H * LU) • (lA W ^ k • x)) -
          (W.π₀ * (ps W 0 ^ H * LU) ^ 2) • y := by
      rw [← hyeq, smul_sub, sub_sub_cancel]
    rw [mul_smul (lA W ^ κ') μ, smul_comm (lA W ^ κ') μ, h1, smul_sub,
      smul_comm (W.π₀ * (ps W 0 ^ H * LU) ^ 2) μ y, sub_add_cancel]
    simp only [smul_smul]
    congr 1
    ring
  have hL := congrArg (levB T a ζ) key
  rw [map_add, map_sum] at hL
  simp only [Formalism.MainNotions.UnusedSlot80.LevE.levB_smul W levB Ti.hEq Ti.hsupp] at hL
  obtain ⟨mx, hmx⟩ := Ti.hsupp T a ζ ⟨x, hxN⟩
  let F' : Fin d → ℤ → T.V ⊗[Qp] B := fun m r => if r = 0 then ((PD.p : LL) ^ κ) •
    ((φVB PD (LL := LL) (V := T.V)) ^ (e + 1)) (cmpD W T (b m)) else 0
  have hF'LB : ∀ m, LB 0 (F' m) := fun m => LB_delta _
  have hHh' : H ≤ A.h := by
    simp only [hH, ArcP.Hs]
    split_ifs
    · exact hA.2.2.2.2.2.1
    · exact le_rfl
  have hM : 3 * (H : ℤ) ≤ (((PD.p - 1) * A.M PD.p : ℕ) : ℤ) + H := by
    have h2 : 2 * A.h < (PD.p - 1) * A.M PD.p := by
      unfold ArcP.M
      exact Nat.lt_mul_div_succ _ (by have := PD.hp.two_le; omega)
    have h3 : 2 * H < (PD.p - 1) * A.M PD.p := by omega
    omega
  have hfr : ∀ m, ∀ r < 3 * (H : ℤ), levB T a ζ ⟨_, hZ m⟩ r =
      smulS (W.lev a ζ (W.q ^ H * LU)) (F' m) r := by
    intro m r hr
    exact E1 A hA c' hc' T hT b sol hb e ζ hζ (A.M PD.p) κ m (Hh m) (hHh m) H (hZ m) r (by omega)
  have hterm : ∀ m, ∀ r < 3 * (H : ℤ),
      smulS (W.lev a ζ (lA W ^ κ' * LU * U m)) (levB T a ζ ⟨_, hZ m⟩) r =
      smulS (W.lev a ζ (W.q ^ H * LU * LU)) (smulS (W.lev a ζ (lA W ^ κ' * U m)) (F' m)) r := by
    intro m r hr
    obtain ⟨mm, hmm⟩ := Ti.hsupp T a ζ ⟨_, hZ m⟩
    have hA1 : LB (min mm 0) (levB T a ζ ⟨_, hZ m⟩) := LB_mono hmm (min_le_left _ _)
    have hA2 : LB (min mm 0) (smulS (W.lev a ζ (W.q ^ H * LU)) (F' m)) :=
      LB_mono (LB_smulS (hF'LB m) _) (min_le_right _ _)
    rw [Formalism.MainNotions.UnusedSlot80.LevE.smulS_congr_lt hA1 hA2 _ (3 * H) (hfr m) r hr]
    rw [← smulS_mul (hF'LB m), ← smulS_mul (hF'LB m), ← map_mul, ← map_mul,
      show lA W ^ κ' * LU * U m * (W.q ^ H * LU) = W.q ^ H * LU * LU * (lA W ^ κ' * U m) by ring]

  obtain ⟨S, hS0, hSq⟩ := Formalism.MainNotions.UnusedSlot80.DivLevR.lev_qP_X (W := W) C.hR a ζ hζ
  have hps0 : W.lev a ζ (ps W 0) = X * S := by rw [frobenius_power_zero_eq_q]; exact hSq
  have hcorr : ∀ r < 3 * (H : ℤ),
      smulS (W.lev a ζ (W.π₀ * abelian₂ W A a (e + 1) ^ 2)) (levB T a ζ ⟨μ • y, hYN⟩) r = 0 := by
    intro r hr
    have hYLB : LB (H : ℤ) (levB T a ζ ⟨μ • y, hYN⟩) := fun r' hr' => hYv r' hr'
    have e1 : W.lev a ζ (W.π₀ * abelian₂ W A a (e + 1) ^ 2) =
        X ^ (2 * H) * (W.lev a ζ W.π₀ * S ^ (2 * H) * W.lev a ζ LU ^ 2) := by
      rw [hΛ, map_mul, map_pow, map_mul, map_pow, hps0]; ring
    rw [e1, smulS_shift _ hYLB]
    exact LB_smulS hYLB _ _ (by omega)

  obtain ⟨u0, hu0, hu0c⟩ := Formalism.MainNotions.N.Pv.LocalLengthBound.lev_q_simple W a ζ hζ
  have hLUc : constantCoeff (W.lev a ζ LU) ≠ 0 := by
    have := Formalism.MainNotions.UnusedSlot80.CrD.cc_lev_piLamUp W C.hR A c' e a ζ hζ
    rw [map_mul, map_mul] at this
    exact right_ne_zero_of_mul this
  set Dd : ℤ → T.V ⊗[Qp] B := smulS (W.lev a ζ (lA W ^ (κ' + κ + k) * ps W 0 ^ H)) (levB T a ζ ⟨x, hxN⟩) -
    ∑ m, smulS (W.lev a ζ (lA W ^ κ' * U m)) (F' m) with hDd
  have hGLB : ∀ m, LB (min mx 0) (smulS (W.lev a ζ (lA W ^ κ' * U m)) (F' m)) := fun m =>
    LB_mono (LB_smulS (hF'LB m) _) (min_le_right _ _)
  have hXLB : LB (min mx 0) (smulS (W.lev a ζ (lA W ^ (κ' + κ + k) * ps W 0 ^ H)) (levB T a ζ ⟨x, hxN⟩)) :=
    LB_smulS (LB_mono hmx (min_le_left _ _)) _
  have hDLB : LB (min mx 0) Dd := LB_sub hXLB (LB_fsum _ _ hGLB)
  have hDv : LB (2 * (H : ℤ)) Dd := by
    have hU : constantCoeff (u0 ^ H * W.lev a ζ LU * W.lev a ζ LU) ≠ 0 := by
      rw [map_mul, map_mul, map_pow]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hu0c) hLUc) hLUc
    apply vanish_of_XU hU hDLB H (2 * H)
    intro r hr
    have e1 : X ^ H * (u0 ^ H * W.lev a ζ LU * W.lev a ζ LU) = W.lev a ζ (W.q ^ H * LU * LU) := by
      rw [map_mul, map_mul, map_pow, hu0]; ring
    rw [e1, hDd, smulS_sub hXLB (LB_fsum _ _ hGLB), smulS_fsum _ _ _ hGLB, Pi.sub_apply, Finset.sum_apply]
    have hl := congrFun hL r
    simp only [Pi.add_apply, Finset.sum_apply] at hl
    rw [hcorr r (by omega), add_zero] at hl
    have e2 : smulS (W.lev a ζ (W.q ^ H * LU * LU))
        (smulS (W.lev a ζ (lA W ^ (κ' + κ + k) * ps W 0 ^ H)) (levB T a ζ ⟨x, hxN⟩)) r =
        smulS (W.lev a ζ (μ * LU * (lA W ^ (κ' + κ + k) * ps W 0 ^ H))) (levB T a ζ ⟨x, hxN⟩) r := by
      rw [← smulS_mul hmx, ← map_mul]
    rw [e2, hl, sub_eq_zero]
    exact Finset.sum_congr rfl fun m _ => hterm m r (by omega)

  intro j hj
  have hLv : ∀ i : ℤ, levB T a ζ ⟨x, hxN⟩ i ∈ FilS W T a 0 (0 - i) := by
    intro i
    have h := (h4 T hT.1 a 0 ζ (by simpa using hζ)).1 ⟨x, hxN⟩ i
    rw [Ti.hEq] at h
    rw [zero_sub]
    exact Formalism.MainNotions.UnusedSlot80.LevR.mem_of_map_ιV (PD := PD) (S := FilS W T a 0 (-i)) h
  have hDj := hDv j hj
  rw [hDd, Pi.sub_apply, sub_eq_zero, Finset.sum_apply] at hDj
  have e1 : W.lev a ζ (lA W ^ (κ' + κ + k) * ps W 0 ^ H) =
      X ^ H * (W.lev a ζ (lA W ^ (κ' + κ + k)) * S ^ H) := by
    simp only [map_mul, map_pow, hps0]; ring
  have hmemL : smulS (W.lev a ζ (lA W ^ (κ' + κ + k) * ps W 0 ^ H)) (levB T a ζ ⟨x, hxN⟩) j ∈
      FilS W T a 0 ((H : ℤ) - j) := by
    rw [e1, smulS_shift _ hmx]
    have := Dg_smulS (Formalism.MainNotions.UnusedSlot80.CrD.crystalline_filtration_antitone W T a) hmx hLv
      (W.lev a ζ (lA W ^ (κ' + κ + k)) * S ^ H) ((j : ℤ) - H)
    rwa [show (0 : ℤ) - ((j : ℤ) - H) = (H : ℤ) - j by ring] at this
  rw [hDj] at hmemL
  have e2 : ∀ m, smulS (W.lev a ζ (lA W ^ κ' * U m)) (F' m) j =
      ((PD.p : LL) ^ κ' * (PD.p : LL) ^ κ) • (coeff j (W.lev a ζ (W.π₀ * LU * u m)) •
        ((φVB PD (LL := LL) (V := T.V)) ^ (e + 1)) (cmpD W T (b m))) := by
    intro m
    show smulS _ (fun r : ℤ => if r = 0 then _ else 0) (j : ℤ) = _
    rw [smulS_delta, lA_eq, map_mul, AlgHom.commutes, Formalism.MainNotions.UnusedSlot80.CrD.coeff_alg_mul, map_pow, map_natCast]
    have hU : W.lev a ζ (U m) = W.lev a ζ (W.π₀ * LU * u m) := by
      show W.lev a ζ (letE a * (W.π₀ * LU) * u m) = _
      rw [mul_assoc, Formalism.MainNotions.UnusedSlot80.DivLevR.lev_letE_mul]
    rw [hU, smul_smul, smul_smul]
    congr 1
    ring
  simp_rw [e2] at hmemL
  rw [← Finset.smul_sum] at hmemL
  have hne : ((PD.p : LL) ^ κ' * (PD.p : LL) ^ κ) ≠ 0 := mul_ne_zero (pow_ne_zero _ hp) (pow_ne_zero _ hp)
  have := (Submodule.smul_mem_iff _ hne).mp hmemL
  simpa [dv] using this
end Formalism.MainNotions.UnusedSlot80.CrC
