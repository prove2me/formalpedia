-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthThreeDescent.split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T21:37:41.23863+00:00
-- url     : https://prove2.me/submissions/0a40bd53-0a84-448c-9384-670be46acc1d

import Definitions.hex_63.hex_13.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsPhiBridge
import Definitions.hex_f8.hex_c0.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_SaturationFractionModule
import Definitions.hex_b8.hex_8a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_IsDistPow
import Theorems.hex_c7.hex_8f.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthThreeDescent_const_int
import Theorems.hex_5a.hex_34.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthThreeDescent_cont_le
import Theorems.hex_74.hex_d8.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthThreeDescent_letE_idem
import Theorems.hex_66.hex_50.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthThreeDescent_letE_mem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_e6.hex_38.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiBridge_cst_mem
import Theorems.hex_1d.hex_b2.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiBridge_cst_one
import Theorems.hex_69.hex_27.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiBridge_cst_pow
import Theorems.hex_1d.hex_a3.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiBridge_inFr_const
import Theorems.hex_c4.hex_c9.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiBridge_lA_eq
import Theorems.hex_b5.hex_58.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiBridge_ps_eq
import Theorems.hex_46.hex_41.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiData_cont_pow_X_pow_eq_zero_of_lt
import Theorems.hex_33.hex_91.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_exists_phiBridge
import Theorems.hex_d3.hex_fb.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_saturation_fraction_ring
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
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
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable [FiniteDimensional Qp LL]
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
namespace ArcLengthThreeDescent
theorem _root_.solution [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    (W : LocWach PD LL O v n) (hcase : Formalism.MainNotions.LiftingTheory.CaseA W) (hP9 : Formalism.MainNotions.DeltaInvariantLattices.P9W W)
    (T : LocLat G Qp LL O) (hT : IsCrys PD T.ρ) (hO : ∀ x : O, 0 ≤ v (algebraMap O LL x))
    (hinj : Function.Injective (algebraMap O LL)) (c : ZMod n) (b₁ y y₀ : ℕ) (hy : 1 ≤ y) (hb : 1 ≤ b₁)
    (f : W.EE) (hf1 : InFr W c 1 (ps W 1 ^ b₁) f)
    (hf2 : ∃ (κ : ℕ) (x : O), InFr W c (ps W 2 ^ y) (ps W 1 ^ b₁)
      (lE W κ * f - algebraMap (LetA O n) W.EE (letE c) * algebraMap O W.EE x))
    (hf0 : ∃ (κ : ℕ) (x : O), InFr W c (ps W 0 ^ y₀) (ps W 1 ^ b₁)
      (lE W κ * f - algebraMap (LetA O n) W.EE (letE c) * algebraMap O W.EE x)) :
    ∃ (X₂ : O) (f₂ : W.EE),
      lE W (ArcLengthThreeDescent.Kc PD.p b₁ y) * f = algebraMap (LetA O n) W.EE (letE c) * algebraMap O W.EE X₂ + f₂ ∧
      InFr W c (ps W 2 ^ y) (ps W 1 ^ b₁) f₂ ∧
      ∃ (κ : ℕ) (X₀ : O), InFr W c (ps W 0 ^ y₀) (ps W 1 ^ b₁)
        (lE W κ * f₂ - algebraMap (LetA O n) W.EE (letE c) * algebraMap O W.EE X₀) := by
  have : Fact PD.p.Prime := Fact.mk PD.hp
  obtain ⟨Br⟩ := exists_phiBridge W hcase hP9 T hT hO hinj
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨κ, x, hx⟩ := hf2
  set K := ArcLengthThreeDescent.Kc PD.p b₁ y with hKdef

  have hf1' : InFr W c (Br.cst 1) (Br.cst (Br.P.p 1 ^ b₁)) f := by
    rw [Br.cst_one, Br.cst_pow, ← Br.ps_eq]; exact hf1
  have hx' : InFr W c (Br.cst (Br.P.p 2 ^ y)) (Br.cst (Br.P.p 1 ^ b₁))
      (lE W κ * f - algebraMap (LetA O n) W.EE (letE c) * algebraMap O W.EE x) := by
    rw [Br.cst_pow, Br.cst_pow, ← Br.ps_eq, ← Br.ps_eq]; exact hx
  obtain ⟨U₁, U₂, hU⟩ := Br.inFr_const c hf1' hx'
  have hrel : C (((PD.p : ℕ) : O) ^ κ) * U₁ - C x * Br.P.p 1 ^ b₁ = Br.P.p 2 ^ y * U₂ := by
    rw [map_pow]; linear_combination -hU
  have hK : cont ϖ (Br.P.p 1 ^ y) ((X : O⟦X⟧) ^ b₁) ≤ ((eO (O := O) PD.p * K : ℕ) : ℕ∞) := by
    rw [hKdef]; unfold ArcLengthThreeDescent.Kc
    split_ifs with hlt
    · rw [Br.P.cont_pow_X_pow_eq_zero_of_lt hϖ y b₁ hy hb hlt]; simp
    · exact ArcLengthThreeDescent.cont_le Br.P hϖ b₁ y hy (by omega)
  obtain ⟨X₂, hX₂⟩ := ArcLengthThreeDescent.const_int Br.P hϖ b₁ y κ K x U₁ U₂ hrel hK

  have hLA : ∀ k : ℕ, algebraMap (LetA O n) W.EE (lA W ^ k) = lE W k := by
    intro k; simp [lA, lE, map_pow, map_natCast]
  have hOE : ∀ z : O, algebraMap O W.EE z = algebraMap (LetA O n) W.EE (algebraMap O (LetA O n) z) :=
    fun z => IsScalarTower.algebraMap_apply O (LetA O n) W.EE z
  have hX₂E : lE W κ * algebraMap O W.EE X₂ = lE W K * algebraMap O W.EE x := by
    have := congrArg (algebraMap O W.EE) hX₂
    simpa [lE, map_mul, map_pow, map_natCast] using this
  have he := ArcLengthThreeDescent.letE_idem (O := O) (n := n) c
  have heM := ArcLengthThreeDescent.letE_mem W c
  have hpsM : ∀ s : ℕ, ps W s ∈ W.AΔ := fun s => by rw [Br.ps_eq]; exact Br.cst_mem _
  have hlM : lA W ∈ W.AΔ := by rw [Br.lA_eq]; exact Br.cst_mem _
  obtain ⟨u₀, hu₀, hf1e⟩ := hf1
  obtain ⟨u₂, hu₂, hxe⟩ := hx
  refine ⟨X₂, lE W K * f - algebraMap (LetA O n) W.EE (letE c) * algebraMap O W.EE X₂, by ring, ?_, ?_⟩
  ·
    set H : LetA O n := lA W ^ K * (letE c * 1 * u₀) - letE c * algebraMap O (LetA O n) X₂ * ps W 1 ^ b₁
      with hHdef
    have hH : algebraMap (LetA O n) W.EE H = algebraMap (LetA O n) W.EE (ps W 1 ^ b₁) *
        (lE W K * f - algebraMap (LetA O n) W.EE (letE c) * algebraMap O W.EE X₂) := by
      rw [hHdef, map_sub, map_mul (algebraMap (LetA O n) W.EE) (lA W ^ K), hLA, ← hf1e, hOE X₂]
      simp only [map_mul]
      ring
    have hHm : H ∈ W.AΔ := by
      rw [hHdef]
      exact sub_mem (mul_mem (pow_mem hlM _) (mul_mem (mul_mem heM (one_mem _)) hu₀))
        (mul_mem (mul_mem heM (Subalgebra.algebraMap_mem _ X₂)) (pow_mem (hpsM 1) _))
    have hk : lA W ^ κ * (1 * H) = ps W 2 ^ y * (lA W ^ K * (letE c * u₂)) := by
      apply W.EE_inj
      rw [one_mul, map_mul, map_mul, map_mul, map_mul, hLA, hLA, hH]
      rw [map_mul, map_mul] at hxe
      linear_combination (lE W K) * hxe -
        (algebraMap (LetA O n) W.EE (ps W 1 ^ b₁) * algebraMap (LetA O n) W.EE (letE c)) * hX₂E
    have hN₂ : ps W 2 ^ y ∈ PiPs W :=
      Submonoid.pow_mem _ (Submonoid.subset_closure (Set.mem_insert_of_mem _ (Set.mem_range_self 2))) y
    obtain ⟨yy, hyy, hyyeq⟩ := saturation_fraction_ring W hcase hP9 hinj (ps W 2 ^ y) 1 1 hN₂ (one_mem _) (one_mem _) H
      (by rw [one_mul]; exact hHm)
      ⟨κ, lA W ^ K * (letE c * u₂), mul_mem (pow_mem hlM _) (mul_mem heM hu₂), hk⟩
    refine ⟨yy, hyy, ?_⟩
    have hHe : letE c * H = H := by
      rw [hHdef]
      linear_combination (lA W ^ K * u₀ - algebraMap O (LetA O n) X₂ * ps W 1 ^ b₁) * he
    rw [← hH, ← hHe, ← one_mul H, hyyeq, mul_assoc]
  ·
    obtain ⟨κ₀, x₀, u₃, hu₃, h0e⟩ := hf0
    refine ⟨κ₀, ((PD.p : ℕ) : O) ^ K * x₀ - ((PD.p : ℕ) : O) ^ κ₀ * X₂, lA W ^ K * u₃,
      mul_mem (pow_mem hlM _) hu₃, ?_⟩
    have hX₀ : algebraMap O W.EE (((PD.p : ℕ) : O) ^ K * x₀ - ((PD.p : ℕ) : O) ^ κ₀ * X₂) =
        lE W K * algebraMap O W.EE x₀ - lE W κ₀ * algebraMap O W.EE X₂ := by
      simp [lE, map_sub, map_mul, map_pow, map_natCast]
    rw [hX₀, map_mul, map_mul, map_mul, hLA]
    rw [map_mul, map_mul] at h0e
    linear_combination (lE W K) * h0e
end ArcLengthThreeDescent
end Formalism.MainNotions.N.FrobeniusPowerSeries
