-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.arc_length_three_descent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:26:39.455795+00:00
-- url     : https://prove2.me/submissions/2cbf600d-8415-490e-947f-66d433ed0842

import Definitions.hex_59.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ImportsAlt
import Definitions.hex_c2.hex_98.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_DivAddLogbLeEightMulErrorScale
import Definitions.hex_4f.hex_53.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_TruncatedCoefficientPoly
import Definitions.hex_b8.hex_8a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_IsDistPow
import Definitions.hex_34.hex_5c.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcLengthThreeDescent
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_9b.hex_b6.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthThreeDescent_Kc_le
import Theorems.hex_70.hex_52.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthThreeDescent_split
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.N.Ln17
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
theorem _root_.solution [NeZero n] [Fintype (K →ₐ[Qp] LL)] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O] (W : LocWach PD LL O v n) (hcase : Formalism.MainNotions.LiftingTheory.CaseA W)
    {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L) {b w S η m : ℕ} {up : ZMod n → Bool}
    {size Mi hi : ZMod n → ℕ} (hB : HypB PD W T₁ T₂ F b w S η m up size Mi hi)
    (CR : ℝ) (hWR : Formalism.MainNotions.LiftingTheory.coreWR W CR)
    (hW₁ : Win W (arcOf b w S η up size) T₁) (hW₂ : Win W (arcOf b w S η up size) T₂) (hH : Formalism.MainNotions.LiftingTheory.coreH W) (hTr : Formalism.MainNotions.LiftingTheory.coreTr W)
    (hRelay : RelayCore W) (hArc : ArcCore W) (hArcL : ArcLCore W) (hNN : UnivNNCore W)
    (hSat : SATcore W) (hSatP : Formalism.MainNotions.ArcLiftingSetup.SATPcore W) (hKill : KillerLevCore W) (hR2 : R2)
    (hO : ∀ x : O, 0 ≤ v (algebraMap O LL x)) (hOv : ∀ x : LL, 0 ≤ v x → ∃ y : O, algebraMap O LL y = x)
    (hinj : Function.Injective (algebraMap O LL))
    (hP2 : Formalism.MainNotions.DeltaInvariantLattices.P2W W) (hP9 : Formalism.MainNotions.DeltaInvariantLattices.P9W W) (hpi0 : ∃ u ∈ W.AΔ, W.γA W.gam W.π₀ = W.π₀ * u)
    (hSec : ArcSecMapCore W) (hGL : ArcGamLiftCore W) (hHF : HorFrameCore W) (hFL : ArcFilLowCore W)
    (rr : ℕ) (hrr : (rr : ℝ) ≤ 3 * Formalism.MainNotions.N.Ln17.Sg PD.p b w S η size)
    (hkill : ∀ c ∈ (arcOf b w S η up size).cuts, Formalism.MainNotions.LiftingTheory.KillsΔ W F c (Formalism.MainNotions.LiftingTheory.lp W rr))
    (c : ZMod n) (hc : c ∈ (arcOf b w S η up size).cuts) {d : ℕ} (bb : Fin d → W.DD T₂)
    (sol : Fin d → ℕ → Fin d → LL)
    (hbb : IsHor W T₂ (c - (((arcOf b w S η up size).len c : ℕ) : ZMod n)) bb sol) (k₀ : Fin d)
    (hk₀ : InLpp W (arcOf b w S η up size) T₂ c bb k₀) (f : W.EE) (hf : InFF W (arcOf b w S η up size) c f) (Pt : ZMod n → LL → (K →ₐ[Qp] LL) → Prop) (hP3 : Formalism.MainNotions.DeltaInvariantLattices.P3W W) (hP4 : Formalism.MainNotions.DeltaInvariantLattices.P4W W Pt)
    (hPtEx : ∀ (i : ZMod n) (τ : K →ₐ[Qp] LL), Formalism.MainNotions.LiftingTheory.Over W τ i →
      ∃ ζ : LL, ζ ^ PD.p = 1 ∧ ζ ≠ 1 ∧ Pt i ζ τ)
    (hC4 : Formalism.MainNotions.N.LetterConditionLocal W)
    (hP5 : Formalism.MainNotions.DeltaInvariantLattices.P5W W) (Cb : ℝ) (hCb : 2 ≤ Cb) (halt : Alt b η up size)
    (hsm : 40 * Formalism.MainNotions.N.Ln17.Sg PD.p b w S η size ≤ (b : ℝ) / 4)
    (hlen : (arcOf b w S η up size).len c = 3) (hD : up (c - 2) = false)
    (hOK : (arcOf b w S η up size).OK) (hσ : (((arcOf b w S η up size).σ PD.p : ℕ) : ℝ) ≤ 3 * Formalism.MainNotions.N.Ln17.Sg PD.p b w S η size)
    (hy : size (c - 1) < PD.p * (size (c - 2) + S + η)) :
    ∃ (t₂ X₂ : O) (f₂ : W.EE),
      (∃ r : ℚ, v (algebraMap O LL t₂) = ((r : ℚ) : WithTop ℚ) ∧
        (r : ℝ) ≤ ((η : ℝ) + 2 + Real.logb PD.p (2 * (((arcOf b w S η up size).h : ℕ) : ℝ))) * bandI PD.p b w S η size Cb) ∧
      algebraMap O W.EE t₂ * f = algebraMap (LetA O n) W.EE (letE c) * algebraMap O W.EE X₂ + f₂ ∧
      InFr W c (ps W 2 ^ (size (c - 2) + S)) (ps W 1 ^ size (c - 1)) f₂ ∧
      ∃ (κ : ℕ) (X₀ : O), InFr W c (ps W 0 ^ (size c + S)) (ps W 1 ^ size (c - 1))
        (lE W κ * f₂ - algebraMap (LetA O n) W.EE (letE c) * algebraMap O W.EE X₀) := by
  have hl11 : 11 ≤ PD.p := hB.1
  have hηs : ∀ i, η < size i := hB.2.1.2.2.1

  have hup1 : up (c - 1) = true := by
    have h := (halt (c - 2)).1
    have e : c - 2 + 1 = c - 1 := by ring
    rw [e, hD] at h
    simpa using h
  have hup0 : up c = false := by
    have h := (halt (c - 1)).1
    have e : c - 1 + 1 = c := by ring
    rw [e, hup1] at h
    simpa using h

  have hnn : nnDen W (arcOf b w S η up size) c = ps W 1 ^ size (c - 1) := by
    unfold nnDen prodTy
    rw [hlen]
    simp [Finset.prod_range_succ, arcOf, hup0, hup1, hD]
  obtain ⟨hf1, hfd⟩ := hf
  rw [hnn] at hf1
  have hf2 := hfd 2 (by rw [hlen]; norm_num) (size (c - 2)) (by simp [arcOf, hD])
  have hf0 := hfd 0 (by rw [hlen]; norm_num) (size c) (by simp [arcOf, hup0])
  rw [hnn] at hf2 hf0

  obtain ⟨-, -, hcut, hnot⟩ := hOK.2.2.1 c hc
  rw [hlen] at hcut hnot
  have hnth : ¬ Formalism.MainNotions.TruncatedSeriesCountingBounds.Thick b η size (c - 2) := by
    have h := hcut
    simp only [arcOf, Finset.mem_filter, Finset.mem_univ, true_and] at h
    have e : c - ((3 : ℕ) : ZMod n) + 1 = c - 2 := by push_cast; ring
    rwa [e] at h
  have hth : Formalism.MainNotions.TruncatedSeriesCountingBounds.Thick b η size (c - 1) := by
    have h := hnot 2 (by norm_num) (by norm_num)
    simp only [arcOf, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at h
    have e : c - ((2 : ℕ) : ZMod n) + 1 = c - 1 := by push_cast; ring
    rwa [e] at h
  have hb1 : 1 ≤ size (c - 1) := by have := hηs (c - 1); omega
  have hy1 : 1 ≤ size (c - 2) + S := by have := hηs (c - 2); omega
  obtain ⟨X₂, f₂, hsplit, hlev2, hlev0⟩ := ArcLengthThreeDescent.split W hcase hP9 T₁ hW₁.1 hO hinj c (size (c - 1))
    (size (c - 2) + S) (size c + S) hy1 hb1 f hf1 hf2 hf0
  have hval : v (algebraMap O LL (((PD.p : ℕ) : O) ^ ArcLengthThreeDescent.Kc PD.p (size (c - 1)) (size (c - 2) + S))) =
      (((ArcLengthThreeDescent.Kc PD.p (size (c - 1)) (size (c - 2) + S) : ℚ) : ℚ) : WithTop ℚ) := by
    rw [map_pow, map_natCast, AddValuation.map_pow, W.v_l, nsmul_one]
    simp
  have heq : algebraMap O W.EE (((PD.p : ℕ) : O) ^ ArcLengthThreeDescent.Kc PD.p (size (c - 1)) (size (c - 2) + S)) * f =
      algebraMap (LetA O n) W.EE (letE c) * algebraMap O W.EE X₂ + f₂ := by
    rw [← hsplit, map_pow, map_natCast]; rfl
  refine ⟨((PD.p : ℕ) : O) ^ ArcLengthThreeDescent.Kc PD.p (size (c - 1)) (size (c - 2) + S), X₂, f₂,
    ⟨(ArcLengthThreeDescent.Kc PD.p (size (c - 1)) (size (c - 2) + S) : ℚ), hval, ?_⟩, heq, hlev2, hlev0⟩
  rw [Rat.cast_natCast]

  have : Fact PD.p.Prime := ⟨PD.hp⟩
  have hth1 : b ≤ size (c - 1) := hth.1
  have hth2 : size (c - 1) ≤ b + η := hth.2
  have hh : ((arcOf b w S η up size).h : ℕ) = Formalism.MainNotions.TruncatedSeriesCountingBounds.hB b w S η size := rfl
  have hhB : Formalism.MainNotions.TruncatedSeriesCountingBounds.hB b w S η size = b + η + S := by
    unfold Formalism.MainNotions.TruncatedSeriesCountingBounds.hB; rw [if_pos ⟨c - 1, hth⟩]
  rw [hh]
  have hp1 : (1 : ℝ) < PD.p := by exact_mod_cast (by omega : 1 < PD.p)
  have hlog0 : 0 ≤ Real.logb PD.p (2 * (Formalism.MainNotions.TruncatedSeriesCountingBounds.hB b w S η size : ℝ)) := by
    apply Real.logb_nonneg hp1
    rw [hhB]; push_cast
    have : (1 : ℝ) ≤ (size (c - 1) : ℝ) := by exact_mod_cast hb1
    have : ((size (c - 1) : ℕ) : ℝ) ≤ b + η := by exact_mod_cast hth2
    have : (0 : ℝ) ≤ S := Nat.cast_nonneg _
    linarith
  have hη0 : (0 : ℝ) ≤ η := Nat.cast_nonneg _
  by_cases hlt : size (c - 1) < PD.p * (size (c - 2) + S)
  · have hK0 : ArcLengthThreeDescent.Kc PD.p (size (c - 1)) (size (c - 2) + S) = 0 := by
      unfold ArcLengthThreeDescent.Kc; rw [if_pos hlt]
    have hbd : 0 ≤ bandI PD.p b w S η size Cb := by unfold bandI; split_ifs <;> norm_num
    rw [hK0, Nat.cast_zero]
    exact mul_nonneg (by linarith) hbd
  · push Not at hlt
    have hK := ArcLengthThreeDescent.Kc_le PD.p (size (c - 1)) (size (c - 2) + S) η hy1 hlt hy
    have hA : (PD.p : ℝ) * size (c - 2) + PD.p * S ≤ size (c - 1) := by
      have : ((PD.p * (size (c - 2) + S) : ℕ) : ℝ) ≤ size (c - 1) := by exact_mod_cast hlt
      push_cast at this; linarith [mul_add (PD.p : ℝ) (size (c - 2)) S]
    have hB' : (size (c - 1) : ℝ) < PD.p * size (c - 2) + PD.p * S + PD.p * η := by
      have : ((size (c - 1) : ℕ) : ℝ) < ((PD.p * (size (c - 2) + S + η) : ℕ) : ℝ) := by exact_mod_cast hy
      push_cast at this; linarith [mul_add (PD.p : ℝ) (size (c - 2) + S) η, mul_add (PD.p : ℝ) (size (c - 2)) S]
    have hC1 : (b : ℝ) ≤ size (c - 1) := by exact_mod_cast hth1
    have hC2 : (size (c - 1) : ℝ) ≤ b + η := by exact_mod_cast hth2
    have hband : bandI PD.p b w S η size Cb = 1 := by
      unfold bandI
      rw [if_pos]
      refine ⟨c - 2, hnth, Or.inl (by rwa [show c - 2 + 1 = c - 1 by ring]), ?_⟩
      have hp0 : (0 : ℝ) < PD.p := by linarith
      have hbl : (0 : ℝ) ≤ (b : ℝ) / PD.p := by positivity
      have hpl : (0 : ℝ) ≤ PD.p * Real.logb PD.p (2 * (Formalism.MainNotions.TruncatedSeriesCountingBounds.hB b w S η size : ℝ)) :=
        mul_nonneg hp0.le hlog0
      have hw0 : (0 : ℝ) ≤ size (c - 2) := Nat.cast_nonneg _
      have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
      have hpη : (η : ℝ) ≤ PD.p * η := by nlinarith
      set Q : ℝ := (PD.p : ℝ) * η + PD.p * S + b / PD.p + size (c - 2) +
        PD.p * Real.logb PD.p (2 * (Formalism.MainNotions.TruncatedSeriesCountingBounds.hB b w S η size : ℝ)) with hQ
      have hpS : (0 : ℝ) ≤ PD.p * S := mul_nonneg hp0.le hS0
      have hQ1 : (PD.p : ℝ) * η + PD.p * S ≤ Q := by rw [hQ]; linarith
      have hQ2 : Q ≤ Cb * Q := by nlinarith
      rw [abs_le]
      constructor <;> linarith
    rw [hband, mul_one]
    have hlb : Real.logb PD.p (size (c - 1) : ℝ) ≤ Real.logb PD.p (2 * (Formalism.MainNotions.TruncatedSeriesCountingBounds.hB b w S η size : ℝ)) := by
      apply Real.logb_le_logb_of_le hp1 (by exact_mod_cast (by omega : 0 < size (c - 1)))
      rw [hhB]; push_cast
      have : (0 : ℝ) ≤ S := Nat.cast_nonneg _
      have : (1 : ℝ) ≤ (size (c - 1) : ℝ) := by exact_mod_cast hb1
      linarith
    linarith
end Formalism.MainNotions.N.FrobeniusPowerSeries
