-- Prove2me | solution 1 for Formalism.MainNotions.ArcLiftingSetup.content_divisibility
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:22:33.359224+00:00
-- url     : https://prove2.me/submissions/a1423c8c-4467-48d1-81b3-23181bfc38a7

import Mathlib
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_1b.hex_7f.Def_Formalism_TruncatedSeriesCounting_EtaDeterminantPolynomialIdentities
import Definitions.hex_8d.hex_43.Def_Formalism_DistinguishedUnitIdeals_DescentLemmasAllHold
import Definitions.hex_9f.hex_d7.Def_Formalism_SharpRestriction_LevelLetterCocycles_DivisibilityInvariantMulLinear
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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


section
noncomputable section
open Classical
namespace Formalism.MainNotions.ArcLiftingSetup
section R2
open PowerSeries
private lemma divisibilityInvariant_mul_linear {O : Type} [CommRing O] (ϖ c : O) (e : ℕ) (hc : ϖ ^ e ∣ c)
    (f : PowerSeries O) (i m : ℕ) (h : DivisibilityInvariant ϖ e f i m) : DivisibilityInvariant ϖ e (f * (X - C c)) (i + 1) m := by
  obtain ⟨h1, h2⟩ := h
  have hcoeff : ∀ k, coeff (k + 1) (f * (X - C c)) = coeff k f - coeff (k + 1) f * c := by
    intro k
    rw [mul_sub, map_sub, coeff_succ_mul_X, coeff_mul_C]
  refine ⟨?_, fun t ht => ?_⟩
  · rw [hcoeff]
    intro hd
    apply h1
    have h3 : ϖ ^ (m + 1) ∣ coeff (i + 1) f * c := by
      have h4 := mul_dvd_mul (h2 1 le_rfl) hc
      rw [← pow_add, mul_one] at h4
      exact (pow_dvd_pow ϖ (by omega)).trans h4
    have h5 := dvd_add hd h3
    rwa [sub_add_cancel] at h5
  · rw [show i + 1 + t = (i + t) + 1 by omega, hcoeff]
    refine dvd_sub (h2 t ht) ?_
    have h4 := mul_dvd_mul (h2 (t + 1) (by omega)) hc
    rw [← pow_add, show i + (t + 1) = i + t + 1 by omega] at h4
    refine (pow_dvd_pow ϖ ?_).trans h4
    rw [mul_add, mul_one]
    generalize e * t = u
    omega
private lemma divisibilityInvariant_mul_pow {O : Type} [CommRing O] (ϖ c : O) (e : ℕ) (hc : ϖ ^ e ∣ c)
    (f : PowerSeries O) (i m : ℕ) (h : DivisibilityInvariant ϖ e f i m) (A : ℕ) :
    DivisibilityInvariant ϖ e (f * (X - C c) ^ A) (i + A) m := by
  induction A with
  | zero => simpa using h
  | succ A ih =>
    rw [pow_succ, ← mul_assoc, show i + (A + 1) = (i + A) + 1 by omega]
    exact divisibilityInvariant_mul_linear ϖ c e hc _ _ _ ih
open Classical in
private lemma exists_divisibilityInvariant {O : Type} [CommRing O] (ϖ : O) (e : ℕ) (he : 1 ≤ e)
    (f : PowerSeries O) (v₁ : ℕ) (h0 : ¬ ϖ ^ (e * v₁ + 1) ∣ coeff 0 f) :
    ∃ i, i ≤ v₁ ∧ DivisibilityInvariant ϖ e f i (e * (v₁ - i)) := by

  let Pr : ℕ → Prop := fun i => ¬ ϖ ^ (e * (v₁ - i) + 1) ∣ coeff i f
  have hP0 : Pr 0 := by simpa [Pr] using h0
  refine ⟨Nat.findGreatest Pr v₁, Nat.findGreatest_le v₁, Nat.findGreatest_spec (Nat.zero_le _) hP0,
    fun t ht => ?_⟩
  set i := Nat.findGreatest Pr v₁ with hi
  have hiv : i ≤ v₁ := Nat.findGreatest_le v₁
  by_cases hit : i + t ≤ v₁
  · have hn := Nat.findGreatest_is_greatest (by omega : i < i + t) hit
    obtain ⟨d, hd⟩ : ∃ d, v₁ = i + t + d := ⟨v₁ - (i + t), by omega⟩
    have hex : e * (v₁ - i) + 1 - e * t = e * (v₁ - (i + t)) + 1 := by
      rw [show v₁ - i = t + d by omega, show v₁ - (i + t) = d by omega, mul_add]
      omega
    rw [hex]
    exact not_not.mp hn
  · have hle : e * (v₁ - i) + 1 ≤ e * t := by
      have h2 : e * (v₁ - i + 1) ≤ e * t := Nat.mul_le_mul_left e (by omega)
      rw [mul_add, mul_one] at h2
      omega
    rw [Nat.sub_eq_zero_of_le hle, pow_zero]
    exact one_dvd _
private lemma coeff_dvd_of_mem_span {O : Type} [CommRing O] (d : O) (B : ℕ) (F : PowerSeries O)
    (hF : F ∈ Ideal.span {C d, (X : PowerSeries O) ^ B}) (j : ℕ) (hj : j < B) : d ∣ coeff j F := by
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hF
  rw [map_add, coeff_mul_C, coeff_mul_X_pow', if_neg (by omega), add_zero]
  exact dvd_mul_left _ _
end R2
section Kap
end Kap
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
section KillerBridge
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
end KillerBridge
end Formalism.MainNotions.ArcLiftingSetup
end
end

set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.ArcLiftingSetup
open PowerSeries
namespace Formalism.MainNotions.ArcLiftingSetup
theorem _root_.solution : R2 := by
  intro O _ _ _ ϖ hϖ l hl e u he hlu f₁ a A' y B v₁ k _ hndiv hB hmem
  have hnd0 : ¬ ϖ ^ (e * v₁ + 1) ∣ coeff 0 f₁ := by
    rwa [coeff_zero_eq_constantCoeff_apply]
  obtain ⟨i₀, hi₀, hinv⟩ := exists_divisibilityInvariant ϖ e he f₁ v₁ hnd0
  have hl_dvd : ϖ ^ e ∣ (l : O) := ⟨u, by rw [hlu, mul_comm]⟩
  have hinv2 := divisibilityInvariant_mul_pow ϖ (l : O) e hl_dvd f₁ i₀ _ hinv A'
  have hF : C ((l : O) ^ a) * f₁ * (X - C (l : O)) ^ A' * X ^ y =
      (C ((l : O) ^ a) * (f₁ * (X - C (l : O)) ^ A')) * X ^ y := by ring
  have hj : i₀ + A' + y < B := by omega
  have hd := coeff_dvd_of_mem_span (ϖ ^ k) B _ hmem (i₀ + A' + y) hj
  rw [hF, coeff_mul_X_pow, coeff_C_mul] at hd

  have hnd : ¬ ϖ ^ (e * (v₁ - i₀) + 1 + e * a) ∣
      (l : O) ^ a * coeff (i₀ + A') (f₁ * (X - C (l : O)) ^ A') := by
    intro h
    apply hinv2.1
    have h' : ϖ ^ (e * a) * ϖ ^ (e * (v₁ - i₀) + 1) ∣
        ϖ ^ (e * a) * (((u ^ a : Oˣ) : O) * coeff (i₀ + A') (f₁ * (X - C (l : O)) ^ A')) := by
      rw [← pow_add, add_comm (e * a)]
      convert h using 1
      rw [hlu, Units.val_pow_eq_pow_val, mul_pow, ← pow_mul]
      ring
    have h'' := (mul_dvd_mul_iff_left (pow_ne_zero _ hϖ.ne_zero)).mp h'
    exact Units.dvd_mul_left.mp h''
  have hk : k < e * (v₁ - i₀) + 1 + e * a := by
    by_contra hcon
    push_neg at hcon
    exact hnd ((pow_dvd_pow ϖ hcon).trans hd)
  have h1 : e * (v₁ - i₀) ≤ e * v₁ := Nat.mul_le_mul_left e (Nat.sub_le _ _)
  have h3 : e * (a + v₁ + 1) = e * a + e * v₁ + e := by ring
  have hk2 : k < e * (a + v₁ + 1) := by
    rw [h3]
    generalize e * (v₁ - i₀) = p at *
    generalize e * v₁ = q at *
    generalize e * a = s at *
    omega
  have he0 : (0 : ℚ) < e := by exact_mod_cast he
  rw [div_lt_iff₀ he0]
  have hq := (Nat.cast_lt (α := ℚ)).mpr hk2
  push_cast at hq
  linarith
end Formalism.MainNotions.ArcLiftingSetup
