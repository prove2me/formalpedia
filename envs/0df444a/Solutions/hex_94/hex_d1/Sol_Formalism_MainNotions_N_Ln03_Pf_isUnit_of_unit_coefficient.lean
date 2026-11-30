-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.Pf.isUnit_of_unit_coefficient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:51:29.166134+00:00
-- url     : https://prove2.me/submissions/7f82fb90-becf-432f-819e-191adf7b1e4c

import Definitions.hex_37.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordStepsOf
import Definitions.hex_e9.hex_9c.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_IdempotentMemInvariants
import Theorems.hex_c4.hex_43.Thm_Formalism_MainNotions_N_Ln03_Pf_isUnit_of_isUnit_mod_l
import Theorems.hex_e8.hex_b4.Thm_Formalism_ExponentWindows_E_Prim_GU_mul
import Theorems.hex_34.hex_ec.Thm_Formalism_ExponentWindows_E_Prim_GU_pow
import Theorems.hex_a8.hex_a4.Thm_Formalism_ExponentWindows_E_Prim_QQ_map
import Theorems.hex_8d.hex_03.Thm_Formalism_ExponentWindows_E_Prim_QQ_mul
import Theorems.hex_0d.hex_a1.Thm_Formalism_ExponentWindows_E_Prim_QQ_pow
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_70.hex_b2.Thm_Formalism_MainNotions_WachCoordinates_Br_Inv1_mul
import Theorems.hex_84.hex_4c.Thm_Formalism_MainNotions_WachCoordinates_Br_Inv1_pow
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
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
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.MainNotions.N.Ln03
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
    [Fintype (K →ₐ[Qp] LL)]
namespace Formalism.MainNotions.N.Ln03.Pf
theorem _root_.solution (hOloc : IsLocalRing O)
    (hOnil : ∀ c ∈ IsLocalRing.maximalIdeal O, ∃ (N : ℕ) (d : O), c ^ N = ((PD.p : ℕ) : O) * d)
    (i : ZMod n) (x : W.EE) (hx : k17e W i * x = x) (m : ℕ) (a : LetA O n)
    (ha : x * algebraMap (LetA O n) W.EE (letπ ^ m) - algebraMap (LetA O n) W.EE a ∈
      Ideal.span {((PD.p : ℕ) : W.EE) ^ 1})
    (hk : ∃ k, IsUnit (PowerSeries.coeff k (a i))) : IsUnit (x + (1 - k17e W i)) := by
  classical
  set k₀ := Nat.find hk with hk₀
  have hu₀ : IsUnit (PowerSeries.coeff k₀ (a i)) := Nat.find_spec hk
  have hlow : ∀ j < k₀, PowerSeries.coeff j (a i) ∈ IsLocalRing.maximalIdeal O := fun j hj =>
    (IsLocalRing.mem_maximalIdeal _).2 (mem_nonunits_iff.2 (Nat.find_min hk hj))
  obtain ⟨Lp, hLp⟩ : ∃ Lp : PowerSeries O, Lp = ∑ j ∈ Finset.range k₀,
    PowerSeries.C (PowerSeries.coeff j (a i)) * PowerSeries.X ^ j := ⟨_, rfl⟩
  have hcL : ∀ d, PowerSeries.coeff d Lp = if d < k₀ then PowerSeries.coeff d (a i) else 0 := by
    intro d
    simp only [hLp, map_sum, PowerSeries.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_range]
  have hdvd : (PowerSeries.X : PowerSeries O) ^ k₀ ∣ a i - Lp := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro d hd
    rw [map_sub, hcL, if_pos hd, sub_self]
  obtain ⟨U, hU⟩ := hdvd
  have hUu : IsUnit U := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    have h1 := congrArg (PowerSeries.coeff k₀) hU
    rw [PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, map_sub, hcL,
      if_neg (lt_irrefl _), sub_zero] at h1
    rw [← h1]
    exact hu₀
  let δf : LetA O n := fun j => if j = i then 1 else PowerSeries.X ^ k₀
  let uf : LetA O n := fun j => if j = i then U else 1
  let γf : LetA O n := fun j => if j = i then PowerSeries.X ^ k₀ * U else 1
  have hγδ : γf * δf = letπ ^ k₀ * uf := by
    funext j
    by_cases h : j = i
    · simp [γf, δf, uf, letπ, h, mul_comm]
    · simp [γf, δf, uf, letπ, h]
  have huf : IsUnit uf := Pi.isUnit_iff.2 fun j => by
    by_cases h : j = i
    · simp [uf, h, hUu]
    · simp [uf, h]
  have hγ : IsUnit (algebraMap (LetA O n) W.EE γf) := by
    have h1 : IsUnit (algebraMap (LetA O n) W.EE (γf * δf)) := by
      rw [hγδ, map_mul, map_pow]
      exact (W.EE_π.pow _).mul (huf.map _)
    rw [map_mul] at h1
    exact isUnit_of_mul_isUnit_left h1
  let t : ℕ → LetA O n := fun j =>
    Pi.single i (PowerSeries.C (PowerSeries.coeff j (a i)) * PowerSeries.X ^ j)
  have hdec : (letE i : LetA O n) * a + (1 - letE i) = ∑ j ∈ Finset.range k₀, t j + γf := by
    funext j'
    by_cases h : j' = i
    · rw [h]
      have hsum : (∑ j ∈ Finset.range k₀, t j) i = Lp := by
        rw [hLp, Finset.sum_apply]
        simp [t]
      have hai : a i = Lp + PowerSeries.X ^ k₀ * U := by rw [← hU]; ring
      rw [show (∑ j ∈ Finset.range k₀, t j + γf) i = (∑ j ∈ Finset.range k₀, t j) i + γf i from rfl,
        hsum]
      simp [letE, γf, hai]
    · simp [t, γf, letE, Finset.sum_apply, h]
  set I := Ideal.span {((PD.p : ℕ) : W.EE)} with hI
  have hnil : ∀ j ∈ Finset.range k₀,
      IsNilpotent (Ideal.Quotient.mk I (algebraMap (LetA O n) W.EE (t j))) := by
    intro j hj
    obtain ⟨N, d, hNd⟩ := hOnil _ (hlow j (Finset.mem_range.1 hj))
    refine ⟨N + 1, ?_⟩
    have hpow : t j ^ (N + 1) = ((PD.p : ℕ) : LetA O n) *
        Pi.single i (PowerSeries.C (PowerSeries.coeff j (a i) * d) * PowerSeries.X ^ (j * (N + 1))) := by
      funext j'
      by_cases h : j' = i
      · subst h
        simp only [t, Pi.pow_apply, Pi.mul_apply, Pi.single_eq_same, Pi.natCast_apply]
        rw [mul_pow, ← map_pow, pow_succ, hNd, ← pow_mul]
        simp only [map_mul, map_natCast]
        ring
      · simp [t, h]
    rw [← map_pow, ← map_pow, Ideal.Quotient.eq_zero_iff_mem, hpow, map_mul, map_natCast]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  have hq : Ideal.Quotient.mk I (x * algebraMap (LetA O n) W.EE (letπ ^ m) + (1 - k17e W i)) =
      Ideal.Quotient.mk I (algebraMap (LetA O n) W.EE ((letE i : LetA O n) * a + (1 - letE i))) := by
    rw [Ideal.Quotient.eq]
    have h1 : x * algebraMap (LetA O n) W.EE (letπ ^ m) + (1 - k17e W i) -
        algebraMap (LetA O n) W.EE ((letE i : LetA O n) * a + (1 - letE i)) =
        k17e W i * (x * algebraMap (LetA O n) W.EE (letπ ^ m) - algebraMap (LetA O n) W.EE a) := by
      rw [map_add, map_mul, map_sub, map_one]
      simp only [k17e] at hx ⊢
      linear_combination (-(algebraMap (LetA O n) W.EE (letπ ^ m))) * hx
    rw [h1, hI, ← pow_one ((PD.p : ℕ) : W.EE)]
    exact Ideal.mul_mem_left _ _ ha
  have hunit : IsUnit (x * algebraMap (LetA O n) W.EE (letπ ^ m) + (1 - k17e W i)) := by
    apply isUnit_of_isUnit_mod_l
    rw [hq, hdec, map_add, map_add, map_sum, map_sum]
    exact (isNilpotent_sum hnil).isUnit_add_right_of_commute (hγ.map _) (Commute.all _ _)
  have hprod : (x + (1 - k17e W i)) * (k17e W i * algebraMap (LetA O n) W.EE (letπ ^ m) +
      (1 - k17e W i)) = x * algebraMap (LetA O n) W.EE (letπ ^ m) + (1 - k17e W i) := by
    have he := idempotent_mul_self_bis (W := W) i
    linear_combination (algebraMap (LetA O n) W.EE (letπ ^ m) - 1) * hx -
      (algebraMap (LetA O n) W.EE (letπ ^ m) - 1) * he
  rw [← hprod] at hunit
  exact isUnit_of_mul_isUnit_left hunit
end Formalism.MainNotions.N.Ln03.Pf
