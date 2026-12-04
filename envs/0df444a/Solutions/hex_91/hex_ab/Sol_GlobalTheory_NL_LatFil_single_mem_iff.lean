-- Prove2me | solution 1 for GlobalTheory.NL.LatFil.single_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T17:35:23.0175+00:00
-- url     : https://prove2.me/submissions/94494927-64a3-4188-a407-dbe4964a0507

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_7f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NBasisLoc
import Definitions.hex_e9.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedSubfieldLeCyclotomicExt
import Definitions.hex_85.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamComponentWachLetterBasisFiltrationStatement
import Definitions.hex_6a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachImageDeRhamPlusComponentLevelStatement
import Definitions.hex_81.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionsSpanFullLatticeStatement
import Definitions.hex_7a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowerSeriesEvaluation
import Definitions.hex_bf.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionBasisDivisibilityStatement
import Definitions.hex_2f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionLatticeGradedOfLevelLe
import Definitions.hex_60.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeEqFiltrationSumAtLevel
import Theorems.hex_f0.hex_9b.Thm_GlobalTheory_NL_LatFil_conv_vanish
import Theorems.hex_d8.hex_8c.Thm_GlobalTheory_NL_LatFil_conv_X_pow_mul
import Theorems.hex_81.hex_82.Thm_GlobalTheory_NL_LatFil_Rep_unique
import Theorems.hex_54.hex_b4.Thm_GlobalTheory_NL_LatFil_Rep_sum
import Theorems.hex_d9.hex_0a.Thm_Bridge_TateSpanAlt_smul_mem
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_8f.hex_b4.Thm_GlobalTheory_DRFil_actVdR_tmul
import Theorems.hex_ee.hex_50.Thm_GlobalTheory_DeRhamCompare_co_tmul
import Theorems.hex_d4.hex_f6.Thm_GlobalTheory_Decompl_Near_mul
import Theorems.hex_4c.hex_1c.Thm_GlobalTheory_Decompl_Near_sum
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_81.hex_4a.Thm_GlobalTheory_ExpImage_Lifts_mul
import Theorems.hex_4f.hex_4e.Thm_GlobalTheory_ExpImage_Lifts_unique
import Theorems.hex_b6.hex_88.Thm_GlobalTheory_ExpImage_Solv_mul
import Theorems.hex_cf.hex_7f.Thm_GlobalTheory_ExpImage_Solv_sum
import Theorems.hex_81.hex_93.Thm_GlobalTheory_MemLoc_CrisUnique_sep
import Theorems.hex_2d.hex_f1.Thm_GlobalTheory_MemLoc_CrisUnique_unique
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.DRFil.actVdR_tmul
attribute [local simp] GlobalTheory.DeRhamCompare.co_tmul
attribute [local simp] GlobalTheory.Decompl.crd_tmul
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.LatFil
variable {LL M R K N : Type} [Field LL] [AddCommGroup M] [Module LL M] [CommRing R] [Ring K] [Module K R]
namespace GlobalTheory.NL.LatFil
theorem _root_.solution {Fil : ℤ → Submodule K R} {t : R} (anti : Antitone Fil) (exh : ∀ b, ∃ a, b ∈ Fil a)
    (sep : ∀ b, (∀ a, b ∈ Fil a) → b = 0)
    (mul : ∀ a b x y, x ∈ Fil a → y ∈ Fil b → x * y ∈ Fil (a + b))
    (ht : ∀ a b, t * b ∈ Fil (a + 1) ↔ b ∈ Fil a) (htu : IsUnit t) (ι : LL → R) (hι : ∀ c, ι c ∈ Fil 0)
    (ev : PowerSeries LL →+* R)
    (hev : ∀ (e : PowerSeries LL) (N : ℕ),
      ev e - ∑ k ∈ Finset.range N, ι (PowerSeries.coeff k e) * t ^ k ∈ Fil (N : ℤ))
    (hdiv : ∀ (e : PowerSeries LL) (N : ℕ), ev e ∈ Fil (N : ℤ) ↔ PowerSeries.X ^ N ∣ e)
    {n r : ℕ} (hr : r ≤ n) (p : Fin n → M →+ R) (hp : ∀ α c d, p α (c • d) = ι c * p α d)
    (ex : N → ℤ → M) (ψ : N → Fin n → R) (hψ : ∀ x α, ψ x α ∈ Fil 0)
    (hspan : ∀ z : Fin n → R, (∀ α, z α ∈ Fil 0) → ∃ (m : ℕ) (b : Fin m → R) (x : Fin m → N),
      (∀ j, b j ∈ Fil 0) ∧ ∀ α, z α = ∑ j, b j * ψ (x j) α)
    (hrep : ∀ (x : N) (a : ℕ), (∀ r : ℤ, r < -(a : ℤ) → ex x r = 0) →
      ∀ α, Rep Fil t (p α) a (ex x) (t ^ a * ψ x α))
    (nb : Fin r → N) (hsupp : ∀ x, ∃ m : ℤ, ∀ k < m, ex x k = 0) (Λ : Submodule LL (ℤ → M))
    (hΛ : ∀ f, f ∈ Λ ↔ ∃ e : Fin r → PowerSeries LL, f = ∑ j, conv (e j) (ex (nb j)))
    (hex : ∀ x, ex x ∈ Λ) (d : M) (m₀ : ℕ) (hfull : ∀ k : ℤ, (m₀ : ℤ) ≤ k → Pi.single k d ∈ Λ) (k : ℤ) :
    Pi.single k d ∈ Λ ↔ ∀ α, p α d ∈ Fil (-k) := by
  have hev0 : ∀ e, ev e ∈ Fil 0 := fun e => by simpa using (hdiv e 0).2 (by simp)
  haveI : Nontrivial R := by
    by_contra hc
    rw [not_nontrivial_iff_subsingleton] at hc
    have h1 : ev 1 ∈ Fil ((1 : ℕ) : ℤ) := by rw [Subsingleton.elim (ev 1) 0]; exact zero_mem _
    have := (hdiv 1 1).1 h1
    rw [pow_one, PowerSeries.X_dvd_iff] at this
    simp at this
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℕ, ∀ j, ∀ r : ℤ, r < -(a₀ : ℤ) → ex (nb j) r = 0 := by
    choose m hm using hsupp
    refine ⟨∑ j, (-m (nb j)).toNat, fun j r hr => hm _ _ ?_⟩
    have := Finset.single_le_sum (f := fun j => (-m (nb j)).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  have key : ∀ (e : Fin r → PowerSeries LL) (a : ℕ), a₀ ≤ a → ∀ α,
      Rep Fil t (p α) a (∑ j, conv (e j) (ex (nb j))) (t ^ a * ∑ j, ev (e j) * ψ (nb j) α) := by
    intro e a ha α
    have hv : ∀ j, ∀ r : ℤ, r < -(a : ℤ) → ex (nb j) r = 0 := fun j r hr => ha₀ j r (by omega)
    have := Rep.sum anti Finset.univ fun j =>
      Rep.conv anti exh mul ht ι hι (hp α) (hev (e j)) (hv j) (hrep (nb j) a (hv j) α)
    convert this using 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hA : ∀ x, ∃ e : Fin r → PowerSeries LL, ∀ α, ψ x α = ∑ j, ev (e j) * ψ (nb j) α := by
    intro x
    obtain ⟨e, he⟩ := (hΛ _).1 (hex x)
    refine ⟨e, fun α => ?_⟩
    have hv : ∀ r : ℤ, r < -(a₀ : ℤ) → ex x r = 0 := fun r hr => by
      rw [he, Finset.sum_apply]
      exact Finset.sum_eq_zero fun j _ => conv_vanish _ _ _ (ha₀ j) r hr
    have h1 := hrep x a₀ hv α
    rw [he] at h1
    exact (htu.pow a₀).mul_left_cancel (h1.unique anti sep (key e a₀ le_rfl α))
  have hspan' : ∀ z : Fin n → R, (∀ α, z α ∈ Fil 0) → ∃ b : Fin r → R,
      (∀ j, b j ∈ Fil 0) ∧ ∀ α, z α = ∑ j, b j * ψ (nb j) α := by
    intro z hz
    obtain ⟨m, b, x, hb, hx⟩ := hspan z hz
    choose e he using hA
    refine ⟨fun j => ∑ u, b u * ev (e (x u) j), fun j => sum_mem fun u _ => ?_, fun α => ?_⟩
    · simpa using mul _ _ _ _ (hb u) (hev0 _)
    · rw [hx α]
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [he (x u) α, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
  have hB : ∀ (e : Fin r → PowerSeries LL) (a q : ℕ), a₀ ≤ a →
      Pi.single ((q : ℤ) - a) d = ∑ j, conv (e j) (ex (nb j)) →
      ∀ α, t ^ q * p α d = t ^ a * ∑ j, ev (e j) * ψ (nb j) α := by
    intro e a q ha he α
    have h1 := Rep.single (p := p α) anti exh ht a q d
    rw [he] at h1
    exact h1.unique anti sep (key e a ha α)
  have hli : LinearIndependent R fun j => ψ (nb j) := by
    refine linearIndependent_of_top_le_span_of_card_le_finrank (fun z _ => ?_) (by simpa using hr)
    choose c hc using fun α => exh (z α)
    let q : ℕ := ∑ α, (-c α).toNat
    have hq : ∀ α, t ^ q * z α ∈ Fil 0 := fun α => by
      have := Finset.single_le_sum (f := fun α => (-c α).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ α)
      exact anti (by omega) ((pow_mul_mem_iff ht q _ _).2 (hc α))
    obtain ⟨b, -, hb⟩ := hspan' _ hq
    obtain ⟨u, hu⟩ := (htu.pow q).exists_left_inv
    have : z = ∑ j, (u * b j) • ψ (nb j) := by
      funext α
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ← hb α]
      rw [← mul_assoc, hu, one_mul]
    rw [this]
    exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨a, q, ha, rfl⟩ : ∃ a q : ℕ, a₀ ≤ a ∧ k = (q : ℤ) - a :=
    ⟨a₀ + (-k).toNat, (k + (a₀ + (-k).toNat : ℕ)).toNat, by omega, by omega⟩
  constructor
  · intro hk α
    obtain ⟨e, he⟩ := (hΛ _).1 hk
    have h1 : ∑ j, ev (e j) * ψ (nb j) α ∈ Fil 0 :=
      sum_mem fun j _ => by simpa using mul _ _ _ _ (hev0 _) (hψ _ α)
    have h2 := (pow_mul_mem_iff ht a _ _).2 h1
    rw [← hB e a q ha he α] at h2
    refine (pow_mul_mem_iff ht q _ _).1 ?_
    convert h2 using 2
    ring
  · intro hd
    obtain ⟨u, hu⟩ := (htu.pow a).exists_right_inv
    have hz : ∀ α, u * (t ^ q * p α d) ∈ Fil 0 := fun α => by
      refine (pow_mul_mem_iff ht a _ _).1 ?_
      rw [← mul_assoc, hu, one_mul]
      convert (pow_mul_mem_iff ht q _ _).2 (hd α) using 2
      ring
    obtain ⟨b, hb0, hb⟩ := hspan' _ hz
    let m : ℕ := m₀ + a
    obtain ⟨e, he⟩ := (hΛ _).1 (hfull (((q + m : ℕ) : ℤ) - a) (by omega))
    have h1 := hB e a (q + m) ha he
    have h2 : ∀ j, ev (e j) = t ^ m * b j := by
      have := Fintype.linearIndependent_iff.1 hli (fun j => ev (e j) - t ^ m * b j) (by
        funext α
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, mul_assoc,
          ← Finset.mul_sum, ← hb α, Pi.zero_apply]
        refine (htu.pow a).mul_left_cancel ?_
        rw [mul_sub, ← h1 α]
        linear_combination (-(t ^ m * t ^ q * p α d)) * hu)
      exact fun j => sub_eq_zero.1 (this j)
    have h3 : ∀ j, ∃ e', e j = PowerSeries.X ^ m * e' := fun j => (hdiv _ m).1 (by
      rw [h2 j]
      simpa using (pow_mul_mem_iff ht m _ _).2 (hb0 j))
    choose e' he' using h3
    refine (hΛ _).2 ⟨e', funext fun r => ?_⟩
    have h4 := congrFun he (r + m)
    rw [Finset.sum_apply] at h4 ⊢
    simp only [he', conv_X_pow_mul m _ _ a₀ (ha₀ _)] at h4
    rw [← h4]
    by_cases hr : r = (q : ℤ) - a
    · have : r + m = ((q + m : ℕ) : ℤ) - a := by omega
      rw [this, hr]
      simp
    · rw [Pi.single_eq_of_ne hr, Pi.single_eq_of_ne (by omega)]
end GlobalTheory.NL.LatFil
