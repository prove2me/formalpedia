-- Prove2me | solution 1 for GlobalTheory.HermGauss.isotropic_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:07:02.006279+00:00
-- url     : https://prove2.me/submissions/36b65443-da7b-436a-83b2-3be22fa31bcb

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_ac.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdxEqRelIndex
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinsumNormNeg
import Definitions.hex_b8.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTraceOneIntegerConjDiffPrimeTo
import Definitions.hex_ed.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FrameEmbeddingUniqueFixedStatement
import Definitions.hex_ce.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsNormCmPrimeInertPrimeSignStatement
import Definitions.hex_3b.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumCompSurjective
import Definitions.hex_2f.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardMulCardOrth
import Theorems.hex_99.hex_0c.Thm_GlobalTheory_HermGauss_beta_comm
import Theorems.hex_98.hex_2b.Thm_GlobalTheory_HermGauss_beta_zero
import Theorems.hex_ff.hex_fd.Thm_GlobalTheory_HermGauss_exists_orth
import Theorems.hex_55.hex_9b.Thm_GlobalTheory_HermGauss_card_mul_card_orth
import Theorems.hex_92.hex_79.Thm_GlobalTheory_HermGauss_sum_eq_sum_orth
import Theorems.hex_8d.hex_56.Thm_GlobalTheory_HermGauss_sum_comp_surj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.RatEqui GlobalTheory.InertParity
open scoped BigOperators Pointwise
open GlobalTheory GlobalTheory.HermGauss
variable {R : Type} [CommRing R] {σ : R →+* R} {M : Type} [AddCommGroup M] [Module R M]
  {φ : M → ℂ} {β : M → M → ℂ}
namespace GlobalTheory.HermGauss
theorem _root_.solution [Finite M] (h : IsHerm σ φ β) {X Y : Submodule R M}
    (hY : ∀ y, y ∈ Y ↔ ∀ x ∈ X, β y x = 1) (hX : ∀ x ∈ X, φ x = 1) :
    Nat.card M = Nat.card X * (Nat.card X * Nat.card (Y ⧸ X.submoduleOf Y)) ∧
    ∃ (φ' : (Y ⧸ X.submoduleOf Y) → ℂ) (β' : (Y ⧸ X.submoduleOf Y) → (Y ⧸ X.submoduleOf Y) → ℂ),
      IsHerm σ φ' β' ∧ ∃ n : ℕ, 0 < n ∧ ∑ᶠ x, φ x = n * ∑ᶠ q, φ' q := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  have hc := beta_comm h0 h1
  have hz := beta_zero h0 h1 h2
  have hXY : X ≤ Y := fun x hx => (hY x).2 fun x' hx' => by
    have := h1 x x'
    rwa [hX _ (X.add_mem hx hx'), hX _ hx, hX _ hx', one_mul, one_mul, eq_comm] at this
  have c1 := card_mul_card_orth hc hz h2 h4 hY
  have c2 : Nat.card Y = Nat.card X * Nat.card (Y ⧸ X.submoduleOf Y) := by
    rw [Submodule.card_eq_card_quotient_mul_card (X.submoduleOf Y),
      Nat.card_congr (Submodule.submoduleOfEquivOfLe hXY).toEquiv]
  obtain ⟨Z, hZ⟩ := exists_orth hz h2 h3 Y
  have c3 := card_mul_card_orth hc hz h2 h4 hZ
  have hXZ : X = Z := by
    have hle : X ≤ Z := fun x hx => (hZ x).2 fun y hy => by rw [hc]; exact (hY y).1 hy x hx
    have hcard : Nat.card Z = Nat.card X := by
      rw [← c1, mul_comm] at c3
      exact Nat.eq_of_mul_eq_mul_right Nat.card_pos c3
    exact SetLike.coe_injective (Set.Finite.eq_of_subset_of_card_le (Set.toFinite _) hle hcard.le)
  refine ⟨by rw [← c1, c2], ?_⟩
  let π := (X.submoduleOf Y).mkQ
  have hπ : Function.Surjective π := Submodule.mkQ_surjective _
  have hout : ∀ y : Y, ∃ x ∈ X, ((Quotient.out (π y) : Y) : M) = y + x := fun y =>
    ⟨((Quotient.out (π y) - y : Y) : M),
      (Submodule.Quotient.eq (X.submoduleOf Y)).1 (Quotient.out_eq (π y)), by simp⟩
  let φ' : (Y ⧸ X.submoduleOf Y) → ℂ := fun q => φ (Quotient.out q : Y)
  let β' : (Y ⧸ X.submoduleOf Y) → (Y ⧸ X.submoduleOf Y) → ℂ :=
    fun p q => β (Quotient.out p : Y) (Quotient.out q : Y)
  have hφ : ∀ y : Y, φ' (π y) = φ y := fun y => by
    obtain ⟨x, hx, e⟩ := hout y
    simp only [φ']
    rw [e, h1, hX x hx, (hY y).1 y.2 x hx, mul_one, mul_one]
  have hβ : ∀ y y' : Y, β' (π y) (π y') = β y y' := fun y y' => by
    obtain ⟨x, hx, e⟩ := hout y
    obtain ⟨x', hx', e'⟩ := hout y'
    simp only [β']
    rw [e, h2, hc x, (hY _).1 (Quotient.out (π y') : Y).2 x hx, mul_one, e', hc, h2, hc x',
      (hY y).1 y.2 x' hx', mul_one, hc]
  refine ⟨φ', β', ⟨fun q => h0 _, fun p q => ?_, fun p p' q => ?_, fun a p q => ?_, fun p hp => ?_,
    fun p => ?_⟩, ?_⟩
  · obtain ⟨p, rfl⟩ := hπ p
    obtain ⟨q, rfl⟩ := hπ q
    rw [← map_add, hφ, hφ, hφ, hβ]; exact h1 _ _
  · obtain ⟨p, rfl⟩ := hπ p
    obtain ⟨p', rfl⟩ := hπ p'
    obtain ⟨q, rfl⟩ := hπ q
    rw [← map_add, hβ, hβ, hβ]; exact h2 _ _ _
  · obtain ⟨p, rfl⟩ := hπ p
    obtain ⟨q, rfl⟩ := hπ q
    rw [← map_smul, ← map_smul, hβ, hβ]; exact h3 _ _ _
  · obtain ⟨p, rfl⟩ := hπ p
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    change (p : M) ∈ X
    rw [hXZ, hZ]
    intro y hy
    exact (hβ p ⟨y, hy⟩).symm.trans (hp _)
  · obtain ⟨p, rfl⟩ := hπ p
    obtain ⟨χ, hχ, hχ'⟩ := h5 (p : M)
    exact ⟨χ, hχ, fun a => by rw [← map_smul, hφ]; exact hχ' a⟩
  · letI := Fintype.ofFinite M
    haveI : Finite (Y ⧸ X.submoduleOf Y) := Finite.of_surjective _ hπ
    letI := Fintype.ofFinite (Y ⧸ X.submoduleOf Y)
    obtain ⟨n, hn, e⟩ := sum_comp_surj π.toAddMonoidHom hπ φ'
    refine ⟨n, hn, ?_⟩
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, ← e, sum_eq_sum_orth hc hz h1 h2 hY hX]
    exact Finset.sum_congr rfl fun y _ => (hφ y).symm
end GlobalTheory.HermGauss
