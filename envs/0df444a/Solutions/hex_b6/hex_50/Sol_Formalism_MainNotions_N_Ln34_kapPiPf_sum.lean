-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.kapPiPf_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:48:30.319195+00:00
-- url     : https://prove2.me/submissions/49bb8469-0de3-45e5-918d-b1dc19894f03

import Definitions.hex_2e.hex_ab.Def_Formalism_SharpRestriction_LevelLetterCocycles_FirstFrameStepImplication
import Definitions.hex_b8.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapCompZero
import Definitions.hex_bc.hex_6d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_SumIocPadicValNatAddFactorial
import Definitions.hex_a9.hex_29.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_KapPiPf
import Theorems.hex_c7.hex_2c.Thm_Formalism_MainNotions_N_Ln34_kapPiPf_sum_biUnion_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ad.hex_67.Thm_Formalism_ResultantValuation_LaplaceProof_glue_castAdd
import Theorems.hex_0d.hex_a9.Thm_Formalism_ResultantValuation_LaplaceProof_glue_natAdd
import Theorems.hex_db.hex_4d.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_castAdd
import Theorems.hex_ca.hex_0f.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_natAdd
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_natAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_natAdd
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
namespace Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
private lemma sum_padicValNat_eq_padicValNat_descFactorial (p : ℕ) [Fact p.Prime] (m S : ℕ) :
    ∑ j ∈ Finset.range S, padicValNat p (m + 1 + j) = padicValNat p ((m + S).descFactorial S) := by
  induction S with
  | zero => simp
  | succ S ih =>
    rw [Finset.sum_range_succ, ih, show m + (S + 1) = (m + S) + 1 by omega,
      Nat.succ_descFactorial_succ,
      padicValNat.mul (by omega) (fun h => by rw [Nat.descFactorial_eq_zero_iff_lt] at h; omega),
      show m + 1 + S = m + S + 1 by omega]
    omega
private lemma padicValNat_descFactorial_le_factorial_add_log (p : ℕ) [hp : Fact p.Prime] (m S : ℕ) :
    padicValNat p ((m + S).descFactorial S) ≤ padicValNat p S.factorial + Nat.log p (m + S) := by
  rw [Nat.descFactorial_eq_factorial_mul_choose,
    padicValNat.mul (Nat.factorial_ne_zero S) (Nat.choose_pos (by omega)).ne']
  have h := Nat.factorization_choose_le_log (p := p) (n := m + S) (k := S)
  rw [Nat.factorization_def _ hp.out] at h
  omega
private lemma sum_one_add_padicValNat_image_le (p : ℕ) [Fact p.Prime] (S h' m : ℕ) (e : ℕ → ℤ)
    (he : ∀ j, (e j).natAbs = m + 1 + j) (hm : m + S ≤ h') :
    ∑ i ∈ (Finset.range S).image e, (1 + padicValNat p i.natAbs) ≤
      S + padicValNat p S.factorial + Nat.log p h' := by
  rw [Finset.sum_image (by
    intro x _ y _ hxy
    have h1 := he x
    have h2 := he y
    rw [hxy] at h1
    omega)]
  simp only [he]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
    sum_padicValNat_eq_padicValNat_descFactorial]
  have h1 := padicValNat_descFactorial_le_factorial_add_log p m S
  have h2 : Nat.log p (m + S) ≤ Nat.log p h' := Nat.log_mono_right hm
  omega
section KapPiPfLocal
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
end KapPiPfLocal
end Formalism.MainNotions.N.Ln34
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution {ι : Type*} [Fintype ι] (p : ℕ) [Fact p.Prime] (up : ι → Bool) (b : ι → ℕ)
    (S h' : ℕ) (hb : ∀ τ, 0 < b τ) (hbh : ∀ τ, b τ + S ≤ h') (Ω : Finset ℤ)
    (hΩ : ∀ i ∈ Ω, ∃ τ, (up τ = true ∧ -((b τ : ℤ) + S) ≤ i ∧ i < -(b τ : ℤ)) ∨
      (up τ = false ∧ (b τ : ℤ) ≤ i ∧ i < b τ + S)) :
    ∑ i ∈ Ω, (1 + padicValNat p i.natAbs) ≤
      Fintype.card ι * (S + padicValNat p S.factorial + Nat.log p h') := by
  classical
  let e : ι → ℕ → ℤ := fun τ j =>
    if up τ = true then -(((b τ + 1 + j : ℕ)) : ℤ) else ((b τ + j : ℕ) : ℤ)
  have hsub : Ω ⊆ (Finset.univ : Finset ι).biUnion (fun τ => (Finset.range S).image (e τ)) := by
    intro i hi
    obtain ⟨τ, hτ⟩ := hΩ i hi
    rw [Finset.mem_biUnion]
    refine ⟨τ, Finset.mem_univ _, ?_⟩
    rw [Finset.mem_image]
    rcases hτ with ⟨hu, h1, h2⟩ | ⟨hu, h1, h2⟩
    · refine ⟨(-i - (b τ : ℤ) - 1).toNat, Finset.mem_range.mpr (by omega), ?_⟩
      simp only [e, hu, ↓reduceIte]
      push_cast
      omega
    · refine ⟨(i - (b τ : ℤ)).toNat, Finset.mem_range.mpr (by omega), ?_⟩
      simp only [e, hu, Bool.false_eq_true, ↓reduceIte]
      push_cast
      omega
  have hwin : ∀ τ, ∑ i ∈ (Finset.range S).image (e τ), (1 + padicValNat p i.natAbs) ≤
      S + padicValNat p S.factorial + Nat.log p h' := by
    intro τ
    have hb0 := hb τ
    have hbh0 := hbh τ
    refine sum_one_add_padicValNat_image_le p S h' (if up τ = true then b τ else b τ - 1) (e τ) ?_ ?_
    · intro j
      simp only [e]
      split_ifs <;> simp <;> omega
    · split_ifs <;> omega
  calc ∑ i ∈ Ω, (1 + padicValNat p i.natAbs)
      ≤ ∑ i ∈ (Finset.univ : Finset ι).biUnion (fun τ => (Finset.range S).image (e τ)),
          (1 + padicValNat p i.natAbs) := Finset.sum_le_sum_of_subset hsub
    _ ≤ ∑ τ : ι, ∑ i ∈ (Finset.range S).image (e τ), (1 + padicValNat p i.natAbs) :=
        kapPiPf_sum_biUnion_le _ _ _
    _ ≤ ∑ _τ : ι, (S + padicValNat p S.factorial + Nat.log p h') :=
        Finset.sum_le_sum (fun τ _ => hwin τ)
    _ = Fintype.card ι * (S + padicValNat p S.factorial + Nat.log p h') := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
end Formalism.MainNotions.N.Ln34
