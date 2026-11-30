-- Prove2me | solution 1 for GlobalTheory.GLq.LabelUnique.exists_eq_of_sum_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:35:00.54629+00:00
-- url     : https://prove2.me/submissions/d71e01c0-5739-4abd-82d7-1504032b39f9

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_01.hex_03.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardLeCardMulCardSupport
import Definitions.hex_f0.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardProperSubfieldElementsLt
import Definitions.hex_20.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIrreducibleCharpolyMemRootsBar
import Definitions.hex_c0.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspidalCharacterLabelUniqueGLn
import Theorems.hex_4e.hex_a4.Thm_GlobalTheory_GLq_LabelUnique_ne_zero_of_pow
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_30.Thm_GlobalTheory_GLm_card_le_card_mul_card_support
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
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.LabelUnique
namespace GlobalTheory.GLq.LabelUnique
theorem _root_.solution {m d : ℕ} [NeZero m] (hm : 1 < m) (ζ ζ' : ℕ → ℂ)
    (hu : ∀ i, ζ i ^ m = 1) (hu' : ∀ i, ζ' i ^ m = 1) (hd : 0 < d) (B : Finset (ZMod m))
    (hB : 2 * d * B.card < m)
    (h : ∀ k : ZMod m, k ∉ B → ∑ i ∈ Finset.range d, ζ i ^ k.val = ∑ i ∈ Finset.range d, ζ' i ^ k.val) :
    ∃ i < d, ζ' 0 = ζ i := by
  have hm0 : m ≠ 0 := by omega
  haveI : Fact (1 < m) := ⟨hm⟩
  let u : ℕ → ℂˣ := fun i => Units.mk0 (ζ i) (ne_zero_of_pow hm0 (hu i))
  let u' : ℕ → ℂˣ := fun i => Units.mk0 (ζ' i) (ne_zero_of_pow hm0 (hu' i))
  have huu : ∀ i, u i ^ m = 1 := fun i => Units.ext (by simp [u, hu i])
  have huu' : ∀ i, u' i ^ m = 1 := fun i => Units.ext (by simp [u', hu' i])
  let θ : ℕ → (Multiplicative (ZMod m) →* ℂˣ) := fun i => chr m (u i) (huu i)
  let θ' : ℕ → (Multiplicative (ZMod m) →* ℂˣ) := fun i => chr m (u' i) (huu' i)
  have hθ : ∀ i z, ((θ i z : ℂˣ) : ℂ) = ζ i ^ (Multiplicative.toAdd z).val := fun i z => by
    simp [θ, chr, u]
  have hθ' : ∀ i z, ((θ' i z : ℂˣ) : ℂ) = ζ' i ^ (Multiplicative.toAdd z).val := fun i z => by
    simp [θ', chr, u']
  let S := (Finset.range d).image θ ∪ (Finset.range d).image θ'
  let c : (Multiplicative (ZMod m) →* ℂˣ) → ℂ := fun φ =>
    (((Finset.range d).filter (fun i => θ i = φ)).card : ℂ) -
      (((Finset.range d).filter (fun i => θ' i = φ)).card : ℂ)
  have fib : ∀ (t : ℕ → (Multiplicative (ZMod m) →* ℂˣ)), (∀ i ∈ Finset.range d, t i ∈ S) → ∀ z,
      ∑ φ ∈ S, (((Finset.range d).filter (fun i => t i = φ)).card : ℂ) * (φ z : ℂ) =
        ∑ i ∈ Finset.range d, ((t i z : ℂˣ) : ℂ) := by
    intro t ht z
    rw [← Finset.sum_fiberwise_of_maps_to ht]
    refine Finset.sum_congr rfl fun φ _ => ?_
    rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.1 hi).2]), Finset.sum_const,
      nsmul_eq_mul]
  have hsum : ∀ z, ∑ φ ∈ S, c φ * (φ z : ℂ) =
      ∑ i ∈ Finset.range d, ζ i ^ (Multiplicative.toAdd z).val -
        ∑ i ∈ Finset.range d, ζ' i ^ (Multiplicative.toAdd z).val := by
    intro z
    simp only [c, sub_mul, Finset.sum_sub_distrib]
    rw [fib θ (fun i hi => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)) z,
      fib θ' (fun i hi => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)) z]
    simp only [hθ, hθ']
  have hS : S.card ≤ 2 * d := by
    refine (Finset.card_union_le _ _).trans ?_
    have h1 := (Finset.card_image_le (s := Finset.range d) (f := θ))
    have h2 := (Finset.card_image_le (s := Finset.range d) (f := θ'))
    simp only [Finset.card_range] at h1 h2
    omega
  have hzero : ∀ z, ∑ φ ∈ S, c φ * (φ z : ℂ) = 0 := by
    by_contra hne
    push_neg at hne
    have key := GlobalTheory.GLm.card_le_card_mul_card_support (Multiplicative (ZMod m)) S c hne
    have hcard : Fintype.card (Multiplicative (ZMod m)) = m := by
      simp [ZMod.card]
    have hsupp : (Finset.univ.filter fun z : Multiplicative (ZMod m) =>
        ∑ θ ∈ S, c θ * (θ z : ℂ) ≠ 0).card ≤ B.card := by
      refine Finset.card_le_card_of_injOn (fun z => Multiplicative.toAdd z) ?_ ?_
      · intro z hz
        have hz' := (Finset.mem_filter.1 hz).2
        by_contra hB'
        apply hz'
        rw [hsum z, h _ hB', sub_self]
      · intro a _ b _ hab; exact hab
    rw [hcard] at key
    have : S.card * (Finset.univ.filter fun z : Multiplicative (ZMod m) =>
        ∑ θ ∈ S, c θ * (θ z : ℂ) ≠ 0).card ≤ 2 * d * B.card := Nat.mul_le_mul hS hsupp
    omega
  have hinj : Function.Injective (fun φ : Multiplicative (ZMod m) →* ℂˣ => (Units.coeHom ℂ).comp φ) := by
    intro φ ψ hφψ
    exact MonoidHom.ext fun z => Units.ext (DFunLike.congr_fun hφψ z)
  have hli := (linearIndependent_monoidHom (Multiplicative (ZMod m)) ℂ).comp _ hinj
  rw [linearIndependent_iff'] at hli
  have hmem : θ' 0 ∈ S := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (by simpa using hd))
  have hc0 := hli S c (by
    funext z
    rw [Finset.sum_apply]
    simpa [smul_eq_mul] using hzero z) (θ' 0) hmem
  simp only [c, sub_eq_zero, Nat.cast_inj] at hc0
  have hpos : 0 < ((Finset.range d).filter (fun i => θ' i = θ' 0)).card :=
    Finset.card_pos.2 ⟨0, Finset.mem_filter.2 ⟨by simpa using hd, rfl⟩⟩
  rw [← hc0] at hpos
  obtain ⟨i, hi⟩ := Finset.card_pos.1 hpos
  obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
  refine ⟨i, by simpa using hi1, ?_⟩
  have := congrArg (fun φ : Multiplicative (ZMod m) →* ℂˣ => ((φ (Multiplicative.ofAdd 1) : ℂˣ) : ℂ)) hi2
  simp only [hθ, hθ', toAdd_ofAdd, ZMod.val_one, pow_one] at this
  exact this.symm
end GlobalTheory.GLq.LabelUnique
