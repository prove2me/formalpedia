-- Prove2me | solution 1 for GlobalTheory.PairOrbit.latMean_sum_eq_tsum_orbits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:46:46.275977+00:00
-- url     : https://prove2.me/submissions/8bfac563-152a-4ece-bcc2-6ef495a8c759

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_df.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingMulLeft
import Definitions.hex_59.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSmallEqZero
import Definitions.hex_a4.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableTranslatedLatticeFunctionsStatement
import Definitions.hex_d0.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeNonzeroVectorPairNormalForms
import Definitions.hex_88.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LineLatticeMeanSumEqTsumPairOrbits
import Theorems.hex_8a.hex_ab.Thm_GlobalTheory_PairOrbit_emb_mul_mul
import Theorems.hex_7e.hex_e3.Thm_GlobalTheory_PairOrbit_emb_one_mul
import Theorems.hex_b1.hex_82.Thm_GlobalTheory_PairOrbit_detNorm_emb_mul_pos
import Theorems.hex_1c.hex_83.Thm_GlobalTheory_PairOrbit_vecAt_emb
import Theorems.hex_f8.hex_aa.Thm_GlobalTheory_PairOrbit_latAt_emb
import Theorems.hex_9d.hex_21.Thm_GlobalTheory_PairOrbit_tsum_latAt
import Theorems.hex_ca.hex_d1.Thm_GlobalTheory_PairOrbit_measurable_vecAt
import Theorems.hex_70.hex_82.Thm_GlobalTheory_PairOrbit_covol_eq_lintegral
import Theorems.hex_4b.hex_06.Thm_GlobalTheory_PairOrbit_pair_le
import Theorems.hex_48.hex_de.Thm_GlobalTheory_PairOrbit_cls_exists
import Theorems.hex_35.hex_63.Thm_GlobalTheory_PairOrbit_cls_eq
import Theorems.hex_43.hex_42.Thm_GlobalTheory_PairOrbit_mem_autGL
import Theorems.hex_1d.hex_3a.Thm_GlobalTheory_PairOrbit_mem_stab
import Theorems.hex_78.hex_a3.Thm_GlobalTheory_PairOrbit_vecAt_single
import Theorems.hex_17.hex_1a.Thm_GlobalTheory_PairOrbit_exists_block
import Theorems.hex_83.hex_28.Thm_GlobalTheory_PairOrbit_exists_sub
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_2e.Thm_GlobalTheory_LatVecPair_classes
import Theorems.hex_c1.hex_8c.Thm_GlobalTheory_StrictDom_exists_strictDomain
import Theorems.hex_5f.hex_ec.Thm_GlobalTheory_T_measurable_translatedLattice_functions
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
noncomputable section
open GlobalTheory GlobalTheory.PairOrbit
variable {E : Type} [Field E] [NumberField E] {j : ℕ}
attribute [local instance] GlobalTheory.PairOrbit.countable_GL
attribute [local instance] GlobalTheory.PairOrbit.countable_field
attribute [local instance] GlobalTheory.PairOrbit.countable_cls
attribute [local instance] GlobalTheory.PairOrbit.countable_ideal
namespace GlobalTheory.PairOrbit
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E], IsTotallyComplex E → ∀ k : ℕ, ∀ Lf : Ideal (𝓞 E) → Submodule (𝓞 E) (Fin k → E) → Submodule (𝓞 E) (Fin (k + 1) → E), (∀ 𝔞 Λ' y, y ∈ Lf 𝔞 Λ' ↔ (∀ t ∈ 𝔞, (t : E) * y 0 ∈ (algebraMap (𝓞 E) E).range) ∧ Fin.tail y ∈ Λ') → ∀ (w : ℝ → ENNReal) (Φ : VecInf E (k + 1) → ENNReal), Measurable w → Measurable Φ → latMean E (k + 1) (fun L => w (covAt E (k + 1) L) * ∑' x : {x : VecInf E (k + 1) // x ∈ L ∧ x ≠ 0}, Φ x.1) = ∑' 𝔞 : {𝔞 : Ideal (𝓞 E) // 𝔞 ≠ ⊥}, ∑' c : Quot (fun Λ Λ' : {Λ : Submodule (𝓞 E) (Fin k → E) // Submodule.IsLattice E Λ} => ∃ γ : GL (Fin k) E, ∀ y, (γ : Matrix (Fin k) (Fin k) E) *ᵥ y ∈ Λ'.1 ↔ y ∈ Λ.1), covol {x | x ∈ autGL E (k + 1) (Lf 𝔞.1 (Quot.out c).1) ∧ ∀ w a, x w a 0 = if a = 0 then 1 else 0} ((haarGL E (k + 1)).withDensity fun g => w (covAt E (k + 1) (latAt E (k + 1) (Lf 𝔞.1 (Quot.out c).1) g)) * Φ (fun u a => (Matrix.of (g u))⁻¹ a 0)) {g | 0 < detNorm E (k + 1) g} := by
  intro E _ _ hE k Lf hLf w Φ hw hΦ
  obtain ⟨hA1, hA2, hA3⟩ := GlobalTheory.LatVecPair.classes E k Lf hLf
  choose D hD hDU hs using fun c : Cls E (k + 1) =>
    GlobalTheory.StrictDom.exists_strictDomain E (k + 1) (Quot.out c).1 (Quot.out c).2 emb (fun _ _ _ _ => rfl) (autSub (Quot.out c).1)
      fun _ h => h
  choose D' hD' hDU' hs' using fun p : {𝔞 : Ideal (𝓞 E) // 𝔞 ≠ ⊥} × Cls E k =>
    GlobalTheory.StrictDom.exists_strictDomain E (k + 1) (Lf p.1.1 (Quot.out p.2).1) (hA1 _ _ p.1.2 (Quot.out p.2).2).1 emb (fun _ _ _ _ => rfl)
      (stabSub (Lf p.1.1 (Quot.out p.2).1) (Pi.single 0 1)) fun _ h => h.1
  let F : Submodule ℤ (VecInf E (k + 1)) → VecInf E (k + 1) → ENNReal := fun L x => w (covAt E (k + 1) L) * Φ x
  have hL : latMean E (k + 1) (fun L => w (covAt E (k + 1) L) *
      ∑' x : {x : VecInf E (k + 1) // x ∈ L ∧ x ≠ 0}, Φ x.1) =
      ∑' i : (Σ c : Cls E (k + 1), {y : Fin (k + 1) → E // y ∈ (Quot.out c).1 ∧ y ≠ 0}),
        ∫⁻ g in D i.1, F (latAt E (k + 1) (Quot.out i.1).1 g) (vecAt i.2.1 g) ∂(haarGL E (k + 1)) := by
    rw [ENNReal.tsum_sigma']
    refine tsum_congr fun c => ?_
    rw [covol_eq_lintegral (autSub (Quot.out c).1) _ (mem_autGL _) (D c) (hD c) (hDU c) (hs c) _
      (fun γ hγ g => by rw [latAt_emb (show Carries γ _ _ from hγ) g])]
    dsimp only
    rw [← lintegral_tsum]
    · refine setLIntegral_congr_fun (hD c) fun g hg => ?_
      simp only [F]
      rw [tsum_latAt _ (hDU c hg), ENNReal.tsum_mul_left]
    · intro y
      refine AEMeasurable.mul ?_ (hΦ.comp (measurable_vecAt _)).aemeasurable
      refine (GlobalTheory.T.measurable_translatedLattice_functions E hE (k + 1) w Φ hw hΦ _ (Quot.out c).2).1.aemeasurable.congr ?_
      filter_upwards [ae_restrict_mem (hD c)] with g hg
      exact Set.indicator_of_mem (hDU c hg) _
  rw [hL, ← ENNReal.tsum_prod]
  have hR : ∀ p : {𝔞 : Ideal (𝓞 E) // 𝔞 ≠ ⊥} × Cls E k,
      covol {x | x ∈ autGL E (k + 1) (Lf p.1.1 (Quot.out p.2).1) ∧ ∀ w a, x w a 0 = if a = 0 then 1 else 0}
        ((haarGL E (k + 1)).withDensity fun g => w (covAt E (k + 1) (latAt E (k + 1) (Lf p.1.1 (Quot.out p.2).1) g)) *
          Φ (fun u a => (Matrix.of (g u))⁻¹ a 0)) {g | 0 < detNorm E (k + 1) g} =
      ∫⁻ g in D' p, F (latAt E (k + 1) (Lf p.1.1 (Quot.out p.2).1) g) (vecAt (Pi.single 0 1) g)
        ∂(haarGL E (k + 1)) := by
    intro p
    simp only [vecAt_single]
    refine covol_eq_lintegral _ _ (mem_stab _) (D' p) (hD' p) (hDU' p) (hs' p) _ fun γ hγ g => ?_
    have := vecAt_emb γ (Pi.single 0 1) g
    rw [hγ.2] at this
    rw [latAt_emb hγ.1, this]
  rw [tsum_congr hR]
  apply le_antisymm
  · refine pair_le (I := Σ c : Cls E (k + 1), {y : Fin (k + 1) → E // y ∈ (Quot.out c).1 ∧ y ≠ 0})
      _ _ _ _ _ _ (fun i => hD i.1) hD' ?_ ?_ F
    · rintro ⟨c, y⟩ ⟨c', y'⟩ γ g hg h1 h2 h3
      obtain rfl : c = c' := cls_eq h1
      obtain rfl : γ = 1 := (hs c g (hDU c hg)).unique ⟨h1, h3⟩ ⟨one_mem _, by rwa [emb_one_mul]⟩
      obtain rfl : y = y' := Subtype.ext (by simpa using h2)
      exact ⟨rfl, rfl⟩
    · rintro ⟨c, y⟩ g hg
      obtain ⟨γ, 𝔞, Λ', h𝔞, hΛ', h1, h2⟩ := hA2 _ (Quot.out c).2 y.1 y.2.1 y.2.2
      obtain ⟨c', δ, hδ⟩ := cls_exists Λ' hΛ'
      obtain ⟨β, b1, b2, b3⟩ := exists_block δ
      have hβ : Carries β (Lf 𝔞 Λ') (Lf 𝔞 (Quot.out c').1) :=
        (hA3 𝔞 𝔞 Λ' _ h𝔞 h𝔞 hΛ' (Quot.out c').2 β b1).2
          ⟨rfl, by rw [b2]; exact hδ, fun y _ t _ => ⟨0, by simp [b3, dotProduct]⟩⟩
      obtain ⟨σ, ⟨s1, s2⟩, -⟩ := hs' (⟨𝔞, h𝔞⟩, c') _ (detNorm_emb_mul_pos (β * γ) (hDU c hg))
      refine ⟨(⟨𝔞, h𝔞⟩, c'), σ * (β * γ), ⟨Carries.mul s1.1 (hβ.mul h2), ?_⟩, by rwa [emb_mul_mul]⟩
      rw [mul_mulVec, mul_mulVec, h1, b1, s1.2]
  · refine pair_le (J := Σ c : Cls E (k + 1), {y : Fin (k + 1) → E // y ∈ (Quot.out c).1 ∧ y ≠ 0})
      _ _ _ _ _ _ hD' (fun i => hD i.1) ?_ ?_ F
    · rintro ⟨𝔞, c⟩ ⟨𝔟, c'⟩ γ g hg h1 h2 h3
      obtain ⟨e1, e2, -⟩ := (hA3 𝔞.1 𝔟.1 _ _ 𝔞.2 𝔟.2 (Quot.out c).2 (Quot.out c').2 γ h2).1 h1
      obtain ⟨δ, hδ⟩ := exists_sub γ h2
      rw [hδ] at e2
      obtain rfl : c = c' := cls_eq e2
      obtain rfl : 𝔞 = 𝔟 := Subtype.ext e1
      exact ⟨rfl, (hs' (𝔞, c) g (hDU' _ hg)).unique ⟨⟨h1, h2⟩, h3⟩ ⟨one_mem _, by rwa [emb_one_mul]⟩⟩
    · rintro ⟨𝔞, c⟩ g hg
      obtain ⟨h1, h2⟩ := hA1 𝔞.1 _ 𝔞.2 (Quot.out c).2
      obtain ⟨c', δ, hδ⟩ := cls_exists _ h1
      obtain ⟨σ, ⟨s1, s2⟩, -⟩ := hs c' _ (detNorm_emb_mul_pos δ (hDU' _ hg))
      have hc : Carries (σ * δ) _ _ := Carries.mul s1 hδ
      refine ⟨⟨c', ⟨_, (hc _).2 h2, fun h0 => ?_⟩⟩, σ * δ, ⟨hc, rfl⟩, by rwa [emb_mul_mul]⟩
      have := inv_mulVec (σ * δ) (Pi.single 0 1)
      rw [h0, Matrix.mulVec_zero] at this
      simpa using congrFun this 0
end GlobalTheory.PairOrbit
