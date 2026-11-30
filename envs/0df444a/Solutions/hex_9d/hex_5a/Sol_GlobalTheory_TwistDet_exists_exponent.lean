-- Prove2me | solution 1 for GlobalTheory.TwistDet.exists_exponent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:10:08.347159+00:00
-- url     : https://prove2.me/submissions/ededfb93-b29c-49bb-8b49-4cb3955802e0

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_a0.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IndexSpanMatrixEqValDet
import Definitions.hex_61.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubgroupIsUnit
import Definitions.hex_84.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalOneSubOne
import Theorems.hex_00.hex_46.Thm_GlobalTheory_TwistDet_pow_val_neg
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_57.hex_61.Thm_Formalism_FrobeniusOrbits_Galois_pow_val_neg
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_9b.hex_2b.Thm_GlobalTheory_TwistDet_antiHom_cConj
import Theorems.hex_86.hex_2d.Thm_GlobalTheory_TwistDet_exists_frob_of_conj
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
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys Formalism.MainNotions.IntegralHeckeForms
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistDet
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
  {Y : NExp D.R D.host D.what₂ D.LL0 N X} {i : X.Tw} {j : ℕ} {b : Bool} {n : ℕ}
variable {A : Module.End (X.O i) (Y.Fm i j b)} {bs : Fin n → Y.Fm i j b} {e : Fin n → Y.Dat i j b} {x : X.O i}
namespace GlobalTheory.TwistDet
theorem _root_.solution {M R : ℕ} (hM : 1 ≤ M) {P : Fin R ⊕ Fin R → PlE D.host}
    {d : Fin R ⊕ Fin R → (GE N →* Multiplicative (ZMod (X.l i ^ M)))} (hanti : ∀ q, AntiHom X.cc (d q))
    {H : Subgroup (GE N)} {z : GE N} (hS : Steps X i M H z P d) (sg : Bool) (a : Fin R) {v : PlE D.host}
    (hv : Over (P (.inr a)) v) {σ : GE N} (hσ : IsFrob (N.plOm.1 v) (normV v) σ) :
    ∃ ε : ℕ, (ε : IsLocalRing.ResidueField (X.O i)) ≠ 0 ∧ ∀ (B : Type) [CommGroup B] (u : Fin R ⊕ Fin R → B),
      (∀ q, u q ^ (X.l i ^ M) = 1) → (∀ a, u (.inr a) = 1) →
      (sgnProd sg u fun q => Multiplicative.toAdd (d q σ)) = u (.inl a) ^ ε := by
  have hl := (X.lPrime i).out
  have : NeZero (X.l i ^ M) := ⟨pow_ne_zero _ hl.ne_zero⟩
  have hlt : 1 < X.l i ^ M := Nat.one_lt_pow (by omega) hl.one_lt
  have : Fact (1 < X.l i ^ M) := ⟨hlt⟩
  have h0 : ∀ σ₀ : GE N, IsFrob (N.plOm.1 (P (.inr a))) (normV (P (.inr a))) σ₀ → ∀ (B : Type) [CommGroup B]
      (u : Fin R ⊕ Fin R → B), (∀ a, u (.inr a) = 1) →
      ∏ q, u q ^ (Multiplicative.toAdd (d q σ₀)).val = u (.inl a) := by
    intro σ₀ h B _ u hu
    rw [Fintype.prod_sum_type, Finset.prod_eq_single a, hS.2 a a σ₀ h]
    · simp [hu, ZMod.val_one]
    · intro c _ hc
      rw [hS.2 a c σ₀ h, if_neg hc.symm]; simp
    · simp
  have h1 : (∀ (B : Type) [CommGroup B] (u : Fin R ⊕ Fin R → B), (∀ q, u q ^ (X.l i ^ M) = 1) →
      (∀ a, u (.inr a) = 1) → (sgnProd sg u fun q => Multiplicative.toAdd (d q σ)) = u (.inl a)) ∨
      (∀ (B : Type) [CommGroup B] (u : Fin R ⊕ Fin R → B), (∀ q, u q ^ (X.l i ^ M) = 1) →
      (∀ a, u (.inr a) = 1) → (sgnProd sg u fun q => Multiplicative.toAdd (d q σ)) = (u (.inl a))⁻¹) := by
    rcases hv with rfl | hv
    · cases sg
      · exact Or.inr fun B _ u _ hu => by simp [sgnProd, h0 σ hσ B u hu]
      · exact Or.inl fun B _ u _ hu => by simp [sgnProd, h0 σ hσ B u hu]
    · obtain ⟨σ₀, g, hσ₀, rfl⟩ := exists_frob_of_conj X hv hσ
      have h2 : ∀ (B : Type) [CommGroup B] (u : Fin R ⊕ Fin R → B), (∀ q, u q ^ (X.l i ^ M) = 1) →
          (∀ a, u (.inr a) = 1) →
          ∏ q, u q ^ (Multiplicative.toAdd (d q (g * cConj X σ₀ * g⁻¹))).val = (u (.inl a))⁻¹ := by
        intro B _ u hu hu'
        rw [← h0 σ₀ hσ₀ B u hu', ← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun q _ => ?_
        rw [(d q).map_mul, (d q).map_mul, (d q).map_inv, mul_inv_cancel_comm, antiHom_cConj X (hanti q), toAdd_inv, pow_val_neg (hu q)]
      cases sg
      · exact Or.inl fun B _ u hu hu' => by simp only [sgnProd, h2 B u hu hu']; simp
      · exact Or.inr fun B _ u hu hu' => by simp only [sgnProd, h2 B u hu hu']; simp
  rcases h1 with h | h
  · exact ⟨1, by simp, fun B _ u hu hu' => by rw [h B u hu hu', pow_one]⟩
  · refine ⟨X.l i ^ M - 1, ?_, fun B _ u hu hu' => ?_⟩
    · have : ((X.l i : ℕ) : IsLocalRing.ResidueField (X.O i)) = 0 := by
        rw [← map_natCast (IsLocalRing.residue (X.O i)), IsLocalRing.residue_eq_zero_iff]
        exact X.O_l i
      rw [Nat.cast_sub hlt.le, Nat.cast_pow, this, zero_pow (by omega)]
      simp
    · rw [h B u hu hu', inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel hlt.le, hu]
end GlobalTheory.TwistDet
