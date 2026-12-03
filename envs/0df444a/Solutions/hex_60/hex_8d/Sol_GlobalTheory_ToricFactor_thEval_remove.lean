-- Prove2me | solution 1 for GlobalTheory.ToricFactor.thEval_remove
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:31:15.508066+00:00
-- url     : https://prove2.me/submissions/103a944c-983d-4709-8a15-23905fc69eaa

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_dc.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ToNatAddValMul
import Definitions.hex_40.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PropEOfAdmissible
import Theorems.hex_44.hex_e7.Thm_GlobalTheory_ToricFactor_isConjPl_unique
import Theorems.hex_24.hex_c7.Thm_GlobalTheory_ToricFactor_exists_isConjPl
import Theorems.hex_af.hex_07.Thm_GlobalTheory_ToricFactor_ne_of_split
import Theorems.hex_e0.hex_af.Thm_GlobalTheory_ToricFactor_over_over
import Theorems.hex_eb.hex_ee.Thm_GlobalTheory_ToricFactor_qOk_of_auxiliary_set
import Theorems.hex_1d.hex_3e.Thm_GlobalTheory_ToricFactor_hom_ext
import Theorems.hex_9a.hex_5b.Thm_P2M_GlobalTheory_ToricFactor_res_art__04534b59e6ca
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys
open scoped TensorProduct
open GlobalTheory GlobalTheory.ToricFactor
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} (X : NTw D.R D.host D.what₂ D.LL0 N)
variable {X}
namespace GlobalTheory.ToricFactor
theorem _root_.solution (h10 : adm10 X) {i : X.Tw} (hi : X.NonzeroIndexPlace i) {M : ℕ} {ι : Type} [DecidableEq ι]
    {P : ι → PlE D.host} {d}
    (hA : SlopeTestRemainingChoices X i M ∅ P d) (lam : X.abelian₂ i) {s : ℤ} (hs : SOk X i lam s) (σ : ι → GE N)
    (hσ : ∀ q, IsFrob (N.plOm.1 (P q)) (normV (P q)) (σ q)) (k : ℕ) (T : ι → Prop) (Q₀ : Finset (PlE D.host))
    (hQ₀ : ∀ v, v ∈ Q₀ ↔ ∃ q, T q ∧ Over (P q) v) (ψ₀ : X.RCG i Q₀ →* (X.Ok i k)ˣ) (W : Finset ι) :
    (∀ q ∈ W, ¬ T q) → ∀ (Q : Finset (PlE D.host)), (∀ v, v ∈ Q ↔ ∃ q, (T q ∨ q ∈ W) ∧ Over (P q) v) →
      ∀ ψ : X.RCG i Q →* (X.Ok i k)ˣ, (∀ g, ψ (X.art i Q g) = ψ₀ (X.art i Q₀ g)) →
      thEval X i Q lam k ψ = (∏ q ∈ W,
        eq' (kMap X i k (algebraMap (X.O i) (FractionRing (X.O i)) (X.Xv i lam (P q))) *
                algebraMap (X.Ok i k) (FractionRing (X.Ok i k))
                  ((ψ₀ (X.art i Q₀ (σ q)) : (X.Ok i k)ˣ) : X.Ok i k))
              (((normV (P q) : ℕ) : FractionRing (X.Ok i k)) ^ (-s)) (normV (P q))) * thEval X i Q₀ lam k ψ₀ := by
  classical
  induction W using Finset.induction_on with
  | empty =>
    intro _ Q hQ ψ hψ
    obtain rfl : Q = Q₀ := by
      ext v
      simp [hQ, hQ₀]
    rw [hom_ext hψ]
    simp
  | insert q W hqW ih =>
    intro hW Q hQ ψ hψ
    obtain ⟨Pb, hPb⟩ := exists_isConjPl (P q)
    have hne : P q ≠ Pb := ne_of_split (hA.1 q _ (Or.inl rfl)).1 hPb
    have h1 : P q ∈ Q := (hQ _).2 ⟨q, Or.inr (Finset.mem_insert_self _ _), Or.inl rfl⟩
    have h2 : Pb ∈ Q := (hQ _).2 ⟨q, Or.inr (Finset.mem_insert_self _ _), Or.inr hPb⟩
    have hQ1 : ∀ v, v ∈ (Q.erase (P q)).erase Pb ↔ ∃ q', (T q' ∨ q' ∈ W) ∧ Over (P q') v := by
      intro v
      rw [Finset.mem_erase, Finset.mem_erase, hQ]
      constructor
      · rintro ⟨a, b, q', hq', ho⟩
        refine ⟨q', ?_, ho⟩
        rcases hq' with h | h
        · exact Or.inl h
        · rcases Finset.mem_insert.1 h with rfl | h
          · rcases ho with ho | ho
            · exact absurd ho b
            · exact absurd (isConjPl_unique ho hPb) a
          · exact Or.inr h
      · rintro ⟨q', hq', ho⟩
        have hqq : ¬ Over (P q) v := fun h => by
          obtain rfl := hA.2.1 _ _ (over_over h ho)
          rcases hq' with h | h
          · exact hW _ (Finset.mem_insert_self _ _) h
          · exact hqW h
        exact ⟨fun h => hqq (Or.inr (h ▸ hPb)), fun h => hqq (Or.inl h), q',
          hq'.imp id Finset.mem_insert_of_mem, ho⟩
    have hsub : Q₀ ⊆ (Q.erase (P q)).erase Pb := fun v hv => by
      obtain ⟨q', a, b⟩ := (hQ₀ v).1 hv
      exact (hQ1 v).2 ⟨q', Or.inl a, b⟩
    have e1 := h10 i hi Q (qOk_of_auxiliary_set hA hQ) lam s hs (P q) Pb h1 h2 hne hPb k
      (ψ₀.comp (X.res i _ Q₀ hsub)) (σ q) (hσ q)
    have e2 := ih (fun q' hq' => hW q' (Finset.mem_insert_of_mem hq')) _ hQ1 (ψ₀.comp (X.res i _ Q₀ hsub))
      (fun g => by rw [MonoidHom.comp_apply, res_art'])
    rw [e2, MonoidHom.comp_apply, res_art'] at e1
    rw [Finset.prod_insert hqW, mul_assoc, ← e1]
    congr 1
    apply hom_ext
    intro g
    rw [hψ, MonoidHom.comp_apply, MonoidHom.comp_apply, res_art', res_art']
end GlobalTheory.ToricFactor
