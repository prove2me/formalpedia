-- Prove2me | solution 1 for GlobalTheory.JumpDictionaryFoundation.chi_jumps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:17:20.826032+00:00
-- url     : https://prove2.me/submissions/964b39e5-fe94-4d3e-b2a4-0ae361b0373c

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_04.hex_16.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_JumpDictionary
import Definitions.hex_0c.hex_6b.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_PrimeTypeRows
import Definitions.hex_0a.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BlockComplementLattice
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsNormPrimeIffInertiaDegEqOneAndFiniteRamified
import Definitions.hex_00.hex_87.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_TwistedGLEmbedding
import Definitions.hex_39.hex_f4.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_DeterminantInTorus
import Definitions.hex_e2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JumpDictCrysAtOfWeights
import Theorems.hex_c7.hex_9c.Thm_GlobalTheory_JumpDictionaryFoundation_exists_embOver
import Theorems.hex_04.hex_19.Thm_GlobalTheory_JumpDictionaryFoundation_eq_of_frob
import Theorems.hex_e2.hex_b1.Thm_GlobalTheory_JumpDictionaryFoundation_mult_eq_count
import Theorems.hex_8d.hex_0a.Thm_GlobalTheory_JumpDictionaryFoundation_jumpsAre_of_mult
import Theorems.hex_3b.hex_83.Thm_GlobalTheory_JumpDictionaryFoundation_continuous_iotaOQ
import Theorems.hex_fc.hex_08.Thm_GlobalTheory_JumpDictionaryFoundation_chiGL_apply
import Theorems.hex_5a.hex_50.Thm_GlobalTheory_JumpDictionaryFoundation_continuous_chiGL
import Theorems.hex_a6.hex_83.Thm_GlobalTheory_JumpDictionaryFoundation_chi_frob
import Theorems.hex_31.hex_d7.Thm_GlobalTheory_JumpDictionaryFoundation_firstJump_int
import Theorems.hex_b3.hex_4b.Thm_GlobalTheory_JumpDictionaryFoundation_inf_block
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.IndefiniteRowSideFullHecke.JumpDictionary
open GlobalTheory GlobalTheory.JumpDictionaryFoundation
variable (D : D7)
namespace GlobalTheory.JumpDictionaryFoundation
theorem _root_.solution (hG : AlgebraicCharacter_at D) (hC : GlobalTheory.TwSys.Cheb) (hB : BlockCharParam D)
    (i : D.nd.Loc) (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i))
    (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ D.R.t) :
    Br.IsdRW D.loc D.nbr i w hw (chiGL D i k) ∧
    ∀ (τ : LocEmb D i w hw) (ρ : D.what₂.Tau) (b : Bool), cxEmb D i w hw τ = embOver D ρ b →
      JumpsAre D i w hw (chiGL D i k) τ {firstJump D i ρ b + ((k : ℚ) - 1)} := by
  have hz : ∀ φ, ∃ z : ℤ, (D.naut.infG (D.naut.tw (D.naut.muC i) D.naut.etaTinv) φ).map
      (· + (blockExp D k : ℂ)) = {(z : ℂ)} := by
    intro φ
    obtain ⟨ρ, b, rfl⟩ := exists_embOver D φ
    obtain ⟨a, ha⟩ := firstJump_int D i ρ b
    refine ⟨-(a + (k - 1)), ?_⟩
    rw [inf_block D hB, ha]
    push_cast
    rfl
  choose z hz using hz
  obtain ⟨r, hrc, hrf, hrd, hrj⟩ := hG i _ _ z hz
  have hr : r = mapRep (iotaOQ D.nd D.naut i) (chiGL D i k) := by
    have h := eq_of_frob D.nd hC i
      (a := fun g => ((r g : GL (Fin 1) (Qbar (D.nd.l i))) : Matrix (Fin 1) (Fin 1) (Qbar (D.nd.l i))) 0 0)
      (b := fun g => iotaOQ D.nd D.naut i ((D.nd.chi i k g : (D.nd.O i)ˣ) : D.nd.O i))
      ((continuous_apply 0).comp ((continuous_apply 0).comp hrc))
      ((continuous_iotaOQ D i w hw).comp (D.nd.chi_cont i k)) fun v hv B σ hB hσ => by
        have e1 := hrf v hv.2.1 (D.naut.chi_mu i v hv).1 B σ hB hσ
        rw [chi_frob D i k h1 h2 v hv B σ hB hσ, Multiset.singleton_inj] at e1
        exact ((D.naut.iotaQC i).injective e1).symm
    ext g a b
    obtain rfl : a = 0 := Subsingleton.elim _ _
    obtain rfl : b = 0 := Subsingleton.elim _ _
    refine (congrFun h g).trans ?_
    rw [← chiGL_apply D i k g 0 0]
    rfl
  subst hr
  have hd : Br.IsdRW D.loc D.nbr i w hw (chiGL D i k) :=
    ((D.loc_tie i w hw).2.1 1 _ (continuous_chiGL D i k)).2.1.1 (hrd w hw)
  refine ⟨hd, fun τ ρ b hτ => ?_⟩
  have hq : firstJump D i ρ b + ((k : ℚ) - 1) = ((-z (embOver D ρ b) : ℤ) : ℚ) := by
    have e := (inf_block D hB i k ρ b).symm.trans (hz _)
    rw [Multiset.singleton_inj] at e
    have e' : -(firstJump D i ρ b + ((k : ℚ) - 1)) = (z (embOver D ρ b) : ℚ) := by exact_mod_cast e
    rw [Int.cast_neg, ← e', neg_neg]
  rw [hq]
  refine jumpsAre_of_mult D i w hw _ (continuous_chiGL D i k) hd τ _
    (fun q hq => ⟨_, Multiset.mem_singleton.1 hq⟩) fun a => ?_
  rw [(mult_eq_count D i w hw _ (continuous_chiGL D i k) hd τ a).2, hrj, ← hτ]
  simp only [Multiset.count_singleton, Int.cast_inj]
  rfl
end GlobalTheory.JumpDictionaryFoundation
