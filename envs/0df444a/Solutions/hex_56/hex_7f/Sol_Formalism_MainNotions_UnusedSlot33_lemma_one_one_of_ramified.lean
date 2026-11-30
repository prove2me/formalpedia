-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot33.lemma_one_one_of_ramified
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:01:18.473722+00:00
-- url     : https://prove2.me/submissions/c7d89b12-5cae-4632-8737-f8262eb4a000

import Mathlib
import Definitions.hex_26.hex_b2.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_PointsPropertyOfD7
import Definitions.hex_be.hex_ca.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_RamificationTwoAndConjugationAtQAndD
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_73.hex_53.Thm_Formalism_FrobeniusOrbits_DiscrB_rdF
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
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


section
noncomputable section
namespace Formalism.MainNotions.UnusedSlot33
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.TwoAdicCyclotomicDecomposition Ideal
private theorem deg_part (D : D7) : Module.finrank ℚ D.host.E = 2 * D.R.f := by
  rw [D.host.der.finrank_E]
  show 4 * D.R.toFrame.ord = 2 * (2 * D.R.toFrame.ord)
  ring
private theorem unram_part (D : D7) (𝔭 : Ideal (𝓞 D.host.F)) (h𝔭 : 𝔭.IsPrime) (h0 : 𝔭 ≠ ⊥) :
    𝔭.ramificationIdxIn (𝓞 D.host.E) = 1 := by

  haveI := D.host.der.cm
  haveI := D.host.galois
  haveI := h𝔭.isMaximal h0
  haveI : IsGalois D.host.F D.host.E := by
    first
    | infer_instance
    | exact IsGalois.tower_top_of_isGalois ℚ D.host.F D.host.E
  have h3 : Module.finrank D.host.F D.host.E = 2 := by
    first
    | exact IsQuadraticExtension.finrank_eq_two _ _
    | (have h4 := Module.finrank_mul_finrank ℚ D.host.F D.host.E; have h5 : 0 < Module.finrank ℚ D.host.F := Module.finrank_pos; rw [D.host.der.finrank_E] at h4; rw [D.host.der.finrank_F] at h4 h5; exact Nat.eq_of_mul_eq_mul_left h5 (by linarith))
  have h2 : Nat.card (D.host.E ≃ₐ[D.host.F] D.host.E) = 2 := by
    first
    | rw [IsGalois.card_aut_eq_finrank, h3]
    | rw [Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, h3]
  have h1 := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn 𝔭 (𝓞 D.host.E)
    (D.host.E ≃ₐ[D.host.F] D.host.E)
  rw [h2] at h1
  rcases D.host.der.eta.1 𝔭 h𝔭 h0 with h | ⟨h, hf⟩
  · rw [h] at h1
    have h6 : 𝔭.ramificationIdxIn (𝓞 D.host.E) * 𝔭.inertiaDegIn (𝓞 D.host.E) = 1 := by
      linarith
    exact Nat.eq_one_of_mul_eq_one_right h6
  · rw [h, hf] at h1
    omega
private theorem split_part (D : D7) (p : ℕ) (hpp : p.Prime) (hp : p ∣ D.host.condN)
    (𝔭 : Ideal (𝓞 D.host.F)) (h𝔭 : 𝔭.IsPrime) (hlo : 𝔭.LiesOver (span {(p : ℤ)})) :
    (primesOver 𝔭 (𝓞 D.host.E)).ncard = 2 := by
  have h0 : 𝔭 ≠ ⊥ := by
    rintro rfl
    have h2 : span {(p : ℤ)} = ⊥ := by
      rw [hlo.over]
      exact Ideal.comap_bot_of_injective _ (algebraMap ℤ (𝓞 D.host.F)).injective_int
    rw [Ideal.span_singleton_eq_bot] at h2
    exact hpp.ne_zero (by exact_mod_cast h2)
  rcases D.host.der.eta.1 𝔭 h𝔭 h0 with h | ⟨h, -⟩
  · exact h
  ·
    exfalso
    obtain ⟨P, hP⟩ := Set.ncard_eq_one.mp h
    have hPm : P ∈ primesOver 𝔭 (𝓞 D.host.E) := by
      rw [hP]
      exact Set.mem_singleton P
    haveI : P.IsPrime := hPm.1
    haveI : P.LiesOver 𝔭 := hPm.2
    haveI : Fact p.Prime := ⟨hpp⟩
    haveI : P.LiesOver (span {(p : ℤ)}) := by
      first
      | exact Ideal.LiesOver.trans P 𝔭 (span {(p : ℤ)})
      | infer_instance
    have h1 := D.host.der.eta.2.2 p hp P
    have hc : P.comap (algebraMap (𝓞 D.host.F) (𝓞 D.host.E)) = 𝔭 :=
      (Ideal.LiesOver.over (P := P) (p := 𝔭)).symm
    rw [hc] at h1
    simp [Formalism.HC.HostRaw.etaF, h] at h1
private theorem rd_part (D : D7) : rdF D = D.host.rdE := by
  unfold Formalism.MainNotions.GlobalTheoryTheory.rdF Formalism.BasicNotions.Host.rdE
  rw [D.host.der.discr_sq, D.host.der.finrank_E, D.host.der.finrank_F]
  push_cast
  rw [abs_pow, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _)]
  congr 1
  ring
end Formalism.MainNotions.UnusedSlot33
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot33
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.TwoAdicCyclotomicDecomposition Ideal
namespace Formalism.MainNotions.UnusedSlot33
theorem _root_.solution (D : D7) (hRam : RamPart D) : Conclusion1 D := by
  unfold Conclusion1
  exact ⟨D.host.der.cm, deg_part D, hRam, D.host.der.norm_mu,
    fun 𝔭 h𝔭 h0 => unram_part D 𝔭 h𝔭 h0,
    fun p hpp hp 𝔭 h𝔭 hlo => split_part D p hpp hp 𝔭 h𝔭 hlo, rd_part D⟩
end Formalism.MainNotions.UnusedSlot33
