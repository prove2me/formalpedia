-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwA_ten_intSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T09:42:44.479619+00:00
-- url     : https://prove2.me/submissions/0baa9f6a-07fe-43f5-baf6-998faa619aaf

import Definitions.hex_84.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LatticeInclusionOfSubIntegral
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_15.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_BwAValIntegralNonneg
import Theorems.hex_9d.hex_bb.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwA_ten_update
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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



set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms NumberField
variable (D : D7) (u : D.what₂.Word)
open Classical
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (D : D7) (w : D.what₂.places.Pl) {N : ℕ} (lam : D.what₂.Tau → DomWeight N) (τv : D.what₂.Tau)
    (f : D.what₂.Tau → MvPolynomial (Fin N × Fin N) ℤ) (hf : ∀ τ, f τ ∈ delSq ℤ N (lam τ))
    (q : MvPolynomial (Fin N × Fin N) ℂ) (hq : q ∈ bwA_span (bwA_Ow D w) le_rfl (lam τv).natW)
    (r : D.what₂.LL) (hr : r ∈ intW D.what₂.places w) :
    D.what₂.embLL r • Formalism.L2.Forms.ten (Function.update (fun τ => MvPolynomial.map (Int.castRingHom ℂ) (f τ)) τv q) ∈
      Formalism.L2.Forms.IntSpan D w lam := by
  classical
  obtain ⟨R, hR⟩ : ∃ R, ∀ Q, Formalism.L2.Forms.ten (Function.update (fun τ => MvPolynomial.map (Int.castRingHom ℂ) (f τ)) τv Q) =
      MvPolynomial.rename (Prod.mk τv) Q * R := ⟨_, fun Q => bwA_ten_update _ τv Q⟩
  let A : Submodule (bwA_Ow D w) (MvPolynomial (Fin N × Fin N) ℂ) :=
    { carrier := {Q | ∀ r' ∈ intW D.what₂.places w,
        D.what₂.embLL r' • (MvPolynomial.rename (Prod.mk τv) Q * R) ∈ Formalism.L2.Forms.IntSpan D w lam}
      add_mem' := by
        intro Q1 Q2 h1 h2
        simp only [Set.mem_setOf_eq] at h1 h2 ⊢
        intro r' hr'
        rw [map_add, add_mul, smul_add]
        exact add_mem (h1 r' hr') (h2 r' hr')
      zero_mem' := by
        simp only [Set.mem_setOf_eq]
        intro r' _
        rw [map_zero, zero_mul, smul_zero]
        exact zero_mem _
      smul_mem' := by
        rintro ⟨o, ho⟩ Q hQ
        simp only [Set.mem_setOf_eq] at hQ ⊢
        intro r' hr'
        obtain ⟨s, hs, rfl⟩ := Subring.mem_map.mp ho
        show D.what₂.embLL r' • (MvPolynomial.rename (Prod.mk τv) (D.what₂.embLL s • Q) * R) ∈ _
        rw [map_smul, smul_mul_assoc, smul_smul, ← map_mul]
        exact hQ _ (mul_mem hr' hs) }
  have hle : bwA_span (bwA_Ow D w) le_rfl (lam τv).natW ≤ A := by
    show Submodule.span _ _ ≤ _
    rw [Submodule.span_le]
    rintro _ ⟨g, hg, rfl⟩
    show ∀ r' ∈ intW D.what₂.places w, D.what₂.embLL r' •
      (MvPolynomial.rename (Prod.mk τv) (MvPolynomial.map (Int.castRingHom ℂ) g) * R) ∈ Formalism.L2.Forms.IntSpan D w lam
    intro r' hr'
    have e : (fun τ => MvPolynomial.map (Int.castRingHom ℂ) (Function.update f τv g τ)) =
        Function.update (fun τ => MvPolynomial.map (Int.castRingHom ℂ) (f τ)) τv (MvPolynomial.map (Int.castRingHom ℂ) g) := by
      funext τ
      by_cases h : τ = τv
      · subst h
        simp
      · simp [Function.update_apply, h]
    rw [← hR, ← e]
    apply AddSubgroup.subset_closure
    refine ⟨r', Function.update f τv g, hr', fun τ => ?_, rfl⟩
    by_cases h : τ = τv
    · subst h
      rw [Function.update_apply, if_pos rfl]
      simp only [delSq]
      exact hg
    · rw [Function.update_apply, if_neg h]
      exact hf τ
  have hq' := hle hq
  rw [hR]
  exact hq' r hr
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
