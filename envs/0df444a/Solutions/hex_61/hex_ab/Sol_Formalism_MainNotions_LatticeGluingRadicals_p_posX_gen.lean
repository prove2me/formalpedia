-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.p_posX_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:52:41.13322+00:00
-- url     : https://prove2.me/submissions/8c62b935-d306-4ae6-90cf-0ef684bae7f3

import Mathlib
import Definitions.hex_42.hex_45.Def_Formalism_GelfandTransference_HadamardGelfand_Hadamard
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_e3.hex_58.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualOrthSum
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_95.hex_82.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JExistsNatSmulMemL
import Definitions.hex_09.hex_db.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MExistsNatSmulMem
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Theorems.hex_f1.hex_91.Thm_Formalism_MainNotions_LatticeGluingRadicals_p_family_neg
import Theorems.hex_9e.hex_71.Thm_Formalism_MainNotions_LatticeGluingRadicals_p_mem_orth
import Theorems.hex_4b.hex_12.Thm_Formalism_MainNotions_LatticeGluingRadicals_p_symm_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7d.hex_99.Thm_Formalism_UG_P_sig_data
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
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module Matrix
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (S : HSpace E) (hτ : StarConj E) (hS : S.SigOK) {r : ℕ}
    (hsig : ∀ τ : E →+* ℂ, (S.sig τ).2 = r + 1) {T : ℕ} (hT : 0 < T) (F : LFlag S r (T : E)) :
    PosX F := by
  intro τ y hy hyX
  by_contra hle
  rw [not_lt] at hle
  rw [p_mem_orth] at hy
  have heX : ∀ a, F.fl.e a ∈ Xsp F := fun a => Submodule.subset_span ⟨a, rfl⟩
  have hey : ∀ a, S.hT (F.fl.e a) y = 0 := fun a => hy _ (Submodule.mem_sup_left (heX a))
  have hzy : S.hT F.fl.z y = 0 :=
    hy _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  have hye : ∀ a, S.hT y (F.fl.e a) = 0 := fun a => p_symm_zero S (hey a)
  have hyz : S.hT y F.fl.z = 0 := p_symm_zero S hzy
  have hez : ∀ a, S.hT (F.fl.e a) F.fl.z = 0 := F.fl.z_orth
  have hze : ∀ a, S.hT F.fl.z (F.fl.e a) = 0 := fun a => p_symm_zero S (hez a)
  have hTE : (T : E) ≠ 0 := Nat.cast_ne_zero.2 hT.ne'
  let w : Fin r ⊕ Fin 2 → S.V := Sum.elim F.fl.e ![F.fl.z, y]
  have hw : LinearIndependent E w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    simp only [Fintype.sum_sum_type, Fin.sum_univ_two, w, Sum.elim_inl, Sum.elim_inr,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    have hcz : c (Sum.inr 0) = 0 := by
      have := congrArg (S.hT F.fl.z) hc
      simp only [map_add, map_sum, map_smul, hze, hzy, F.fl.z_norm, smul_eq_mul, mul_zero,
        Finset.sum_const_zero, zero_add, add_zero, map_zero] at this
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd (neg_eq_zero.1 h) hTE
    have hcy : c (Sum.inr 1) = 0 := by
      by_contra hne
      apply hyX
      have h2 : c (Sum.inr 1) • y = -∑ a, c (Sum.inl a) • F.fl.e a := by
        rw [hcz, zero_smul, zero_add] at hc
        exact eq_neg_of_add_eq_zero_right hc
      have h3 : c (Sum.inr 1) • y ∈ Xsp F := by
        rw [h2]
        exact Submodule.neg_mem _ (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (heX a))
      exact (Submodule.smul_mem_iff _ hne).1 h3
    rw [hcz, hcy, zero_smul, zero_smul, add_zero, add_zero] at hc
    have hce := Fintype.linearIndependent_iff.1 F.fl.e_indep (fun a => c (Sum.inl a)) hc
    intro i
    rcases i with a | j
    · exact hce a
    · fin_cases j
      · exact hcz
      · exact hcy
  have hcc : ∀ z : ℂ, star z * z = ((Complex.normSq z : ℝ) : ℂ) := by
    intro z; rw [Complex.normSq_eq_conj_mul_self]; rfl
  have hquad : ∀ x : Fin r ⊕ Fin 2 → ℂ,
      star x ⬝ᵥ (((Matrix.of fun i j => S.hT (w i) (w j)).map τ) *ᵥ x) =
        -(T : ℂ) * ((Complex.normSq (x (Sum.inr 0)) : ℝ) : ℂ) +
          τ (S.hT y y) * ((Complex.normSq (x (Sum.inr 1)) : ℝ) : ℂ) := by
    intro x
    simp only [dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.map_apply,
      Matrix.of_apply, w, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
      F.fl.e_iso, hey, hye, hez, hze, hzy, hyz, F.fl.z_norm, map_zero, zero_mul, mul_zero,
      Finset.sum_const_zero, add_zero, zero_add, map_neg, map_natCast, Pi.star_apply]
    rw [← hcc, ← hcc]
    ring
  have hp := p_family_neg S τ (hτ τ) w hw (hS τ) (by
    intro x
    rw [hquad x]
    have h1 : 0 ≤ Complex.normSq (x (Sum.inr 0)) := Complex.normSq_nonneg _
    have h2 : 0 ≤ Complex.normSq (x (Sum.inr 1)) := Complex.normSq_nonneg _
    have h3 : (τ (S.hT y y)).re ≤ 0 := hle
    have h4 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.natCast_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    nlinarith [mul_nonneg h4 h1, mul_nonneg (neg_nonneg.2 h3) h2])
  have hsum : (S.sig τ).1 + (S.sig τ).2 = S.rank := by
    have := (Formalism.UG.P.sig_data _ _ _ (hS τ)).1
    simpa using this.symm
  rw [hsig τ] at hsum
  simp only [Fintype.card_sum, Fintype.card_fin] at hp
  omega
end Formalism.MainNotions.LatticeGluingRadicals
