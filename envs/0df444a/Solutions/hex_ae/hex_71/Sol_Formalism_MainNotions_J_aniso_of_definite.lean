-- Prove2me | solution 1 for Formalism.MainNotions.J.aniso_of_definite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:12:13.750766+00:00
-- url     : https://prove2.me/submissions/6a1956f1-5c14-415f-84ea-4073c33c7fab

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_17.hex_37.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stdform
import Definitions.hex_bd.hex_9c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLw
import Theorems.hex_9f.hex_e6.Thm_Formalism_MainNotions_J_hT_frame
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
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.J
theorem _root_.solution {E : Type} [Field E] [NumberField E] [StarRing E] (S : HSpace E) (τ : E →+* ℂ)
    (hτ : ∀ a, τ (star a) = starRingEnd ℂ (τ a)) (h1 : S.SigOK) (h2 : S.IsDefinite) (x : S.V) (hx : x ≠ 0) :
    S.hT x x ≠ 0 := by
  intro hx0
  have key : ∀ (p q : ℕ), Formalism.UG.HasSignature (S.gram.map τ) p q → (p = 0 ∨ q = 0) → False := by
    intro p q hsig hpq
    obtain ⟨e, P, hP⟩ := hsig
    let v : Fin p ⊕ Fin q → ℂ := fun k => τ (S.frame.repr x (e.symm k))
    have hv0 : v ≠ 0 := by
      intro h
      apply hx
      apply S.frame.repr.injective
      ext i
      have := congrFun h (e i)
      simp only [v, Equiv.symm_apply_apply, Pi.zero_apply, map_eq_zero] at this
      simpa using this
    have hQ : dotProduct (star v) (Matrix.mulVec ((S.gram.map τ).reindex e e) v) = 0 := by
      have hexp : dotProduct (star v) (Matrix.mulVec ((S.gram.map τ).reindex e e) v) = τ (S.hT x x) := by
        calc dotProduct (star v) (Matrix.mulVec ((S.gram.map τ).reindex e e) v)
            = ∑ k, ∑ l, star (v k) * (((S.gram.map τ).reindex e e) k l * v l) := by
              simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
          _ = ∑ i, ∑ j, star (τ (S.frame.repr x i)) * (τ (S.gram i j) * τ (S.frame.repr x j)) := by
              refine Fintype.sum_equiv e.symm _ _ (fun k => ?_)
              refine Fintype.sum_equiv e.symm _ _ (fun l => ?_)
              simp [v, Matrix.reindex_apply]
          _ = τ (S.hT x x) := by
              rw [hT_frame]
              simp [map_sum, map_mul, hτ, Complex.star_def, mul_assoc]
      rw [hexp, hx0, map_zero]
    let w : Fin p ⊕ Fin q → ℂ := Matrix.mulVec (↑P⁻¹ : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) v
    have hvw : v = Matrix.mulVec (↑P : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) w := by
      show v = Matrix.mulVec (↑P : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) (Matrix.mulVec (↑P⁻¹ : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) v)
      rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
    have hw0 : w ≠ 0 := by
      intro h
      apply hv0
      rw [hvw, h, Matrix.mulVec_zero]
    have hcT : Formalism.UG.cT (starRingEnd ℂ) (↑P : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) = Matrix.conjTranspose (↑P : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) := by
      ext i j
      simp [Formalism.UG.cT, Matrix.conjTranspose_apply, Complex.star_def]
    have hQ' : dotProduct (star w) (Matrix.mulVec (Formalism.UG.Jpq p q) w) = 0 := by
      rw [← hP, hcT, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.star_mulVec, ← hvw]
      exact hQ
    have hself : dotProduct (star w) w = 0 := by
      rcases hpq with hp | hq
      · subst hp
        have hJ : Formalism.UG.Jpq 0 q = -1 := by
          ext i j
          rcases i with i | i
          · exact i.elim0
          rcases j with j | j
          · exact j.elim0
          simp [Formalism.UG.Jpq, Matrix.one_apply]
        rw [hJ, Matrix.neg_mulVec, Matrix.one_mulVec] at hQ'
        simpa [dotProduct_neg] using hQ'
      · subst hq
        have hJ : Formalism.UG.Jpq p 0 = 1 := by
          ext i j
          rcases i with i | i
          · rcases j with j | j
            · simp [Formalism.UG.Jpq, Matrix.one_apply]
            · exact j.elim0
          · exact i.elim0
        rw [hJ, Matrix.one_mulVec] at hQ'
        exact hQ'
    apply hw0
    open scoped ComplexOrder in
    first
    | exact Matrix.dotProduct_star_self_eq_zero.1 hself
    | exact dotProduct_star_self_eq_zero.1 hself
  exact key _ _ (h1 τ) (by rcases h2 τ with hs | hs <;> simp [hs])
end Formalism.MainNotions.J
