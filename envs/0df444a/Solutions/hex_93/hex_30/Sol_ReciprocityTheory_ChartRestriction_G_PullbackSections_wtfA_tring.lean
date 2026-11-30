-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.wtfA_tring
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:26:02.721384+00:00
-- url     : https://prove2.me/submissions/6b880381-84c1-41f7-8d29-ac8e379ce3ee

import Definitions.hex_3d.hex_42.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_BcField
import Definitions.hex_9f.hex_1a.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameProofs
import Definitions.hex_d7.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_WtFieldPfA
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
variable {K : Type} [Field K]
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
theorem _root_.solution (p : TRing K) {S : Type} [Field S] [Algebra K S] (φ : p.R →ₐ[K] S) {J : Type} [Fintype J]
    (g : J → S) :
    ∃ (r : TRing K) (α : p.R →ₐ[K] r.R) (χ : r.R →ₐ[K] S) (gr : J → r.R),
      Function.Injective χ ∧ χ.comp α = φ ∧ ∀ j, χ (gr j) = g j := by
  classical
  let e := Fintype.equivFin J
  let f1 : Fin p.n → S := fun k => φ (Ideal.Quotient.mk p.I (MvPolynomial.X k))
  let vals : Fin (p.n + Fintype.card J) → S := fun i => Fin.addCases f1 (fun k => g (e.symm k)) i
  let Φ : MvPolynomial (Fin (p.n + Fintype.card J)) K →ₐ[K] S := MvPolynomial.aeval vals
  have hrad : (RingHom.ker Φ).IsRadical := (RingHom.ker_isPrime Φ).isRadical
  let r0 : TRing K := ⟨p.n + Fintype.card J, RingHom.ker Φ, hrad⟩
  have hφ : (MvPolynomial.aeval f1 : MvPolynomial (Fin p.n) K →ₐ[K] S) =
      φ.comp (Ideal.Quotient.mkₐ K p.I) :=
    MvPolynomial.algHom_ext fun k => by simp [f1]
  have hvals : vals ∘ Fin.castAdd (Fintype.card J) = f1 := funext fun k => by
    simp [vals, Fin.addCases_left]
  have hker : ∀ a ∈ p.I, (Ideal.Quotient.mkₐ K (RingHom.ker Φ)).comp
      (MvPolynomial.rename (Fin.castAdd (Fintype.card J))) a = 0 := by
    intro a ha
    rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker]
    show MvPolynomial.aeval vals (MvPolynomial.rename (Fin.castAdd (Fintype.card J)) a) = 0
    rw [MvPolynomial.aeval_rename, hvals, hφ, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  let al : p.R →ₐ[K] r0.R := Ideal.Quotient.liftₐ p.I ((Ideal.Quotient.mkₐ K (RingHom.ker Φ)).comp
      (MvPolynomial.rename (Fin.castAdd (Fintype.card J)))) hker
  let ch : r0.R →ₐ[K] S := Ideal.kerLiftAlg Φ
  refine ⟨r0, al, ch, fun j => Ideal.Quotient.mk (RingHom.ker Φ)
    (MvPolynomial.X (Fin.natAdd p.n (e j))), Ideal.kerLiftAlg_injective Φ, ?_, ?_⟩
  · apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro k
    change ch (al (Ideal.Quotient.mk p.I (MvPolynomial.X k))) =
      φ (Ideal.Quotient.mk p.I (MvPolynomial.X k))
    have h1 : al (Ideal.Quotient.mk p.I (MvPolynomial.X k)) = Ideal.Quotient.mk (RingHom.ker Φ)
        (MvPolynomial.X (Fin.castAdd (Fintype.card J) k)) := by
      change Ideal.Quotient.mk (RingHom.ker Φ)
        (MvPolynomial.rename (Fin.castAdd (Fintype.card J)) (MvPolynomial.X k)) = _
      rw [MvPolynomial.rename_X]
    rw [h1]
    change MvPolynomial.aeval vals (MvPolynomial.X (Fin.castAdd (Fintype.card J) k)) = _
    rw [MvPolynomial.aeval_X]
    change Fin.addCases (motive := fun _ => S) f1 (fun k => g (e.symm k)) (Fin.castAdd (Fintype.card J) k) = _
    rw [Fin.addCases_left]
  · intro j
    change MvPolynomial.aeval vals (MvPolynomial.X (Fin.natAdd p.n (e j))) = g j
    rw [MvPolynomial.aeval_X]
    change Fin.addCases (motive := fun _ => S) f1 (fun k => g (e.symm k)) (Fin.natAdd p.n (e j)) = g j
    rw [Fin.addCases_right, Equiv.symm_apply_apply]
end ReciprocityTheory.ChartRestriction.G.PullbackSections
