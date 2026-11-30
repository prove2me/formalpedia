-- Prove2me | solution 1 for GlobalTheory.FrameReadHw.cof_pG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:43:22.150121+00:00
-- url     : https://prove2.me/submissions/eeeee07f-2937-4407-a40c-a97fc3650d64

import Mathlib
import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_36.hex_e2.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_TotalDegreeEqOfMemHarmA
import Definitions.hex_ec.hex_42.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FrameReadingLeadingMinorProductExtremal
import Theorems.hex_0c.hex_ff.Thm_P2M_GlobalTheory_FrameReadHw_PM_rfl__b24d9bcfdd72
import Theorems.hex_51.hex_ca.Thm_GlobalTheory_FrameReadHw_PM_mul
import Theorems.hex_49.hex_c2.Thm_GlobalTheory_FrameReadHw_PM_pow
import Theorems.hex_4e.hex_31.Thm_GlobalTheory_FrameReadHw_PM_prod
import Theorems.hex_09.hex_af.Thm_GlobalTheory_FrameReadHw_lead_zero
import Theorems.hex_c2.hex_54.Thm_GlobalTheory_FrameReadHw_lead_self
import Theorems.hex_ab.hex_ee.Thm_GlobalTheory_FrameReadHw_jacobi_rev
import Theorems.hex_8a.hex_bc.Thm_GlobalTheory_FrameReadHw_prod_steps
import Theorems.hex_65.hex_6f.Thm_GlobalTheory_FrameReadHw_cut_antitone
import Theorems.hex_47.hex_91.Thm_GlobalTheory_FrameReadHw_prod_cut
import Theorems.hex_76.hex_fb.Thm_GlobalTheory_FrameReadHw_sum_cut
import Theorems.hex_31.hex_f3.Thm_GlobalTheory_FrameReadHw_gen_det_ne_zero
import Theorems.hex_b7.hex_c3.Thm_GlobalTheory_FrameReadHw_blockEmb_extremal
import Theorems.hex_98.hex_f0.Thm_GlobalTheory_FrameReadHw_not_inPsi_conj
import Theorems.hex_53.hex_c5.Thm_GlobalTheory_FrameReadHw_prod_types
import Theorems.hex_df.hex_f5.Thm_GlobalTheory_FrameReadHw_cof_X_type
import Theorems.hex_9b.hex_15.Thm_GlobalTheory_FrameReadHw_cof_X_conj
import Theorems.hex_46.hex_8c.Thm_GlobalTheory_FrameReadHw_mult_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrameReadHw
open NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.FrameRead
open scoped Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (Dw : Datum H) {n : ℕ} {Ix : Type} [Fintype Ix]
  {pl : Ix → (E →+* ℂ)}
namespace GlobalTheory.FrameReadHw
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (n : ℕ) (Ix : Type) [Fintype Ix] (pl : Ix → (E →+* ℂ)), IsEnum H pl → Dw.p + Dw.q ≤ n → ∀ (l : Level H) (c : Coeff l) (a : (E →+* ℂ) × ℕ → ℕ) (s : Ix → ℤ) (lam : Ix → DomWeight n), (∀ τ, Antitone fun i => a (τ, i)) → WtIs Dw pl a s lam → ∃ ε : ℤˣ, cof Dw pl c.F n (pG (Dw := Dw) c a n) = ((ε : ℤ) : c.F) • (detFac Dw pl c.F a s lam * ten fun t => extremal c.F n (lam t)) := by
  intro E _ _ _ H Dw n Ix _ pl h hn l c a s lam ha hw
  suffices hs : PM (cof Dw pl c.F n (pG (Dw := Dw) c a n))
      (detFac Dw pl c.F a s lam * ten fun t => extremal c.F n (lam t)) by
    obtain ⟨ε, hε⟩ := hs
    refine ⟨ε, ?_⟩
    rw [hε, smul_eq_C_mul, map_intCast]
  rw [pG, map_prod, prod_types h, detFac, ten, ← Finset.prod_mul_distrib]
  refine PM.prod _ fun t _ => ?_
  have hp := mult_le Dw hn (pl t)
  have hq := mult_le Dw hn (ComplexEmbedding.conjugate (pl t))
  have key := prod_steps (lead (gen c.F n t)) (lead_zero _) (cut (fun i => a (pl t, i)) (Dw.mult (pl t)))
    (cut (fun i => a (ComplexEmbedding.conjugate (pl t), i)) (Dw.mult (ComplexEmbedding.conjugate (pl t))))
    (cut_antitone (ha _) _) (cut_antitone (ha _) _) (by simp [cut, hp]) (by simp [cut, hq]) (s t) (lam t) (by
      intro i
      rw [hw t i, Fin.val_rev, show n - (i + 1) = n - 1 - i by omega]
      simp only [cut]
      push_cast
      rfl)
  rw [← sum_cut _ hq, ← prod_cut (fun i => lead (gen c.F n t) (i + 1)) _ hp,
    ← prod_cut (fun i => lead (gen c.F n t) n ^ i * lead (gen c.F n t) (n - 1 - i)) _ hq, lead_self] at key
  rw [blockEmb_extremal, degC, ← key, map_prod, map_prod]
  refine PM.mul (PM.prod _ fun i _ => ?_) (PM.prod _ fun i _ => ?_)
  · have hi : (i : ℕ) + 1 ≤ n := by have := i.isLt; omega
    rw [map_pow, dif_pos hi, if_pos ((h.2 _).2 ⟨t, rfl⟩)]
    refine PM.pow ?_ _
    rw [minorPolynomial, AlgHom.map_det, lead, dif_pos hi, ← Matrix.det_transpose]
    convert PM.rfl' _ using 2
    ext u b : 2
    simp only [Matrix.of_apply, Matrix.transpose_apply, AlgHom.mapMatrix_apply, Matrix.map_apply]
    rw [cof_X_type Dw h _ _ _ _ (by have := b.isLt; simp only; omega)]
    rfl
  · have hi : (i : ℕ) + 1 ≤ n := by have := i.isLt; omega
    rw [map_pow, dif_pos hi, if_neg (not_inPsi_conj h t)]
    refine PM.pow ?_ _
    rw [minorPolynomial, AlgHom.map_det]
    convert jacobi_rev hi (gen c.F n t) (gen_det_ne_zero _ _ _) (fun u => Fin.rev (Fin.castLE hi u))
      (fun b => Fin.cast (by omega) (Fin.natAdd (n - (i.val + 1)) b))
      (fun u => by simp [Fin.val_rev]; omega) (fun b => by simp) using 2
    ext u b : 2
    simp only [Matrix.of_apply, AlgHom.mapMatrix_apply, Matrix.map_apply]
    rw [cof_X_conj Dw h _ _ _ _ (by have := u.isLt; simp only; omega)]
    rfl
end GlobalTheory.FrameReadHw
