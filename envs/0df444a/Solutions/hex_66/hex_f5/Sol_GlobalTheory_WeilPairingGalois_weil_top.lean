-- Prove2me | solution 1 for GlobalTheory.WeilPairingGalois.weil_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:28:44.836916+00:00
-- url     : https://prove2.me/submissions/83da1322-ec94-4bae-bf98-dc3a003c49ee

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_6d.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalStarComplexMultiplicationPointsStatement
import Definitions.hex_6d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisConjTaylorThetaTranslateStatement
import Definitions.hex_e2.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsRingEquivComplexCompEq
import Definitions.hex_ac.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilPairingGaloisEquivariantCmTorsion
import Theorems.hex_b6.hex_54.Thm_GlobalTheory_WeilPairingGalois_cj_top_mul
import Theorems.hex_bc.hex_a3.Thm_GlobalTheory_WeilPairingGalois_cj_one
import Theorems.hex_46.hex_0a.Thm_GlobalTheory_WeilPairingGalois_ee_add
import Theorems.hex_8c.hex_5a.Thm_GlobalTheory_WeilPairingGalois_latticeRiemannForm_add_left
import Theorems.hex_6f.hex_fc.Thm_GlobalTheory_WeilPairingGalois_latticeRiemannForm_add_right
import Theorems.hex_ad.hex_7e.Thm_GlobalTheory_WeilPairingGalois_latticeRiemannForm_natCast_mul_comm
import Theorems.hex_ed.hex_cf.Thm_GlobalTheory_WeilPairingGalois_expTwoPiI_latticeRiemannForm_of_mem
import Theorems.hex_cd.hex_c6.Thm_GlobalTheory_WeilPairingGalois_periodPair_of_isLattice
import Theorems.hex_b9.hex_1e.Thm_GlobalTheory_WeilPairingGalois_periodPair_conj
import Theorems.hex_16.hex_81.Thm_GlobalTheory_WeilPairingGalois_value_shift_sg
import Theorems.hex_3b.hex_d9.Thm_GlobalTheory_WeilPairingGalois_value_ne_zero
import Theorems.hex_aa.hex_f9.Thm_GlobalTheory_WeilPairingGalois_natMul_mem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_68.hex_ea.Thm_GlobalTheory_CurveLattice_lattice_of_curve
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_39.hex_c6.Thm_GlobalTheory_InducedType_induced_type
import Theorems.hex_18.hex_86.Thm_GlobalTheory_JetConj_JetRel_congr
import Theorems.hex_92.hex_a2.Thm_GlobalTheory_JetConj_JetRel_zero
import Theorems.hex_ae.hex_15.Thm_GlobalTheory_T_galStar_complexMultiplication_points
import Theorems.hex_3e.hex_8c.Thm_GlobalTheory_T_galois_conj_taylor_thetaTranslate
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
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
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk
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
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.WeilPairingGalois
namespace GlobalTheory.WeilPairingGalois
theorem _root_.solution (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (hc : Crv D cc δ)
    (s : (⊤ : IntermediateField ℚ ℂ) →ₐ[ℚ] ℂ) (hK : FixK D ⊤ s) (a b a' b' : ℂ) (m : ℕ) (hm : 0 < m)
    (ha : (m : ℂ) * a ∈ lamOf D cc δ) (hb : (m : ℂ) * b ∈ lamOf D cc δ)
    (haa : Adp1 ⊤ s (lamOf D cc δ) m a a') (hbb : Adp1 ⊤ s (lamOf D cc δ) m b b') :
    cj ⊤ s (ee (gl3FieldFirst (lamOf D cc δ) a b)) = ee (gl3FieldFirst (lamConj ⊤ s (lamOf D cc δ)) a' b') := by
  obtain ⟨L, hL⟩ := periodPair_of_isLattice _
    (GlobalTheory.CurveLattice.lattice_of_curve D (GlobalTheory.InducedType.induced_type D).1 cc δ hc).1
  obtain ⟨L', hL'⟩ := periodPair_conj L _ hL ⊤ s IntermediateField.mem_top IntermediateField.mem_top
  obtain ⟨hex, hun, -, hadd, -, hord, -⟩ :=
    GlobalTheory.T.galStar_complexMultiplication_points D cc δ hc ⊤ s hK IntermediateField.mem_top IntermediateField.mem_top
  have hgal := GlobalTheory.T.galois_conj_taylor_thetaTranslate D cc δ hc ⊤ s hK IntermediateField.mem_top IntermediateField.mem_top
  generalize lamOf D cc δ = Λ at *
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hmul : ∀ (n : ℕ) t t', StarPt ⊤ s Λ t t' → StarPt ⊤ s Λ (n * t) (n * t') := by
    intro n t t' h
    induction n with
    | zero => exact Or.inl ⟨by simp, by simp⟩
    | succ n ih => simpa [add_mul] using hadd _ _ _ _ ih h
  have ha' : (m : ℂ) * a' ∈ lamConj ⊤ s Λ := by
    have := (hord (m ^ 2) _ _ haa).1 (by convert ha using 1; push_cast; field_simp)
    convert this using 1; push_cast; field_simp
  have hb' : (m : ℂ) * b' ∈ lamConj ⊤ s Λ := by
    have := (hord (m ^ 2) _ _ hbb).1 (by convert hb using 1; push_cast; field_simp)
    convert this using 1; push_cast; field_simp
  have e1 : gl3FieldFirst Λ a b = gl3FieldFirst Λ (a / m) (m * b) := by
    rw [latticeRiemannForm_natCast_mul_comm]; congr 1; field_simp
  have e2 : gl3FieldFirst (lamConj ⊤ s Λ) a' b' = gl3FieldFirst (lamConj ⊤ s Λ) (a' / m) (m * b') := by
    rw [latticeRiemannForm_natCast_mul_comm]; congr 1; field_simp
  rw [e1, e2]
  rcases id haa with ⟨h1, h2⟩ | ⟨h1, -⟩
  · rw [expTwoPiI_latticeRiemannForm_of_mem L Λ hL h1 hb, expTwoPiI_latticeRiemannForm_of_mem L' _ hL' h2 hb', cj_one]
  obtain ⟨t, ht⟩ := hex (a / m / ((2 * (2 * m ^ 2) : ℕ) : ℂ))
    ⟨2 * (2 * m ^ 2) * m ^ 2, by positivity, by convert ha using 1; push_cast; field_simp⟩
    (Or.inr ⟨IntermediateField.mem_top, IntermediateField.mem_top⟩)
  obtain ⟨u, hu⟩ := hex (b / m / 2)
    ⟨2 * m ^ 2, by positivity, by convert hb using 1; push_cast; field_simp⟩
    (Or.inr ⟨IntermediateField.mem_top, IntermediateField.mem_top⟩)
  have hx : StarPt ⊤ s Λ (a / m) (4 * m ^ 2 * t) := by
    convert hmul (2 * (2 * m ^ 2)) _ _ ht using 1 <;> push_cast <;> field_simp <;> ring
  have hy : StarPt ⊤ s Λ (b / m) (2 * u) := by
    convert hmul 2 _ _ hu using 1 <;> push_cast <;> field_simp
  have hν := (hun _ _ _ hx).1 haa
  have hμ := (hun _ _ _ hy).1 hbb
  have hx' : 4 * m ^ 2 * t ∉ lamConj ⊤ s Λ := by
    rcases hx with h | h
    · exact absurd h.1 h1
    · exact h.2.1
  have hl' : 2 * m ^ 2 * u ∈ lamConj ⊤ s Λ := by
    have := (hord (m ^ 2) _ _ hy).1 (by convert hb using 1; push_cast; field_simp)
    convert this using 1; push_cast; ring
  have g1 := hgal (a / m) (4 * m ^ 2 * t) (2 * m ^ 2) (by positivity)
    (by convert ha using 1; push_cast; field_simp)
    (by unfold Adp1; convert ht using 1; push_cast; field_simp; ring)
    (fun _ => IntermediateField.mem_top) 0
  have g2 := hgal (a / m + 2 * (m * b)) (4 * m ^ 2 * t + 2 * (2 * m ^ 2 * u)) (2 * m ^ 2) (by positivity)
    (by convert Λ.add_mem ha (natMul_mem (2 * m ^ 2) hb) using 1; push_cast; field_simp)
    (by unfold Adp1; convert hadd _ _ _ _ ht hu using 1 <;> push_cast <;> field_simp <;> ring)
    (fun _ => IntermediateField.mem_top) 0
  rw [value_shift_sg L Λ hL _ hb, value_shift_sg L' _ hL' _ hl', cj_top_mul, g1] at g2
  rw [mul_right_cancel₀ (value_ne_zero L' _ hL' hx') g2]
  have e3 : (4 * m ^ 2 * t : ℂ) = a' / m + (4 * m ^ 2 * t - a' / m) := by ring
  have e4 : (2 * m ^ 2 * u : ℂ) = m * b' + m * (m * (2 * u - b' / m)) := by field_simp; ring
  rw [e3, latticeRiemannForm_add_left, ee_add, expTwoPiI_latticeRiemannForm_of_mem L' _ hL' hν hl', mul_one, e4, latticeRiemannForm_add_right, ee_add,
    latticeRiemannForm_natCast_mul_comm _ m _ (m * _), latticeRiemannForm_natCast_mul_comm _ m _ (2 * u - _),
    expTwoPiI_latticeRiemannForm_of_mem L' _ hL' (by convert ha' using 1; field_simp) hμ, mul_one]
end GlobalTheory.WeilPairingGalois
