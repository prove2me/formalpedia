-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.srcInjAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:17:31.903481+00:00
-- url     : https://prove2.me/submissions/2c6a25b1-3143-4be3-9929-77b1b1b9126f

import Definitions.hex_4f.hex_9c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KLettersDegEven
import Definitions.hex_83.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentChainDegreeEven
import Theorems.hex_c3.hex_0b.Thm_Formalism_MainNotions_ColumnSystems_Pf_jE_S
import Theorems.hex_b3.hex_b2.Thm_Formalism_MainNotions_ColumnSystems_Pf_level_bounds
import Theorems.hex_ed.hex_c2.Thm_Formalism_MainNotions_ColumnSystems_Pf_levW
import Theorems.hex_b1.hex_af.Thm_Formalism_MainNotions_ColumnSystems_Pf_levE
import Theorems.hex_b1.hex_67.Thm_Formalism_MainNotions_ColumnSystems_Pf_levU
import Theorems.hex_d0.hex_16.Thm_Formalism_MainNotions_ColumnSystems_Pf_jE_at
import Theorems.hex_32.hex_b4.Thm_Formalism_MainNotions_ColumnSystems_Pf_segBlock_ext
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
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Function
variable {s r : ℕ}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution : SrcInjAt := by
  intro C0 CE1 CE2 X _ j m rz ry z z' hz hz' hka hjp
  obtain ⟨b, ⟨jl, jp⟩, ka⟩ := z
  obtain ⟨b', ⟨jl', jp'⟩, ka'⟩ := z'
  dsimp only at hka hjp
  subst hka hjp
  obtain ⟨⟨hK, hrz, hry⟩, hL, hch, -⟩ := hz
  obtain ⟨⟨hK', hrz', hry'⟩, hL', hch', -⟩ := hz'
  dsimp only at hK hrz hry hL hch hK' hrz' hry' hL' hch'
  have hdeg : ∀ a, ((BD C0 CE1 CE2 X j m b).lettersAt jl jp).deg a = ((BD C0 CE1 CE2 X j m b').lettersAt jl' jp).deg a := by
    intro a
    have h1 := hch.2 a
    have h2 := hch'.2 a
    by_cases hv : ((BD C0 CE1 CE2 X j m b).lettersAt jl jp).vec a = true
    · have hv' : ((BD C0 CE1 CE2 X j m b').lettersAt jl' jp).vec a = true := hv
      rw [if_pos hv] at h1
      rw [if_pos hv'] at h2
      exact_mod_cast h1.2.2.symm.trans h2.2.2
    · have hv' : ¬ ((BD C0 CE1 CE2 X j m b').lettersAt jl' jp).vec a = true := hv
      rw [if_neg hv] at h1
      rw [if_neg hv'] at h2
      exact_mod_cast h1.2.2.symm.trans h2.2.2
  have hC : ∀ i, coarseC X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) b i =
      coarseC X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) b' i := fun i => by
    unfold coarseC
    rw [hry, hry']
  have hB := level_bounds _ _ _ _ _ _ _ _ hL
  have hB' := level_bounds _ _ _ _ _ _ _ _ hL'
  have key : ∀ i : Fin (segS X.TT j), b.o i = b'.o i ∧ b.w i = b'.w i ∧ b.sg i = b'.sg i ∧
      jE (X.seg C0 CE1 CE2 j) jl i.val = jE (X.seg C0 CE1 CE2 j) jl' i.val := by
    intro i
    have dW := hdeg ⟨2 * i.val, by omega⟩
    have dE := hdeg ⟨2 * i.val + 1, by omega⟩
    rw [levW, levW] at dW
    rw [levE, levE] at dE
    have hCi := hC i
    rcases Nat.lt_or_ge i.val (X.seg C0 CE1 CE2 j).sigma with h | h
    · obtain ⟨ho, -, hsg, -, -⟩ := hK.2.2.1 i h
      obtain ⟨ho', -, hsg', -, -⟩ := hK'.2.2.1 i h
      rw [if_pos h, if_pos h, jE_S _ _ h, jE_S _ _ h] at dW dE
      rw [jE_S _ _ h, jE_S _ _ h]
      refine ⟨by omega, by omega, by omega, rfl⟩
    · obtain ⟨-, -, hw, hsg⟩ := hK.2.1 i h
      obtain ⟨-, -, hw', hsg'⟩ := hK'.2.1 i h
      have b1 := hB.1 i h
      have b2 := hB'.1 i h
      rw [if_neg (by omega), if_neg (by omega)] at dW dE
      refine ⟨by omega, by omega, by omega, by omega⟩
  have hU := hdeg ⟨2 * segS X.TT j, by omega⟩
  rw [levU, levU] at hU
  have hbb : b = b' := segBlock_ext b b' (hrz.trans hrz'.symm) (hry.trans hry'.symm) (funext fun i => (key i).1)
    (funext fun i => (key i).2.1) (funext fun i => (key i).2.2.1) (by have := hB.2; have := hB'.2; omega)
  have hjl : jl = jl' := by
    funext l
    have hl : l.val < segS X.TT j - (X.seg C0 CE1 CE2 j).sigma := l.2
    have := (key ⟨(X.seg C0 CE1 CE2 j).sigma + l.val, by omega⟩).2.2.2
    rw [jE_at, jE_at] at this
    exact this
  rw [hbb, hjl]
end Formalism.MainNotions.ColumnSystems.Pf
