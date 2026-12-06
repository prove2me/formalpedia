-- Prove2me | solution 2 for GlobalTheory.SymChain.RowShift.exists_mem_iter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:45:45.459089+00:00
-- url     : https://prove2.me/submissions/7b068d46-04c0-4351-aa81-851268608104

import Mathlib
import Definitions.hex_61.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_AllPositions
import Definitions.hex_d2.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IteratedDepthOneLevelCharacterClosedForm
import Definitions.hex_6e.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymLevelChainTestFunctionAddRow
import Theorems.hex_6f.hex_13.Thm_GlobalTheory_SymChain_RowShift_exists_add_row
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b0.hex_20.Thm_GlobalTheory_SymBridge_iter_lam_closed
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain
open GlobalTheory GlobalTheory.SymChain GlobalTheory.SymChain.RowShift
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {s κ : ℕ} (S : SymData k s κ) (t : Type) [Fintype t] [DecidableEq t]
namespace GlobalTheory.SymChain.RowShift
theorem _root_.solution (hP : S.Pattern t) (j : ℕ) (q : Fin (s + 1)) (hq : q.val + 1 ≤ S.ρ)
    (w : Ix (Fin κ ⊕ Fin (s + 1)) t j → k) (hw : ∀ b, w b ∈ 𝒪[k])
    (h0 : ∀ l : Fin (s + 1), l.val ≤ q.val + 1 → w (.inl (.inr l)) = 0) (μ : kˣ →* ℂˣ) (hμ : IsTame μ)
    (g : (S.P.iter t S.μ S.tame j).J) :
    ∃ g' : (S.P.iter t S.μ S.tame j).J,
      g'.1.val = g.1.val + vecMulVec (Pi.single (.inl (.inr q)) 1) w ∧
      (S.P.iter t S.μ S.tame j).rho μ g' = (S.P.iter t S.μ S.tame j).rho μ g := by
  obtain ⟨hg, hgp⟩ := (hP j g.1).1 g.2
  obtain ⟨hgi, hgip⟩ := (hP j g.1⁻¹).1 (inv_mem g.2)
  obtain ⟨g', hg', e, hd⟩ := exists_add_row hg (.inl (.inr q)) w hw (by
    refine Valuation.map_sum_lt _ one_ne_zero fun b _ => ?_
    by_cases hb : w b = 0
    · simp [hb]
    · have hne : b ≠ .inl (.inr q) := by
        rintro rfl; exact hb (h0 q (by omega))
      have hnf : ¬ FreeIx S.ρ b (.inl (.inr q)) := by
        rcases b with (b | b) | b
        · simp only [FreeIx, FreeTop]; omega
        · simp only [FreeIx, FreeTop]
          intro hlt
          exact hb (h0 b (by have := Fin.lt_def.1 hlt; omega))
        · simp [FreeIx]
      have := hgip b _ hnf
      rw [Matrix.one_apply_ne hne, sub_zero] at this
      rw [map_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_right (hw b) zero_le this)
  have ent : ∀ a b, (a ≠ .inl (.inr q) ∨ w b = 0) → g'.val a b = g.1.val a b := by
    intro a b hab
    rw [e, Matrix.add_apply, vecMulVec_apply]
    rcases hab with hab | hab
    · rw [Pi.single_eq_of_ne hab, zero_mul, add_zero]
    · rw [hab, mul_zero, add_zero]
  have hm : g' ∈ (S.P.iter t S.μ S.tame j).J := by
    refine (hP j g').2 ⟨hg', fun a b hab => ?_⟩
    rw [ent a b]
    · exact hgp a b hab
    · by_cases ha : a = .inl (.inr q)
      · subst ha
        right
        rcases b with (b | b) | b
        · simp only [FreeIx, FreeTop] at hab; omega
        · simp only [FreeIx, FreeTop] at hab
          exact h0 b (by have := Fin.lt_def.not.1 hab; omega)
        · simp [FreeIx] at hab
      · exact Or.inl ha
  refine ⟨⟨g', hm⟩, e, ?_⟩
  rw [TypeDatum.rho_apply, TypeDatum.rho_apply, hd μ hμ]
  congr 1
  obtain ⟨a, D, ea, hD, el⟩ := GlobalTheory.SymBridge.iter_lam_closed k _ t S.P S.μ S.tame j g
  obtain ⟨a', D', ea', hD', el'⟩ := GlobalTheory.SymBridge.iter_lam_closed k _ t S.P S.μ S.tame j ⟨g', hm⟩
  have eD : D' = D := by
    funext i
    refine Units.ext ?_
    rw [(hD i).2, (hD' i).2]
    ext x y
    exact ent _ _ (Or.inl (by simp))
  have ela : S.P.lam a' = S.P.lam a := by
    refine Units.ext ?_
    rw [S.sym.2, S.sym.2]
    have e1 : simpleSum a'.1 = simpleSum a.1 := by
      unfold simpleSum
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      split_ifs with hxy
      · rw [ea, ea']
        refine ent _ _ ?_
        by_cases hx : x = q
        · subst hx; exact Or.inr (h0 y hxy.le)
        · exact Or.inl (by simpa using hx)
      · rfl
    have e2 : a'.1.val.toBlocks₁₁ = a.1.val.toBlocks₁₁ := by
      rw [ea, ea']
      ext x y
      exact ent _ _ (Or.inl (by simp))
    rw [e1, e2]
  rw [el, el', eD, ela]
end GlobalTheory.SymChain.RowShift
