-- Prove2me | solution 1 for GlobalTheory.GLm.Cell.sum_cell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:35:13.860036+00:00
-- url     : https://prove2.me/submissions/7ce400a8-9970-414b-ba74-c310287934fd

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_60.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFiel
import Definitions.hex_2f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MackeyCellTermOfBlockSizes
import Theorems.hex_cb.hex_00.Thm_GlobalTheory_GLm_Cell_coe_toG
import Theorems.hex_73.hex_ee.Thm_GlobalTheory_GLm_Cell_toG_coe
import Theorems.hex_db.hex_c8.Thm_GlobalTheory_GLm_Cell_isUnit_of_blocks
import Theorems.hex_48.hex_9e.Thm_GlobalTheory_GLm_Cell_coe_conj
import Theorems.hex_fc.hex_db.Thm_GlobalTheory_GLm_Cell_bM_spec
import Theorems.hex_9b.hex_c4.Thm_GlobalTheory_GLm_Cell_blocks_spec
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5e.hex_d5.Thm_GlobalTheory_GLm_ParBasic_par_basic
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
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.Cell
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
set_option synthInstance.maxSize 2000
namespace GlobalTheory.GLm.Cell
theorem _root_.solution (p q r s : ℕ) (Λ : Gn g (p + q) → Gn g (r + s) → ℂ) (Φ : Gn g (p + r) → Gn g (q + s) → ℂ) :
    (∑ τ : Tup g p q r s, if Good τ then Λ τ.2.2.1 τ.2.2.2.1 * Φ τ.2.2.2.2.1 τ.2.2.2.2.2 else 0) =
    ∑ x : Gn g (p + q + (r + s)), if InPar (p + q) (x : Mt g (p + q + (r + s))) ∧
        InPar (p + r) (cj (p + r) (p + q) p (x : Mt g (p + q + (r + s)))) then
      Λ (toG (tl (p + q) (x : Mt g (p + q + (r + s))))) (toG (br (p + q) (r + s) (x : Mt g (p + q + (r + s))))) *
      Φ (toG (tl (p + r) (cj (p + r) (p + q) p (x : Mt g (p + q + (r + s))))))
        (toG (br (p + r) (q + s) (cj (p + r) (p + q) p (x : Mt g (p + q + (r + s)))))) else 0 := by
  have key : ∀ τ : Tup g p q r s, Good τ → ((toG (asm τ) : Gn g _) : Mt g _) = asm τ ∧
      Ov (p + q) (r + s) (asm τ) τ.2.2.1 τ.2.2.2.1 ∧
      Ov (p + r) (q + s) (cj (p + r) (p + q) p (asm τ)) τ.2.2.2.2.1 τ.2.2.2.2.2 ∧ cor p q r s (asm τ) = τ.1 := by
    intro τ h
    have k := bM_spec τ.1 h.1 h.2.1 h.2.2.1 h.2.2.2
    refine ⟨coe_toG (isUnit_of_blocks _ k.1.1 ?_ ?_), k⟩
    · rw [asm, k.1.2.1]; exact Units.isUnit _
    · rw [asm, k.1.2.2]; exact Units.isUnit _
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun τ _ => toG (asm τ)) ?_ ?_ ?_ ?_
  · intro τ hτ
    have k := key τ (Finset.mem_filter.1 hτ).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [k.1]; exact ⟨k.2.1.1, k.2.2.1.1⟩
  · intro τ hτ τ' hτ' e
    have h := (Finset.mem_filter.1 hτ).2
    have h' := (Finset.mem_filter.1 hτ').2
    have k := key τ h
    have k' := key τ' h'
    have e' : asm τ = asm τ' := by rw [← k.1, ← k'.1]; exact congrArg Units.val e
    rw [e'] at k
    obtain ⟨E, ⟨⟨y₁, y₂⟩, y₃, y₄⟩, z, z', t, t'⟩ := τ
    obtain ⟨E', ⟨⟨w₁, w₂⟩, w₃, w₄⟩, Z, Z', T, T'⟩ := τ'
    obtain rfl : E = E' := k.2.2.2.symm.trans k'.2.2.2
    obtain rfl : z = Z := Units.ext (k.2.1.2.1.symm.trans k'.2.1.2.1)
    obtain rfl : z' = Z' := Units.ext (k.2.1.2.2.symm.trans k'.2.1.2.2)
    obtain rfl : t = T := Units.ext (k.2.2.1.2.1.symm.trans k'.2.2.1.2.1)
    obtain rfl : t' = T' := Units.ext (k.2.2.1.2.2.symm.trans k'.2.2.1.2.2)
    obtain rfl : y₁ = w₁ := Units.ext (h.1.2.1.symm.trans h'.1.2.1)
    obtain rfl : y₃ = w₃ := Units.ext (h.1.2.2.symm.trans h'.1.2.2)
    obtain rfl : y₂ = w₂ := Units.ext (h.2.1.2.1.symm.trans h'.2.1.2.1)
    obtain rfl : y₄ = w₄ := Units.ext (h.2.1.2.2.symm.trans h'.2.1.2.2)
    rfl
  · intro x hx
    obtain ⟨h, h'⟩ := (Finset.mem_filter.1 hx).2
    obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := blocks_spec h h'
    obtain ⟨⟨z, hz⟩, ⟨z', hz'⟩⟩ := (GlobalTheory.GLm.ParBasic.par_basic g (p + q) (r + s) _ rfl).2.2.1 x h
    have ec := coe_conj (p + r) (p + q) p (p + q + (r + s)) (by omega) (by omega) (by omega) x
    obtain ⟨⟨t, ht⟩, ⟨t', ht'⟩⟩ := (GlobalTheory.GLm.ParBasic.par_basic g (p + r) (q + s) _ (by omega)).2.2.1 _ (ec ▸ h')
    rw [ec] at ht ht'
    rw [← hz] at b₁ b₅
    rw [← hz'] at b₂ b₅
    rw [← ht] at b₃ b₅
    rw [← ht'] at b₄ b₅
    obtain ⟨⟨y₁, hy₁⟩, ⟨y₃, hy₃⟩⟩ := (GlobalTheory.GLm.ParBasic.par_basic g p q _ rfl).2.2.1 z b₁.1
    obtain ⟨⟨y₂, hy₂⟩, ⟨y₄, hy₄⟩⟩ := (GlobalTheory.GLm.ParBasic.par_basic g r s _ rfl).2.2.1 z' b₂.1
    rw [b₁.2.1] at hy₁
    rw [b₁.2.2] at hy₃
    rw [b₂.2.1] at hy₂
    rw [b₂.2.2] at hy₄
    rw [← hy₁, ← hy₃] at b₁
    rw [← hy₂, ← hy₄] at b₂
    rw [← hy₁, ← hy₂] at b₃
    rw [← hy₃, ← hy₄] at b₄
    refine ⟨(cor p q r s x.val, ((y₁, y₂), (y₃, y₄)), z, z', t, t'),
      Finset.mem_filter.2 ⟨Finset.mem_univ _, b₁, b₂, b₃, b₄⟩, ?_⟩
    show toG (bM p q r s _ _ _ _ _) = x
    rw [b₅, toG_coe]
  · intro τ hτ
    have k := key τ (Finset.mem_filter.1 hτ).2
    rw [k.1, k.2.1.2.1, k.2.1.2.2, k.2.2.1.2.1, k.2.2.1.2.2]
    simp only [toG_coe]
end GlobalTheory.GLm.Cell
