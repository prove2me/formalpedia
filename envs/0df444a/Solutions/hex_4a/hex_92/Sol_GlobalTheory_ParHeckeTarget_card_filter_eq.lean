-- Prove2me | solution 1 for GlobalTheory.ParHeckeTarget.card_filter_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T14:46:07.125223+00:00
-- url     : https://prove2.me/submissions/b7a9f551-e7a4-47d9-97fa-46d04200ef02

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_c5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LowerDiagonalBlockAsGLMemIntegralGeneralLinear
import Definitions.hex_65.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CardFilterParahoricCosetsEqSchurCount
import Theorems.hex_7f.hex_27.Thm_GlobalTheory_ParHeckeTarget_val_lt_mul_right
import Theorems.hex_1f.hex_2d.Thm_GlobalTheory_ParHeckeTarget_nlow_mem
import Theorems.hex_4a.hex_f9.Thm_GlobalTheory_ParHeckeTarget_torus_int
import Theorems.hex_6b.hex_b2.Thm_GlobalTheory_ParHeckeTarget_nlow_mul_eq
import Theorems.hex_3a.hex_2a.Thm_GlobalTheory_ParHeckeTarget_inSupp_mul_iff
import Theorems.hex_2c.hex_a4.Thm_GlobalTheory_ParHeckeTarget_key_mem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_e3.hex_76.Thm_GlobalTheory_DatumEigen_val_det_blocks
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_80.hex_22.Thm_GlobalTheory_IndefiniteRowSideFullHecke_VolumeFlatSection_mem_parahoric
import Theorems.hex_f6.hex_59.Thm_GlobalTheory_ParHeckeSource_dg_mem
import Theorems.hex_69.hex_c4.Thm_GlobalTheory_ParHeckeSource_fromBlocks_diag_mul
import Theorems.hex_91.hex_1c.Thm_GlobalTheory_ParHeckeSource_isIntM_inv
import Theorems.hex_e1.hex_11.Thm_GlobalTheory_ParHeckeSource_isIntM_mul
import Theorems.hex_7a.hex_05.Thm_GlobalTheory_ParHeckeSource_isIntM_of_mem_KO
import Theorems.hex_18.hex_e1.Thm_GlobalTheory_ParHeckeSource_isIntM_of_mem_parahoric
import Theorems.hex_ed.hex_81.Thm_GlobalTheory_ParHeckeSource_isIntM_toBlocks
import Theorems.hex_62.hex_c2.Thm_GlobalTheory_ParHeckeSource_key_mem
import Theorems.hex_bd.hex_ff.Thm_GlobalTheory_ParHeckeSource_lowerDiagonalBlockAsGL_mem_integralGeneralLinear
import Theorems.hex_ab.hex_4b.Thm_GlobalTheory_ParHeckeSource_lowerDiagonalBlockAsGL_val_eq_toBlocks_two_two
import Theorems.hex_47.hex_75.Thm_GlobalTheory_ParHeckeSource_mtor_eq_dg
import Theorems.hex_4b.hex_26.Thm_GlobalTheory_ParHeckeSource_mul_fromBlocks_diag
import Theorems.hex_e0.hex_7c.Thm_GlobalTheory_ParHeckeSource_val_dg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf



set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke
noncomputable section
open GlobalTheory GlobalTheory.ParHeckeTarget
open GlobalTheory.ParHeckeSource
open Classical
namespace GlobalTheory.ParHeckeTarget
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (A D D' : Type) [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D'] (ϖ : kˣ), valuation k (ϖ : k) = uniformizer k → ∀ (s : Finset D') (R : Finset (GL (A ⊕ D') k)) d, IsReps (mtor ϖ (indic s)) R d → ∀ RK, IsRepsK (torusElt k D' ϖ (indic s)) RK → ∀ x : Matrix (A ⊕ D') (A ⊕ D) k, InSupp x → (R.filter fun j => InSupp (((j * mtor ϖ (indic s))⁻¹).1 * x)).card = (RK.filter fun g => ∀ i l, ((g⁻¹).1 * schur x) i l ∈ 𝒪[k]).card := by
  intro k _ _ _ _ A D D' _ _ _ _ _ _ ϖ hϖ s R d hR RK hRK x hx
  rw [mtor_eq_dg] at hR ⊢
  set T := torusElt k D' ϖ (indic s) with hTdef
  have hT : IsIntM T.val := torus_int hϖ s
  set S := schur x with hSdef
  have hν : ∀ i l, valuation k ((-(x.toBlocks₂₁ * x.toBlocks₁₁⁻¹)) i l) < 1 := by
    obtain ⟨i11, -, -, -⟩ := isIntM_toBlocks (show IsIntM x from hx.1)
    intro i l
    rw [Matrix.neg_apply, Valuation.map_neg]
    exact val_lt_mul_right (fun a b => hx.2.2 a b) (isIntM_inv i11 hx.2.1) i l
  set c := nlow (-(x.toBlocks₂₁ * x.toBlocks₁₁⁻¹)) with hcdef
  have hc : c ∈ parahoric k A D' := nlow_mem hν
  have hcx : c.val * x = fromBlocks x.toBlocks₁₁ x.toBlocks₁₂ 0 S := nlow_mul_eq hx
  have hJR : ∀ j ∈ R, j ∈ parahoric k A D' := fun j hj => (hR.1 j hj).1
  have hcond : ∀ j ∈ parahoric k A D', InSupp (((j * dg A T)⁻¹).val * x) ↔
      (∀ i l, valuation k (((T⁻¹).val * ((c * j)⁻¹).val.toBlocks₂₁) i l) < 1) ∧
        IsIntM ((T⁻¹).val * ((c * j)⁻¹).val.toBlocks₂₂ * S) := by
    intro j hj
    have hY : (c * j)⁻¹ ∈ parahoric k A D' := inv_mem (mul_mem hc hj)
    have e1 : (j * dg A T)⁻¹ = dg A T⁻¹ * (c * j)⁻¹ * c := by rw [map_inv]; group
    have e2 : (dg A T⁻¹ * (c * j)⁻¹).val = fromBlocks ((c * j)⁻¹).val.toBlocks₁₁ ((c * j)⁻¹).val.toBlocks₁₂
        ((T⁻¹).val * ((c * j)⁻¹).val.toBlocks₂₁) ((T⁻¹).val * ((c * j)⁻¹).val.toBlocks₂₂) := by
      rw [Units.val_mul, val_dg, fromBlocks_diag_mul]
    obtain ⟨y11, y12, -, -⟩ := isIntM_toBlocks (isIntM_of_mem_parahoric hY)
    rw [e1, Units.val_mul (dg A T⁻¹ * (c * j)⁻¹) c, Matrix.mul_assoc, hcx,
      inSupp_mul_iff hx _ (by rw [e2, toBlocks_fromBlocks₁₁]; exact y11)
        (by rw [e2, toBlocks_fromBlocks₁₁]; exact (GlobalTheory.DatumEigen.val_det_blocks hY).1)
        (by rw [e2, toBlocks_fromBlocks₁₂]; exact y12),
      e2, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  have hkey : ∀ j ∈ parahoric k A D', (∀ i l, valuation k (((T⁻¹).val * ((c * j)⁻¹).val.toBlocks₂₁) i l) < 1) →
      (c * j * dg A T)⁻¹ * dg A ((lowerDiagonalBlockAsGL ((c * j)⁻¹))⁻¹ * T) ∈ parahoric k A D' := fun j hj hl => by
    have hY : (c * j)⁻¹ ∈ parahoric k A D' := inv_mem (mul_mem hc hj)
    have := key_mem hY (lowerDiagonalBlockAsGL_mem_integralGeneralLinear hY) (lowerDiagonalBlockAsGL_val_eq_toBlocks_two_two hY) hT hl
    rw [show (c * j * dg A T)⁻¹ = dg A T⁻¹ * (c * j)⁻¹ by rw [map_inv]; group]
    exact this
  let pick : GL (A ⊕ D') k → GL D' k := fun j =>
    if h : ∃ g, g ∈ RK ∧ g⁻¹ * ((lowerDiagonalBlockAsGL ((c * j)⁻¹))⁻¹ * T) ∈ KO k D' then h.choose else 1
  have spec : ∀ j ∈ parahoric k A D', pick j ∈ RK ∧ (pick j)⁻¹ * ((lowerDiagonalBlockAsGL ((c * j)⁻¹))⁻¹ * T) ∈ KO k D' :=
    fun j hj => by
      have hY : (c * j)⁻¹ ∈ parahoric k A D' := inv_mem (mul_mem hc hj)
      have h := (hRK.2 _ (inv_mem (lowerDiagonalBlockAsGL_mem_integralGeneralLinear hY))).exists
      simp only [pick, dif_pos h]; exact h.choose_spec
  have uniq : ∀ j ∈ parahoric k A D', ∀ g ∈ RK, g⁻¹ * ((lowerDiagonalBlockAsGL ((c * j)⁻¹))⁻¹ * T) ∈ KO k D' → pick j = g :=
    fun j hj g hg h => (hRK.2 _ (inv_mem (lowerDiagonalBlockAsGL_mem_integralGeneralLinear (inv_mem (mul_mem hc hj))))).unique (spec j hj) ⟨hg, h⟩
  apply Finset.card_nbij pick
  · intro j hj
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter] at hj ⊢
    obtain ⟨hjR, hin⟩ := hj
    have hJ := hJR j hjR
    have hY : (c * j)⁻¹ ∈ parahoric k A D' := inv_mem (mul_mem hc hJ)
    obtain ⟨-, h22⟩ := (hcond j hJ).1 hin
    obtain ⟨hg, hK⟩ := spec j hJ
    refine ⟨hg, ?_⟩
    have e : ((pick j)⁻¹).val = ((pick j)⁻¹ * ((lowerDiagonalBlockAsGL ((c * j)⁻¹))⁻¹ * T)).val *
        ((T⁻¹).val * (lowerDiagonalBlockAsGL ((c * j)⁻¹)).val) := by
      rw [← Units.val_mul, ← Units.val_mul]; congr 1; group
    have : IsIntM (((pick j)⁻¹).val * S) := by
      rw [e, Matrix.mul_assoc, lowerDiagonalBlockAsGL_val_eq_toBlocks_two_two hY]
      exact isIntM_mul (isIntM_of_mem_KO hK) h22
    exact this
  · intro j₁ hj₁ j₂ hj₂ he
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hj₁ hj₂
    obtain ⟨h1R, h1⟩ := hj₁
    obtain ⟨h2R, h2⟩ := hj₂
    have hJ1 := hJR _ h1R
    have hJ2 := hJR _ h2R
    have m1 := hkey j₁ hJ1 ((hcond j₁ hJ1).1 h1).1
    have m2 := hkey j₂ hJ2 ((hcond j₂ hJ2).1 h2).1
    obtain ⟨-, hK1⟩ := spec j₁ hJ1
    obtain ⟨-, hK2⟩ := spec j₂ hJ2
    rw [he] at hK1
    have hm : (j₁ * dg A T)⁻¹ * (j₂ * dg A T) ∈ parahoric k A D' := by
      have := mul_mem (mul_mem (mul_mem m1 (dg_mem (inv_mem hK1))) (dg_mem hK2)) (inv_mem m2)
      convert this using 1
      simp only [map_mul, map_inv]; group
    exact (hR.2 j₂ hJ2).unique ⟨h1R, hm⟩ ⟨h2R, by simp⟩
  · intro g hg
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter] at hg
    obtain ⟨hgR, hSg⟩ := hg
    obtain ⟨κ, hκ, κ', hκ', hgdef⟩ := hRK.1 g hgR
    have hj₀ : c⁻¹ * dg A κ ∈ parahoric k A D' := mul_mem (inv_mem hc) (dg_mem hκ)
    obtain ⟨j, ⟨hjR, hm⟩, -⟩ := hR.2 _ hj₀
    set n := (j * dg A T)⁻¹ * (c⁻¹ * dg A κ * dg A T) with hndef
    have hJ := hJR j hjR
    have hY : (c * j)⁻¹ ∈ parahoric k A D' := inv_mem (mul_mem hc hJ)
    have eV : dg A T⁻¹ * (c * j)⁻¹ = n * dg A (κ * T)⁻¹ := by
      rw [hndef]; simp only [map_mul, map_inv]; group
    have hb : ∀ (P : Matrix (A ⊕ D') (A ⊕ D') k), P = (dg A T⁻¹ * (c * j)⁻¹).val →
        P.toBlocks₂₁ = (T⁻¹).val * ((c * j)⁻¹).val.toBlocks₂₁ ∧
          P.toBlocks₂₂ = (T⁻¹).val * ((c * j)⁻¹).val.toBlocks₂₂ := by
      rintro P rfl
      rw [Units.val_mul, val_dg, fromBlocks_diag_mul, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
      exact ⟨rfl, rfl⟩
    obtain ⟨h21, h22⟩ := hb _ (by rw [eV])
    rw [Units.val_mul, val_dg, mul_fromBlocks_diag, toBlocks_fromBlocks₂₁] at h21
    rw [Units.val_mul, val_dg, mul_fromBlocks_diag, toBlocks_fromBlocks₂₂] at h22
    have hE : lowerDiagonalBlockAsGL ((c * j)⁻¹) = T * lowerDiagonalBlockAsGL n * (κ * T)⁻¹ := by
      ext1
      rw [lowerDiagonalBlockAsGL_val_eq_toBlocks_two_two hY, Units.val_mul, Units.val_mul, lowerDiagonalBlockAsGL_val_eq_toBlocks_two_two hm, Matrix.mul_assoc, h22, ← Matrix.mul_assoc,
        ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
    have hpick : pick j = g := by
      refine uniq j hJ g hgR ?_
      rw [hE, hgdef, show (κ * T * κ')⁻¹ * ((T * lowerDiagonalBlockAsGL n * (κ * T)⁻¹)⁻¹ * T) = κ'⁻¹ * (lowerDiagonalBlockAsGL n)⁻¹ by group]
      exact mul_mem (inv_mem hκ') (inv_mem (lowerDiagonalBlockAsGL_mem_integralGeneralLinear hm))
    refine ⟨j, ?_, hpick⟩
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter]
    refine ⟨hjR, (hcond j hJ).2 ⟨fun i l => ?_, ?_⟩⟩
    · rw [← h21]; exact (mem_parahoric.1 hm).2 i l
    · rw [← h22, show (κ * T)⁻¹ = κ' * g⁻¹ by rw [hgdef]; group, Units.val_mul κ' g⁻¹, ← Matrix.mul_assoc,
        Matrix.mul_assoc]
      exact isIntM_mul (isIntM_mul (isIntM_toBlocks (isIntM_of_mem_parahoric hm)).2.2.2 (isIntM_of_mem_KO hκ')) hSg
end GlobalTheory.ParHeckeTarget
