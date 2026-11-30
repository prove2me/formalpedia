-- Prove2me | solution 1 for GlobalTheory.endDeterminedOnTorsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:59:03.327241+00:00
-- url     : https://prove2.me/submissions/56ac5a23-5b37-425b-9bcd-74879ab85044

import Mathlib
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_12.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsIntegralOfIsAbelianSchemeField
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_AppLESurjective
import Definitions.hex_2a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_CardZerosOnTorsionCosetLe
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueDescendOfTorsionInvariant
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_8e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_EqOfAgreeOnTorsion
import Theorems.hex_a6.hex_08.Thm_GlobalTheory_EndOnTorsion_sum_pull_act
import Theorems.hex_01.hex_06.Thm_GlobalTheory_EndOnTorsion_eq_of_agree_on_torsion
import Theorems.hex_3a.hex_4e.Thm_GlobalTheory_EndOnTorsion_eq_of_dim_zero
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_55.hex_b5.Thm_GlobalTheory_ThetaPtDet_act_natCast
import Theorems.hex_d4.hex_00.Thm_GlobalTheory_ThetaPtDet_conclusion_natCast
import Theorems.hex_9d.hex_28.Thm_GlobalTheory_polAV_isIntegral_of_isAlgClosed
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open CechPic EndOnTorsion
namespace GlobalTheory
theorem _root_.solution : Out.Laws →
    (∀ (K : Type) [Field K] [IsAlgClosed K] (P : Out.PolAV (Sp K)) (N d k : ℕ) (b : Out.baseOver (Sp K) ⟶ P.A),
      1 ≤ P.g → 4 ≤ N → (k : K) ≠ 0 → ∀ s : (lbPow P.L (N * d)).Sec, (∃ j, s.f j ≠ 0) →
      Nat.card {x : Out.baseOver (Sp K) ⟶ P.A // x ^ k = b ∧ ¬ ⊤ ≤ x.left ⁻¹ᵁ Out.nonzeroLocus s} ≤
        N ^ P.g * P.g.factorial * d * k ^ (2 * P.g - 2)) →
    EndDeterminedOnTorsionSt := by
  rintro laws hZ g c M hc K _ _ hM P P' rfl - φ ⟨hφ, hφL⟩ O _ _ ρ ρ' a ⟨m, r, b, hm, hb⟩ hx
  rcases Nat.eq_zero_or_pos P.g with hg | hg
  · exact eq_of_dim_zero P P' hg _ _ (hx 1 (one_pow _))
  have := ρ'.hom a
  have hl : pull φ.hom.left (cls P'.L P'.isLB) = cls P.L P.isLB :=
    (cls_eq_iff (pull_isLB P'.isLB _) P.isLB).2 hφL
  have e₁ : ρ.act (m * a) ≫ φ.hom = mulA P.A m ≫ ρ.act a ≫ φ.hom := by
    rw [Nat.cast_comm, ρ.map_mul, ThetaPtDet.act_natCast ρ.toRingAct, Category.assoc]
  have e₂ : φ.hom ≫ ρ'.act (m * a) = mulA P.A m ≫ φ.hom ≫ ρ'.act a := by
    rw [Nat.cast_comm, ρ'.map_mul, ← Category.assoc,
      ← ThetaPtDet.conclusion_natCast P P' φ ⟨hφ, hφL⟩ ρ ρ' m, ThetaPtDet.act_natCast ρ.toRingAct, Category.assoc]
  have e₃ : ρ.act (m * a) ≫ φ.hom = (ρ.act a ≫ φ.hom) ^ m := by
    have := ρ.hom a
    rw [e₁, MonObj.pow_comp, Category.id_comp]
  have e₄ : φ.hom ≫ ρ'.act (m * a) = (φ.hom ≫ ρ'.act a) ^ m := by
    rw [e₂, MonObj.pow_comp, Category.id_comp]
  have key : ρ.act (m * a) ≫ φ.hom = φ.hom ≫ ρ'.act (m * a) := by
    refine eq_of_agree_on_torsion laws.ample laws.mulN P P' hM hg hc (hZ K P 4 (2 * c) M 1 hg le_rfl hM) _ _
      (I := Fin r ⊕ Fin r) (Sum.elim (fun l => (ρ.act (b l)).left ≫ φ.hom.left)
        fun l => φ.hom.left ≫ (ρ'.act (b l)).left) ?_ fun x h => ?_
    · have h₁ := sum_pull_act P ρ laws.mulPull laws.cube _ b hb
      have h₂ := congrArg (pull φ.hom.left) (sum_pull_act P' ρ' laws.mulPull laws.cube _ b hb)
      rw [map_add, map_sum, map_nsmul _ (4 * c), hl] at h₂
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Over.comp_left, pull_comp,
        map_nsmul (pull φ.hom.left) 4 (cls P'.L P'.isLB), hl]
      rw [add_add_add_comm, h₁, h₂]
      module
    · rw [e₃, e₄, MonObj.comp_pow, MonObj.comp_pow, hx x h]
  rw [e₁, e₂] at key
  have := polAV_isIntegral_of_isAlgClosed K P
  have := P'.isAb.proper
  have := (laws.mulN _ P m hm).2.2.1
  exact Over.OverMorphism.ext (ext_of_isDominant_of_isSeparated P'.A.hom ((Over.w _).trans (Over.w _).symm)
    (mulA P.A m).left (congrArg (·.left) key))
end GlobalTheory
