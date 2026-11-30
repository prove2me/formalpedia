-- Prove2me | solution 1 for GlobalTheory.ThGal.exists_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:26:04.398283+00:00
-- url     : https://prove2.me/submissions/72ab0a25-00bf-4d57-bb96-370f5fa2ea91

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_85.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpecialLinearGroupIntMapZmodSurjective
import Definitions.hex_e2.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsCuspFunctionalValueGalBEquivariant
import Theorems.hex_d3.hex_fb.Thm_GlobalTheory_ThGal_exists_root
import Theorems.hex_12.hex_53.Thm_GlobalTheory_ThGal_recip_zmod
import Theorems.hex_95.hex_a8.Thm_GlobalTheory_ThGal_cast_of_dvd
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_d7.hex_aa.Thm_GlobalTheory_specialLinearGroup_map_intCast_zmod_surjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk



set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion GlobalTheory.Glue
open scoped MatrixGroups
open GlobalTheory GlobalTheory.ThGal
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.ThGal
theorem _root_.solution [IsAlgClosed Ω] (X : Tower Ω ε) (s : Ω ≃ₐ[ℚ] Ω) (N l n : ℕ) (hl : 0 < l) (f : X.K)
    (hf : Inv X (CongruenceSubgroup.Gamma1 (N * l ^ n)) f) (δ : SL(2, ℤ))
    (h1 : δ ∈ CongruenceSubgroup.Gamma1 N) (h2 : -δ ∈ CongruenceSubgroup.Gamma (l ^ n)) :
    ∃ δ' : SL(2, ℤ), δ' ∈ CongruenceSubgroup.Gamma1 N ∧ -δ' ∈ CongruenceSubgroup.Gamma (l ^ n) ∧
      X.gal s (X.sl (ofSL δ') f) = X.sl (ofSL δ) (X.gal s f) := by
  rw [CongruenceSubgroup.Gamma1_mem] at h1
  rw [CongruenceSubgroup.Gamma_mem] at h2
  simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.cast_neg] at h2
  obtain ⟨g00, g01, g10, g11⟩ := h2
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    obtain ⟨M0, h0, hlev⟩ := X.level f
    obtain ⟨ζ, d, e, hζ, hd, hde⟩ := exists_root s M0 h0
    obtain ⟨a, b, c⟩ := h1
    have a' : (δ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1 := by simpa using a
    have b' : (δ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 := by simpa using b
    have c' : (δ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := by simpa using c
    refine ⟨ModularGroup.T ^ (e * en δ 0 1), ?_, ?_, ?_⟩
    · rw [CongruenceSubgroup.Gamma1_mem]; simp [ModularGroup.coe_T_zpow]
    · rw [CongruenceSubgroup.Gamma_mem]
      rw [a'] at g00
      simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, ModularGroup.coe_T_zpow, en]
      refine ⟨by simpa using g00, ?_, by simp, by simpa using g00⟩
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
        Matrix.cons_val_fin_one, Matrix.head_cons, Int.cast_neg, Int.cast_mul]
      rw [mul_comm, ← neg_mul, g01, zero_mul]
    · apply recip_zmod X s M0 h0 f hlev ζ hζ d e hd hde δ
      · simp [en, ModularGroup.coe_T_zpow, a']
      · simp [en, ModularGroup.coe_T_zpow]
      · simp [en, ModularGroup.coe_T_zpow, c']
      · simp [en, ModularGroup.coe_T_zpow, b']
  · set M1 := N * l ^ n with hM1def
    have hM1 : 0 < M1 := Nat.mul_pos hN (pow_pos hl n)
    have hlev : ∀ g ∈ CongruenceSubgroup.Gamma M1, X.sl (ofSL g) f = f := by
      intro g hg
      apply hf g
      rw [CongruenceSubgroup.Gamma_mem] at hg
      rw [CongruenceSubgroup.Gamma1_mem]
      exact ⟨hg.1, hg.2.2.2, hg.2.2.1⟩
    obtain ⟨ζ, d, e, hζ, hd, hde⟩ := exists_root s M1 hM1
    let m : Matrix (Fin 2) (Fin 2) (ZMod M1) :=
      !![(en δ 0 0 : ZMod M1), e * en δ 0 1; d * en δ 1 0, en δ 1 1]
    have hm : m.det = 1 := by
      rw [Matrix.det_fin_two_of]
      have hdet : en δ 0 0 * en δ 1 1 - en δ 0 1 * en δ 1 0 = 1 := by
        have := δ.det_coe; rw [Matrix.det_fin_two] at this; exact this
      have := congrArg (fun z : ℤ => (z : ZMod M1)) hdet
      push_cast at this
      linear_combination this - ((en δ 0 1 : ZMod M1) * en δ 1 0) * hde
    obtain ⟨δ', hδ'⟩ := GlobalTheory.specialLinearGroup_map_intCast_zmod_surjective M1 ⟨m, hm⟩
    have he : ∀ i j, (((δ' : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) : ZMod M1) = m i j := fun i j => by
      have := congrArg (fun g : SL(2, ZMod M1) => (g : Matrix (Fin 2) (Fin 2) (ZMod M1)) i j) hδ'
      simpa [Matrix.SpecialLinearGroup.map_apply_coe] using this
    have e00 : (en δ' 0 0 : ZMod M1) = en δ 0 0 := he 0 0
    have e01 : (en δ' 0 1 : ZMod M1) = ((e * en δ 0 1 : ℤ) : ZMod M1) := by rw [Int.cast_mul]; exact he 0 1
    have e10 : (en δ' 1 0 : ZMod M1) = ((d * en δ 1 0 : ℤ) : ZMod M1) := by rw [Int.cast_mul]; exact he 1 0
    have e11 : (en δ' 1 1 : ZMod M1) = en δ 1 1 := he 1 1
    have dN : N ∣ M1 := Dvd.intro _ rfl
    have dl : l ^ n ∣ M1 := Dvd.intro_left _ rfl
    refine ⟨δ', ?_, ?_, ?_⟩
    · rw [CongruenceSubgroup.Gamma1_mem]
      obtain ⟨a, b, c⟩ := h1
      refine ⟨?_, ?_, ?_⟩
      · exact (cast_of_dvd dN _ _ e00).trans a
      · exact (cast_of_dvd dN _ _ e11).trans b
      · refine (cast_of_dvd dN _ _ e10).trans ?_
        rw [Int.cast_mul, show ((en δ 1 0 : ℤ) : ZMod N) = 0 from c, mul_zero]
    · rw [CongruenceSubgroup.Gamma_mem]
      simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.cast_neg]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [show (((δ' : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) : ZMod (l ^ n)) = en δ 0 0 from cast_of_dvd dl _ _ e00]
        exact g00
      · rw [show (((δ' : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℤ) : ZMod (l ^ n)) = ((e * en δ 0 1 : ℤ) : ZMod (l ^ n)) from
          cast_of_dvd dl _ _ e01]
        push_cast; rw [← mul_neg]; rw [show -((en δ 0 1 : ℤ) : ZMod (l ^ n)) = 0 from g01, mul_zero]
      · rw [show (((δ' : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) : ZMod (l ^ n)) = ((d * en δ 1 0 : ℤ) : ZMod (l ^ n)) from
          cast_of_dvd dl _ _ e10]
        push_cast; rw [← mul_neg]; rw [show -((en δ 1 0 : ℤ) : ZMod (l ^ n)) = 0 from g10, mul_zero]
      · rw [show (((δ' : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) : ZMod (l ^ n)) = en δ 1 1 from cast_of_dvd dl _ _ e11]
        exact g11
    · exact recip_zmod X s M1 hM1 f hlev ζ hζ d e hd hde δ δ' e00 (by rw [e01]; push_cast; rfl)
        (by rw [e10]; push_cast; rfl) e11
end GlobalTheory.ThGal
