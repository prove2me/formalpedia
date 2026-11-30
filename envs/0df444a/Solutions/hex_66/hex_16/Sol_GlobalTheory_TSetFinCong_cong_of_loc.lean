-- Prove2me | solution 1 for GlobalTheory.TSetFinCong.cong_of_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:24:27.456272+00:00
-- url     : https://prove2.me/submissions/055bf11d-9acf-4f01-8c52-ca9b77d8614e

import Mathlib
import Definitions.hex_8f.hex_39.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsAut
import Definitions.hex_a2.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteCosetsHeckeSetAtSplitPlaceOutsideLevel
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_32.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegerUnitSplitPlaceConjugatePrime
import Definitions.hex_09.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteImageHeckeSetSplitPlaceCosets
import Theorems.hex_2a.hex_26.Thm_GlobalTheory_TSetFinCong_IntM_add
import Theorems.hex_ba.hex_c0.Thm_GlobalTheory_TSetFinCong_IntM_smul
import Theorems.hex_4c.hex_24.Thm_GlobalTheory_TSetFinCong_IntM_one
import Theorems.hex_bb.hex_d4.Thm_GlobalTheory_TSetFinCong_natCast_le_one
import Theorems.hex_82.hex_bb.Thm_GlobalTheory_TSetFinCong_proj_tmul_one
import Theorems.hex_68.hex_9b.Thm_GlobalTheory_TSetFinCong_mem_Umax_of_loc
import Theorems.hex_3c.hex_80.Thm_GlobalTheory_SplitSep_exists_sep
import Theorems.hex_fd.hex_b1.Thm_GlobalTheory_TSetFin_exists_sep
import Theorems.hex_16.hex_db.Thm_GlobalTheory_TSetFin_mem_ALint_of_local
import Theorems.hex_ad.hex_a2.Thm_GlobalTheory_TSetFin_mem_Umax_of_loc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP
noncomputable section
open GlobalTheory GlobalTheory.TSetFinCong
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
local notation3 "L⁺" => maximalRealSubfield L
namespace GlobalTheory.TSetFinCong
theorem _root_.solution (s : SplitPlace L) (N : ℕ) (hN : 0 < N) (κ : GAf L n) (hκ : TrivOutside {s.v} κ)
    (h1 : ∃ X : Matrix (Fin n) (Fin n) (s.v.adicCompletion L⁺), IntM X ∧
      ((s.loc n κ : GL (Fin n) (s.v.adicCompletion L⁺)) : Matrix (Fin n) (Fin n) (s.v.adicCompletion L⁺)) = 1 + (N : s.v.adicCompletion L⁺) • X)
    (h2 : ∃ X : Matrix (Fin n) (Fin n) (s.v.adicCompletion L⁺), IntM X ∧
      ((s.loc n κ⁻¹ : GL (Fin n) (s.v.adicCompletion L⁺)) : Matrix (Fin n) (Fin n) (s.v.adicCompletion L⁺)) = 1 + (N : s.v.adicCompletion L⁺) • X) :
    Formalism.L2.NG.Cong L n N κ := by
  obtain ⟨X, hX, eX⟩ := h1
  obtain ⟨Y, hY, eY⟩ := h2
  have hNv := natCast_le_one s.v N
  have iX : IntM ((s.loc n κ : GL (Fin n) (s.v.adicCompletion L⁺)) : Matrix (Fin n) (Fin n) (s.v.adicCompletion L⁺)) := by
    rw [eX]; exact IntM.one.add (hX.smul hNv)
  have iY : IntM ((s.loc n κ⁻¹ : GL (Fin n) (s.v.adicCompletion L⁺)) : Matrix (Fin n) (Fin n) (s.v.adicCompletion L⁺)) := by
    rw [eY]; exact IntM.one.add (hY.smul hNv)
  refine ⟨mem_Umax_of_loc s κ hκ iX iY, fun i j => ?_⟩
  obtain ⟨e, he, he'⟩ := GlobalTheory.SplitSep.exists_sep L s
  have hN0 : (N : L) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hconj : conjAL L ((κ.1 : Matrix (Fin n) (Fin n) (AL L)) i j) =
      (((κ⁻¹ : GA L n).1 : GL (Fin n) (AL L)) : Matrix (Fin n) (Fin n) (AL L)) j i := by
    have hm := κ.2
    simp only [GA, UGroup, Subgroup.mem_mk] at hm
    have h1 : ((κ.1⁻¹ : GL (Fin n) (AL L)) : Matrix (Fin n) (Fin n) (AL L)) = conjT (conjAL L) κ.1 :=
      Units.inv_eq_of_mul_eq_one_right hm
    simp only [InvMemClass.coe_inv, h1, conjT, Matrix.transpose_apply, Matrix.map_apply]
  have hNK : (N : s.v.adicCompletion L⁺) ≠ 0 := by
    rw [← map_natCast s.i N]; exact (map_ne_zero _).2 hN0
  have hone : ∀ i j, s.proj ((1 : Matrix (Fin n) (Fin n) (AL L)) i j) = (1 : Matrix (Fin n) (Fin n) (s.v.adicCompletion L⁺)) i j := by
    intro i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hconj1 : conjAL L ((1 : Matrix (Fin n) (Fin n) (AL L)) i j) = (1 : Matrix (Fin n) (Fin n) (AL L)) j i := by
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij, Matrix.one_apply_ne (Ne.symm hij)]
  have hcN : conjAL L ((N : L)⁻¹ ⊗ₜ[L⁺] (1 : AFplus L)) = (N : L)⁻¹ ⊗ₜ[L⁺] (1 : AFplus L) := by
    simp [conjAL, Algebra.TensorProduct.map_tmul]
  refine ⟨((N : L)⁻¹ ⊗ₜ[L⁺] (1 : AFplus L)) * ((κ.1 : Matrix (Fin n) (Fin n) (AL L)) i j - (1 : Matrix (Fin n) (Fin n) (AL L)) i j), ?_, ?_⟩
  · apply GlobalTheory.TSetFin.mem_ALint_of_local s e he he'
    · intro w hw
      have := congrFun (congrFun (hκ w (by simpa using hw)) i) j
      simp only [Matrix.map_apply] at this
      rw [map_mul, map_sub, this]
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    · rw [map_mul, proj_tmul_one, map_sub, hone]
      have e1 : s.proj ((κ.1 : Matrix (Fin n) (Fin n) (AL L)) i j) =
          ((s.loc n κ : GL (Fin n) (s.v.adicCompletion L⁺)) : Matrix (Fin n) (Fin n) (s.v.adicCompletion L⁺)) i j := rfl
      rw [e1, eX]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_sub_cancel_left, map_inv₀, map_natCast]
      rw [← mul_assoc, inv_mul_cancel₀ hNK, one_mul]; exact hX i j
    · rw [map_mul, map_sub, hconj, hconj1, hcN, map_mul, proj_tmul_one, map_sub, hone]
      have e1 : s.proj ((((κ⁻¹ : GA L n).1 : GL (Fin n) (AL L)) : Matrix (Fin n) (Fin n) (AL L)) j i) =
          ((s.loc n κ⁻¹ : GL (Fin n) (s.v.adicCompletion L⁺)) : Matrix (Fin n) (Fin n) (s.v.adicCompletion L⁺)) j i := rfl
      rw [e1, eY]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_sub_cancel_left, map_inv₀, map_natCast]
      rw [← mul_assoc, inv_mul_cancel₀ hNK, one_mul]; exact hY j i
  · rw [← mul_assoc]
    have : (N : AL L) * ((N : L)⁻¹ ⊗ₜ[L⁺] (1 : AFplus L)) = 1 := by
      rw [← map_natCast (Algebra.TensorProduct.includeLeftRingHom : L →+* AL L) N,
        Algebra.TensorProduct.includeLeftRingHom_apply, Algebra.TensorProduct.tmul_mul_tmul,
        mul_inv_cancel₀ hN0, one_mul, Algebra.TensorProduct.one_def]
    rw [this, one_mul]
end GlobalTheory.TSetFinCong
