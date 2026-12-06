-- Prove2me | solution 1 for GlobalTheory.LevelActAnyField.cong_of_red
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:04:09.630478+00:00
-- url     : https://prove2.me/submissions/9aca2dde-d5e6-4e63-9e9a-5c9d81dede96

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_36.hex_91.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LevelMoveModuliUniqueUniversalTriple
import Definitions.hex_13.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueFramedPointMoveUniversalTriple
import Definitions.hex_c3.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointMoveCalculus
import Definitions.hex_68.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrMoveTransfer
import Definitions.hex_e1.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeRationalTranslateInvariance
import Definitions.hex_d5.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongruenceLatticeFractionalMultipleAgree
import Definitions.hex_be.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfOfBasePins
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_dc.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelCoefficientCompatibility
import Theorems.hex_2d.hex_cb.Thm_Formalism_L2_DIV_redFn_frGL
import Theorems.hex_21.hex_ef.Thm_GlobalTheory_LevelActAnyField_exists_div
import Theorems.hex_1a.hex_8f.Thm_GlobalTheory_LevelActAnyField_mem_idS_prod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelActAnyField
open NumberField IsDedekindDomain Formalism.L2.DIV Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
theorem solution (β : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) (Λ : Submodule (𝓞 E) (Fin n → E)) (hβ : IsFrame β Λ)
    (Pg : Finset (Pl E)) {J : Ideal (𝓞 E)} {M : ℕ} (hIJ : (∏ PP ∈ Pg, PP.asIdeal) * J = Ideal.span {(M : 𝓞 E)})
    (x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) (hS : x ∈ St β) (hx : ∀ PP ∈ Pg, redFn β PP x = 1)
    {b : 𝓞 E} (hb : b ∈ J) {z : Fin n → E ⊗[F] Formalism.L2.Herm.Af F} (hz : z ∈ Formalism.L2.Herm.hatL (F := F) Λ) :
    ∃ y ∈ Formalism.L2.Herm.hatL (F := F) Λ,
      x.1 *ᵥ ((oToS F E b : E ⊗[F] Formalism.L2.Herm.Af F) • z) - (oToS F E b : E ⊗[F] Formalism.L2.Herm.Af F) • z = M • y := by
  obtain ⟨u, rfl⟩ := hS
  have hr : ∀ i j, ∃ t, oToS F E b * (u.1 - 1) i j = (M : Formalism.L2.Herm.intAf F E) * t := fun i j => by
    refine exists_div hIJ hb (mem_idS_prod Pg _ fun PP hP => ?_)
    have h := hx PP hP
    rw [redFn_frGL] at h
    have h2 : resS F PP (u.1 i j) = (1 : Matrix (Fin n) (Fin n) (kP PP)) i j :=
      congrArg (fun g : GL (Fin n) (kP PP) => g.1 i j) h
    rw [Matrix.sub_apply, map_sub, h2, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  choose t ht using hr
  set T : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F) := fun i j => (t i j : E ⊗[F] Formalism.L2.Herm.Af F) with hT
  set Y : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F) := (intGL F E n u).1 with hY
  have e1 : ((frGL β u : GL (Fin n) _) : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) = β.1 * Y * (β⁻¹).1 := rfl
  have e2 : (oToS F E b : E ⊗[F] Formalism.L2.Herm.Af F) • (Y - 1) = M • T := by
    ext i j
    have e5 : (((u.1 - 1) i j : Formalism.L2.Herm.intAf F E) : E ⊗[F] Formalism.L2.Herm.Af F) = (Y - 1) i j := by
      rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> rfl
    have := congrArg Subtype.val (ht i j)
    rw [Subring.coe_mul, e5, Subring.coe_mul, Subring.coe_natCast] at this
    rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, this, nsmul_eq_mul]
  refine ⟨β.1 *ᵥ (T *ᵥ ((β⁻¹).1 *ᵥ z)), (hβ _).2 fun i => ?_, ?_⟩
  · rw [Matrix.mulVec_mulVec _ (β⁻¹).1 β.1, Units.inv_mul, Matrix.one_mulVec]
    show ∑ j : Fin n, _ * _ ∈ _
    exact Subring.sum_mem _ fun j _ => Subring.mul_mem _ (t i j).2 ((hβ z).1 hz j)
  · rw [← Matrix.mulVec_smul, ← Matrix.smul_mulVec, ← e2, Matrix.smul_mulVec, Matrix.mulVec_smul,
      Matrix.mulVec_smul, ← smul_sub, Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.one_mulVec,
      Matrix.mulVec_mulVec _ β.1 (β⁻¹).1, Units.mul_inv, Matrix.one_mulVec, e1, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]
