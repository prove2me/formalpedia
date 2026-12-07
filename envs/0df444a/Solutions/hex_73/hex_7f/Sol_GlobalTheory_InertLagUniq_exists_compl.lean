-- Prove2me | solution 1 for GlobalTheory.InertLagUniq.exists_compl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:42:08.88849+00:00
-- url     : https://prove2.me/submissions/fb412059-81a6-4a1d-a83f-0935a4c803d8

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_34.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLagrAt
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_53.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPlace
import Definitions.hex_09.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeisenbergActsByLocalSchrodinger
import Definitions.hex_42.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerMemSchwartzBruhatFinitePlace
import Definitions.hex_00.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianInvariantFormsProportionalFinitePlaceStatement
import Definitions.hex_19.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticFormEqZeroOfLagrangianAtPlaceStatement
import Definitions.hex_34.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergInvariantFormVanishesLagrangianTest
import Theorems.hex_64.hex_d9.Thm_GlobalTheory_InertLagUniq_exists_map_compFin
import Theorems.hex_99.hex_ef.Thm_GlobalTheory_InertLagUniq_mul_eq_self
import Theorems.hex_54.hex_68.Thm_GlobalTheory_InertLagUniq_at_mul
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix GlobalTheory.VacAny
noncomputable section
open GlobalTheory GlobalTheory.InertLagUniq
open GlobalTheory.LatVac GlobalTheory.InertVacLag
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.InertLagUniq
theorem _root_.solution (σ : E →ₐ[F] E) {d m : ℕ} (W : Spc F E d) (v : Pl F) (C : Matrix (Fin d) (Fin m) (AE F E))
    (hC : IsLagrAt σ W v C) (n : ℕ) : ∃ C' : Matrix (Fin d) (Fin m) (AE F E), IsLagrAt σ W v C' ∧
      ∀ u : Matrix (Fin n) (Fin d) (AE F E), At (evFin F v) u → ∃ x ∈ lagAt v C, ∃ y ∈ lagAt v C', u = x + y := by
  obtain ⟨h0, Cx, M, hx, h1, h2⟩ := hC
  obtain ⟨C', hC'⟩ := exists_map_compFin v Cx
  obtain ⟨M₁, hM₁⟩ := exists_map_compFin v M.toRows₁
  obtain ⟨M₂, hM₂⟩ := exists_map_compFin v M.toRows₂
  rw [← Matrix.fromRows_toRows M] at h1 h2
  rw [Matrix.fromCols_mul_fromRows] at h1
  rw [Matrix.fromRows_mul_fromCols, ← Matrix.fromBlocks_one, Matrix.fromBlocks_inj] at h2
  refine ⟨C', ⟨by rw [hC']; exact hx, _, Matrix.fromRows M.toRows₂ M.toRows₁, h0, ?_, ?_⟩, fun u hu => ?_⟩
  · rw [hC', Matrix.fromCols_mul_fromRows, add_comm, h1]
  · rw [hC', Matrix.fromRows_mul_fromCols, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2, Matrix.fromBlocks_one]
  · have hN : ((C * M₁ + C' * M₂)ᵀ).map (compFin F E v) = 1 := by
      rw [Matrix.transpose_map, Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, hC', hM₁, hM₂, h1,
        Matrix.transpose_one]
    refine ⟨u * M₁ᵀ * Cᵀ, ⟨at_mul v _ (at_mul v u hu _) _, _, rfl⟩, u * M₂ᵀ * C'ᵀ,
      ⟨at_mul v _ (at_mul v u hu _) _, _, rfl⟩, ?_⟩
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_add, ← Matrix.transpose_mul, ← Matrix.transpose_mul,
      ← Matrix.transpose_add, mul_eq_self v u hu _ hN]
end GlobalTheory.InertLagUniq
