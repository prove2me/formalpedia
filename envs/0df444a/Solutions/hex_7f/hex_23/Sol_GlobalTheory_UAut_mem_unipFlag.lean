-- Prove2me | solution 1 for GlobalTheory.UAut.mem_unipFlag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:06:28.08341+00:00
-- url     : https://prove2.me/submissions/a565b032-dc9e-46ee-a8fb-c1f8c03b8f6f

import Mathlib
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_68.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsotropicUnipotentRadicalsRationalCocompact
import Definitions.hex_0f.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocallyCompactUnipFlag
import Theorems.hex_ec.hex_52.Thm_GlobalTheory_UAut_exists_dualCols
import Theorems.hex_fb.hex_db.Thm_GlobalTheory_UAut_mem_unipSet_iff
import Theorems.hex_36.hex_30.Thm_GlobalTheory_UAut_mem_unipFlag_iff_raise
import Theorems.hex_d5.hex_14.Thm_GlobalTheory_OpTrace_finite_range
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.Mem.UnipCocompact
open Formalism.UG (cT cT_mul cT_one)
open scoped TensorProduct
open GlobalTheory GlobalTheory.UAut
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {r : ℕ}
variable {σ J}
variable (hJ : IsHermND σ J)
include hJ
variable (hσ : ∀ x, σ (σ x) = x)
include hσ
variable {C : Matrix (Fin n) (Fin r) E} (hC : IsIsoCols σ J C) (d : Fin r → ℕ)
include hC
namespace GlobalTheory.UAut
theorem _root_.solution {g : GAd σ J} : g ∈ unipFlag σ J C d ↔ g ∈ unipSet σ J C d := by
  obtain ⟨L, hL, hLL⟩ := exists_dualCols hJ hσ hC
  obtain ⟨M, hM⟩ := (Set.finite_range d).bddAbove
  have hd : ∀ j, d j < M + 1 := fun j => Nat.lt_succ_of_le (hM ⟨j, rfl⟩)
  rw [mem_unipFlag_iff_raise hJ hσ C L hL hC.2 hLL hd, mem_unipSet_iff hJ hσ C L hL hC.2 hLL hd]
end GlobalTheory.UAut
