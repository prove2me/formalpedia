-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.LevRead.exists_isRed
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:35:29.287855+00:00
-- url     : https://prove2.me/submissions/f5e6fef8-e31c-4647-bea2-c8c3641d1c43

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueEqZeroIff
import Theorems.hex_c0.hex_80.Thm_GlobalTheory_Mem_Col2_LevRead_IsRed_mul
import Theorems.hex_38.hex_6a.Thm_GlobalTheory_Mem_Col2_LevRead_IsRed_unique
import Theorems.hex_f7.hex_06.Thm_GlobalTheory_Mem_Col2_LevRead_exists_hasRes
import Theorems.hex_cf.hex_9c.Thm_GlobalTheory_Mem_Col2_LevRead_isRed_one
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 Formalism.UG Formalism.UG.P Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.LevRead
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)}
variable {F : Type} [Field F] [NumberField F] [Algebra F E] {n : ℕ}
theorem solution {x : GL (Fin n) (AfE F E)}
    (h : ∀ i j, Valued.v (adAt F P ((x : Matrix (Fin n) (Fin n) (AfE F E)) i j)) ≤ 1)
    (h' : ∀ i j, Valued.v (adAt F P (((x⁻¹ : GL (Fin n) (AfE F E)) : Matrix (Fin n) (Fin n) (AfE F E)) i j)) ≤ 1) :
    ∃ A : GL (Fin n) (𝓞 E ⧸ P.asIdeal), IsRed P x A := by
  choose A hA using fun i j => exists_hasRes (h i j)
  choose B hB using fun i j => exists_hasRes (h' i j)
  have h1 : IsRed P x (Matrix.of A) := hA
  have h2 : IsRed P x⁻¹ (Matrix.of B) := hB
  have h3 := h1.mul h2
  rw [mul_inv_cancel] at h3
  have h4 := h3.unique isRed_one
  exact ⟨⟨_, _, h4, mul_eq_one_comm.1 h4⟩, h1⟩
