-- Prove2me | solution 1 for GlobalTheory.UniLevelIndex.unip_index
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:06:39.966996+00:00
-- url     : https://prove2.me/submissions/f1ffd83f-ef7f-4139-b541-d00ac9f5766d

import Mathlib
import Definitions.hex_60.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceHeckeOperatorScalarOnSpherical
import Definitions.hex_d1.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryFiniteAdelesSplitPlaceDecomposition
import Definitions.hex_18.hex_a5.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsLevel
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_e3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PinsCardIndexRanks
import Definitions.hex_17.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RelIndexLevelUnipotentCoprimePrime
import Theorems.hex_75.hex_c0.Thm_GlobalTheory_Mem_GrpCount_card_unip
import Theorems.hex_07.hex_75.Thm_GlobalTheory_UniLevelIndex_card_pairs_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.L2
open Formalism.AUTREP (GAf)
noncomputable section
open GlobalTheory GlobalTheory.UniLevelIndex
open IsDedekindDomain.HeightOneSpectrum
variable (κ : Type) [Field κ] [Finite κ]
theorem solution (n : ℕ) : (Formalism.L2.DIV.unip κ n).index = ∏ i : Fin n, (Nat.card κ ^ (n - i) - 1) := by
  classical
  letI := Fintype.ofFinite κ
  have h1 := Subgroup.card_mul_index (Formalism.L2.DIV.unip κ n)
  rw [GlobalTheory.Mem.GrpCount.card_unip, card_pairs_lt, Matrix.card_GL_field, ← Nat.card_eq_fintype_card] at h1
  have h2 : ∏ i : Fin n, (Nat.card κ ^ n - Nat.card κ ^ (i : ℕ)) =
      Nat.card κ ^ (∑ i : Fin n, (i : ℕ)) * ∏ i : Fin n, (Nat.card κ ^ (n - i) - 1) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Nat.mul_sub_one, ← pow_add, Nat.add_sub_cancel' i.2.le]
  rw [h2] at h1
  have hq : 0 < Nat.card κ ^ (∑ i : Fin n, (i : ℕ)) := pow_pos Nat.card_pos _
  exact Nat.eq_of_mul_eq_mul_left hq h1
