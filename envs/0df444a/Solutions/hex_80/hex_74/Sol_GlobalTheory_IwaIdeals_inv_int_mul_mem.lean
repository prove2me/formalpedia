-- Prove2me | solution 1 for GlobalTheory.IwaIdeals.inv_int_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T21:35:49.190599+00:00
-- url     : https://prove2.me/submissions/33270f3a-8269-4269-992a-321179b86349

import Mathlib
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittCoreEmbeddingPreservesSupportedUnitarySubgro
import Definitions.hex_9b.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsTameRamified
import Definitions.hex_6b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EventuallyIncAMulMemIntAt
import Definitions.hex_6e.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticeHyperbolicLineIdealsAtPlace
import Theorems.hex_0a.hex_ba.Thm_GlobalTheory_FinPl_AeUnit_idem_mul_finPart
import Theorems.hex_3c.hex_3c.Thm_GlobalTheory_FinPl_AeUnit_inv_smul_singleV_mem
import Theorems.hex_a1.hex_ac.Thm_GlobalTheory_FinPl_AeUnit_tmul_eq_inv_smul_tmul
import Theorems.hex_95.hex_0b.Thm_GlobalTheory_HostAdeleIso_intAE_mul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.IwaPlace Matrix
open NumberField
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.IwaIdeals
variable {D : D7}
namespace GlobalTheory.IwaIdeals
theorem _root_.solution {v : Pl D} (n : ℤ) (hn : (n : 𝓞 D.host.F) ∉ v.asIdeal) {a : AE D} (ha : a ∈ intAt D (· = v)) :
    incA D (n : D.host.E)⁻¹ * a ∈ intAt D (· = v) := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hn (by rw [Int.cast_zero]; exact zero_mem _)
  have hNF : (n : D.host.F) ≠ 0 := Int.cast_ne_zero.2 hn0
  have hNE : (n : D.host.E) ≠ 0 := Int.cast_ne_zero.2 hn0
  refine ⟨Ideal.mul_mem_left _ _ ha.1, ?_⟩
  have hc : finPart D (incA D (n : D.host.E)⁻¹) = (1 : Af D.host.F) ⊗ₜ[D.host.F] (n : D.host.E)⁻¹ := rfl
  rw [map_mul, hc, ← GlobalTheory.FinPl.AeUnit.idem_mul_finPart D v ha.1, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, mul_one]
  refine GlobalTheory.HostAdeleIso.intAE_mul_mem D ?_ ha.2
  refine AddSubgroup.subset_closure ⟨_, GlobalTheory.FinPl.AeUnit.inv_smul_singleV_mem v n hn, 1, ?_⟩
  rw [GlobalTheory.FinPl.AeUnit.tmul_eq_inv_smul_tmul n hNF, zsmul_eq_mul, mul_inv_cancel₀ hNE]
  rfl
end GlobalTheory.IwaIdeals
