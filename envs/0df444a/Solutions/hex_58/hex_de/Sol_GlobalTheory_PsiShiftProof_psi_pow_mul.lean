-- Prove2me | solution 1 for GlobalTheory.PsiShiftProof.psi_pow_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:52:24.569463+00:00
-- url     : https://prove2.me/submissions/bebace2f-989c-4b4b-ab79-d828fd5f3674

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_37.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicExistsIff
import Definitions.hex_fb.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZpowSmulMem
import Definitions.hex_7e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompOneAddPowMul
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Theorems.hex_15.hex_65.Thm_GlobalTheory_PsiShiftProof_phi_coeff
import Theorems.hex_ad.hex_98.Thm_GlobalTheory_PsiBasis_comp_one_add_pow_mul
import Theorems.hex_04.hex_a0.Thm_GlobalTheory_PsiBasis_psi_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PsiShiftProof
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam GlobalTheory.PhiGam.Inh GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters GlobalTheory.PsiLemmaCompare
variable (k : Type) [Field k] (l : ℕ) [hl : Fact l.Prime]
namespace GlobalTheory.PsiShiftProof
theorem _root_.solution {j : ℕ} (hj : j < l) (a : k⸨X⸩) :
    psiPi k l ((1 + vv k) ^ j * phiPi k l a) = if j = 0 then a else 0 := by
  rw [psiPi, PsiBasis.psi_apply]
  have : ∀ i ∈ Finset.range l, ((-1 : ℤ) ^ i) • PsiBasis.comp l hl.out.pos i ((1 + vv k) ^ j * phiPi k l a)
      = ((-1 : ℤ) ^ i * (j.choose i : ℤ)) • a := by
    intro i hi
    have := PsiBasis.comp_one_add_pow_mul l hl.out.pos (phiPi k l) (phi_coeff k l) (Finset.mem_range.1 hi) hj a
    rw [vv, this, mul_smul, natCast_zsmul]
  rw [Finset.sum_congr rfl this, ← Finset.sum_smul,
    ← Finset.sum_subset (Finset.range_subset_range.2 (show j + 1 ≤ l from hj)),
    Int.alternating_sum_range_choose]
  · split_ifs <;> simp
  · intro i _ hi
    rw [Nat.choose_eq_zero_of_lt (by simpa using hi)]
    simp
end GlobalTheory.PsiShiftProof
