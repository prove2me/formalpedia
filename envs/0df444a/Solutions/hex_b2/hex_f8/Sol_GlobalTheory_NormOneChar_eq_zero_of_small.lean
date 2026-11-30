-- Prove2me | solution 1 for GlobalTheory.NormOneChar.eq_zero_of_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:13:30.547133+00:00
-- url     : https://prove2.me/submissions/f18b2650-4e26-4d20-8403-3ac6ed5653c0

import Mathlib
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsContinuousCircleCharExtension
import Definitions.hex_bf.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousCharacterFiniteOrderIntegralUnits
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_a3.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsRootNear
import Definitions.hex_4b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PowClassNumberIntegral
import Theorems.hex_6c.hex_7a.Thm_GlobalTheory_NormOneChar_diag_apply
import Theorems.hex_05.hex_d0.Thm_GlobalTheory_NormOneChar_isUnit_nat
import Theorems.hex_98.hex_67.Thm_GlobalTheory_AdIdem_mem_range_of_one_tmul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NormOneChar
open NumberField IsDedekindDomain GlobalTheory.AdLat GlobalTheory.CharFin
open scoped TensorProduct nonZeroDivisors
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.NormOneChar
theorem _root_.solution {N : ℕ} (hN : 2 < N) (y : E) (w : RA F E) (hw : w ∈ hatRing F E)
    (e : diag F E y = N * w) (hy : ∀ φ : E →+* ℂ, ‖φ y‖ ≤ 2) : y = 0 := by
  have hN' : (N : E) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have h1 : diag F E (y / N) = w := by
    apply (isUnit_nat F E (N := N) (by omega)).mul_left_cancel
    rw [← e, ← map_natCast (diag F E), ← map_mul, mul_div_cancel₀ _ hN']
  obtain ⟨r, hr⟩ := GlobalTheory.AdIdem.mem_range_of_one_tmul_mem F E (x := y / N) (by rw [← diag_apply, h1]; exact hw)
  have hlt : ∀ z : InfinitePlace E, z r < 1 := fun z => by
    have h2 : (2 : ℝ) < N := by exact_mod_cast hN
    have h3 : (r : E) = y / N := hr
    rw [← z.norm_embedding_eq, h3, map_div₀, map_natCast, norm_div, Complex.norm_natCast,
      div_lt_one (by linarith)]
    exact (hy _).trans_lt h2
  by_contra h0
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact div_ne_zero h0 hN' (by rw [← hr, map_zero])
  obtain ⟨z⟩ : Nonempty (InfinitePlace E) := inferInstance
  exact absurd (InfinitePlace.one_le_of_lt_one hr0 fun z _ => hlt z) (not_le.2 (hlt z))
end GlobalTheory.NormOneChar
