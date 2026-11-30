-- Prove2me | solution 1 for PositivityTheory.KB.SpectralGap.GlueM.mem_map_Kg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:45:46.79073+00:00
-- url     : https://prove2.me/submissions/823a7089-8bbf-4930-afc5-79615b674606

import Definitions.hex_6c.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_Arith
import Definitions.hex_63.hex_02.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PGlueM
import Theorems.hex_97.hex_8d.Thm_PositivityTheory_KB_SpectralGap_GlueM_mem_map_congruence_iff_conj_mem_lattice_of_inverse

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SpectralGap PositivityTheory.KB.SpectralGap.GlueM
variable (L : Type) [Field L] [NumberField L] (N : ℕ)
namespace PositivityTheory.KB.SpectralGap.GlueM
theorem _root_.solution (π : 𝓞 L) (hπ : π ≠ 0) (r : ℕ) (q : Sp L N) (s : InfinitePlace L → ℂˣ)
    (hq : ∀ w, (q w : Matrix (Fin N) (Fin N) ℂ) = (s w : ℂ) • (dg L N π r).map w.embedding) (y : Sp L N) :
    y ∈ (Kg L N π r).map (jS L N) ↔ q * y * q⁻¹ ∈ latS L N := by
  have hπL : (π : L) ≠ 0 := by exact_mod_cast hπ
  refine mem_map_congruence_iff_conj_mem_lattice_of_inverse L N π r (diagonal fun i : Fin N => if (i : ℕ) < r then (π : L)⁻¹ else 1) ?_ ?_ q s hq y
  · rw [dg, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    split_ifs <;> simp [hπL]
  · rw [dg, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    split_ifs <;> simp [hπL]
end PositivityTheory.KB.SpectralGap.GlueM
