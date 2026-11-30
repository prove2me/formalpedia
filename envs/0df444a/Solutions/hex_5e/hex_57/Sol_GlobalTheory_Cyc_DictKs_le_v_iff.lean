-- Prove2me | solution 1 for GlobalTheory.Cyc.DictKs.le_v_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T22:20:35.650397+00:00
-- url     : https://prove2.me/submissions/98f9c70b-beb9-4421-ad29-0efbd6c4037d

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicTowerLevelGeneratorProperties
import Definitions.hex_cd.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_T2SpaceLocLatV
import Theorems.hex_87.hex_97.Thm_GlobalTheory_Cyc_DictKs_mem_OL_iff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.DictKs
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Cyc.DictKs
theorem _root_.solution (P : LocPrime l) (LL : FinExt l) (x : ℚ_[l]) (k : ℕ) :
    (k : WithTop ℚ) ≤ P.v LL (algebraMap ℚ_[l] ↥LL.1 x) ↔ ‖x‖ ≤ (l : ℝ) ^ (-(k : ℤ)) := by
  have hl : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : l.Prime).ne_zero
  have hlR : (0 : ℝ) < (l : ℝ) ^ (-(k : ℤ)) := zpow_pos (Nat.cast_pos.mpr (Fact.out : l.Prime).pos) _
  obtain ⟨y, rfl⟩ : ∃ y, x = (l : ℚ_[l]) ^ k * y := ⟨x / l ^ k, by field_simp⟩
  rw [map_mul, map_pow, map_natCast, AddValuation.map_mul, AddValuation.map_pow, P.v_l, nsmul_one,
    norm_mul, Padic.norm_p_pow, mul_le_iff_le_one_right hlR, ← mem_OL_iff LL, ← P.v_O]
  have : (k : WithTop ℚ) ≠ ⊤ := by exact_mod_cast WithTop.coe_ne_top (a := (k : ℚ))
  conv_lhs => lhs; rw [← add_zero (k : WithTop ℚ)]
  exact WithTop.add_le_add_iff_left this
end GlobalTheory.Cyc.DictKs
