-- Prove2me | solution 1 for GlobalTheory.FixedByDense.norm_of_v_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:57:25.780313+00:00
-- url     : https://prove2.me/submissions/984b5d25-458f-4a31-abce-9fbbbc43705b

import Mathlib
import Definitions.hex_14.hex_27.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsGenerators
import Definitions.hex_af.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsIsoOfGenerators
import Definitions.hex_c5.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_ZlWCbInjective
import Definitions.hex_4a.hex_3f.Def_Formalism_SharpRestriction_LevelLetterCocycles_NormLtOneIffToZMod
import Definitions.hex_5d.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvariantsStatementHolds
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FixedByDense
open Formalism.MainNotions Formalism.MainNotions.InvariantsGenerators Formalism.MainNotions.InvariantsGenerators.InvariantsFromGenerators
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.tableLineDegreeTwo Formalism.MainNotions.LocalSituation Topology Filter
variable {l : ℕ} [hl : Fact l.Prime]
namespace GlobalTheory.FixedByDense
theorem _root_.solution (P : LocPrime l) (LL : FinExt l) (x : ℚ_[l])
    (hv : P.v LL (algebraMap ℚ_[l] ↥LL.1 x) = 1) : ‖x‖ = (l : ℝ)⁻¹ := by
  have hint : ∀ z : ℚ_[l], 0 ≤ P.v LL (algebraMap ℚ_[l] ↥LL.1 z) → ‖z‖ ≤ 1 := by
    intro z hz
    have hO := (P.v_O LL _).1 hz
    have hI : IsIntegral ℤ_[l] (algebraMap ℚ_[l] ↥LL.1 z) := hO
    have hI' : IsIntegral ℤ_[l] z :=
      (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ_[l] ℚ_[l] ↥LL.1) (algebraMap ℚ_[l] ↥LL.1).injective).1 hI
    obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hI'
    rw [PadicInt.algebraMap_apply]
    exact PadicInt.norm_le_one y
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero, AddValuation.map_zero] at hv
    exact WithTop.top_ne_one hv
  have hl0 : (l : ℚ_[l]) ≠ 0 := by exact_mod_cast hl.out.ne_zero
  set y := x / l with hy
  have hy0 : y ≠ 0 := div_ne_zero hx0 hl0
  have hvl : P.v LL (algebraMap ℚ_[l] ↥LL.1 (l : ℚ_[l])) = 1 := by rw [map_natCast]; exact P.v_l LL
  have hxy : x = y * l := by rw [hy, div_mul_cancel₀ _ hl0]
  have hvy : P.v LL (algebraMap ℚ_[l] ↥LL.1 y) = 0 := by
    rw [hxy, map_mul, AddValuation.map_mul, hvl] at hv
    have h2 : P.v LL (algebraMap ℚ_[l] ↥LL.1 y) + 1 = 0 + 1 := by rw [hv, zero_add]
    exact WithTop.add_right_cancel WithTop.one_ne_top h2
  have hvy' : P.v LL (algebraMap ℚ_[l] ↥LL.1 y⁻¹) = 0 := by
    have h1 : algebraMap ℚ_[l] ↥LL.1 y * algebraMap ℚ_[l] ↥LL.1 y⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hy0, map_one]
    have := congrArg (P.v LL) h1
    rwa [AddValuation.map_mul, AddValuation.map_one, hvy, zero_add] at this
  have hy1 := hint y (by rw [hvy])
  have hy2 := hint y⁻¹ (by rw [hvy'])
  have hyn : ‖y‖ = 1 := by
    rw [norm_inv] at hy2
    have hpos : 0 < ‖y‖ := norm_pos_iff.2 hy0
    exact le_antisymm hy1 (by rwa [inv_le_one₀ hpos] at hy2)
  rw [hxy, norm_mul, hyn, one_mul, Padic.norm_p]
end GlobalTheory.FixedByDense
