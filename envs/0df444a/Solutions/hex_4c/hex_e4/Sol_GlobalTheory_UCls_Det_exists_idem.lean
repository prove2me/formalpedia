-- Prove2me | solution 1 for GlobalTheory.UCls.Det.exists_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:38:24.175524+00:00
-- url     : https://prove2.me/submissions/047b8192-c7a1-44c8-9840-4802f85602e9

import Mathlib
import Definitions.hex_a1.hex_a7.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DefiniteBound
import Definitions.hex_fa.hex_54.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_SmulBasisMemHatIff
import Definitions.hex_83.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ZeroMemLatOf
import Definitions.hex_dc.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisAutMemAdelicCompletionIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.AdLat GlobalTheory.UCls ReciprocityTheory.ChartRestriction.G.FD
open scoped TensorProduct nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.UCls GlobalTheory.UCls.Det
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {n : ℕ}
namespace GlobalTheory.UCls.Det
theorem _root_.solution {ι T : Type} [Fintype T] [DecidableEq T] (O : ι → Type) [∀ v, CommRing (O v)]
    (f : T → ∀ v, O v) (hf : ∀ v, ∃ m, IsUnit (f m v)) :
    ∃ (ε : T → ∀ v, O v) (u : ∀ v, O v), (∀ m m', ε m * ε m' = if m = m' then ε m else 0) ∧
      u * ∑ m, ε m * f m = 1 := by
  choose i hi using hf
  choose u hu using fun v => (hi v).exists_left_inv
  refine ⟨fun m v => if i v = m then 1 else 0, u, fun m m' => ?_, ?_⟩
  · funext v
    by_cases h : m = m'
    · subst h
      by_cases h' : i v = m <;> simp [h']
    · by_cases h' : i v = m
      · subst h'
        simp [h]
      · simp [h, h']
  · funext v
    simpa [Finset.sum_apply] using hu v
end GlobalTheory.UCls.Det
