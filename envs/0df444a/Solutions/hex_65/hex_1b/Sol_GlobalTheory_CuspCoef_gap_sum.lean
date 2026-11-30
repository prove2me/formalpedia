-- Prove2me | solution 1 for GlobalTheory.CuspCoef.gap_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:13:03.56398+00:00
-- url     : https://prove2.me/submissions/99a68138-07da-46a9-b556-0fa1bf4fb01f

import Mathlib
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CartanAntitone
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubsingletonJacquetOfPerm
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
import Definitions.hex_d7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryAdmissibleMatrixCoefficient
import Definitions.hex_a4.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSupercuspidalOfIsCuspidal
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf



set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.CuspCoef
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CuspCoef
theorem _root_.solution {N : ℕ} (M : ℕ) (ν : Fin N → ℤ)
    (hg : ∀ (r : ℕ) (h0 : 0 < r) (h1 : r < N), ν ⟨r - 1, by omega⟩ - ν ⟨r, h1⟩ < M) :
    ∀ (d i : ℕ) (hi : i + d < N), ν ⟨i, by omega⟩ - ν ⟨i + d, hi⟩ ≤ d * M := by
  intro d
  induction d with
  | zero => intro i hi; simp
  | succ d ih =>
    intro i hi
    have h1 := ih i (by omega)
    have h2 := hg (i + d + 1) (by omega) (by omega)
    have e1 : (⟨i + d + 1 - 1, by omega⟩ : Fin N) = ⟨i + d, by omega⟩ := Fin.ext (by simp)
    have e2 : (⟨i + (d + 1), hi⟩ : Fin N) = ⟨i + d + 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [e1] at h2
    rw [e2]
    push_cast
    linarith
end GlobalTheory.CuspCoef
