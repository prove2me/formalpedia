-- Prove2me | solution 1 for GlobalTheory.LatPair.Det.valuation_det_of_mem_latStab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T21:52:56.18961+00:00
-- url     : https://prove2.me/submissions/541db552-ce07-4902-9ba4-e2a1526e3f4d

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_1f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnramifiedCharacterDetLatticeStabilizerEqOne
import Theorems.hex_e0.hex_d7.Thm_GlobalTheory_LatPair_Det_det_mem_of_mem_latStab
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.FinPl GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing Matrix
open scoped Pointwise
open GlobalTheory GlobalTheory.LatPair GlobalTheory.LatPair.Det
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.LatPair.Det
theorem _root_.solution {L : Submodule 𝒪[k] (n → k)} [L.IsLattice k] {g : GL n k} (hg : g ∈ latStab L) :
    valuation k ((Matrix.GeneralLinearGroup.det g : kˣ) : k) = 1 := by
  have h1 := det_mem_of_mem_latStab hg
  have h2 := det_mem_of_mem_latStab (inv_mem hg)
  rw [map_inv, Units.val_inv_eq_inv_val] at h2
  set d : k := ((Matrix.GeneralLinearGroup.det g : kˣ) : k) with hd
  have hd0 : d ≠ 0 := Units.ne_zero _
  have hu : IsUnit (⟨d, h1⟩ : 𝒪[k]) :=
    ⟨⟨⟨d, h1⟩, ⟨d⁻¹, h2⟩, Subtype.ext (mul_inv_cancel₀ hd0), Subtype.ext (inv_mul_cancel₀ hd0)⟩, rfl⟩
  exact ((Valuation.integer.integers (valuation k)).isUnit_iff_valuation_eq_one).1 hu
end GlobalTheory.LatPair.Det
