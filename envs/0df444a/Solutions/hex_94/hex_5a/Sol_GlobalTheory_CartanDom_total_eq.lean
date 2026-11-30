-- Prove2me | solution 1 for GlobalTheory.CartanDom.total_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:24:02.507511+00:00
-- url     : https://prove2.me/submissions/34aa4649-c96d-4963-b514-03c85778b511

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_a7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CardValLt
import Definitions.hex_43.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CartanDecompositionDominanceLocalField
import Theorems.hex_81.hex_86.Thm_GlobalTheory_CartanDom_KO_det
import Theorems.hex_be.hex_ee.Thm_GlobalTheory_CartanDom_val_torus_prod
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_7d.hex_e9.Thm_GlobalTheory_GLDoubling_val_torusElt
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
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke
noncomputable section
open GlobalTheory GlobalTheory.CartanDom
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CartanDom
theorem _root_.solution {N : ℕ} (ϖ : kˣ) (hϖ : valuation k (ϖ : k) = uniformizer k) (μ ν ε : Fin N → ℤ) (g : GL (Fin N) k)
    (hg : ∃ κ ∈ KO k (Fin N), ∃ κ' ∈ KO k (Fin N), g = κ * torusElt k (Fin N) ϖ ε * κ')
    (hmain : ∃ κ ∈ KO k (Fin N), ∃ κ' ∈ KO k (Fin N),
      torusElt k (Fin N) ϖ μ * g = κ * torusElt k (Fin N) ϖ ν * κ') :
    ∑ i, ν i = ∑ i, μ i + ∑ i, ε i := by
  obtain ⟨κ, hκ, κ', hκ', rfl⟩ := hg
  obtain ⟨κ₁, hκ₁, κ₁', hκ₁', h1⟩ := hmain
  have hw1 : valuation k (ϖ : k) < 1 := hϖ ▸ uniformizer_lt_one
  have hw0 : 0 < valuation k (ϖ : k) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ϖ.ne_zero)
  have hd : ∀ e : Fin N → ℤ, valuation k (torusElt k (Fin N) ϖ e).1.det = valuation k (ϖ : k) ^ ∑ i, e i := by
    intro e; rw [val_torusElt, det_diagonal, val_torus_prod]
  have h2 := congrArg (fun x : GL (Fin N) k => valuation k x.1.det) h1
  simp only [Units.val_mul, det_mul, map_mul] at h2
  rw [hd, hd, hd, KO_det hκ, KO_det hκ', KO_det hκ₁, KO_det hκ₁'] at h2
  simp only [mul_one, one_mul] at h2
  rw [← zpow_add₀ hw0.ne'] at h2
  have a := (zpow_le_zpow_iff_right_of_lt_one₀ hw0 hw1).1 h2.le
  have b := (zpow_le_zpow_iff_right_of_lt_one₀ hw0 hw1).1 h2.ge
  omega
end GlobalTheory.CartanDom
