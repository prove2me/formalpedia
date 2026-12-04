-- Prove2me | solution 1 for GlobalTheory.ParHecke.CosetSubL.rowKer_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:21:37.750948+00:00
-- url     : https://prove2.me/submissions/971ae637-452e-4dc8-ab0b-bdb6dcd5d87a

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_47.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SumIntegralIndicatorCosetsSubspacesContaining
import Theorems.hex_b8.hex_30.Thm_GlobalTheory_ParHecke_CosetSubL_exists_range_eq
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ParHecke_CosetSubL_KO_of_int
import Theorems.hex_bc.hex_b7.Thm_GlobalTheory_ParHecke_CosetSubL_KO_mul_int_iff
import Theorems.hex_2e.hex_e1.Thm_GlobalTheory_ParHecke_CosetSubL_int_iff_rowKer
import Theorems.hex_5f.hex_91.Thm_GlobalTheory_ParHecke_CosetSubL_int_quot_of_le
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke
open GlobalTheory GlobalTheory.ParHecke GlobalTheory.ParHecke.CosetSubL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n m : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.ParHecke.CosetSubL
theorem _root_.solution {ϖ : kˣ} (hϖ : valuation k (ϖ : k) = uniformizer k) (s : Finset n) (κ₁ κ₂ : GL n 𝒪[k]) :
    rowKer s κ₁ = rowKer s κ₂ ↔
      (incG κ₁ * torusElt k n ϖ (indic s))⁻¹ * (incG κ₂ * torusElt k n ϖ (indic s)) ∈ KO k n := by
  constructor
  · intro h
    refine KO_of_int (int_quot_of_le hϖ s κ₁ κ₂ h.ge) ?_
    rw [_root_.mul_inv_rev, inv_inv]
    exact int_quot_of_le hϖ s κ₂ κ₁ h.le
  · intro h
    set t := torusElt k n ϖ (indic s)
    have key : ∀ y : Matrix n n 𝒪[k], LinearMap.range (red y).mulVecLin ≤ rowKer s κ₁ ↔
        LinearMap.range (red y).mulVecLin ≤ rowKer s κ₂ := by
      intro y
      have e : (incG κ₂ * t)⁻¹ = ((incG κ₁ * t)⁻¹ * (incG κ₂ * t))⁻¹ * (incG κ₁ * t)⁻¹ := by group
      rw [← int_iff_rowKer hϖ, ← int_iff_rowKer hϖ, e, Units.val_mul, Matrix.mul_assoc, KO_mul_int_iff (inv_mem h)]
    have key2 : ∀ U : Submodule 𝓀[k] (n → 𝓀[k]), ∃ y : Matrix n n 𝒪[k], LinearMap.range (red y).mulVecLin = U := by
      intro U
      obtain ⟨M, hM⟩ := exists_range_eq 𝓀[k] n U
      choose A hA using fun i j => IsLocalRing.residue_surjective (R := 𝒪[k]) (M i j)
      have hAM : red (k := k) (Matrix.of A) = M := by
        ext i j
        exact hA i j
      exact ⟨Matrix.of A, by rw [hAM, hM]⟩
    apply le_antisymm
    · obtain ⟨y, hy⟩ := key2 (rowKer s κ₁)
      rw [← hy, ← key, hy]
    · obtain ⟨y, hy⟩ := key2 (rowKer s κ₂)
      rw [← hy, key, hy]
end GlobalTheory.ParHecke.CosetSubL
