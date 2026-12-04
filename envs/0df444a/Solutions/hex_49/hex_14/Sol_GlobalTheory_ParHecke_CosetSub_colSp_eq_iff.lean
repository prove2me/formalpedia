-- Prove2me | solution 1 for GlobalTheory.ParHecke.CosetSub.colSp_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:41:42.456541+00:00
-- url     : https://prove2.me/submissions/26435bea-3208-4434-9806-54431b86e2e1

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_23.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SumIntegralIndicatorCosetsKernelSubspaces
import Theorems.hex_3e.hex_b8.Thm_GlobalTheory_ParHecke_CosetSub_KO_of_int
import Theorems.hex_04.hex_ec.Thm_GlobalTheory_ParHecke_CosetSub_int_mul_KO_iff
import Theorems.hex_47.hex_cb.Thm_GlobalTheory_ParHecke_CosetSub_int_iff_colSp
import Theorems.hex_83.hex_31.Thm_GlobalTheory_ParHecke_CosetSub_int_quot_of_le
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
open GlobalTheory GlobalTheory.ParHecke GlobalTheory.ParHecke.CosetSub
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {D D' : Type} [Fintype D] [DecidableEq D]
namespace GlobalTheory.ParHecke.CosetSub
theorem _root_.solution {ϖ : kˣ} (hϖ : valuation k (ϖ : k) = uniformizer k) (s : Finset D) (κ₁ κ₂ : GL D 𝒪[k]) :
    colSp s κ₁ = colSp s κ₂ ↔
      (incG κ₁ * torusElt k D ϖ (-indic s))⁻¹ * (incG κ₂ * torusElt k D ϖ (-indic s)) ∈ KO k D := by
  constructor
  · intro h
    refine KO_of_int (int_quot_of_le hϖ s κ₁ κ₂ h.ge) ?_
    rw [_root_.mul_inv_rev, inv_inv]
    exact int_quot_of_le hϖ s κ₂ κ₁ h.le
  · intro h
    have key : ∀ y : Matrix D D 𝒪[k], colSp s κ₁ ≤ LinearMap.ker (red y).mulVecLin ↔
        colSp s κ₂ ≤ LinearMap.ker (red y).mulVecLin := by
      intro y
      rw [← int_iff_colSp hϖ, ← int_iff_colSp hϖ, ← int_mul_KO_iff h, Matrix.mul_assoc, ← Units.val_mul,
        mul_inv_cancel_left]
    have key2 : ∀ U : Submodule 𝓀[k] (D → 𝓀[k]), ∃ y : Matrix D D 𝒪[k], LinearMap.ker (red y).mulVecLin = U := by
      intro U
      obtain ⟨U', hU⟩ := U.exists_isCompl
      let p : (D → 𝓀[k]) →ₗ[𝓀[k]] (D → 𝓀[k]) := U'.subtype ∘ₗ Submodule.projectionOnto U' U hU.symm
      choose A hA using fun i j => IsLocalRing.residue_surjective (R := 𝒪[k]) (LinearMap.toMatrix' p i j)
      have hAM : red (Matrix.of A) = LinearMap.toMatrix' p := by
        ext i j
        exact hA i j
      refine ⟨Matrix.of A, ?_⟩
      rw [hAM, ← toLin'_apply', toLin'_toMatrix', LinearMap.ker_comp, Submodule.ker_subtype, Submodule.comap_bot,
        Submodule.ker_projectionOnto]
    apply le_antisymm
    · obtain ⟨y, hy⟩ := key2 (colSp s κ₂)
      rw [← hy, key, hy]
    · obtain ⟨y, hy⟩ := key2 (colSp s κ₁)
      rw [← hy, ← key, hy]
end GlobalTheory.ParHecke.CosetSub
