-- Prove2me | solution 1 for GlobalTheory.Proof.LatticeNormalFormUnipotent.exists_equiv_map_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:38:23.026727+00:00
-- url     : https://prove2.me/submissions/e2020d7a-8e46-4d32-bb5a-eff66190466c

import Mathlib
import Definitions.hex_90.hex_5a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeNormalFormUnipotent
import Definitions.hex_4e.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticeNormalFormUnipotent
import Theorems.hex_ac.hex_e4.Thm_GlobalTheory_Proof_LatticeNormalFormUnipotent_span_range_extend

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.LatticeNormalFormUnipotent
open GlobalTheory.IndefiniteRowSideFullHecke.FlagUnipotentSemidirect Module
variable {O F Y : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field F] [Algebra O F]
  [IsFractionRing O F] [AddCommGroup Y] [Module F Y] [Module O Y] [IsScalarTower O F Y]
namespace GlobalTheory.Proof.LatticeNormalFormUnipotent
theorem _root_.solution (M L : Submodule O Y) [Submodule.IsLattice F M] [Submodule.IsLattice F L] :
    ∃ γ : Y ≃ₗ[F] Y, M.map (γ.toLinearMap.restrictScalars O) = L := by
  let bM := Module.Free.chooseBasis O M
  let bL := Module.Free.chooseBasis O L
  let e := (bM.extendOfIsLattice F).indexEquiv (bL.extendOfIsLattice F)
  refine ⟨(bM.extendOfIsLattice F).equiv (bL.extendOfIsLattice F) e, ?_⟩
  refine (congrArg (Submodule.map _) (span_range_extend (F := F) bM).symm).trans
    (Eq.trans ?_ (span_range_extend (F := F) bL))
  rw [Submodule.map_span, ← Set.range_comp, ← e.surjective.range_comp (bL.extendOfIsLattice F)]
  congr 2
  funext i
  exact (bM.extendOfIsLattice F).equiv_apply i (bL.extendOfIsLattice F) e
end GlobalTheory.Proof.LatticeNormalFormUnipotent
