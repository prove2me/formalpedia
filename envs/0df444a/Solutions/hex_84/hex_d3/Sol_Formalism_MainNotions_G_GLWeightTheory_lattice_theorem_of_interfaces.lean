-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.lattice_theorem_of_interfaces
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:33:57.60166+00:00
-- url     : https://prove2.me/submissions/61f601d7-5cc2-4633-941c-597eafc40643

import Definitions.hex_68.hex_91.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_OperatorsKillInvariantProjection
import Definitions.hex_4f.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CyclicSubmoduleIsSubrepresentation
import Theorems.hex_0c.hex_ec.Thm_Formalism_MainNotions_G_GLWeightTheory_log_bound_monotone
import Theorems.hex_76.hex_60.Thm_P2M_Formalism_MainNotions_G_GLWeightTheory_pow_smul_mem_of_le__626d74331851
import Theorems.hex_b5.hex_48.Thm_Formalism_MainNotions_G_GLWeightTheory_lattice_theorem_single_rep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h : InvariantDenominatorEllPBound) (hTop : IsotypicSubmodulesSpanTop) (hRes : RestrictionIsRepresentation) (hHom : HomSpaceIsRepresentation)
    (hInv : InvariantProjectionExists) (hTh : IsotypicProjectorTraceFormula) (hB : LatticeAdaptedBasisExists) (hLat : HomLatticeDividedPowerStable) (hEll : HomRepEllBoundedByTarget) :
    IsotypicProjectorTheoremField D := by
  unfold IsotypicProjectorTheoremField
  intro p n' O _ _ _ S hG n _ V _ _ _ _ _ E hE M hM hMQ Sw _ e he x hx
  rw [Finset.smul_sum]
  refine Submodule.sum_mem _ fun lam hlam => ?_
  have h1 := lattice_theorem_single_rep h hTop hRes hHom hInv hTh hB hLat hEll p n' O S hG n V E hE M hM hMQ lam (e lam)
    (he lam hlam) x hx
  refine pow_smul_mem_of_le' M (p : O) ?_ h1
  calc N0 n * deF p n (ellOf E (MQ M)) ≤ N0 n * deF p n (ellOf E (MQ M) + ellWt lam) :=
        Nat.mul_le_mul_left _ (log_bound_monotone p n (Nat.le_add_right _ _))
    _ ≤ _ := Finset.le_sup (f := fun lam => N0 n * deF p n (ellOf E (MQ M) + ellWt lam)) hlam
end Formalism.MainNotions.G.GLWeightTheory
