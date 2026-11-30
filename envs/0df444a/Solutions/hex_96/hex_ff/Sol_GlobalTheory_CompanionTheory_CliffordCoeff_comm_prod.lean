-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CliffordCoeff.comm_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T15:55:44.285498+00:00
-- url     : https://prove2.me/submissions/e33e459a-ca72-4b58-a43b-29f08ba8cd0a

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_1a.hex_f8.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialBoundedSupport
import Definitions.hex_e1.hex_0f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CanonicalAnticommutationRelationsConsequence

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset CompanionTheory.RgExh CompanionTheory.RgExh.U
open CompanionTheory.D.LK (Pos Cn ann cre lift bd om cpt allT LocFin)
open Formalism.REAL (GlRel KHighest IsWeight)
open CompanionTheory.D.DSIC (KUnit)
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CliffordCoeff
variable {R : Type} [Ring R]
namespace GlobalTheory.CompanionTheory.CliffordCoeff
theorem _root_.solution (D C X : R) :
    (D * C) * X - X * (D * C) = D * (C * X + X * C) - (D * X + X * D) * C := by
  noncomm_ring
end GlobalTheory.CompanionTheory.CliffordCoeff
