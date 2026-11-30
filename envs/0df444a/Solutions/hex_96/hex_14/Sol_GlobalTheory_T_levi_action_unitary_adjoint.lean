-- Prove2me | solution 1 for GlobalTheory.T.levi_action_unitary_adjoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T16:40:21.688137+00:00
-- url     : https://prove2.me/submissions/1c77f7f5-d012-4546-9453-d1e30e8561b0

import Mathlib
import Definitions.hex_1c.hex_bb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionUnitaryAdjoint
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_1a.hex_f8.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialBoundedSupport
import Definitions.hex_56.hex_1e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionUnitaryAdjointStatement
import Theorems.hex_ac.hex_3e.Thm_GlobalTheory_CompanionTheory_RgExhFarReg_ChainAdj_lF_adjoint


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (E : Fin n → Fin n → Module.End ℂ V), KUnit ε E → ∀ p q : Fin n, ε p = ε q → ∀ x z : Cn n V,
      ∑ A, ⟪lF E p q x A, z A⟫_ℂ = ∑ A, ⟪x A, lF E q p z A⟫_ℂ := by
  first | exact @GlobalTheory.CompanionTheory.RgExhFarReg.ChainAdj.lF_adjoint | exact GlobalTheory.CompanionTheory.RgExhFarReg.ChainAdj.lF_adjoint | (intros; apply GlobalTheory.CompanionTheory.RgExhFarReg.ChainAdj.lF_adjoint <;> assumption)
end _root_.GlobalTheory.T
