-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Cartan.cre_mul_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T15:54:54.043245+00:00
-- url     : https://prove2.me/submissions/31808a96-e543-43c5-ac4c-65738e84712b

import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_1a.hex_f8.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialBoundedSupport
import Definitions.hex_fb.hex_a3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_BoundaryCreationAnticommutator
import Theorems.hex_e1.hex_86.Thm_CompanionTheory_D_LK_lift_cre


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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Cartan
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.CompanionTheory.Cartan
theorem _root_.solution (φ : Module.End ℂ V) (e : Pos n) :
    (cre e * (lift n φ : Module.End ℂ (Cn n V)) : Module.End ℂ (Cn n V)) = (lift n φ : Module.End ℂ (Cn n V)) * cre e :=
  LinearMap.ext fun x => (CompanionTheory.D.LK.lift_cre φ e x).symm
end GlobalTheory.CompanionTheory.Cartan
