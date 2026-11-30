-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FarReg.BdProd.lF_cre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T16:04:51.649003+00:00
-- url     : https://prove2.me/submissions/c2bcfc8d-4c81-40ce-b1b6-63ee5cdfe31c

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_1a.hex_f8.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialBoundedSupport
import Definitions.hex_4f.hex_46.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_OrderedCreationCommutesPastLevi
import Theorems.hex_30.hex_68.Thm_GlobalTheory_CompanionTheory_FarReg_BdProd_adL_cre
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FarReg GlobalTheory.CompanionTheory.FarReg.BdProd
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.CompanionTheory.FarReg.BdProd
theorem _root_.solution (E : Fin n → Fin n → Module.End ℂ V) (p q : Fin n) (g : Pos n) :
    (lF E p q * cre g : Module.End ℂ (Cn n V)) = cre g * lF E p q + ∑ k : Pos n, adC p q g k • cre k := by
  have h1 : (lift n (E p q) * cre g : Module.End ℂ (Cn n V)) = cre g * lift n (E p q) :=
    LinearMap.ext fun x => CompanionTheory.D.LK.lift_cre (E p q) g x
  rw [← adL_cre, lF, add_mul, mul_add, h1]
  abel
end GlobalTheory.CompanionTheory.FarReg.BdProd
