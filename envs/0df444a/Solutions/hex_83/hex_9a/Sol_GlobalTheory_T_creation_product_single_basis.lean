-- Prove2me | solution 1 for GlobalTheory.T.creation_product_single_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:01:49.734467+00:00
-- url     : https://prove2.me/submissions/54f01ff2-c1e2-4bd2-b77a-9d9dc8cca019

import Mathlib
import Definitions.hex_ca.hex_f7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CreationProductSingleBasis
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_1a.hex_f8.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialBoundedSupport
import Definitions.hex_fe.hex_d3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CreationProductSingleBasisStatement
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_28.hex_41.Thm_GlobalTheory_CompanionTheory_Chains_prod_cre_single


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
theorem _root_.solution : ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (l : List (Pos n)) (S : Finset (Pos n)) (w : V),
    l.Nodup → (∀ i ∈ l, i ∉ S) → ∃ c : ℂ, c ≠ 0 ∧
      ((l.map cre).prod : Module.End ℂ (Cn n V)) (Pi.single S w : Cn n V) = c • (Pi.single (S ∪ l.toFinset) w : Cn n V) := by
  first | exact @GlobalTheory.CompanionTheory.Chains.prod_cre_single | exact GlobalTheory.CompanionTheory.Chains.prod_cre_single | (intros; apply GlobalTheory.CompanionTheory.Chains.prod_cre_single <;> assumption)
end _root_.GlobalTheory.T
