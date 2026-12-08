-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.LowestDataIso.inner_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:09:39.915317+00:00
-- url     : https://prove2.me/submissions/027c7a22-9145-41d0-a201-2c52a1ab4784

import Definitions.hex_9a.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ScalarCharacterOfL2Embedding
import Definitions.hex_20.hex_1f.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_LowKTypeMultiplicityOneUnconditional
import Definitions.hex_9e.hex_96.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_LowKMultOnePOf
import Definitions.hex_7b.hex_87.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExistsIsoOfHighest
import Theorems.hex_57.hex_68.Thm_CompanionTheory_D_LK_cyc_stab
import Theorems.hex_4b.hex_be.Thm_CompanionTheory_D_LK_hMultAlg
import Theorems.hex_31.hex_92.Thm_CompanionTheory_D_LK_mem_cyc
import Theorems.hex_b9.hex_ac.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_inner_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LowestDataIso
open Formalism.REAL (GlRel IsUnitary KHighest IsWeight)
open PI.UpqRep (lowK)
open CompanionTheory.D.DSIC (KUnit KStab)
open CompanionTheory.D.LK (LocFin IsMin Cyc mem_cyc cyc_stab hMultAlg)
variable {n : ℕ} {V V' : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℂ V']
theorem solution (x y : WithLp 2 (V × V')) :
    ⟪x, y⟫_ℂ = ⟪fstL V V' x, fstL V V' y⟫_ℂ + ⟪sndL V V' x, sndL V V' y⟫_ℂ := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold fstL; try unfold sndL; first | rfl | ring | abel | norm_num | simp_all | grind)
