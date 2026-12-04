-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OrbUniq.isClosed_gS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T17:38:11.790513+00:00
-- url     : https://prove2.me/submissions/b3381b7b-7e28-4d81-9f02-86baa5b4b722

import Mathlib
import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_3f.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEqSmulOfInvariant
import Theorems.hex_22.hex_85.Thm_GlobalTheory_CompanionTheory_OrbUniq_mx_facts
import Theorems.hex_b4.hex_9c.Thm_GlobalTheory_CompanionTheory_OrbUniq_continuous_mt
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_49.hex_ba.Thm_GlobalTheory_MixModel_continuous_mt
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
open PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OrbUniq
variable {D : D7} {r t : ℕ}
namespace GlobalTheory.CompanionTheory.OrbUniq
theorem _root_.solution (V : HSp D) (e : AE D) : IsClosed (gS V e : Set (GA D V)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := mx_facts D V.rank V.rank
  haveI : ContinuousSub (Matrix (Fin V.rank) (Fin V.rank) (AE D)) := @IsTopologicalAddGroup.to_continuousSub _ _ _ h4
  have hc : Continuous fun h : GA D V => Formalism.L2.Theta.mt V h - 1 := (continuous_mt V).sub continuous_const
  exact isClosed_eq (hc.const_smul e) hc
end GlobalTheory.CompanionTheory.OrbUniq
