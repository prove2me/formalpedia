-- Prove2me | solution 1 for Tw.VacIndic.at_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:37:44.200989+00:00
-- url     : https://prove2.me/submissions/eeecec97-1663-41d4-b937-51aa51c56e43

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_63.hex_f1.Def_Development_WeilBound_ThetaLifts_TowerModels_TwistedSums_ExistsIntAddConjEqOneOfBaseGood
import Definitions.hex_bd.hex_91.Def_Development_WeilBound_ThetaLifts_TowerModels_TwistedSums_EventuallySelfDualLatticeIndicatorIsVacuum
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open IsDedekindDomain NumberField MeasureTheory Matrix
open Classical
open scoped TensorProduct ComplexConjugate GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model HasExp SplitsFully Chars)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.AdelicU GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Filter Topology
open Tw Tw.VacIndic
open _root_.GlobalTheory
variable {F : Type} [Field F] [NumberField F]
variable {v : HeightOneSpectrum (𝓞 F)}
namespace Tw.VacIndic
theorem _root_.solution {a b : AF F} (hb : At (evFin F v) b) : At (evFin F v) (a * b) := fun u hu => by
  rw [smul_eq_mul, mul_left_comm, ← smul_eq_mul u b, hb u hu, mul_zero]
end Tw.VacIndic
