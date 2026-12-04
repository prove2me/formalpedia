-- Prove2me | solution 1 for GlobalTheory.LevSplit.supp_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:19:37.233872+00:00
-- url     : https://prove2.me/submissions/a4affe25-2223-4a99-8203-34fa4628e56b

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_f0.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotentsStatement
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LevSplit
open Formalism.IndefR.Lev Formalism.L2.DIV
variable {D : D7}
namespace GlobalTheory.LevSplit
theorem _root_.solution {R T : Type} [CommRing R] [CommRing T] {n : ℕ} (ψ : R →+* T) (f : R) (M : Matrix (Fin n) (Fin n) R)
    (h : ∀ i j, f * (M - 1) i j = (M - 1) i j) : ψ f • (M.map ψ - 1) = M.map ψ - 1 := by
  have e : M.map ψ - 1 = (M - 1).map ψ := by
    rw [Matrix.map_sub _ (map_sub ψ), Matrix.map_one _ (map_zero ψ) (map_one ψ)]
  rw [e]
  ext i j
  show ψ f * ψ ((M - 1) i j) = ψ ((M - 1) i j)
  rw [← map_mul, h]
end GlobalTheory.LevSplit
