-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GaussLam.TestFn.integrable_coset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:35:47.917348+00:00
-- url     : https://prove2.me/submissions/8d8b5e21-69af-4e9d-85d6-22d1de252e49

import Mathlib
import Definitions.hex_59.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GTil
import Definitions.hex_47.hex_0e.Def_GroundTheory_LocalFields_LocalZetaGauss
import Definitions.hex_5e.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSchwartzZetaSeparatingCharacter
import Theorems.hex_92.hex_15.Thm_GlobalTheory_CompanionTheory_GaussLam_TestFn_isOpen_coset
import Theorems.hex_28.hex_fe.Thm_GlobalTheory_CompanionTheory_GaussLam_TestFn_isCompact_coset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GaussLam GlobalTheory.CompanionTheory.GaussLam.TestFn
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.GaussLam.TestFn
theorem _root_.solution {V : Subgroup Fˣ} (ho : IsOpen (V : Set Fˣ)) (hc : IsCompact (V : Set Fˣ))
    (a : Fˣ) (c : ℂ) :
    Integrable ((coset (V : Set Fˣ) a).indicator fun _ => c) (multHaar F) := by
  refine (integrable_indicator_iff (isOpen_coset ho a).measurableSet).2 ?_
  exact integrableOn_const (isCompact_coset hc a).measure_lt_top.ne
end GlobalTheory.CompanionTheory.GaussLam.TestFn
