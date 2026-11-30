-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SaGen.CompactSingles.idem_empty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:58:25.118421+00:00
-- url     : https://prove2.me/submissions/d96d8f37-a15e-415b-8aa4-c7aac37ad68d

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_fc.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjMemSupp
import Definitions.hex_2c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlaneStrongApproxProduct
import Definitions.hex_47.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactSpecialUnitarySupport
import Theorems.hex_9b.hex_c2.Thm_GlobalTheory_CompanionTheory_SaGen_CompactSingles_place_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.CompactSingles
open GlobalTheory.CompanionTheory.StrongApproxSub GlobalTheory.CompanionTheory.Sa2Prod
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.SaGen.CompactSingles
theorem _root_.solution {δ : AF F} (h : IsPlacesIdem (∅ : Finset (InfinitePlace F)) ∅ δ) : δ = 0 := by
  refine place_ext (fun w => ?_) (fun v => ?_)
  · rw [h.2.1 w (Finset.notMem_empty w)]; rfl
  · rw [h.2.2.2 v (Finset.notMem_empty v), map_zero, map_zero]
end GlobalTheory.CompanionTheory.SaGen.CompactSingles
