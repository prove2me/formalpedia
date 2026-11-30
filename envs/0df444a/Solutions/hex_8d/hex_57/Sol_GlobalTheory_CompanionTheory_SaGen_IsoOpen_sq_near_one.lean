-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SaGen.IsoOpen.sq_near_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:57:30.067558+00:00
-- url     : https://prove2.me/submissions/b9b8b99d-131e-4b95-8808-592b2d756a35

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_b5.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsotropicPlaneOpenNear
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.IsoOpen
namespace GlobalTheory.CompanionTheory.SaGen.IsoOpen
theorem _root_.solution {K : Type} [NontriviallyNormedField K] [CompleteSpace K] (h2 : (2 : K) ≠ 0) :
    ∀ᶠ y in 𝓝 (1 : K), ∃ t : K, t * t = y := by
  have hd : HasStrictDerivAt (fun t : K => t * t) (1 * 1 + 1 * 1) (1 : K) :=
    (hasStrictDerivAt_id (1 : K)).mul (hasStrictDerivAt_id (1 : K))
  have hm := hd.map_nhds_eq (by norm_num; exact h2)
  rw [mul_one] at hm
  rw [← hm, Filter.eventually_map]
  exact Filter.Eventually.of_forall fun t => ⟨t, rfl⟩
end GlobalTheory.CompanionTheory.SaGen.IsoOpen
