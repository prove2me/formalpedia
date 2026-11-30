-- Prove2me | solution 1 for GlobalTheory.T.eigen_component_map_compat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:59:26.755011+00:00
-- url     : https://prove2.me/submissions/fbc2f3a6-4d4a-4cae-b39c-db3c461b546b

import Mathlib
import Definitions.hex_64.hex_92.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenComponentMapCompat
import Mathlib
import Definitions.hex_8c.hex_b9.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ExistsIntSmulIsAdicIntegralInTensorBasis
import Definitions.hex_46.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenComponentMapCompatStatement
import Theorems.hex_99.hex_ab.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_EigMap_eigComp_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k k' V V' O : Type) [Field k] [Field k'] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k' V'] [CommRing O] (κ : k →+* k') (j : V →+ V'), (∀ (c : k) x, j (c • x) = κ c • j x) → ∀ (ρ : O →+* Module.End k V) (ρ' : O →+* Module.End k' V'), (∀ a x, ρ' a (j x) = j (ρ a x)) → ∀ (σ : O →+* k) (x : V), eigComp ρ σ x ≠ 0 → eigComp ρ' (κ.comp σ) (j x) = j (eigComp ρ σ x) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Cusp.EigMap.eigComp_map | exact GlobalTheory.CompanionTheory.Ar.Cusp.EigMap.eigComp_map | (intros; apply GlobalTheory.CompanionTheory.Ar.Cusp.EigMap.eigComp_map <;> assumption)
end _root_.GlobalTheory.T
