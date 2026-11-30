-- Prove2me | solution 1 for GroundTheory.Automorphic.Anisotropic.finite_algebraMap_preimage
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:32:00.635135+00:00
-- url     : https://prove2.me/submissions/33a90ad0-d5a4-4457-bb5e-c8262acfcb17

import Mathlib
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_1a.hex_68.Def_GroundTheory_AutomorphicForms_AnisotropicOrbit
import Theorems.hex_e4.hex_99.Thm_GroundTheory_Global_discreteTopology_principalSubgroup
import Theorems.hex_3e.hex_b4.Thm_GroundTheory_Global_isClosed_principalSubgroup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open NumberField IsDedekindDomain Topology Set Matrix
open scoped NumberField.AdeleRing Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Anisotropic
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Automorphic.Anisotropic
theorem _root_.solution {X : Set 𝔸[K]} (hX : IsCompact X) :
    (algebraMap K 𝔸[K] ⁻¹' X).Finite := by
  have hd := GroundTheory.Global.discreteTopology_principalSubgroup K
  have hc := GroundTheory.Global.isClosed_principalSubgroup K
  set P : Set 𝔸[K] := (AdeleRing.principalSubgroup (𝓞 K) K : Set 𝔸[K]) with hP
  have hXP : IsCompact (X ∩ P) := hX.inter_right hc
  have hdP : DiscreteTopology P := hd
  have hdisc : DiscreteTopology (X ∩ P : Set 𝔸[K]) :=
    DiscreteTopology.of_subset hdP Set.inter_subset_right
  have hfin : (X ∩ P).Finite := hXP.finite ⟨hdisc⟩
  refine (hfin.preimage (AdeleRing.algebraMap_injective (𝓞 K) K).injOn).subset ?_
  intro k hk
  exact ⟨hk, k, rfl⟩
end GroundTheory.Automorphic.Anisotropic
