-- Prove2me | solution 1 for Formalism.LFunctionChainParameters.LHost.galois_map_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:26:03.284373+00:00
-- url     : https://prove2.me/submissions/3a10490c-6579-43d6-aa34-3eb0383d4ec5

import Definitions.hex_4b.hex_9e.Def_Formalism_SizeWindowBrackets_GaloisToProductIsIso
import Definitions.hex_b2.hex_38.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_StronglyIrreducible
import Definitions.hex_53.hex_a4.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_CoprimeTwoPow
import Definitions.hex_59.hex_d6.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_Galois
import Definitions.hex_a3.hex_6d.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_FrobMulInertia
import Definitions.hex_c1.hex_75.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_Inertia
import Definitions.hex_4c.hex_bf.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_Decomp
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Theorems.hex_09.hex_63.Thm_Formalism_LFunctionChainParameters_LHost_sgn2_toAdd_surjective
import Theorems.hex_e7.hex_8b.Thm_Formalism_LFunctionChainParameters_LHost_galois_map_mul
import Theorems.hex_b1.hex_81.Thm_Formalism_LFunctionChainParameters_LHost_galois_map_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.LHost
open Formalism Formalism.D5 Formalism.LFunctionChainParameters.characterSumData
open Formalism.FrobeniusOrbits (HostHyp HGrp hcl)
namespace Formalism.LFunctionChainParameters.LHost
theorem _root_.solution : GaloisToProductIsIso := by
  intro e
  refine ⟨⟨galois_map_injective e, ?_⟩, galois_map_mul e⟩
  rintro ⟨⟨x, y⟩, t⟩
  obtain ⟨s, hs⟩ := sgn2_toAdd_surjective x
  obtain ⟨s', hs'⟩ := sgn2_toAdd_surjective y
  exact ⟨((s', s), Additive.toMul t), by unfold galoisToProduct; simp only [hs, hs']; rfl⟩
end Formalism.LFunctionChainParameters.LHost
