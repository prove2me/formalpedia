-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DerExhaust.isCompact_intGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:26:20.31353+00:00
-- url     : https://prove2.me/submissions/d79f1656-7414-41c6-a6d6-084256557a2a

import Mathlib
import Definitions.hex_85.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_DerUnipLeUnipB
import Definitions.hex_1f.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentFiniteSetCompactSubgroup
import Theorems.hex_d5.hex_da.Thm_GlobalTheory_CompanionTheory_DerExhaust_t2
import Theorems.hex_59.hex_ee.Thm_GlobalTheory_CompanionTheory_DerExhaust_isCompact_O
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir ValuativeRel
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DerExhaust
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.DerExhaust
theorem _root_.solution (N : ℕ) : IsCompact (intGL k N : Set (GL (Fin N) k)) := by
  haveI := t2 (k := k)
  let S : Set (Matrix (Fin N) (Fin N) k) := Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => (𝒪[k] : Set k)
  have hS : IsCompact S := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_O
  have hS' : IsCompact (S ×ˢ (MulOpposite.op '' S)) :=
    hS.prod (hS.image MulOpposite.continuous_op)
  convert Units.isClosedEmbedding_embedProduct.isCompact_preimage hS' using 1
  ext g
  constructor
  · intro h
    refine ⟨fun i _ j _ => (h i j).1, ⟨_, fun i _ j _ => (h i j).2, rfl⟩⟩
  · rintro ⟨h1, ⟨x, hx, hxe⟩⟩ i j
    have hx' : x = ((g⁻¹ : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) := MulOpposite.op_injective hxe
    subst hx'
    exact ⟨h1 i (Set.mem_univ _) j (Set.mem_univ _), hx i (Set.mem_univ _) j (Set.mem_univ _)⟩
end GlobalTheory.CompanionTheory.DerExhaust
