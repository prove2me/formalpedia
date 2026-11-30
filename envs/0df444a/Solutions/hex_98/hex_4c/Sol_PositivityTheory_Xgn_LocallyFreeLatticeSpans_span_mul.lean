-- Prove2me | solution 1 for PositivityTheory.Xgn.LocallyFreeLatticeSpans.span_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:54:54.789537+00:00
-- url     : https://prove2.me/submissions/2c050dfc-8db8-42c7-aabd-34bd60754459

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeFiniteProjectiveBaseChange
import Definitions.hex_0e.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_Imports
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem
import Definitions.hex_53.hex_67.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XDotdualBc
import Definitions.hex_13.hex_dd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XGraphRestrictBc
import Definitions.hex_4c.hex_0d.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_CharacterDataBaseChange
import Theorems.hex_44.hex_ab.Thm_PositivityTheory_Xgn_LocallyFreeLatticeSpans_exists_of_map
import Theorems.hex_12.hex_d7.Thm_PositivityTheory_Xgn_A_graph_restrict_bc_map_mem
import Theorems.hex_91.hex_88.Thm_PositivityTheory_Xgn_A_graph_restrict_bc_mem_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.LocallyFreeLatticeSpans
open PositivityTheory.Xgn.A_graph_restrict_bc
variable {o Ω C : Type} [CommRing o] [Field Ω] [Field C] [Algebra o C] [Algebra Ω C]
  (RC : Subalgebra o C)
  {V Vc : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup Vc] [Module C Vc] [Module Ω Vc]
  [IsScalarTower Ω C Vc]
  {Z Zc : Type} [AddCommGroup Z] [Module Ω Z] [AddCommGroup Zc] [Module C Zc] [Module Ω Zc]
  [IsScalarTower Ω C Zc] (b : V →ₗ[Ω] Vc) (b' : Z →ₗ[Ω] Zc)
namespace PositivityTheory.Xgn.LocallyFreeLatticeSpans
theorem _root_.solution (c : Ω) (L : AddSubgroup V) (x : Vc) :
    x ∈ spanOver RC (b '' mulLat c L) ↔
      x ∈ mulLat (algebraMap Ω C c) (spanOver RC (b '' L)) := by
  constructor
  · intro hx
    refine exists_of_map RC (algebraMap Ω C c • LinearMap.id) ?_ hx
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨b v, ⟨v, hv, rfl⟩, by simp⟩
  · rintro ⟨y, hy, rfl⟩
    refine map_mem (algebraMap Ω C c • LinearMap.id) ?_ hy
    rintro _ ⟨v, hv, rfl⟩
    exact mem_span ⟨c • v, ⟨v, hv, rfl⟩, by simp⟩
end PositivityTheory.Xgn.LocallyFreeLatticeSpans
