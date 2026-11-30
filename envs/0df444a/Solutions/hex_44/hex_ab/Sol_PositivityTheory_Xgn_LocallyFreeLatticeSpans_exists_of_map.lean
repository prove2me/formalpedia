-- Prove2me | solution 1 for PositivityTheory.Xgn.LocallyFreeLatticeSpans.exists_of_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:47:11.965175+00:00
-- url     : https://prove2.me/submissions/d2227755-0ba7-475b-af76-6aeb943e81a4

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeFiniteProjectiveBaseChange
import Definitions.hex_0e.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_Imports
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem
import Definitions.hex_53.hex_67.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XDotdualBc
import Definitions.hex_13.hex_dd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XGraphRestrictBc
import Definitions.hex_4c.hex_0d.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_CharacterDataBaseChange
import Theorems.hex_91.hex_88.Thm_PositivityTheory_Xgn_A_graph_restrict_bc_mem_span
import Theorems.hex_2a.hex_22.Thm_PositivityTheory_Xgn_A_graph_restrict_bc_smul_mem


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
theorem _root_.solution {A B : Type} [AddCommGroup A] [Module C A] [AddCommGroup B] [Module C B]
    (T : A →ₗ[C] B) {S : Set A} {S' : Set B} (h : ∀ e ∈ S', ∃ x ∈ S, T x = e)
    {y : B} (hy : y ∈ spanOver RC S') : ∃ x ∈ spanOver RC S, T x = y := by
  induction hy using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨c, hc, e, he, rfl⟩ := hy
    obtain ⟨x, hx, rfl⟩ := h e he
    exact ⟨c • x, smul_mem hc (mem_span hx), map_smul _ _ _⟩
  | zero => exact ⟨0, AddSubgroup.zero_mem _, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨y, hy, rfl⟩ := hy
    exact ⟨x + y, AddSubgroup.add_mem _ hx hy, map_add _ _ _⟩
  | neg x _ hx =>
    obtain ⟨x, hx, rfl⟩ := hx
    exact ⟨-x, AddSubgroup.neg_mem _ hx, map_neg _ _⟩
end PositivityTheory.Xgn.LocallyFreeLatticeSpans
