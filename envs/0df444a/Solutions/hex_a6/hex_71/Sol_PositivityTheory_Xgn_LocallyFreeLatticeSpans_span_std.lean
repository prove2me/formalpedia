-- Prove2me | solution 1 for PositivityTheory.Xgn.LocallyFreeLatticeSpans.span_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:52:40.187449+00:00
-- url     : https://prove2.me/submissions/f7c6b193-7154-49a9-88f7-56f72d3d1ad5

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeFiniteProjectiveBaseChange
import Definitions.hex_0e.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_Imports
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem
import Definitions.hex_53.hex_67.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XDotdualBc
import Definitions.hex_13.hex_dd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XGraphRestrictBc
import Definitions.hex_4c.hex_0d.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_CharacterDataBaseChange
import Theorems.hex_49.hex_71.Thm_PositivityTheory_Xgn_LocallyFreeLatticeSpans_mem_std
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
theorem _root_.solution [Algebra o Ω] (R : Subalgebra o Ω) (hR : ∀ a ∈ R, algebraMap Ω C a ∈ RC)
    (ι : Type) [Finite ι] : spanOver RC (bcMap Ω C ι '' stdLat R ι) = stdLat RC ι := by
  classical
  have := Fintype.ofFinite ι
  apply le_antisymm
  · refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨a, ha, _, ⟨v, hv, rfl⟩, rfl⟩
    exact (mem_std RC _).2 fun i => RC.mul_mem ha (hR _ ((mem_std R _).1 hv i))
  · intro x hx
    have h1 : x = ∑ i, x i • bcMap Ω C ι (Pi.single i 1) := by
      funext j
      have h2 : ∀ i, bcMap Ω C ι (Pi.single i 1) j = if j = i then 1 else 0 := fun i => by
        change algebraMap Ω C ((Pi.single i 1 : ι → Ω) j) = _
        rw [Pi.single_apply]
        split_ifs <;> simp
      simp [Finset.sum_apply, h2]
    rw [h1]
    refine AddSubgroup.sum_mem _ fun i _ => smul_mem ((mem_std RC _).1 hx i)
      (mem_span ⟨_, (mem_std R _).2 fun j => ?_, rfl⟩)
    rw [Pi.single_apply]
    split_ifs
    · exact R.one_mem
    · exact R.zero_mem
end PositivityTheory.Xgn.LocallyFreeLatticeSpans
