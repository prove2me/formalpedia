-- Prove2me | solution 1 for GlobalTheory.IntRowLattice.mem_iff_repr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:11:04.539725+00:00
-- url     : https://prove2.me/submissions/78c9764c-5d18-4a90-8ed5-77b37d77c3f4

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_3b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCombinationGlNormalForm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.IntRowLattice
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.IntRowLattice
theorem _root_.solution {d : ℕ} (L : Submodule 𝒪[k] (Fin d → k)) [L.IsLattice k]
    (b : Module.Basis (Fin d) 𝒪[k] L) (y : Fin d → k) :
    y ∈ L ↔ ∀ j, (b.extendOfIsLattice k).repr y j ∈ 𝒪[k] := by
  set bK := b.extendOfIsLattice k
  have hbK : ∀ i, bK i = (b i : Fin d → k) := Module.Basis.extendOfIsLattice_apply k b
  constructor
  · intro hy
    have e2 : y = ∑ l, ((b.repr ⟨y, hy⟩ l : 𝒪[k]) : k) • bK l := by
      have h := congrArg Subtype.val (b.sum_repr ⟨y, hy⟩)
      rw [Submodule.coe_sum] at h
      refine Eq.trans h.symm (Finset.sum_congr rfl fun l _ => ?_)
      rw [Submodule.coe_smul, hbK]
      rfl
    intro j
    rw [e2, bK.repr_sum_self]
    exact (b.repr ⟨y, hy⟩ j).2
  · intro h
    rw [← bK.sum_repr y]
    refine Submodule.sum_mem _ fun l _ => ?_
    have : bK.repr y l • bK l = (⟨_, h l⟩ : 𝒪[k]) • (b l : Fin d → k) := by
      rw [hbK]; rfl
    rw [this]
    exact Submodule.smul_mem _ _ (b l).2
end GlobalTheory.IntRowLattice
