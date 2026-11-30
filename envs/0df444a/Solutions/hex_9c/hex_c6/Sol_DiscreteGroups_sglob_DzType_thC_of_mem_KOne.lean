-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.thC_of_mem_KOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:01:31.380305+00:00
-- url     : https://prove2.me/submissions/b11d50f5-b565-4bc9-b4fe-d207b94a632c

import Mathlib
import Definitions.hex_8f.hex_e6.Def_Development_DiscreteGroups_GlobalIrreducibility_CellVecFixed
import Definitions.hex_48.hex_16.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenCpt
import Definitions.hex_e6.hex_94.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenLin
import Definitions.hex_c0.hex_f0.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenFun
import Theorems.hex_06.hex_ff.Thm_DiscreteGroups_sglob_DzType_blk_eOne
import Theorems.hex_92.hex_70.Thm_DiscreteGroups_sglob_DzType_eOne_mk
import Theorems.hex_71.hex_1e.Thm_DiscreteGroups_sglob_DzType_val_lt_of_mem_KOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] DiscreteGroups.sglob.DzType.blk_eOne
attribute [local simp] DiscreteGroups.sglob.DzType.eOne_mk



set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.SplitWeil ValuativeRel Matrix MeasureTheory
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {m : ℕ}
namespace DiscreteGroups.sglob.DzType
theorem _root_.solution (ψ : AddChar k Circle) (hψ : ∀ x, valuation k x < 1 → ψ x = 1) {c : GL (Fin m) k}
    (hc : c ∈ KOne k (Fin m)) : thC ψ c = 1 := by
  have hv : valuation k (superDiag c) < 1 := by
    unfold superDiag
    refine Valuation.map_sum_lt _ one_ne_zero fun i _ => Valuation.map_sum_lt _ one_ne_zero fun j hj => ?_
    have hij : i ≠ j := by
      intro h; have := (Finset.mem_filter.1 hj).2; rw [h] at this; omega
    exact val_lt_of_mem_KOne hc hij
  have h1 : ψ (-superDiag c) = 1 := hψ _ (by rwa [Valuation.map_neg])
  simp [thC, AddChar.inv_apply, h1]
end DiscreteGroups.sglob.DzType
