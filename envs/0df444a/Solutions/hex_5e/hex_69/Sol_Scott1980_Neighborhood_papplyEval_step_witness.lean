-- Prove2me | solution 1 for Scott1980.Neighborhood.papplyEval_step_witness
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:04:50.579658+00:00
-- url     : https://prove2.me/submissions/577f978e-8e48-42d3-9a49-a04c6d728364

import Definitions.hex_8e.hex_2f.Def_Scott1980_Neighborhood_Exercise719
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_fa.hex_c2.Def_Scott1980_Neighborhood_Exercise721
import Theorems.hex_7d.hex_a8.Thm_Scott1980_Neighborhood_NeighborhoodSystem_PDmem_upSet


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β : Type*}
namespace Scott1980.Neighborhood
theorem _root_.solution {V : NeighborhoodSystem α} {W : NeighborhoodSystem β}
    {X₀ : Set α} {Y₀ : Set β} (hX₀ : V.mem X₀) (hY₀ : W.mem Y₀) :
    (papplyEval V W).rel ((funSpace V W).upSet (step X₀ Y₀)) (V.upSet X₀) (W.upSet Y₀) := by
  refine ⟨(funSpace V W).PDmem_upSet (step_mem hX₀ hY₀), V.PDmem_upSet hX₀,
    W.PDmem_upSet hY₀, ?_⟩
  intro G hG X hX
  obtain ⟨hGmem, hGsub⟩ := hG
  obtain ⟨hXmem, hXsub⟩ := hX
  refine ⟨Y₀, ⟨hY₀, subset_rfl⟩, hGmem, hXmem, hY₀, ?_⟩
  intro f hf
  have hfstep : f.rel X₀ Y₀ := mem_step.mp (hGsub hf)
  exact f.mono hfstep hXsub subset_rfl hXmem hY₀
end Scott1980.Neighborhood
