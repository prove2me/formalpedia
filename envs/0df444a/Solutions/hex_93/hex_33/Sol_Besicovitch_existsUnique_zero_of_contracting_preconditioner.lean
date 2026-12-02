-- Prove2me | solution 1 for Besicovitch.existsUnique_zero_of_contracting_preconditioner
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:53:43.132155+00:00
-- url     : https://prove2.me/submissions/1967afcc-855a-4782-b491-53a3e5393cdf

module
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.Contracting
public import Definitions.hex_a6.hex_cf.Def_Besicovitch_Certificates_Krawczyk
public import Theorems.hex_93.hex_a4.Thm_Besicovitch_existsUnique_fixedPoint_mem

set_option autoImplicit false
@[expose] public section
public section
open Function NNReal Set
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : ℝ≥0} {F T : E → E} {R : E →ₗ[ℝ] E} {box : Set E}
namespace Besicovitch
theorem _root_.solution (hbox : box.Nonempty)
    (hcomplete : IsComplete box) (hmaps : MapsTo T box box)
    (hcontract : ContractingWith K (hmaps.restrict T box box))
    (hupdate : ∀ x ∈ box, T x = x - R (F x)) (hR : Injective R) :
    ∃! x, x ∈ box ∧ F x = 0 := by
  obtain ⟨x, hx, hx_unique⟩ :=
    existsUnique_fixedPoint_mem hbox hcomplete hmaps hcontract
  have hzero : F x = 0 := by
    apply hR
    rw [map_zero]
    exact sub_eq_self.mp ((hupdate x hx.1).symm.trans hx.2)
  refine ⟨x, ⟨hx.1, hzero⟩, ?_⟩
  intro y hy
  apply hx_unique y
  refine ⟨hy.1, ?_⟩
  change T y = y
  rw [hupdate y hy.1, hy.2, map_zero, sub_zero]
end Besicovitch
