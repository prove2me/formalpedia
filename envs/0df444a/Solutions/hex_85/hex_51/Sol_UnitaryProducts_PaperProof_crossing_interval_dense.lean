-- Prove2me | solution 1 for UnitaryProducts.PaperProof.crossing_interval_dense
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:32:20.659133+00:00
-- url     : https://prove2.me/submissions/aa72e72b-cff7-4485-b2a2-0b6cf75ca61c

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_b2.hex_62.Def_UnitaryProducts_PaperProof_Crossings
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped Matrix.Norms.L2Operator Topology
open Set Real Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution (s₀ : ℝ) :
    Icc (0 : ℝ) 1 ⊆ closure (Icc (0 : ℝ) 1 \ {s₀}) := by
  have hinner : Ioo (0 : ℝ) 1 ⊆ closure (Icc (0 : ℝ) 1 \ {s₀}) := by
    apply ((dense_compl_singleton s₀).open_subset_closure_inter isOpen_Ioo).trans
    apply closure_mono
    intro s hs
    exact ⟨⟨hs.1.1.le, hs.1.2.le⟩, hs.2⟩
  have hclosed := closure_minimal hinner isClosed_closure
  simpa only [closure_Ioo (show (0 : ℝ) ≠ 1 by norm_num)] using hclosed
end UnitaryProducts.PaperProof
