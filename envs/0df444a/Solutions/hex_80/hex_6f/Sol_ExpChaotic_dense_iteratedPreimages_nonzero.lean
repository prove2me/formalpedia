-- Prove2me | solution 1 for ExpChaotic.dense_iteratedPreimages_nonzero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T04:18:15.942605+00:00
-- url     : https://prove2.me/submissions/a10cee87-b454-4e5a-8aec-e934646c669c

import Mathlib.Dynamics.Transitive
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Exponential
import Mathlib.GroupTheory.GroupAction.IterateAct
import Mathlib.Topology.UniformSpace.Uniformizable
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic
import Definitions.hex_5a.hex_81.Def_ExpChaotic_Normality
import Definitions.hex_93.hex_f1.Def_ExpChaotic_PaperConsequences
import Definitions.hex_cb.hex_5b.Def_ExpChaotic_Spherical
import Definitions.hex_50.hex_64.Def_ExpChaotic_Results
import Theorems.hex_39.hex_a2.Thm_ExponentialJuliaSetMisiurewicz_dense_iterated_preimages_nonzero


set_option autoImplicit true
open Function Filter Set Metric
open ExpChaotic
noncomputable section
namespace ExpChaotic
theorem _root_.solution {w : ℂ} (hw : w ≠ 0) :
    Dense {z : ℂ | ∃ n : ℕ, expIterate n z = w} := by
  exact ExponentialJuliaSetMisiurewicz.dense_iterated_preimages_nonzero hw
end ExpChaotic
