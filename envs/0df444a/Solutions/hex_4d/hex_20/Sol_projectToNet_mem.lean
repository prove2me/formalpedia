-- Prove2me | solution 1 for projectToNet_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:04:02.827383+00:00
-- url     : https://prove2.me/submissions/387ba7e7-84ef-46f0-b447-2e8e2acbc5c5

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_8e.hex_5b.Def_SLT_Chaining
import Theorems.hex_c4.hex_7b.Thm_nearestInFinset_mem

set_option autoImplicit false
open Set Metric Real
open scoped BigOperators
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]
theorem _root_.solution {s : Set A} {D : ℝ} (dn : DyadicNets s D) (k : ℕ)
    (ht : (dn.nets k).Nonempty) (x : A) :
    projectToNet dn k ht x ∈ dn.nets k :=
  nearestInFinset_mem _ ht x
