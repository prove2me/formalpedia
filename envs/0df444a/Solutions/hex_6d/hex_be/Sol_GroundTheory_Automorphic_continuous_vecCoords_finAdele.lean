-- Prove2me | solution 1 for GroundTheory.Automorphic.continuous_vecCoords_finAdele
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:47:42.317111+00:00
-- url     : https://prove2.me/submissions/5475d8fa-2924-41eb-939b-88e1b605697d

import Mathlib
import Definitions.hex_2c.hex_11.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_Places
import Definitions.hex_c2.hex_5d.Def_GroundTheory_AutomorphicForms_AdelicUnitaryGroups_LatticeCompact
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
import Definitions.hex_47.hex_e1.Def_GroundTheory_GlobalFields_Adele_Topology
import Definitions.hex_bc.hex_da.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_AdelicLattice
import Theorems.hex_40.hex_b5.Thm_GroundTheory_Automorphic_tensorCoordsHomeomorph_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Module Matrix TensorProduct Topology NumberField IsDedekindDomain GroundTheory.Global
attribute [local instance] tensorTopology finite_of_isQuadraticExtension isModuleTopology_tensor
  isTopologicalRing_tensor
variable {K : Type*} [Field K] [NumberField K]
variable {E : Type*} [CommRing E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] (b : Basis κ K E)
variable {H : Matrix ι ι E} {b}
omit [Fintype ι] [DecidableEq ι]
namespace GroundTheory.Automorphic
theorem _root_.solution (a : ι × κ) :
    Continuous fun z : ι → FinAdele K ⊗[K] E => vecCoords (FinAdele K) b z a := by
  have : (fun z : ι → FinAdele K ⊗[K] E => vecCoords (FinAdele K) b z a) =
      fun z => tensorCoordsHomeomorph (FinAdele K) b (z a.1) a.2 := by
    funext z
    rw [tensorCoordsHomeomorph_apply]
    rfl
  rw [this]
  exact (continuous_apply a.2).comp ((tensorCoordsHomeomorph (FinAdele K) b).continuous.comp
    (continuous_apply a.1))
end GroundTheory.Automorphic
