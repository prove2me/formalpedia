-- Prove2me | solution 1 for GroundTheory.Automorphic.isIntegral_of_algebraMap_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:58:58.785047+00:00
-- url     : https://prove2.me/submissions/e6f868a7-b833-4f75-83a4-3fef47249e38

import Mathlib
import Definitions.hex_2c.hex_11.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_Places
import Definitions.hex_c2.hex_5d.Def_GroundTheory_AutomorphicForms_AdelicUnitaryGroups_LatticeCompact
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
import Definitions.hex_47.hex_e1.Def_GroundTheory_GlobalFields_Adele_Topology
import Definitions.hex_bc.hex_da.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_AdelicLattice
import Theorems.hex_12.hex_c4.Thm_GroundTheory_Global_exists_eq_of_forall_mem_adicCompletionIntegers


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
omit [Algebra.IsQuadraticExtension K E]
namespace GroundTheory.Automorphic
theorem _root_.solution {t : K} (h : algebraMap K (FinAdele K) t ∈ intAdeles K) :
    IsIntegral ℤ t := by
  obtain ⟨z, hz⟩ := exists_eq_of_forall_mem_adicCompletionIntegers K t fun v => h v
  rw [← hz]
  exact RingOfIntegers.isIntegral_coe z
end GroundTheory.Automorphic
