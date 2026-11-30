-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FiniteCovolume_isOpen_transCore_430b58f6c276
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:36:51.710641+00:00
-- url     : https://prove2.me/submissions/855aa764-04f5-4740-b5d1-d47c78c248f6

import Mathlib
import Definitions.hex_bc.hex_da.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_AdelicLattice
import Definitions.hex_80.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_CoreLatticeEqOfMemCoreStabilizer
import Theorems.hex_c4.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_isOpen_integralCore_072b0d64a350

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume
open Module Matrix TensorProduct Topology NumberField IsDedekindDomain GroundTheory.Automorphic
  GroundTheory.Global
attribute [local instance] tensorTopology finite_of_isQuadraticExtension isModuleTopology_tensor
  isTopologicalRing_tensor
variable {K : Type*} [Field K] [NumberField K]
variable {E : Type*} [Field E] [NumberField E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] (b : Basis κ K E)
variable (H : Matrix ι ι E)
variable {H}
namespace GroundTheory.Heights₂.Heights.FiniteCovolume
theorem _root_.solution (g : unitaryPoints K E H (FinAdele K)) : IsOpen (transCore b H g) :=
  (isOpen_integralCore b).preimage (continuous_const.matrix_mulVec continuous_id)
end GroundTheory.Heights₂.Heights.FiniteCovolume
