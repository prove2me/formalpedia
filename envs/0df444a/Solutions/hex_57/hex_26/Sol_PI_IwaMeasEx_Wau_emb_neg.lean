-- Prove2me | solution 1 for PI.IwaMeasEx.Wau.emb_neg
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T02:30:32.283413+00:00
-- url     : https://prove2.me/submissions/79c350db-78da-4ee4-af6a-0d6335ad4902

import Definitions.hex_14.hex_3e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_ExistsDenLattice
import Definitions.hex_d4.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_T2SpaceFiniteAdeleRing
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open PI.IwaMeasEx.Wau IsDedekindDomain NumberField
open scoped TensorProduct
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.Wau
open IsDedekindDomain NumberField Formalism.MainNotions.S Topology
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [Field E] [Algebra F E] {B : Type} [CommRing B] [Algebra F B]
variable {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E)
theorem _root_.solution (c : ι → B) : emb b (-c) = -emb b c  := by
  simp [PI.IwaMeasEx.Wau.emb, TensorProduct.tmul_neg]

