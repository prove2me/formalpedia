-- Prove2me | solution 1 for GlobalTheory.RegSch.Inhab.isMaj_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:20:20.480117+00:00
-- url     : https://prove2.me/submissions/f21ff8cf-0d40-4cab-8ad1-c1579a4e8d67

import Mathlib
import Definitions.hex_be.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SphericalEisensteinSeriesOnGroup
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ContinuesConst
import Definitions.hex_8f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSelfDualAtSumLattice
import Theorems.hex_2e.hex_23.Thm_GlobalTheory_RegSch_Inhab_maj_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix Classical TensorProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RegSch GlobalTheory.RegSch.Inhab
variable {D : D7}
theorem solution (V : HSp D) (a : GL (Fin V.rank) (AE D)) : IsMaj V a ↔ ∀ w, ∃ ε : Fin V.rank → Bool,
    (adj a.1 ⬝ gA V ⬝ a.1).map (compInf D.host.F D.host.E w) = Matrix.diagonal fun i => if ε i = true then 1 else -1 := by
  exact forall_congr' fun w => exists_congr fun _ => ⟨(maj_eq V a w).symm.trans, (maj_eq V a w).trans⟩
