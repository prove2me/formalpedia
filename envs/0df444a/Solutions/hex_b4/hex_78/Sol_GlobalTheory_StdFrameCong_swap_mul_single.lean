-- Prove2me | solution 1 for GlobalTheory.StdFrameCong.swap_mul_single
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:33:47.011416+00:00
-- url     : https://prove2.me/submissions/d72fb455-2849-445e-bc68-8447030ac207

import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_46.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCongruenceLevelMapsIntoLatticeCongruence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
open GlobalTheory GlobalTheory.StdFrameCong
open ReciprocityTheory.Aut
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem solution {A : Type} [Ring A] (i j : Fin n) (c : A) :
    (Equiv.swap i j).permMatrix A * single j j c = single i j c := by
  ext a b
  by_cases hb : b = j
  · subst hb
    by_cases ha : a = i
    · subst ha
      simp [Matrix.mul_apply, Matrix.single_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
    · simp [Matrix.mul_apply, Matrix.single_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, ha,
        Equiv.swap_apply_eq_iff]
      intro h; exact absurd h.symm ha
  · have hb' : ¬ j = b := fun h => hb h.symm
    simp [Matrix.mul_apply, Matrix.single_apply, hb']
