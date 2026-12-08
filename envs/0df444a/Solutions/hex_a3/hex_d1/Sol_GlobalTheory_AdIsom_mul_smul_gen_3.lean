-- Prove2me | solution 3 for GlobalTheory.AdIsom.mul_smul_gen
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:17:48.162618+00:00
-- url     : https://prove2.me/submissions/65066ba7-c5f9-4812-8576-6d8c6f2d55af

import Mathlib
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_94.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGLOfIsVecBasisAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Lev Formalism.IndefR.Links
open Formalism.IndefR.Datum (IsSelfDualC)
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.AdIsom
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents
open GlobalTheory.StdFrames hiding OA
open GlobalTheory.IdemSupport (cP cO)
open GlobalTheory.NormSum.AdLattice (lat)
variable {D : D7}
open Formalism.UG
variable {A : Type} [CommRing A]
theorem solution {a b c : ℕ} (x : Matrix (Fin a) (Fin b) A) (e : A) (y : Matrix (Fin b) (Fin c) A) :
    x * (e • y) = e • (x * y) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
