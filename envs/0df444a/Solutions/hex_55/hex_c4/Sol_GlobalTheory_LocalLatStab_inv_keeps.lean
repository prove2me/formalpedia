-- Prove2me | solution 1 for GlobalTheory.LocalLatStab.inv_keeps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:38:23.258127+00:00
-- url     : https://prove2.me/submissions/bce6da41-9449-42a4-984c-94acce6108db

import Mathlib
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
import Definitions.hex_b8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLocalHomLatticeOfKeepsCompletedLattices
import Theorems.hex_36.hex_f0.Thm_GlobalTheory_LocalLatStab_finMat_mul_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.WeilParts
open scoped TensorProduct Kronecker ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.LocalLatStab
open GlobalTheory.AdelicLatMove
variable {D : D7}
namespace GlobalTheory.LocalLatStab
theorem _root_.solution (V : HSp D) (L : Set (Fin V.rank → D.host.E)) (g : GA D V)
    (hg : ∀ y, y ∈ latHat D.host.F D.host.E L ↔
      (finMat D.sp.cm.sig V.gram g).mulVec y ∈ latHat D.host.F D.host.E L) :
    ∀ y ∈ latHat D.host.F D.host.E L, finMat D.sp.cm.sig V.gram g⁻¹ *ᵥ y ∈ latHat D.host.F D.host.E L := by
  intro y hy
  rw [hg, Matrix.mulVec_mulVec, finMat_mul_inv, Matrix.one_mulVec]
  exact hy
end GlobalTheory.LocalLatStab
