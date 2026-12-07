-- Prove2me | solution 2 for GlobalTheory.TopExt.extM_supp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:27:11.261366+00:00
-- url     : https://prove2.me/submissions/ae8cfa10-3176-4e84-b05c-ebb6fa6b1277

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_1e.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridTopVertexFramePointTransportLattice
import Theorems.hex_be.hex_dd.Thm_GlobalTheory_TopExt_extM_sub_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TopExt
open Formalism.UG GlobalTheory.AutFunCounterexample
variable {D : D7} {A B : HSp D}
local notation "σ" => (D.sp.cm.sig : D.host.E →+* D.host.E)
variable {R : Type} [CommRing R] {n r : ℕ} (P : Matrix (Fin n) (Fin r) R) (Q : Matrix (Fin r) (Fin n) R)
  (h : Matrix (Fin r) (Fin r) R)
namespace GlobalTheory.TopExt
theorem _root_.solution (ε : R) (hs : ∀ i j, ε * (h - 1) i j = (h - 1) i j) (i j : Fin n) :
    ε * (extM P Q h - 1) i j = (extM P Q h - 1) i j := by
  have e : ε • (h - 1) = h - 1 := Matrix.ext fun i j => hs i j
  have : ε • (extM P Q h - 1) = extM P Q h - 1 := by
    rw [extM_sub_one, ← Matrix.smul_mul, ← Matrix.mul_smul, e]
  exact congrFun (congrFun this i) j
end GlobalTheory.TopExt
