-- Prove2me | solution 1 for GlobalTheory.PMon.ResIndep.resS_smul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:44:54.769629+00:00
-- url     : https://prove2.me/submissions/904aa4b5-ea36-40dd-87a6-8d0bf9d20ec9

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_90.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiltrationZeroMembership
import Definitions.hex_3a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReducibleOfStableRationalRowSubspaceStatement
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidueIndepOfNotReducibleOverUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.ResIndep
variable {l : ℕ} [Fact l.Prime]
variable (P : LocPrime l) {n : Type} [Fintype n] [DecidableEq n]
theorem solution (m : ℕ) (u : n → P.R.BdR) (e : ↥(MaximalUnramifiedExtension l)) (d : n → ↥(MaximalUnramifiedExtension l)) :
    resS P m u (e • d) = kd P (fr l m e) * resS P m u d := by
  simp [resS, Finset.mul_sum, mul_assoc]
