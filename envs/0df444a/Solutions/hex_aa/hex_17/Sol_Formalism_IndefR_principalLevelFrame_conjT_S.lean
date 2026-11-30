-- Prove2me | solution 1 for Formalism.IndefR.principalLevelFrame.conjT_S
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T12:06:28.373693+00:00
-- url     : https://prove2.me/submissions/98269101-331d-4aed-99a2-0e18cccb8efd

import Definitions.hex_e3.hex_34.Def_Formalism_LocalToGlobal_IndefiniteReal_CongNormal
import Definitions.hex_38.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_PeterssonHilbertSpace
import Definitions.hex_c7.hex_7d.Def_Formalism_LocalToGlobal_Columns_MtRowRep
import Definitions.hex_97.hex_93.Def_Formalism_LocalToGlobal_IndefiniteReal_ConjSubConjSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism.L2.Theta
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.principalLevelFrame
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}

set_option maxHeartbeats 400000 in
theorem solution (π : Formalism.L2.NG.FinTyp L n) : (FinTyp.conjT π).S = conjSub π.S := by
  first
  | rfl
  | (simp; done)
  | (simp_all; done)
  | decide
  | (ext <;> simp)
  | (norm_num; done)
  | omega
  | (aesop)
  | (simp [FinTyp.conjT, Formalism.L2.NG.FinTyp, conjSub]; done)
  | (simp [FinTyp.conjT, Formalism.L2.NG.FinTyp, conjSub] <;> ring)
  | (unfold FinTyp.conjT Formalism.L2.NG.FinTyp conjSub <;> simp)
  | (simp only [FinTyp.conjT, Formalism.L2.NG.FinTyp, conjSub] <;> rfl)
