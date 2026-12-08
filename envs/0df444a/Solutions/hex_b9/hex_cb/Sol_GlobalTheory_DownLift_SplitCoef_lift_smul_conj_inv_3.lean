-- Prove2me | solution 3 for GlobalTheory.DownLift.SplitCoef.lift_smul_conj_inv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:28:53.593638+00:00
-- url     : https://prove2.me/submissions/120a8e21-96ec-44da-95e7-d25758e6d6df

import Definitions.hex_41.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasShape
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExist
import Definitions.hex_8d.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_InfPartOfSplitIdem
import Definitions.hex_aa.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUnitarySupportedAtSplitPlaceLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
open GlobalTheory.DownLift.SplitCoef
open GlobalTheory GlobalTheory.DownLift GlobalTheory.DownLift.SplitCoef
open GlobalTheory.ParahoricLift GlobalTheory.LevSplit Formalism.L2.NTheta
theorem solution {A : Type} [CommRing A] {n : ℕ} (β : GL (Fin n) A) (p : A) (M : Matrix (Fin n) (Fin n) A) :
    p • ((β⁻¹).1 * M * β.1) = (β⁻¹).1 * (p • M) * β.1 := by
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
