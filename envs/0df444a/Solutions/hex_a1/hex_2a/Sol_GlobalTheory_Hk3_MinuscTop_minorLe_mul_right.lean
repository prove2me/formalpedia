-- Prove2me | solution 1 for GlobalTheory.Hk3.MinuscTop.minorLe_mul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T19:54:45.072104+00:00
-- url     : https://prove2.me/submissions/5c3b231b-9de9-49f8-9ac1-22c49b4e32d8

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_c8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ElementaryDivisorsMulMinusculeTopTerm
import Theorems.hex_26.hex_01.Thm_GlobalTheory_Hk3_MinuscTop_minorLe_mul_left
import Theorems.hex_ca.hex_49.Thm_GlobalTheory_Hk3_MinuscTop_minorLe_transpose
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.Hk3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.MinuscTop
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}
local notation "Γ" => WithZero (Multiplicative ℤ)
namespace GlobalTheory.Hk3.MinuscTop
theorem _root_.solution {c : Γ} {r : ℕ} {B M : Matrix (Fin n) (Fin n) L}
    (hB : ∀ i j, B i j ∈ Formalism.UG.intL L) (h : MinorLe c r M) : MinorLe c r (M * B) := by
  have := minorLe_transpose (minorLe_mul_left (A := B.transpose) (fun i j => hB j i) (minorLe_transpose h))
  rwa [← Matrix.transpose_mul, Matrix.transpose_transpose] at this
end GlobalTheory.Hk3.MinuscTop
