-- Prove2me | solution 1 for Formalism.IndefR.Cx.PrincipalLevelLattice.RowsId.c_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:00:12.447754+00:00
-- url     : https://prove2.me/submissions/26f64d05-783e-40c5-9716-a6dd1f098bd6

import Mathlib
import Definitions.hex_8b.hex_fd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxLemmas
import Definitions.hex_54.hex_42.Def_Formalism_LocalToGlobal_IndefiniteReal_PrincipalLevelLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx Formalism.IndefR.Cx.PrincipalLevelLattice
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {Bs : DefBase K} {A : DefAmb Bs} (X : CxData A) {fc : DefSub A → DefFace Bs} (cr : Crd A fc) (b : Bool)
variable {X b} {c : ℂ →+* ℂ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
namespace Formalism.IndefR.Cx.PrincipalLevelLattice
namespace RowsId
theorem _root_.solution (I : RowsId X b c E) {z : ℂ} (hz : starRingEnd ℂ z = z) : c z = z := by
  rcases I.c_cases with rfl | rfl
  · rfl
  · exact hz
end RowsId
end Formalism.IndefR.Cx.PrincipalLevelLattice
