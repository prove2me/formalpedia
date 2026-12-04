-- Prove2me | solution 1 for Formalism.IndefR.Cx.PrincipalLevelLattice.embedding_norm_eq_lattice_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:17:12.679616+00:00
-- url     : https://prove2.me/submissions/042766f5-31c5-41af-898e-70c9a7adc04b

import Mathlib
import Definitions.hex_8b.hex_fd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxLemmas
import Definitions.hex_54.hex_42.Def_Formalism_LocalToGlobal_IndefiniteReal_PrincipalLevelLattice
import Theorems.hex_0b.hex_c5.Thm_Formalism_IndefR_Cx_PrincipalLevelLattice_jEE_norm_mk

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
variable (X b)
namespace Formalism.IndefR.Cx.PrincipalLevelLattice
theorem _root_.solution (h2 : X.H2 cr b) (I : RowsId X b c E) (hn : 0 < X.nP b) (σ : K →+* ℂ) (hc : ∀ a, Bs.v0.embedding a = c (σ a))
    (x : (principalHermitianLattice X cr b).V) :
    Formalism.HermitianLatticesTheory.normAt (principalHermitianLattice X cr b).b (principalHermitianLattice X cr b).X (InfinitePlace.mk σ) x = ‖jEE X cr b h2 I hn σ hc x‖ :=
  jEE_norm_mk X cr b h2 I hn σ hc x
end Formalism.IndefR.Cx.PrincipalLevelLattice
