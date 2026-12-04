-- Prove2me | solution 1 for Formalism.IndefR.Cx.PrincipalLevelLattice.rowsMap_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:03:05.016627+00:00
-- url     : https://prove2.me/submissions/4ac2d358-8f0e-42ec-be8c-0e13573e42d4

import Mathlib
import Definitions.hex_8b.hex_fd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxLemmas
import Definitions.hex_54.hex_42.Def_Formalism_LocalToGlobal_IndefiniteReal_PrincipalLevelLattice
import Theorems.hex_13.hex_d8.Thm_Formalism_IndefR_Cx_PrincipalLevelLattice_e_rowsMap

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
theorem _root_.solution (h2 : X.H2 cr b) (I : RowsId X b c E) (hn : 0 < X.nP b) :
    Function.Bijective (rowsMap X cr b h2 I hn) := by
  constructor
  · intro y z hyz
    apply h2.1
    rw [← e_rowsMap X cr b h2 I hn y, ← e_rowsMap X cr b h2 I hn z, hyz]
  · intro w
    have hw : I.e w ∈ (X.EEl b : Set X.EE) := by
      rw [← I.range_e]
      exact ⟨w, rfl⟩
    rw [← h2.2.2, SetLike.mem_coe, LinearMap.mem_range] at hw
    obtain ⟨y, hy⟩ := hw
    exact ⟨y, I.e_injective hn (by rw [e_rowsMap, hy])⟩
end Formalism.IndefR.Cx.PrincipalLevelLattice
