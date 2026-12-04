-- Prove2me | solution 1 for GlobalTheory.PsiOp.coef_gam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:41:17.314059+00:00
-- url     : https://prove2.me/submissions/98761fa1-cfd3-414e-b256-9bd13d01e87c

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_38.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaleRingFreeOverFrobeniusImageStatement
import Definitions.hex_9d.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachFunctorRingPsiOperatorExistsOfGood
import Theorems.hex_47.hex_01.Thm_GlobalTheory_PsiOp_trace_eq
import Theorems.hex_eb.hex_bd.Thm_GlobalTheory_PsiOp_repr_gam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
noncomputable section
open GlobalTheory GlobalTheory.PsiOp
variable {R : Type} [CommRing R] (φ : R →+* R) (u : R) (l : ℕ)
variable {φ u l}
namespace GlobalTheory.PsiOp
theorem _root_.solution [NeZero l] (hu : u ^ l = φ u) (γ γi : R →+* R) (h1 : ∀ a, γ (γi a) = a)
    (h2 : ∀ a, γi (γ a) = a) (hφγ : ∀ a, φ (γ a) = γ (φ a))
    (htf : ∀ x : R, (l : R) * x = 0 → x = 0)
    (hex : ∀ x : R, ∃! c : Fin l → R, x = ∑ j : Fin l, u ^ (j : ℕ) * φ (c j)) (x : R) :
    (bas hex).repr (γ x) 0 = γ ((bas hex).repr x 0) := by
  have hu' : γ u ^ l = φ (γ u) := by rw [← map_pow, hu, hφγ]
  have t1 := trace_eq hex hu (γ x)
  have t2 := trace_eq (hex_gam γ γi h1 h2 hφγ hex) hu' (γ x)
  have t3 : (Algebra.trace R (Tw φ)) (γ x) = (l : R) * γ ((bas hex).repr x 0) :=
    t2.trans (congrArg _ (repr_gam γ γi h1 h2 hφγ hex x 0))
  rw [← sub_eq_zero]
  apply htf
  rw [mul_sub, ← t1, ← t3, sub_self]
end GlobalTheory.PsiOp
