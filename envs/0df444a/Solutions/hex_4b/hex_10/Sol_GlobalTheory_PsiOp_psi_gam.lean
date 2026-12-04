-- Prove2me | solution 1 for GlobalTheory.PsiOp.psi_gam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:49:19.855996+00:00
-- url     : https://prove2.me/submissions/27e478d8-725c-4c1f-b699-d680d61f819d

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_38.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaleRingFreeOverFrobeniusImageStatement
import Definitions.hex_9d.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachFunctorRingPsiOperatorExistsOfGood
import Theorems.hex_a1.hex_a4.Thm_GlobalTheory_PsiOp_coef_gam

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
variable (hex : ∀ x : R, ∃! c : Fin l → R, x = ∑ j : Fin l, u ^ (j : ℕ) * φ (c j))
namespace GlobalTheory.PsiOp
theorem _root_.solution [NeZero l] (hu : u ^ l = φ u) (γ γi : R →+* R) (h1 : ∀ a, γ (γi a) = a)
    (h2 : ∀ a, γi (γ a) = a) (hφγ : ∀ a, φ (γ a) = γ (φ a))
    (htf : ∀ x : R, (l : R) * x = 0 → x = 0) (x : R) : psi hex (γ x) = γ (psi hex x) :=
  coef_gam hu γ γi h1 h2 hφγ htf hex x
end GlobalTheory.PsiOp
