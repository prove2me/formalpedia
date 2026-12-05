-- Prove2me | solution 1 for GlobalTheory.SiegelSet.Model.isWittFrame_one
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:27:01.994137+00:00
-- url     : https://prove2.me/submissions/a5e9e0fc-4b45-498c-8f2a-9b9d44020659

import Mathlib
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_b2.hex_67.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCuspidalNeZero_8aff89994d7c1409
import Theorems.hex_aa.hex_d4.Thm_GlobalTheory_SiegelSet_Model_aniso_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal Pointwise
open GlobalTheory GlobalTheory.SiegelSet GlobalTheory.SiegelSet.Model
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ}
theorem solution (h : IsCMExt F E σ) :
    IsWittFrame σ (1 : Matrix (Fin n) (Fin n) E) (0 : Matrix (Fin n) (Fin 0) E) 0 := by
  exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _, fun z _ _ hz => aniso_one h z hz⟩
