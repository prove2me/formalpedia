-- Prove2me | solution 2 for GlobalTheory.SiegelSet.Model.exists_cuspidal_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T02:07:59.533642+00:00
-- url     : https://prove2.me/submissions/d722d9ec-287a-48c6-8cfe-8dc32e2c3432

import Mathlib
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_b2.hex_67.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCuspidalNeZero_8aff89994d7c1409
import Theorems.hex_8f.hex_73.Thm_GlobalTheory_SiegelSet_Model_isWittFrame_one
import Theorems.hex_94.hex_bf.Thm_GlobalTheory_SiegelSet_Model_isCuspidal_of_empty
import Theorems.hex_f5.hex_97.Thm_GlobalTheory_SiegelSet_isSmoothModerate_const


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
namespace GlobalTheory.SiegelSet.Model
theorem _root_.solution (h : IsCMExt F E σ) : ∃ φ : GAd σ (1 : Matrix (Fin n) (Fin n) E) → ℂ,
    φ ≠ 0 ∧ IsSmoothModerate σ _ φ ∧ IsCuspidal σ _ φ :=
  ⟨fun _ => 1, fun e => one_ne_zero (congrFun e 1), isSmoothModerate_const σ _ 1,
    isCuspidal_of_empty (isWittFrame_one h) _⟩
end GlobalTheory.SiegelSet.Model
