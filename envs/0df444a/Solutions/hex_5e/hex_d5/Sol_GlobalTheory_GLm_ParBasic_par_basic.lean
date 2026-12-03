-- Prove2me | solution 1 for GlobalTheory.GLm.ParBasic.par_basic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:30:56.118442+00:00
-- url     : https://prove2.me/submissions/dff82b5a-8f15-4cb7-bd2c-ac66a544acca

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_60.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFiel
import Theorems.hex_12.hex_16.Thm_GlobalTheory_GLm_ParBasic_isUnit_blocks
import Theorems.hex_f4.hex_8f.Thm_GlobalTheory_GLm_ParBasic_blocks_mul
import Theorems.hex_e4.hex_07.Thm_GlobalTheory_GLm_ParBasic_exists_subgroup
import Theorems.hex_2d.hex_aa.Thm_GlobalTheory_GLm_ParBasic_inPar_one
import Theorems.hex_62.hex_e9.Thm_GlobalTheory_GLm_ParBasic_card_fibre
import Theorems.hex_8f.hex_15.Thm_GlobalTheory_GLm_ParBasic_card_par
import Theorems.hex_20.hex_23.Thm_GlobalTheory_GLm_ParBasic_isUniUp_one
import Theorems.hex_32.hex_96.Thm_GlobalTheory_GLm_ParBasic_isUniUp_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.ParBasic
variable {g : ℕ} [Fact g.Prime] {a b : ℕ}
namespace GlobalTheory.GLm.ParBasic
theorem _root_.solution : ∀ (g : ℕ) [Fact g.Prime] (a b n : ℕ), n = a + b → (∃ P : Subgroup (Gn g n), ∀ x, x ∈ P ↔ InPar a (x : Mt g n)) ∧ (∃ U : Subgroup (Gn g n), ∀ x, x ∈ U ↔ IsUniUp (x : Mt g n)) ∧ (∀ x : Gn g n, InPar a (x : Mt g n) → IsUnit (tl a (x : Mt g n)) ∧ IsUnit (br a b (x : Mt g n))) ∧ (∀ x y : Mt g n, InPar a x → InPar a y → tl a (x * y) = tl a x * tl a y ∧ br a b (x * y) = br a b x * br a b y) ∧ (∀ (h₁ : Gn g a) (h₂ : Gn g b), (Finset.univ.filter fun x : Gn g n => InPar a (x : Mt g n) ∧ tl a (x : Mt g n) = (h₁ : Mt g a) ∧ br a b (x : Mt g n) = (h₂ : Mt g b)).card = g ^ (a * b)) ∧ (Finset.univ.filter fun x : Gn g n => InPar a (x : Mt g n)).card = Fintype.card (Gn g a) * Fintype.card (Gn g b) * g ^ (a * b) := by
  intro g _ a b n hn
  subst hn
  exact ⟨exists_subgroup _ (inPar_one _ _) fun x y hx hy => (blocks_mul _ _ hx hy).1,
    exists_subgroup _ (isUniUp_one _) fun x y hx hy => isUniUp_mul _ _ hx hy,
    isUnit_blocks, fun x y hx hy => (blocks_mul x y hx hy).2, card_fibre, card_par⟩
end GlobalTheory.GLm.ParBasic
