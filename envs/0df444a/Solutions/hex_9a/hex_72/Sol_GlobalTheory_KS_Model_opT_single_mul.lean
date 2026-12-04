-- Prove2me | solution 1 for GlobalTheory.KS.Model.opT_single_mul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:35:22.071579+00:00
-- url     : https://prove2.me/submissions/f63f7e59-a401-4122-b743-9a78ca1bfdd8

import Mathlib
import Definitions.hex_27.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CircleAsphGNontrivial
import Definitions.hex_c7.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HxiTZeroComb
import Definitions.hex_2f.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NontrivialOfArtinQE
import Theorems.hex_d3.hex_27.Thm_GlobalTheory_KS_Model_matBC_mul
import Theorems.hex_27.hex_5b.Thm_GlobalTheory_KS_Model_opT_single
import Theorems.hex_d0.hex_8f.Thm_GlobalTheory_KS_Model_pullEt_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KS
open GlobalTheory.KS.Model
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.EtC GlobalTheory.UPel.HT
open scoped TensorProduct
variable {S : Scheme.{0}} {O : Type} [Ring O]
variable (l : ℕ) [Fact l.Prime] {E : Type} [CommRing E] [Algebra ℚ_[l] E]
theorem solution {A : Over S} [GrpObj A] (act : OActN O A) {B B' : Scheme.{0}} (p : S ⟶ B) (b : B' ⟶ B) {m : ℕ}
    (M N : Matrix (Fin m) (Fin m) O) (n t : ℤ) :
    opT l act p b (Finsupp.single (M * N) (1 : E)) n t =
      opT l act p b (Finsupp.single N (1 : E)) n t * opT l act p b (Finsupp.single M (1 : E)) n t := by
  simp only [opT_single, one_smul, matBC_mul, pullEt_comp]
  rfl
