-- Prove2me | solution 1 for GlobalTheory.Mean4O.CalcModel.diag_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:02:21.308019+00:00
-- url     : https://prove2.me/submissions/58cc2de6-c554-4fd6-bbc0-e93296224d4a

import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_58.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ChernOn
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_32.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernClassPotential
import Definitions.hex_c7.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MIntEqOfLeviEq
import Definitions.hex_cd.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCalcNumOn
import Theorems.hex_84.hex_55.Thm_GlobalTheory_Mean4O_CalcModel_diag_add_smul
import Theorems.hex_f3.hex_41.Thm_GlobalTheory_Mean4O_CalcModel_diag_zero_of_int
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory GlobalTheory.ArInt GlobalTheory.Mean4O
noncomputable section
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.CalcModel
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] {e : ℕ}
    (F : MultilinearMap ℝ (fun _ : Fin (e + 1) => Option ι → ℝ) ℝ)
    (hs : ∀ (v : Fin (e + 1) → Option ι → ℝ) (ρ : Equiv.Perm (Fin (e + 1))), F (v ∘ ρ) = F v)
    (h0 : ∀ n : Option ι → ℤ, n none = 0 → F (fun _ j => (n j : ℝ)) = 0)
    (h1 : ∀ n : Option ι → ℤ, F (Fin.cons (Pi.single none 1) fun _ j => (n j : ℝ)) = 0) (a : Option ι → ℝ) :
    F (fun _ => a) = 0 := by
  refine diag_zero_of_int F (fun n => ?_) a
  have h2 := diag_zero_of_int (F.curryLeft (Pi.single none 1)) h1
  have h3 := diag_add_smul F hs _ h2 (fun j => ((Function.update n none 0 j : ℤ) : ℝ)) (n none)
  rw [h0 _ (by simp)] at h3
  refine Eq.trans (congrArg F ?_) h3
  funext _ j
  cases j <;> simp
