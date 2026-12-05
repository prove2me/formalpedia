-- Prove2me | solution 1 for GlobalTheory.MinorWeight.Filt.prod
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:00:17.163917+00:00
-- url     : https://prove2.me/submissions/3f7d893f-88c8-4268-b507-eb5d56817d19

import Mathlib
import Definitions.hex_5e.hex_ae.Def_Formalism_LocalToGlobal_IndefiniteReal_ExistsChosenExtremalVector
import Definitions.hex_4a.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MinorProductTorusWeightBlockTranslates
import Theorems.hex_8a.hex_60.Thm_GlobalTheory_MinorWeight_Filt_bot
import Theorems.hex_d1.hex_1f.Thm_GlobalTheory_MinorWeight_Filt_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MinorWeight
variable {D : D7} {m n : ℕ}
theorem solution {τ : D.what₂.Tau} {ι : Type} (S : Finset ι) (N : ι → ℕ) (P : ι → MvPolynomial (FVar D m n) ℂ)
    (h : ∀ i ∈ S, Filt τ (N i) (P i)) : Filt τ (∑ i ∈ S, N i) (∏ i ∈ S, P i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Filt.bot τ 1
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (h a (by simp)).mul (ih fun i hi => h i (by simp [hi]))
