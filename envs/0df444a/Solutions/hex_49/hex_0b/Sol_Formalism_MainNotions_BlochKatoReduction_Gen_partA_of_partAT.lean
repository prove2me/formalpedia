-- Prove2me | solution 1 for Formalism.MainNotions.BlochKatoReduction.Gen.partA_of_partAT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T09:20:59.751582+00:00
-- url     : https://prove2.me/submissions/30ff310b-a94f-44eb-905e-1eca88330585

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_LevelLetterCocycles_CurveIdealTorusProperties
import Theorems.hex_52.hex_43.Thm_Formalism_MainNotions_BlochKatoReduction_Gen_mem_SigG


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open scoped ENNReal
open Formalism Formalism.MainNotions Formalism.MainNotions.BlochKatoReduction
open Formalism.MainNotions.BlochKatoReduction.Gen
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
  (bkP : BKPh X)
namespace Formalism.MainNotions.BlochKatoReduction.Gen
theorem _root_.solution (i : X.Tw) (Q : Finset (HeightOneSpectrum (𝓞 D.host.E))) (k' : ℕ)
    (ψ' : X.RCG i Q →* (X.Ok i k')ˣ) (eps' : ℝ) (h : partAT bkP i Q k' ψ' eps') :
    partA bkP i Q k' ψ' eps' := by
  obtain ⟨epsT, h0, hs, hb⟩ := h
  unfold partA
  calc ∑ s ∈ SigG bkP i, sLen bkP i s k' Q (psiAt (X.side i s) (ψ'.comp (X.art i Q)))
      ≤ ∑ s ∈ SigG bkP i, ENNReal.ofReal ((nu X i : ℝ) + epsT s) :=
        Finset.sum_le_sum (fun s hs' => hb s ((mem_SigG bkP i s).1 hs'))
    _ = ENNReal.ofReal (∑ s ∈ SigG bkP i, ((nu X i : ℝ) + epsT s)) :=
        (ENNReal.ofReal_sum_of_nonneg (fun s _ => add_nonneg (Nat.cast_nonneg _) (h0 s))).symm
    _ ≤ ENNReal.ofReal (eps' + (nu X i : ℝ) * (SigG bkP i).card) := by
        apply ENNReal.ofReal_le_ofReal
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        linarith
end Formalism.MainNotions.BlochKatoReduction.Gen
