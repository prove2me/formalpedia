-- Prove2me | solution 1 for GlobalTheory.ConjEval.lab_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T03:17:20.632675+00:00
-- url     : https://prove2.me/submissions/494d4639-2395-4aa9-b65a-2afb0ef2a9c6

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_ab.hex_13.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasSign
import Definitions.hex_5f.hex_ec.Def_Development_AbelianVarietyTheory_Counterexamples_TwistSurvey_SubsingletonOfEvInj
import Definitions.hex_a6.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsAntilinear
import Theorems.hex_de.hex_02.Thm_GlobalTheory_ConjEval_exists_label
import Theorems.hex_84.hex_ed.Thm_GlobalTheory_ConjEval_conj_comp_eq_iff
import Theorems.hex_d8.hex_c7.Thm_GlobalTheory_ConjEval_labE_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ConjEval
namespace GlobalTheory.ConjEval
theorem _root_.solution {D : D7} (σ : D.what₂.LL →+* ℂ) (ρ : D.what₂.Tau) : lab ((starRingEnd ℂ).comp σ) ρ = lab σ ρ := by
  have e : (fun τ => labE ((starRingEnd ℂ).comp σ) τ = tauE D ρ ∨
        labE ((starRingEnd ℂ).comp σ) τ = (starRingEnd ℂ).comp (tauE D ρ)) =
      fun τ => labE σ τ = tauE D ρ ∨ labE σ τ = (starRingEnd ℂ).comp (tauE D ρ) := by
    funext τ
    rw [labE_conj, conj_comp_eq_iff, conj_comp_eq_iff, ← (conj_comp_eq_iff (tauE D ρ) _).1 rfl, or_comm]
  unfold lab
  rw [dif_pos (exists_label _ ρ), dif_pos (exists_label σ ρ)]
  congr 1
end GlobalTheory.ConjEval
