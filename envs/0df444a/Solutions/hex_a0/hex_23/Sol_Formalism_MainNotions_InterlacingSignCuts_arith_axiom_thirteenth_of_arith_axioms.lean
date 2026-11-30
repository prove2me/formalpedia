-- Prove2me | solution 1 for Formalism.MainNotions.InterlacingSignCuts.arith_axiom_thirteenth_of_arith_axioms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:58:25.631635+00:00
-- url     : https://prove2.me/submissions/50619070-6287-447d-a1d0-c355cca0c349

import Definitions.hex_46.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialChainStatements
import Definitions.hex_26.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEstimateTheorem
import Definitions.hex_e1.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_HereditaryPositivity
import Definitions.hex_93.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialLemmaE
import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_60.hex_b2.Def_Formalism_YangianSpanCharacter_YangianRelationFirst
import Definitions.hex_6e.hex_32.Def_Formalism_FormalDegreeBessel_FinalWR
import Definitions.hex_18.hex_fd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BoxOne
import Definitions.hex_5b.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualVolumePowerIdentity
import Definitions.hex_a7.hex_e2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChebyshevExtremalPolynomials
import Definitions.hex_f3.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FacSuccOfNotMem
import Definitions.hex_cf.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdditiveCharacterPsi
import Definitions.hex_6e.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AffineChangeOfVariables
import Definitions.hex_4a.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerBlockPoint
import Definitions.hex_d3.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousInvUpper
import Definitions.hex_a5.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralConvergesAbs
import Definitions.hex_dc.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Markov
import Definitions.hex_50.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneLevelInequality
import Definitions.hex_4d.hex_e4.Def_Formalism_LatticeTheta_ThetaShiftInversion
import Mathlib
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_79.hex_ca.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalDataRealPlace
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_c7.hex_4e.Def_Formalism_LatticeRigidity_RecursionUnrestrictedFalse
import Definitions.hex_bd.hex_7a.Def_Formalism_HermitianCurvature_StatementTA
import Definitions.hex_f5.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OscillatoryIntegralBounds
import Theorems.hex_f0.hex_ef.Thm_Formalism_MainNotions_InterlacingSignCuts_pull_psd
import Theorems.hex_57.hex_e4.Thm_Formalism_MainNotions_InterlacingSignCuts_ph_ext
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.InterlacingSignCuts
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.FourierDecayAlt.TA
attribute [local instance] Classical.propDecidable
variable (D : D7) (L : LatticeDataWithDual D) (Kd : KernelData D) (Lv : ℕ → AddSubgroup D.host.E)
variable {D L Kd}
namespace Formalism.MainNotions.InterlacingSignCuts
theorem _root_.solution (h : ArithAx D L Kd) : ThetaDomination (taData D L Kd Lv) := by
  intro i s hs hsi hi
  obtain ⟨j, rfl⟩ : ∃ j, i = j + s := ⟨i - s, by omega⟩
  obtain ⟨hdom, hper, hpsd, hsum⟩ := h.2.2.2.2 j s hs hi
  have e : j + s - s = j := by omega
  refine ⟨fun t Hd hHd => ?_, fun t l hl => ?_, fun t Hd ht hHd => ?_, fun R Hd hR hHd => ?_⟩
  · show PSDOn Hd (fun p p' => Kd.Th (j + s - s) s t (ph (j + s - s) p') (ph (j + s - s) p))
    rw [e] at hHd ⊢
    exact pull_psd (hpsd t) Hd (ph j) unsw (fun x hx => unsw_ph (hHd x hx))
  · show (fun p p' => Kd.Th (j + s - s) s (t + l) (ph (j + s - s) p') (ph (j + s - s) p)) =
      fun p p' => Kd.Th (j + s - s) s t (ph (j + s - s) p') (ph (j + s - s) p)
    have hl' : l ∈ L.La (j + 1) s := by
      have : l ∈ (L.La (j + s - s + 1) s).toAddSubgroup := hl
      rwa [e, Submodule.mem_toAddSubgroup] at this
    rw [e, hper t l hl']
  · show PSDOn Hd (fun p p' => Kd.Th (j + s - s) s t (ph (j + s - s) p') (ph (j + s - s) p) -
      Kd.K (j + s) (ph (j + s) (ext p' s t)) (ph (j + s) (ext p s t)))
    rw [e] at hHd ⊢
    have h1 := pull_psd (hdom t ht) Hd (ph j) unsw (fun x hx => unsw_ph (hHd x hx))
    refine ⟨fun x hx y hy => ?_, fun a => ?_⟩
    · have := h1.1 x hx y hy
      beta_reduce at this ⊢
      rw [ph_ext D (hHd x hx) hs ht, ph_ext D (hHd y hy) hs ht]
      exact this
    · have := h1.2 a
      refine le_of_le_of_eq this ?_
      congr 1
      refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
      beta_reduce
      rw [ph_ext D (hHd x hx) hs ht, ph_ext D (hHd y hy) hs ht]
  · show PSDOn Hd (fun p p' => ((1 + Kd.e (j + s) : ℝ) : ℂ) * Kd.K (j + s - s) (ph (j + s - s) p') (ph (j + s - s) p) -
      ∑ t ∈ R, Kd.Th (j + s - s) s t (ph (j + s - s) p') (ph (j + s - s) p))
    have hR' : ∀ t ∈ R, ∀ t' ∈ R, t - t' ∈ L.La (j + 1) s → t = t' := fun t ht t' ht' hm => by
      refine hR t ht t' ht' ?_
      show t - t' ∈ (L.La (j + s - s + 1) s).toAddSubgroup
      rw [e, Submodule.mem_toAddSubgroup]; exact hm
    rw [e] at hHd ⊢
    have h1 := pull_psd (hsum R hR') Hd (ph j) unsw (fun x hx => unsw_ph (hHd x hx))
    have e2 : ((1 + Kd.e (j + s) : ℝ) : ℂ) = 1 + (Kd.e (j + s) : ℂ) := by push_cast; ring
    rw [e2]
    exact h1
end Formalism.MainNotions.InterlacingSignCuts
