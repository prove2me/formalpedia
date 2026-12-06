-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.real_inputs_closed_typed
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:31:38.145656+00:00
-- url     : https://prove2.me/submissions/8f7d4ec3-70f3-4b7f-bc07-13c445eed6cb

import Definitions.hex_b4.hex_bd.Def_Formalism_HermitianCurvature_StatementTop
import Definitions.hex_28.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RealInputsBuiltClosedForm
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_66.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HighestWeightPolynomials
import Definitions.hex_33.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameCompletion
import Definitions.hex_a8.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParametersUPrimeForULower
import Theorems.hex_b3.hex_f5.Thm_Formalism_FourierDecayAlt_P_Topx1_isBuiltPlaceT_mono
import Theorems.hex_61.hex_ce.Thm_Formalism_FourierDecayAlt_P_cutoff_smooth
import Theorems.hex_5d.hex_13.Thm_Formalism_FourierDecayAlt_P_good_of_admissible
import Theorems.hex_49.hex_f9.Thm_Formalism_FourierDecayAlt_P_jct_isBuiltPlace_mono
import Theorems.hex_e4.hex_8a.Thm_Formalism_FourierDecayAlt_P_jct_parts_loc
import Theorems.hex_c6.hex_6e.Thm_Formalism_FourierDecayAlt_P_lemma_E_of_model
import Theorems.hex_94.hex_1d.Thm_Formalism_FourierDecayAlt_P_lemma_E_of_residue
import Theorems.hex_11.hex_ac.Thm_Formalism_FourierDecayAlt_P_level_zero_holds
import Theorems.hex_f3.hex_f5.Thm_Formalism_FourierDecayAlt_P_real_inputs_concrete_holds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset MeasureTheory NumberField Formalism.FourierDecayAlt
open scoped Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Topx1
noncomputable section
theorem solution : Top.RealInputsBuiltClosedT := by
  intro hPA hRMF hPD hFS hMA hIB hMu hLEM hLA hSL hWv hLB hLT hSF hMP hTP
  obtain ⟨C₆, hC₆, hLE⟩ := lemma_E_of_model lemma_E_of_residue level_zero_holds good_of_admissible hLEM
  obtain ⟨c1, hLA⟩ := hLA
  obtain ⟨c2, hSL⟩ := hSL
  obtain ⟨c3, hWv⟩ := hWv
  obtain ⟨c4, hLB⟩ := hLB
  obtain ⟨c5, hLT⟩ := hLT
  obtain ⟨c6, C₄, hC₄, hSF⟩ := hSF
  obtain ⟨c7, hMP⟩ := hMP
  refine ⟨C₆, max c1 (max c2 (max c3 (max c4 (max c5 (max c6 c7))))), C₄, hC₆, hC₄, ?_⟩
  intro E _ _ _ Wp Wq _ _ _ _ _ _ S T f χ ν' m₀ Θ TP A₀ c H _ _ Vt hBPT hSB hc hcut hVt
  set top := Top.topsOf S T ν' m₀ Θ TP with htopdef
  have hBP : JCT.IsBuiltPlace (max c1 (max c2 (max c3 (max c4 (max c5 (max c6 c7)))))) S T f χ ν' m₀ top A₀ := hBPT.1
  have m1 := jct_isBuiltPlace_mono (by simp) hBP (c := c1)
  have m2 := jct_isBuiltPlace_mono (by simp) hBP (c := c2)
  have m3 := isBuiltPlaceT_mono (by simp) hBPT (c := c3)
  have m4 := jct_isBuiltPlace_mono (by simp) hBP (c := c4)
  have m5 := isBuiltPlaceT_mono (by simp) hBPT (c := c5)
  have m6 := isBuiltPlaceT_mono (by simp) hBPT (c := c6)
  have m7 := jct_isBuiltPlace_mono (by simp) hBP (c := c7)
  have htop : ∀ v, D.TopPSD (T v) (f v) χ (D.AdmAt S v) (top v) := fun v =>
    hTP (Wp (S.pl v)) (Wq (S.pl v)) (D.parOf S v) (S.l + 1) (T v) (ν' v) (m₀ v) (Θ v) (TP v) (f v) χ (D.AdmAt S v)
  obtain ⟨hg1, hg2, hU, hB, hl1, hl2, hGr, -, -, hsm, -, -⟩ := hBP
  choose L j lam Cm σ hmod using hMP E Wp Wq S T f χ ν' m₀ top A₀ m7 c hc
  obtain ⟨Lw, hW, hTW⟩ := hWv E Wp Wq S T f χ ν' m₀ Θ TP A₀ m3
  obtain ⟨Ll, hLB1, hTL1⟩ := hLB E Wp Wq S T f χ ν' m₀ top A₀ m4
  obtain ⟨Ll', hLT1, hTL2⟩ := hLT E Wp Wq S T f χ ν' m₀ Θ TP A₀ m5
  have hTL : JC.ThresholdsLift S Ll Ll' := by
    unfold JC.ThresholdsLift
    exact ⟨hTL1, hTL2⟩
  have hIn : JCT.BuiltInputs C₄ C₆ S T f χ ν' m₀ top L j lam c Cm σ Lw Ll Ll' Vt := by
    unfold JCT.BuiltInputs
    exact ⟨hl1, hl2, hLA E Wp Wq S T f χ ν' m₀ top A₀ m1, hSL E Wp Wq S T f χ ν' m₀ top A₀ m2 hSB, htop, hGr, hW,
      hTW, hLB1, hLT1, hTL, hSF E Wp Wq S T f χ ν' m₀ Θ TP A₀ m6, hsm, hcut, hmod, hVt⟩
  refine ⟨L, j, lam, Cm, σ, hmod, ?_⟩
  intro Kr hK0 Th e
  obtain ⟨hPos, hGr', hInt, hP1, hP23, hT, hPG⟩ :=
    jct_parts_loc hPA hRMF hPD hFS hMA hMu C₄ C₆ E Wp Wq S T f χ ν' m₀ top A₀ L j lam c Cm σ Lw Ll Ll' H Vt
      hg1 hg2 hU hB (hIB E Wp Wq S T f χ ν' m₀ Θ TP A₀ hg1 hg2 hU hBPT.2) hIn
  have hE : C.LemmaE S (JCT.jvModel S j Cm) :=
    hLE E Wp Wq S T f χ ν' m₀ top A₀ L j lam c Cm σ hB
      (fun v ε hε => cutoff_smooth _ _ _ _ (T v).base χ (f v) ε hB.1 (hsm v) hε) hcut hmod
  exact real_inputs_concrete_holds E Wp Wq S (JCT.jvModel S j Cm) H Vt C₄ hg1 hg2 hPos hGr' hInt hP1 hP23 hT hE
    hPG Kr hK0 Th e
