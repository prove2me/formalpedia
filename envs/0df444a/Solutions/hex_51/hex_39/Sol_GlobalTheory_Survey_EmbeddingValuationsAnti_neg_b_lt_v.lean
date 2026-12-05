-- Prove2me | solution 1 for GlobalTheory.Survey.EmbeddingValuationsAnti.neg_b_lt_v
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:44:17.672299+00:00
-- url     : https://prove2.me/submissions/6340550c-e338-4c2d-af9f-1a706bd0888e

import Mathlib
import Definitions.hex_33.hex_5f.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_CMTypeEmbeddings
import Definitions.hex_a2.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_EmbeddingValuationsAnti
import Theorems.hex_ca.hex_b0.Thm_GlobalTheory_Survey_EmbeddingValuationsAnti_b_strictMono
import Theorems.hex_d2.hex_3a.Thm_GlobalTheory_Survey_EmbeddingValuationsAnti_v_strictAnti
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.EmbeddingValuationsAnti
open Formalism.BasicNotions Formalism.MainNotions.N Formalism.L2.Host NumberField IsDedekindDomain GlobalTheory.IndefiniteRowSideFullHecke.CMTypeEmbeddings GlobalTheory.HeightCounting
theorem solution {R : Ranks} (P : HCParam R) (i : Fin (R.k - 1)) (j : Fin R.m) : -P.b j < P.v i := by
  have hk := R.m_add_three_le_k
  have hm := R.two_le_m
  have h1 := P.u_last_gt (by omega) (by omega)
  have h2 : P.u ⟨R.k - 1, by omega⟩ < P.v ⟨R.k - 2, by omega⟩ := by
    have := P.v_gt_u ⟨R.k - 2, by omega⟩
    have e : (⟨R.k - 2 + 1, by omega⟩ : Fin R.k) = ⟨R.k - 1, by omega⟩ := Fin.ext (by simp; omega)
    simpa [e] using this
  have h3 : P.v ⟨R.k - 2, by omega⟩ ≤ P.v i := (v_strictAnti P).antitone (by
    have := i.2; show i.1 ≤ R.k - 2; omega)
  have h4 : P.b ⟨0, by omega⟩ ≤ P.b j := (b_strictMono P).monotone (by show 0 ≤ j.1; omega)
  linarith
