-- Prove2me | solution 1 for GlobalTheory.T.complexForms_finiteDimensional
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:26:21.8379+00:00
-- url     : https://prove2.me/submissions/e1d3bd5b-35e0-4c22-9b01-5bf54c272520

import Mathlib
import Definitions.hex_0c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ComplexFormsFiniteDimensional
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_a3.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ComplexFormsFiniteDimensionalStatement
import Theorems.hex_0c.hex_ae.Thm_GlobalTheory_Mem_Col2_GStep_fi_finiteDimensional

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
set_option maxHeartbeats 1000000
theorem solution : ∀ {E K ι : Type} [Field E] [NumberField E] [StarRing E] [Field K] [NumberField K] [StarRing K] [Fintype ι] {n : ℕ} (S : GStep E K n) (emb : ι → E →+* K) (σ : K →+* ℂ) (lam : ι → DomWeight n), FOk emb σ → S.Ok → FiniteDimensional ℂ (S.Fi emb σ lam) := by
  first | exact @GlobalTheory.Mem.Col2.GStep.fi_finiteDimensional | exact GlobalTheory.Mem.Col2.GStep.fi_finiteDimensional | (intros; apply GlobalTheory.Mem.Col2.GStep.fi_finiteDimensional <;> assumption)
