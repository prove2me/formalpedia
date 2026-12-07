-- Prove2me | solution 2 for GlobalTheory.LabSelf.conj_conj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:18:55.426694+00:00
-- url     : https://prove2.me/submissions/9ff1ba05-5d20-42d6-b1d4-beb8fad4b69a

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_33.hex_25.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NotInPsiConj
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.LabSelf
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
omit [NumberField E] [IsCMField E]
theorem solution (τ : E →+* ℂ) : ComplexEmbedding.conjugate (ComplexEmbedding.conjugate τ) = τ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
