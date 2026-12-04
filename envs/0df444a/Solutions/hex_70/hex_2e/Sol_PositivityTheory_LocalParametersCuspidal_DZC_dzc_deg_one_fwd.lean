-- Prove2me | solution 1 for PositivityTheory.LocalParametersCuspidal.DZC.dzc_deg_one_fwd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:01:27.072224+00:00
-- url     : https://prove2.me/submissions/49814ff9-5399-4ec5-b68a-f873d0b060ba

import Mathlib
import Definitions.hex_e2.hex_cf.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_DegOneOfChar
import Definitions.hex_9b.hex_ef.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_FixedOfCharNeBotIff
import Definitions.hex_8a.hex_fa.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_TameLpOfCharIff
import Definitions.hex_33.hex_d4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_LeviInductionForms
import Definitions.hex_18.hex_1d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_DzcDegOneFwd
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_f9.hex_a7.Thm_Formalism_MainNotions_N_KillingConditions_WildPf_IsWild_one
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_4c.hex_23.Thm_PositivityTheory_LocalParametersCuspidal_DZC_deg_one_ofChar
import Theorems.hex_f0.hex_b3.Thm_PositivityTheory_LocalParametersCuspidal_DZC_ofChar_fixed_iff
import Theorems.hex_e4.hex_11.Thm_PositivityTheory_LocalParametersCuspidal_DZC_tame_lpOfChar_iff
import Theorems.hex_75.hex_5e.Thm_PositivityTheory_LocalParametersCuspidal_DZC_wild_to_unitsOne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.LocalParametersCuspidal PositivityTheory.LocalParametersCuspidal.DZC
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
namespace PositivityTheory.LocalParametersCuspidal.DZC
theorem _root_.solution (rc : IrrGL (w.adicCompletion E) → WD h) (hrc : IsRecLit h rc)
    (x : IrrGL (w.adicCompletion E)) (hx : x.1 = 1) :
    fixed x.rep (KOne (w.adicCompletion E) (Fin x.1)) ≠ ⊥ → IsTameWD (rc x) := by
  obtain ⟨a, ha, ε, -, H⟩ := hrc
  obtain ⟨χ, hχ, rfl⟩ := deg_one_ofChar x hx
  rw [ofChar_fixed_iff, H.one, tame_lpOfChar_iff]
  exact fun h1 σ hσ => h1 _ (wild_to_unitsOne a ha σ hσ)
end PositivityTheory.LocalParametersCuspidal.DZC
