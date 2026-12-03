-- Prove2me | solution 1 for Formalism.MainNotions.N.K.eON_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:38:53.826789+00:00
-- url     : https://prove2.me/submissions/981eb4c3-b2c9-4b53-ad99-fc77d3584d48

import Definitions.hex_90.hex_e4.Def_Formalism_AdmissibleDesigns_NonemptyPl
import Definitions.hex_5c.hex_d5.Def_Formalism_AdmissibleDesigns_HigherColumnInvariantsBound
import Theorems.hex_ba.hex_dd.Thm_Formalism_MainNotions_TruncatedSeriesCountingIdentities_Br_exists_eO
import Theorems.hex_8c.hex_45.Thm_Formalism_NG_IdempotentNormalFormsLenFacts_length_quot_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Formalism.BasicNotions Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.MainNotions Formalism.MainNotions.N
variable {D : D7} (i : D.nd.Loc) (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
  (dc : TruncatedSeriesCountingIdentities.Decl D i)
open Formalism.MainNotions.N.Glob Formalism.BasicNotions.Loc
namespace Formalism.MainNotions.N.K
theorem _root_.solution : ∃ e : ℕ, e ≠ 0 ∧ eON i = e := by
  obtain ⟨e, he0, he⟩ := Formalism.MainNotions.TruncatedSeriesCountingIdentities.Br.exists_eO D.nd i
  exact ⟨e, he0, by unfold eON; rw [Formalism.NG.IdempotentNormalFormsLenFacts.length_quot_span, he]⟩
end Formalism.MainNotions.N.K
