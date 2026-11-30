-- Prove2me | solution 1 for GlobalTheory.FrobeniusCharacterNorms.eta_frob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:33:17.105903+00:00
-- url     : https://prove2.me/submissions/c6c0b347-50aa-41d4-89b1-a3a8d90df1f9

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_13.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnramifiedFrobeniusEigenUnit
import Definitions.hex_d5.hex_99.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SixthWeightStatement
import Theorems.hex_1a.hex_f8.Thm_GlobalTheory_FrobeniusCharacterNorms_frob_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrobeniusCharacterNorms
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.SumRepresentations Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N}
namespace GlobalTheory.FrobeniusCharacterNorms
theorem _root_.solution (hAut : At.TieAut N A) (w : PlE H) : ∃ b, A.frobEig (A.locG A.etaT w) = {b} ∧ ‖b‖ = 1 := by
  obtain ⟨b, hb⟩ := frob_one (A.etaT_unr w) (A.locG_dim A.etaT w)
  refine ⟨b, hb, (A.tempered_unr _ (A.etaT_unr w)).1 (hAut.2.2.1 w) b ?_⟩
  rw [hb]
  exact Multiset.mem_singleton_self b
end GlobalTheory.FrobeniusCharacterNorms
