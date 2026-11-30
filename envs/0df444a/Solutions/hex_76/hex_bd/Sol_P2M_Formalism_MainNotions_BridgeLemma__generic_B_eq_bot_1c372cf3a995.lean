-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__generic_B_eq_bot_1c372cf3a995
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:35:08.599417+00:00
-- url     : https://prove2.me/submissions/2c896393-f6eb-4dfe-9f93-f44f29388395

import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_48.hex_89.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenericAdmissibleFamilyOfSteps
import Definitions.hex_1d.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FibreCountOfFirstSteps
import Definitions.hex_4b.hex_9b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_PartnerThetaInclusion
import Theorems.hex_b6.hex_dc.Thm_P2M_Formalism_MainNotions_BridgeLemma__generic_kills_B_9dc148011f80

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.LatticeGluingRadicals
open scoped ENNReal
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {r : ℕ}
  {Λ : Submodule (𝓞 E) S.V} {g : ℕ} {T T' : E} {F : LFlag S r T} {F' : LFlag S r T'}
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (hg : g ≠ 0) (hz : IsLift Λ F) (hz' : IsLift Λ F') (hc : IsFixedConv Λ g F)
    (hc' : IsFixedConv Λ g F') (hgen : IsGeneric Λ g F F') : gB Λ g F F' = ⊥ := by
  unfold gB
  rw [eq_bot_iff, Submodule.smul_le]
  intro a ha q _
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [Submodule.mem_bot, mul_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
    Submodule.Quotient.mk_eq_zero]
  exact Submodule.smul_mem _ c (generic_kills_B hg hz hz' hc hc' hgen w.1 w.2)
end Formalism.MainNotions.BridgeLemma₂
