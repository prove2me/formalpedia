-- Prove2me | solution 1 for GlobalTheory.muSof_isHaar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:28:38.614002+00:00
-- url     : https://prove2.me/submissions/9abb1327-c785-419b-84cb-abb8f0c4543a

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_9f.hex_ed.Def_Formalism_PeriodIntegrals_QuotSetU
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_d2.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_UnitaryWeylCompact
import Definitions.hex_48.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_EqSmulOfTwoSided
import Definitions.hex_2d.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselSubgroupProductMeasureIsHaar
import Theorems.hex_50.hex_cd.Thm_GlobalTheory_ProdHaar_Sset_subset
import Theorems.hex_ff.hex_7b.Thm_GlobalTheory_ProdHaar_isMatGroup_Sset
import Theorems.hex_5c.hex_98.Thm_GlobalTheory_ProdHaar_haar_prod
import Theorems.hex_d8.hex_f0.Thm_GlobalTheory_BesselPeriodCompare_haar_prod
import Theorems.hex_9c.hex_59.Thm_GlobalTheory_UnipotentRadicalHaar_unimodular_normal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
namespace GlobalTheory
theorem _root_.solution : ∀ (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ) (μW μN : Measure (Formalism.QuantumDeterminants.Mt k r)), Formalism.QuantumDeterminants.inWb k r z → 0 < Formalism.QuantumDeterminants.Tz k r z → PI.BesselPeriodGGP.IsHaarOn (Formalism.QuantumDeterminants.UWset k r z) μW → PI.BesselPeriodGGP.IsHaarOn (Formalism.QuantumDeterminants.Nset k r) μN → PI.IsMatGroup (Formalism.QuantumDeterminants.Sset k r z) ∧ Formalism.QuantumDeterminants.Sset k r z ⊆ GG k r ∧ PI.IsHaarOnM (Formalism.QuantumDeterminants.Sset k r z) (muSof μW μN) ∧ PI.IsRightInvM (Formalism.QuantumDeterminants.Sset k r z) (muSof μW μN) := by
  intro k r z μW μN hz hT hW hN
  obtain ⟨h1, -, h3, h4, h5⟩ := GlobalTheory.UnipotentRadicalHaar.unimodular_normal k r z μW μN hz hT hW hN
  have h := GlobalTheory.ProdHaar.haar_prod (k := k) (r := r) (z := z) hz hT μW μN hW hN h1 h3 h4 h5
  exact ⟨GlobalTheory.ProdHaar.isMatGroup_Sset (k := k) (r := r) (z := z) hz hT h4,
    GlobalTheory.ProdHaar.Sset_subset (k := k) (r := r) (z := z), h.1, h.2⟩
end GlobalTheory
