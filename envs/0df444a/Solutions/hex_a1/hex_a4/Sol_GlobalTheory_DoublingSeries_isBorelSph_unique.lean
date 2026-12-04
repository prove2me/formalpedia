-- Prove2me | solution 1 for GlobalTheory.DoublingSeries.isBorelSph_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T04:05:17.981867+00:00
-- url     : https://prove2.me/submissions/90786056-5e21-437b-b639-7d95174b7a4e

import Mathlib
import Definitions.hex_2b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelParam
import Definitions.hex_14.hex_17.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatFunDifferentiableOn
import Definitions.hex_f4.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormLeCard
import Definitions.hex_6e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIrreducibleFixed
import Definitions.hex_5e.hex_62.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SummableNonnegFamilyOfDifferentiableOn
import Definitions.hex_a1.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumOfDominatedOfEqNearZero
import Definitions.hex_c0.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnramifiedDoublingSumGLConvergentLValue
import Theorems.hex_69.hex_af.Thm_GlobalTheory_CuspRep_ParLaws_val_diagU
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_bc.hex_21.Thm_GlobalTheory_SmGL_mem_borel
import Theorems.hex_07.hex_9b.Thm_GlobalTheory_SplitWeil_iwasawa_blockTriangular


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound
noncomputable section
open GlobalTheory GlobalTheory.DoublingSeries
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {N : ℕ}
namespace GlobalTheory.DoublingSeries
theorem _root_.solution {γ : Fin N → ℂ} {ψ ψ' : GL (Fin N) k → ℂ} (h : IsBorelSph k γ ψ) (h' : IsBorelSph k γ ψ') :
    ψ = ψ' := by
  funext g
  obtain ⟨b, hb, x, hx, rfl⟩ := iwasawa_blockTriangular k (Fin N) Fin.val g
  have hb' : b ∈ borel k (Fin N) := (mem_borel _).2 hb
  have ht := fun i => (GlobalTheory.CuspRep.ParLaws.val_diagU ⟨b, hb'⟩ i).symm
  rw [h.1 _ _ hx, h'.1 _ _ hx, h.2 b hb' _ ht, h'.2 b hb' _ ht]
end GlobalTheory.DoublingSeries
