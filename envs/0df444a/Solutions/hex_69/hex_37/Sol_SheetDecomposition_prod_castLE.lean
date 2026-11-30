-- Prove2me | solution 1 for SheetDecomposition.prod_castLE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:21:14.096234+00:00
-- url     : https://prove2.me/submissions/1f48d92c-9640-4df4-b92e-ed53484609c2

import Definitions.hex_d3.hex_02.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushDefs
import Definitions.hex_e4.hex_8c.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushFibLinkA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open GlobalTheory.CompanionTheory.Ar
variable {Ω₃ : Type} [Field Ω₃] (O : ValuationSubring Ω₃)
namespace SheetDecomposition
theorem _root_.solution {M : Type} [CommMonoid M] {r : ℕ} (m : Fin r) (f : Fin r → M) :
    ∏ a : Fin (m + 1), f (Fin.castLE m.2 a) = ∏ m' ∈ Finset.Iic m, f m' := by
  refine Finset.prod_bij (fun a _ => Fin.castLE m.2 a) (fun a _ => ?_) (fun a _ b _ h => Fin.castLE_injective _ h)
    (fun b hb => ⟨⟨b, ?_⟩, Finset.mem_univ _, rfl⟩) fun _ _ => rfl
  · exact Finset.mem_Iic.2 (Fin.le_def.2 (Nat.lt_succ_iff.1 a.2))
  · exact Nat.lt_succ_iff.2 (Fin.le_def.1 (Finset.mem_Iic.1 hb))
end SheetDecomposition
