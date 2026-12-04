-- Prove2me | solution 1 for GlobalTheory.T.hermitianTerm_stabilizer_commensurable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:31:44.930261+00:00
-- url     : https://prove2.me/submissions/c7f90442-42e4-47c7-a85e-907fea36ad73

import Mathlib
import Definitions.hex_be.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianTermStabilizerCommensurable
import Definitions.hex_d8.hex_5a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsTermOver
import Definitions.hex_ed.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianTermStabilizerCommensurableStatement
import Theorems.hex_d5.hex_ef.Thm_GlobalTheory_HL_LocComm_stab_commensurable
import Theorems.hex_06.hex_cf.Thm_GlobalTheory_LatComm_stab_commensurable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc
open scoped Pointwise ENNReal Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (M : Model F E), M.OK → ∀ {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V) (r k : ℕ) (P : LocNG.FPair H r), Module.finrank E V = k + 2 * r + 1 → P.RelG (LocNG.theta M) → ∀ (d : LocNG.Datum P) (τ : Term V M r), LocNG.IsTermOver P d τ → P.UW0 ⊓ LocNG.Aut τ.abelian₂ ≤ LocNG.Datum.Stab d ∧ (P.UW0 ⊓ LocNG.Aut τ.abelian₂).relIndex (LocNG.Datum.Stab d) ≠ 0 ∧ ∀ (d' : LocNG.Datum P) (τ' : Term V M r), LocNG.IsTermOver P d' τ' → (LocNG.Datum.Stab d).relIndex (LocNG.Datum.Stab d') ≠ 0 := by
  first | exact @GlobalTheory.HL.LocComm.stab_commensurable | exact GlobalTheory.HL.LocComm.stab_commensurable | (intros; apply GlobalTheory.HL.LocComm.stab_commensurable <;> assumption)
end _root_.GlobalTheory.T
