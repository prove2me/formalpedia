-- Prove2me | solution 1 for GlobalTheory.RowTest.isSBHalf_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:54:42.824664+00:00
-- url     : https://prove2.me/submissions/9511cf61-0947-4521-ad70-0a3d25145d9c

import Mathlib
import Definitions.hex_07.hex_76.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_MemHalfCosetSelf
import Definitions.hex_e8.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PadOneMemSecondBlockTriangular
import Definitions.hex_75.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddNsmulResidueAssoc
import Definitions.hex_3d.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCosetExpansionExpDepth
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj
open Formalism.L2.Host (HChar)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri FieldCond)
open GlobalTheory GlobalTheory.RowTest
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {W : G.Weil}
variable {m n : ℕ}
namespace GlobalTheory.RowTest
theorem _root_.solution {e : AE D} {Λ : AddSubgroup (Mx D m n)} {f : Mx D m n → ℂ} (h : IsSBHalf e Λ f) {K : ℕ}
    (hK : h.2.choose ∣ K) :
    (∀ x, f x ≠ 0 → IsHalf e x ∧ K • x ∈ Λ) ∧ ∀ u ∈ Λ, IsHalf e u → ∀ x, f (x + K • u) = f x := by
  obtain ⟨c, rfl⟩ := hK
  obtain ⟨-, h2, h3⟩ := h.2.choose_spec
  refine ⟨fun x hx => ⟨h.1 x hx, ?_⟩, fun u hu hu' x => ?_⟩
  · rw [show h.2.choose * c = c * h.2.choose from mul_comm _ _, mul_smul]
    exact nsmul_mem (h3 x hx) c
  · rw [mul_smul]
    exact h2 _ (nsmul_mem hu c) (isHalf_nsmul_of c hu') x
end GlobalTheory.RowTest
