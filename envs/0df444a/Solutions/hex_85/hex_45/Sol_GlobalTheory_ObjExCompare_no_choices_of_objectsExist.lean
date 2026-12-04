-- Prove2me | solution 1 for GlobalTheory.ObjExCompare.no_choices_of_objectsExist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:49:54.203565+00:00
-- url     : https://prove2.me/submissions/902cb4de-02b8-40e4-a55a-d7c39ccb5da6

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_FewBadPrimes
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_da.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KitExOfHostWeightObj
import Definitions.hex_02.hex_04.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SamePointOfSameScale
import Definitions.hex_3e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRefill
import Definitions.hex_5f.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ObjOnNarrowOfObjectsExist
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ObjExCompare
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory NumberField GlobalTheory.EX GlobalTheory.IndefiniteRowSideFullHecke.FewBadPrimes
variable {R : Ranks}
namespace GlobalTheory.ObjExCompare
theorem _root_.solution {Q : PtProp} {δ : ℝ} (h : ObjectsExist (Q.and (EpsLe δ))) (eps : ℝ) (h1 : 0 < eps)
    (h2 : eps < 1 / 52) (h3 : δ < eps) : ∀ C8 : ℝ, 1 ≤ C8 → ∃ K0 : TransportedAlt, ∀ C : FC, Std C → C.P.Cpde = C8 → C.Large K0 C.P.CF → ∃ x0 : ℝ,
      ∀ s : Scale, s.eps = eps → x0 ≤ s.x → ∀ (R : Ranks), RankVal s R →
        ∀ (H : Host R) (q0 : ℕ) (bs : R.A → R.A → R.A), ArithData C s H q0 bs →
        ∀ a b : ℕ → ℤ, Win s R.k (H.TT.image Formalism.HC.Frame.A.val) (bTop C s R) a b →
        ∀ code : Finset (Fin (R.k - 2) → Bool), code.card ≠ numWords C s R := by
  intro C8 h8
  obtain ⟨Cdg, -, h⟩ := h
  obtain ⟨K0, h⟩ := h eps h1 h2 C8 h8
  refine ⟨K0, fun C hC hP hL => ?_⟩
  obtain ⟨c1, h⟩ := h C hC hP hL
  obtain ⟨c2, h⟩ := h c1 le_rfl
  obtain ⟨x0, h⟩ := h c2 le_rfl
  refine ⟨x0, fun s hs hx R hR H q0 bs hH a b hw code hc => ?_⟩
  obtain ⟨off, h⟩ := h s hs hx R hR H q0 bs hH a b hw code hc
  obtain ⟨T, p, hO, -, -, hQ, -⟩ := h 0
  have h4 : p.L.sc.eps ≤ δ := hQ.2
  rw [hO.2.1, hs] at h4
  linarith
end GlobalTheory.ObjExCompare
