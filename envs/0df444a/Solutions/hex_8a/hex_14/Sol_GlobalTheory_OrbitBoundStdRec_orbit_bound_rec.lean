-- Prove2me | solution 1 for GlobalTheory.OrbitBoundStdRec.orbit_bound_rec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:02:51.408189+00:00
-- url     : https://prove2.me/submissions/d4e85a8a-b0c9-497f-aea8-ac84913f6cb0

import Mathlib
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_82.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BeData
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_e5.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementB
import Definitions.hex_48.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WordFreeNumberLeOrbitBound
import Definitions.hex_08.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StandardOrbitSeriesValuationBoundZeroStatement
import Definitions.hex_92.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KvalGeOrbitGainWithoutOperatorStatement
import Definitions.hex_05.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OrbitBoundStandardSeriesInertPlaces
import Theorems.hex_bc.hex_d2.Thm_GlobalTheory_OrbitBoundStdRec_kvalGe_le
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_12.hex_87.Thm_Formalism_L2_Th1_F_Hk1_row
import Theorems.hex_4c.hex_ab.Thm_GlobalTheory_KerStd_WordFree_not_signal
import Theorems.hex_07.hex_6e.Thm_GlobalTheory_KerStd_WordFree_wordFreeNumber_le_orbitBound
import Theorems.hex_25.hex_13.Thm_GlobalTheory_T_kvalGe_orbitGainWithoutOperator
import Theorems.hex_00.hex_71.Thm_GlobalTheory_T_standardOrbitSeries_valuationBound_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (F1 F2 OwOK TrDual addC thetaInZ sumE)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog cob)
open GlobalTheory GlobalTheory.OrbitBoundStdRec
namespace GlobalTheory.OrbitBoundStdRec
theorem _root_.solution : ∀ (D : D7) (L : SizeData₂ D) (X : Inst D L) (K : Consts) (Ee : OrbitPlaces.Ent D), OrbitPlaces.Shape D L X Ee →
    (∀ u, ∀ i < D.R.m, ∀ t ∈ D.host.TT, Ee.row u i (false, t) 0 - Ee.row u i (false, t) 1 ≤ 2 * L.sc.a) → 5 ≤ K.dl1 → 4 ≤ K.dl2 →
    BeFam D Ee.ep Ee.be → (Ee.sg = fun _ _ => -1) → OrbitPlaces.OrbitBoundWithoutOperator Ee X K := by
  intro D L X K Ee hS hG hd1 hd2 hBe hsg
  intro w h hC0 hh hX u j hj t0 ht0 Th hB
  have hEv : HEv D (D.what₂.places.resChar w) := by
    have he := h.even
    unfold nP at he
    rw [if_neg (GlobalTheory.KerStd.WordFree.not_signal hC0)] at he
    exact he
  obtain ⟨hep, hbe⟩ := hBe w (Or.inl ⟨hC0, hEv⟩)
  have hs : Ee.sg w (false, t0) = -1 := by rw [hsg]
  rw [hs] at hB
  have z0 := GlobalTheory.T.standardOrbitSeries_valuationBound_zero (OrbitPlaces.orbLoc Ee _ h u j (false, t0) Th) _ _ hep (hbe (false, t0)) hB
  have z1 := GlobalTheory.T.kvalGe_orbitGainWithoutOperator (OrbitPlaces.orbLoc Ee _ h u j (false, t0) Th) _ _ hep (hbe (false, t0)) hB
  have z2 := GlobalTheory.KerStd.WordFree.wordFreeNumber_le_orbitBound D L X K Ee hS hG hd1 hd2 _ h hC0 hh hX u j hj t0 ht0 Th
  rcases le_total (g0 X K (aL L) (bL L) (D.what₂.places.resChar w) (j + 1) t0) 0 with hm | hm
  · rw [max_eq_right hm]
    exact z0
  · rw [max_eq_left hm]
    exact kvalGe_le _ _ _ _ _ z2 z1
end GlobalTheory.OrbitBoundStdRec
