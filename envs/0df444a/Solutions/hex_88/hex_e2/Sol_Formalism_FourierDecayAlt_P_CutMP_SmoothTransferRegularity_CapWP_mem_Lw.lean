-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.CapWP.mem_Lw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:42:25.302265+00:00
-- url     : https://prove2.me/submissions/4be51e42-f879-45a2-b5d8-778a35595148

import Definitions.hex_d1.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapRWordsOfParts
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_15.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SinglePairFinsuppEqIff
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField Matrix
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.CapWP
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.CapWP
theorem _root_.solution {t N : ℕ} {G : Equiv.Perm (Fin t) → List (GenW k r)} {Ys : Fin (N + 1) → ℝ}
    {lam : Fin (N + 1) → ℂ} {c : ℂ} {j : ℕ} (hD : FExpDeg) (hdeg : ∀ σ, ∀ gn ∈ G σ, gn.1.natDegree ≤ 1)
    (hlie : ∀ σ, ∀ gn ∈ G σ, ∀ dX ∈ gn.2, B.inLie k r dX.2) :
    ∀ tm ∈ Lw G Ys lam c j, tm.2.length ≤ j ∧ ∀ X ∈ tm.2, B.inLie k r X := by
  intro tm htm
  obtain ⟨σ, -, htm⟩ := List.mem_flatMap.1 htm
  obtain ⟨tm', htm', rfl⟩ := List.mem_map.1 htm
  obtain ⟨htm', hl⟩ := List.mem_filter.1 htm'
  refine ⟨of_decide_eq_true hl, fun X hX => ?_⟩
  obtain ⟨gn, hgn, d, hdX⟩ := (hD k r (G σ) (hdeg σ) tm' htm').2 X hX
  exact hlie σ gn hgn (d, X) hdX
end Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.CapWP
