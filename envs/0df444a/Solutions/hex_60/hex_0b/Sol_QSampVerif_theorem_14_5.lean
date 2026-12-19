-- Prove2me | solution 1 for QSampVerif.theorem_14_5
-- status  : ACCEPTED   (prove)
-- author  : @ethanlee515
-- created : 2026-12-19T13:52:52.343942+00:00
-- url     : https://prove2.me/submissions/93db1adf-969d-4921-bd10-48a2ee49e859

import Theorems.hex_3a.hex_e5.Thm_QSampVerif_HNTest_NativeMeasurement_originalNativeForest_depths
import Theorems.hex_c1.hex_d3.Thm_QSampVerif_HNTest_NativeMeasurement_protocolNativeOriginalForest_inputs
import Theorems.hex_f5.hex_10.Thm_QSampVerif_HNTest_NativeMeasurement_protocolNativeOriginalGraphProfile_of_lowTail
import Theorems.hex_30.hex_96.Thm_QSampVerif_HNTest_NativeMeasurement_protocolNativeOriginalGraphLowTail_centered
import Theorems.hex_73.hex_16.Thm_QSampVerif_HNTest_NativeMeasurement_protocolNativeOriginalHonestPair
import Theorems.hex_f2.hex_ad.Thm_QSampVerif_HNTest_NativeMeasurement_finalProtocol_of_originalNativeSignedOutput
import Definitions.hex_b9.hex_15.Def_CVQC_GraphState_86d3c3b5c8
import Theorems.hex_49.hex_b0.Thm_QSampVerif_HNTest_NativeMeasurement_protocolNativePristineCenteredAt_eventually_of_profileCells
import Definitions.hex_21.hex_39.Def_CVQC_GraphState_d7dbc0fe53
import Definitions.hex_b4.hex_22.Def_CVQC_GraphState_d34638edfd

set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option cleanup.letToHave false
set_option maxRecDepth 12000

open QSampVerif QAlgorithms QAlgorithms.Complexity
open QSampVerif.HNTest.NativeMeasurement QSampVerif.NativeFixedTranscript QSampVerif.RealCompilerLayout

/-- Chung, Cojocaru, Lee, Lin, *Classical Verification of Quantum Sampling with Negligible
Error*, STOC 2027 submission (held version, sha256 dbc19d8f…7ee7), Theorem 14.5 (Classical
verification with negligible error), p.189 (PDF 190), as the formal version of Theorem 1.2
(p.2, PDF 3); operator-requested pinned-down version.

If some QFHE scheme satisfies Definition 3.20 with the bounds of Assumption 3.21, then there are
a classical PPT verifier `V`, a uniform QPT honest prover `P*` and a constant `c > 0` such that
* (correctness) for all `λ` beyond some `λ₀` and every target circuit `C`, the honest prover is
  rejected with probability at most `e^{−cλ}` and the verifier's output distribution is within
  total variation distance `e^{−cλ}` of `P_C`;
* (soundness) for every polynomial `q` there is `λ₀` such that for all `λ ≥ λ₀`, every target
  circuit `C`, every prover `P` and every quantum distinguisher `D`, both of size at most
  `q(λ + |C|)`, `D` distinguishes the verifier's output from `D_ideal` (a fresh sample of `P_C`
  with the actual acceptance probability `p`, else `⊥`) with advantage at most `e^{−cλ}`.

**Formalization Note.** The protocol is existentially quantified (Protocol 14.1 is its witness);
target circuits are Clifford+T layered circuits on `|0…0⟩`; "negligible" is `e^{−cλ}`, one `c`
for both clauses, fixed before the adversary's polynomial (paper.md decisions 2–13). -/
theorem solution :
    (∃ S : QFHEScheme, IsSubexpQFHE S) →
    ∃ (V : ClassicalVerifier) (Pstar : ℕ → TargetCircuit → Prover) (c : ℝ),
      V.IsPPT ∧ IsQPTProver Pstar ∧ 0 < c ∧
      (∃ lam₀ : ℕ, ∀ lam : ℕ, lam₀ ≤ lam → ∀ C : TargetCircuit, C.Valid →
        outDist V (Pstar lam C) lam C none ≤ Real.exp (-(c * lam)) ∧
        tvDist (outDist V (Pstar lam C) lam C) C.pushSome ≤ Real.exp (-(c * lam))) ∧
      (∀ q : Polynomial ℕ, ∃ lam₀ : ℕ, ∀ lam : ℕ, lam₀ ≤ lam → ∀ C : TargetCircuit, C.Valid →
        ∀ P : Prover, P.size ≤ q.eval (lam + C.encode.length) →
        ∀ D : QDistinguisher, D.size ≤ q.eval (lam + C.encode.length) →
          advantage D (outDist V P lam C) (idealDist V P lam C) ≤ Real.exp (-(c * lam))) := by
  rintro ⟨S,hS⟩
  let split : Fin 8 ≃ Fin 4 ⊕ Fin 4 := (finSumFinEquiv : Fin 4 ⊕ Fin 4 ≃ Fin (4 + 4)).symm
  let tracks : Fin 4 ≃ Bool × Fin 2 :=
    (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm.trans (finTwoEquiv.prodCongr (Equiv.refl _))
  let reference : HNTest.Question 9 := .basis (.pure HNTest.Z)
  have hRef : reference.jointSize ≤ 3 := by decide
  obtain ⟨b,η,hPositive,hEta,hPower,front,beforeCCZ,prior,V,Pprep,P,suffix,setup,offset,config,encodeSource,
    geometry,physicalBase,bank,retained,family,decode,M,alphabet,hHonest,hFrontPPT,hV,hPrepQPT,hPQPT,hMsg,hCoin,hFit,
    hFront,hAuth,hCCZ,hFourQuotient,hCCZQuotient,hLayout,hImpl,hWidth,hNext,hComplete,hActors,hTargetQuotient,hSource,
    hProjected,hLabels,hFinish,hBell,hReplyBell,hFour,hDecoder,hAccept,hAcceptPrior,hPriorClock,context,seed,hContext,
    hSeed,hTargetActor,hPriorMsg,hPriorNext,hRuntime,hDecoded⟩ := protocolNativeOriginalHonestPair hS split tracks
  have hClock (lam : ℕ) (C : TargetCircuit) := (hActors lam C).2.1
  refine finalProtocol_of_originalNativeSignedOutput hFront hV hPQPT hFit hClock hHonest
    (protocolNativeSignedOutputBound_of_pristineRankCentered hS.1 hFront hProjected hSource hReplyBell
      hFrontPPT hV hFit hMsg hCoin hAccept hNext hClock hWidth reference hRef hEta hPower ?_)
  intro polynomial
  obtain ⟨stageThreshold,hStage⟩ := protocolNativePristineRankedSourceAdvice_eventually hFront hFrontPPT hMsg hEta hPower
  obtain ⟨sourceThreshold,hCentered⟩ := protocolNativePristineCenteredAt_eventually_of_profileCells
    hS.1 hFront hProjected hSource hDecoded hFrontPPT hMsg hAccept hNext reference hRef hEta hPower polynomial
  refine ⟨max stageThreshold sourceThreshold,?_⟩
  intro lam C hTime hCircuit attacker hSize
  change ProtocolNativePristineCenteredAt S b V suffix offset family lam C attacker reference
  let x := commonInput lam C
  have hClockAt : V.rounds x = prior.rounds x + (targetReadRounds lam C).length := by
    rw [hClock lam C,hPriorClock lam C]
    unfold protocolThroughTargetRounds
    omega
  have hTimeAt : front.rounds x ≤ prior.rounds x := by
    change front.rounds (commonInput lam C) ≤ prior.rounds (commonInput lam C)
    rw [hPriorClock lam C]
    omega
  refine protocolNativePristineCenteredAt_of_fittingReplies hFront hAuth hLayout hCCZ hPriorMsg
    (hPriorMsg.symm.trans hMsg) hContext hSeed hRuntime hSource attacker lam C hCircuit reference
    (hPriorClock lam C) hClockAt (hAccept lam C) (hAcceptPrior lam C) ?_
  intro hOutput hReplies
  apply hCentered lam C ((le_max_right _ _).trans hTime) attacker hSize hTimeAt hClockAt (hAcceptPrior lam C)
  intro T hT f majority q word
  let decode (s : Str) := nativeOutputWord (compiledTargetCircuit lam C).outW.length (some s)
  have records (roster : OriginalRankedGraphCoins lam C) := protocolNativePristineCanonicalRawCell_recorded
    hFront hAuth hLayout hCCZ hFourQuotient hCCZQuotient hTargetQuotient hPriorMsg hMsg
    (fun lam C => ⟨hPriorClock lam C,hClock lam C⟩) hNext hPriorNext hAcceptPrior
    attacker lam C decode (protocolNativePristineRankedRosterTape lam C (offset x).length roster) reference q True true true
  have ready := hStage lam C ((le_max_left _ _).trans hTime)
  have fourParts := hFour
  obtain ⟨reveal,fourContext,bounds,send,check,fourSend,fourCheck,terminalSend,terminalCommand,
    hCB,hFourState,hRoute,hTerminal,hTerminalRoute,hFourContext,hFourFit,hFourBounds,hReveal⟩ := fourParts
  have hBeforeMsg : prior.msgBound = beforeCCZ.msgBound := hCCZ.2.2.2.2.2
  have hVerBeforeMsg : V.msgBound = beforeCCZ.msgBound := hPriorMsg.trans hBeforeMsg
  have hBeforeFrontMsg : beforeCCZ.msgBound = front.msgBound := hVerBeforeMsg.symm.trans hMsg
  let Inputs (B : Prover) := protocolNativeOriginalForest_inputs hFront hAuth hLayout hCCZ hPriorMsg
    (hPriorMsg.symm.trans hMsg) hFour hContext hSeed hRuntime lam C hCircuit.1 B (hPriorNext lam C)
    (hAccept lam C) (hAcceptPrior lam C) (hPriorClock lam C)
  let slots := protocolFourSlots_fit lam C
  let hDepth := (originalNativeForest_depths lam C).2
  let runtime := Classical.choice (Inputs attacker).2.2.2
  have hLow : ProtocolNativeOriginalGraphLowTailSpec (S := S) (b := b) (front := front) (prior := prior)
      (V := V) (suffix := suffix) (family := family) hLayout lam C :=
    protocolNativeOriginalGraphLowTail_centered hLayout lam C (originalNativeForest_depths lam C).1
    (fun B => (Inputs B).1) slots hDepth (fun B => (Inputs B).2.1)
    (hAccept lam C) (hAcceptPrior lam C) (Inputs attacker).2.2.1 (hPriorNext lam C)
    (hPriorClock lam C) hClockAt runtime
  exact protocolNativeOriginalGraphProfile_of_lowTail hFront hAuth hVerBeforeMsg hBeforeFrontMsg hFourContext hNext
    hLayout attacker lam C reference T hT f majority q word records ready hLow

