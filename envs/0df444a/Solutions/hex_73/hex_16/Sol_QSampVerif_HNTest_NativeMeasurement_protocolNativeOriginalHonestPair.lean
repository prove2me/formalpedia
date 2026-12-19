-- Prove2me | solution 1 for QSampVerif.HNTest.NativeMeasurement.protocolNativeOriginalHonestPair
-- status  : ACCEPTED   (prove)
-- author  : @ethanlee515
-- created : 2026-12-19T06:58:18.397111+00:00
-- url     : https://prove2.me/submissions/941480fb-a189-44df-9377-3d75f63ceeaa

/-
MIT License

Copyright (c) 2026 Yi Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Definitions.hex_e5.hex_7c.Def_CVQC_TargetCircuit_bc821ddf8b
import Definitions.hex_05.hex_a4.Def_CVQC_Protocol_72fbdd92c0
import Definitions.hex_3c.hex_b9.Def_CVQC_Protocol_2c1bde537d
import Definitions.hex_86.hex_b3.Def_CVQC_QuantumCircuits_d5ded99746

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

open QSampVerif QSampVerif.HNTest QSampVerif.HNTest.NativeMeasurement


open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval QSampVerif.NativeEvalProgram NativeRoundSerializer NativeFixedTranscript
open NativeProgramEncoding RealCompilerLayout
open scoped Matrix

attribute [local irreducible] protocolScale

theorem solution {S : QFHEScheme} (hS : IsSubexpQFHE S)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    ∃ (b : ℕ) (η : ℕ → ℝ), 0 < b ∧ (∀ μ, 0 < η μ) ∧
      (∀ (budget loss : ℝ), ∃ μ₀ : ℕ, ∀ μ : ℕ, μ₀ ≤ μ →
        let κ := μ^b
        let σ := Real.exp (budget*(μ : ℝ)^2)
        (∀ L A, Prover.Valid A → (Prover.size A : ℝ) ≤ σ → indcpaAdvantage S κ L A ≤ η μ) ∧
        (∀ L, S.CorrectWithin κ L σ (η μ)) ∧
        Real.exp (loss*(μ : ℝ)^2)*η μ ≤ Real.exp (-(μ : ℝ))) ∧
    ∃ (front beforeCCZ prior V : ClassicalVerifier) (Pprep P : ℕ → TargetCircuit → Prover)
      (suffix setup offset config encodeSource geometry physicalBase bank retained : Str → Str)
      (family : ℕ → TargetCircuit → PublicSource) (decode : Str → Str)
      (M : TM2ComputableInPolyTime (id : Str → Str) id decode) (alphabet : ∀ k, Fintype (M.tm.Γ k)),
      letI := alphabet
      (∃ threshold : ℕ, ∀ lam C, threshold ≤ lam → C.Valid →
        let ε := 4*Real.exp (-(protocolScale lam C.encode.length : ℝ))
        outDist V (P lam C) lam C none ≤ ε ∧
          tvDist (outDist V (P lam C) lam C) (compiledTargetCircuit lam C).pushSome ≤ ε) ∧
      front.IsPPT ∧ V.IsPPT ∧ IsQPTProver Pprep ∧ IsQPTProver P ∧
      V.msgBound = front.msgBound ∧ V.coinLen = front.coinLen ∧ ProtocolSharedEvalFits V Pprep ∧
      ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family ∧
      ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank ∧
      ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks ∧
      ProtocolFourGadgetSuffixQuotient front beforeCCZ offset bank ∧
      ProtocolCCZSuffixQuotient front beforeCCZ prior offset bank retained ∧
      ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase ∧
      ProtocolHonestPreparationImplementation S family Pprep physicalBase ∧
      (∀ lam C tape tr sample, V.output (V.view (commonInput lam C) tape tr) = some sample →
        sample.length = (targetTerminalWires lam C).length) ∧
      (∀ lam C tape tr, let x := commonInput lam C
        tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr)) ∧
      (∀ (lam : ℕ) (C : TargetCircuit) (ε : ℝ), 0 ≤ ε →
        S.CorrectWithin ((protocolScale lam C.encode.length)^b) protocolSourceDepth sourceCircuit.size ε →
        ProtocolPreparationCompleteBound front Pprep lam C ε) ∧
      (∀ lam C, let x := commonInput lam C
        let prep := Pprep lam C
        let gates := protocolFourGateSlots lam C
        let reports := protocolFourReportSlots lam C
        let rounds := protocolThroughTargetRounds lam C
        let base := (physicalBase x).length
        let width (tape : Str) := mbqcPlanVertices (protocolRosterPlansFromTape lam C (offset x).length tape)
        let bounds := sharedEvalBounds M prep.n gates reports
        let honest := appendSharedPipeline M.toTM2ComputableAux prep.appendDisclosure bounds rfl rounds
        prep.steps.length = front.rounds x ∧
        V.rounds x = front.rounds x+1+rounds ∧
        P lam C = honest ∧
        ∃ fit : ∀ tape, base+width tape ≤ prep.n, ∀ event : Finset Str,
          SharedEvalEventPathLaw M prep.appendDisclosure gates reports rounds V lam C event ∧
          SharedEvalReducedEventPathLaw M prep.appendDisclosure gates reports rounds V lam C event width
            (fun tape => wireOffset base (fit tape)) ∧
          ∀ (tape : Str) (history : Transcript), history.length = prep.appendDisclosure.steps.length →
            let place := wireOffset base (fit tape)
            let next := fun tr => (V.next (V.view x tape tr)).take (V.msgBound x)
            let accept := fun tr => acceptedEvent (V.output (V.view x tape tr)) event
            ∃ E : Matrix (Qubits (width tape)) (Qubits (width tape)) ℂ, IndependentEnsembleHybrid.IsEffect E ∧
              ∀ ψ : QState prep.n,
                runFrom (party next accept) honest (some [true]) prep.appendDisclosure.steps.length rounds history
                  (appendZeroState ψ (rounds*(bounds.width M.toTM2ComputableAux-prep.n))) =
                  (E * referenceMarginal place (Matrix.vecMulVec ψ (star ψ))).trace.re) ∧
      ProtocolTargetSuffixQuotient beforeCCZ prior V offset bank retained ∧
      ProtocolNativeSourceSuffixCallbacks S b V suffix offset family ∧
      ProtocolNativeSourceProjectedCallbacks S b V suffix offset family ∧
      ProtocolPreparedLabelSuffixCallbacks S b front V suffix offset family ∧
      ProtocolNativePreparedFinishSpec S b front V suffix offset physicalBase family Pprep M ∧
      ProtocolPostBellSuffixCallbacks S b V suffix offset family ∧
      ProtocolPostBellSuffixCallbacksWith S b V suffix offset family true ∧
      ProtocolOriginalFourSuffix front beforeCCZ Pprep offset bank ∧
      (∀ (n g r : ℕ) (E : EvalCircuit) (h : E.N ≤ n), decode (evalProgram n g r E h) = rawEvalProgram n g r E h) ∧
      (∀ lam C tape tr, let x := commonInput lam C
        (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true) ∧
      (∀ lam C tape tr, let x := commonInput lam C
        (V.output (V.view x tape tr)).isSome = true →
        (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true) ∧
      (∀ lam C, let x := commonInput lam C
        prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C) ∧
      ∃ context seed : Str → Str, TargetFrontContextSpec prior.rounds bank context ∧
        TargetInitialFromViewSpec context seed ∧
        ProtocolTargetHonestContinuationSpec M V beforeCCZ prior Pprep offset bank retained seed split tracks ∧
        V.msgBound = prior.msgBound ∧
        (∀ lam C tape tr, let x := commonInput lam C
          tr.length < prior.rounds x → V.next (V.view x tape tr) = prior.next (prior.view x tape tr)) ∧
        ProtocolNativeLiteralTargetRuntime V prior Pprep offset bank retained context seed split tracks ∧
        ProtocolNativeSourceDecodedCallbacks S b V suffix offset family := by
  obtain ⟨b,η,hPositive,hEta,hPower⟩ := hS.powerSecurityWithLoss
  obtain ⟨front,beforeCCZ,prior,V,Pprep,P,suffix,setup,offset,config,encodeSource,geometry,physicalBase,bank,retained,family,
    decode,M,alphabet,hFrontPPT,hV,hPrepQPT,hPQPT,hMsg,hCoin,hFit,hFront,hAuth,hCCZ,hFourQuotient,hCCZQuotient,
    hLayout,hImpl,hWidth,hNext,hComplete,hActors,hTargetQuotient,hSource,hProjected,hLabels,hFinish,hBell,hReplyBell,hFour,
    hDecoder,hAccept,hAcceptPrior,hPriorClock,context,seed,hContext,hSeed,hTargetActor,hPriorMsg,hPriorNext,hRuntime,hDecoded⟩ :=
    protocolNativeTargetPhysicalPair hS.1 b split tracks
  let _ := alphabet
  have hCorrect (budget loss : ℝ) : ∃ μ₀ : ℕ, ∀ μ : ℕ, μ₀ ≤ μ →
      (∀ L, S.CorrectWithin (μ^b) L (Real.exp (budget*(μ : ℝ)^2)) (η μ)) ∧
      Real.exp (loss*(μ : ℝ)^2)*η μ ≤ Real.exp (-(μ : ℝ)) := by
    obtain ⟨threshold,hThreshold⟩ := hPower budget loss
    exact ⟨threshold,fun μ hμ => (hThreshold μ hμ).2⟩
  have hTail (lam : ℕ) (C : TargetCircuit) :
      ProtocolOriginalCCZHonestTail (V := V) (beforeCCZ := beforeCCZ) hFront physicalBase Pprep M lam C :=
    protocolOriginalCCZHonestTail_of_strictForest hFront hAuth hLayout hCCZ hPriorMsg (hPriorMsg.symm.trans hMsg) hContext hSeed
      M hTargetActor hDecoder hFit lam C (hActors lam C).1 (hPriorClock lam C) (hPriorNext lam C)
  have hHonest := protocolHonestOriginal_outputs_eventually hFront hAuth hLayout hFour hCCZ hImpl hFrontPPT hMsg hCoin
    hPriorMsg hPriorClock hPriorNext M hDecoder hFinish hNext hAccept (fun lam C => (hActors lam C).2.1)
    (fun lam C => (hActors lam C).2.2.1) η (fun μ => (hEta μ).le) hCorrect (fun lam C _ => hTail lam C)
  exact ⟨b,η,hPositive,hEta,hPower,front,beforeCCZ,prior,V,Pprep,P,suffix,setup,offset,config,encodeSource,geometry,
    physicalBase,bank,retained,family,decode,M,alphabet,hHonest,hFrontPPT,hV,hPrepQPT,hPQPT,hMsg,hCoin,hFit,hFront,
    hAuth,hCCZ,hFourQuotient,hCCZQuotient,hLayout,hImpl,hWidth,hNext,hComplete,hActors,hTargetQuotient,hSource,hProjected,hLabels,
    hFinish,hBell,hReplyBell,hFour,hDecoder,hAccept,hAcceptPrior,hPriorClock,context,seed,hContext,hSeed,hTargetActor,hPriorMsg,
    hPriorNext,hRuntime,hDecoded⟩
