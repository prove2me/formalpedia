-- Prove2me | solution 1 for GlobalTheory.Proof.NarrowJetMoments.compare
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:43:19.680852+00:00
-- url     : https://prove2.me/submissions/d431bd63-bff7-4f58-af70-340ecdb2bbe7

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_6a.hex_d7.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_ConjReal
import Definitions.hex_24.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_JetSumTable
import Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_StandardKernelAtTorus
import Definitions.hex_46.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDivsOfMem
import Definitions.hex_03.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NarrowJetMoments
import Theorems.hex_d3.hex_88.Thm_GlobalTheory_Proof_NarrowJetMoments_clause_iff
import Theorems.hex_f1.hex_19.Thm_GlobalTheory_Proof_NarrowJetMoments_jetMoments_iff_narrowB
import Theorems.hex_67.hex_d7.Thm_GlobalTheory_Proof_NarrowJetMoments_jetMoments_of_momT
import Theorems.hex_bd.hex_49.Thm_GlobalTheory_Proof_NarrowJetMoments_momT_iff_wideA
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.NarrowJetMoments
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke
theorem solution :
    (∀ {X : Fields} (A : Amb X) (Pr : Primes X) (u : Pr.Word) {p : ℕ} [Fact p.Prime] (w : HeightOneSpectrum (𝓞 X.K))
      (ι : X.K →+* ℂ_[p]) (uu : X.Tau → ℂ_[p]) {a b : ℕ} (SB Sall : Finset (HeightOneSpectrum (𝓞 X.E)))
      {SG SG' : Finset (HeightOneSpectrum (𝓞 X.E))} (d : DecoSet X.E a (Pr.vT u) SG) (d' : DecoSet X.E b (Pr.vT u) SG'),
      SB ⊆ Sall → Pr.T u ≠ 0 → (∀ P ∈ SB, (Pr.T u : 𝓞 X.E) ∉ P.asIdeal) → ∀ cA cB' : ℕ,
        (ClauseA A Pr u w ι uu SB Sall d d' cA cB' ↔ ClauseB A Pr u w ι uu SB Sall d d' cA cB')) ∧
    (JetSumTable.JetMoments ↔ NarrowB) ∧ (StandardKernelAtTorus.MomT ↔ WideA) ∧ (StandardKernelAtTorus.MomT → JetSumTable.JetMoments) := by
  exact ⟨fun A Pr u _ _ w ι uu _ _ SB Sall _ _ d d' => clause_iff A Pr u w ι uu SB Sall d d',
    jetMoments_iff_narrowB, momT_iff_wideA, jetMoments_of_momT⟩
