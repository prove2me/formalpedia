-- Prove2me | solution 1 for GlobalTheory.Proof.NarrowJetMoments.conclA_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T11:59:00.409092+00:00
-- url     : https://prove2.me/submissions/a42c776a-efc3-4c62-a05c-56b64617bfb5

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_6a.hex_d7.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_ConjReal
import Definitions.hex_24.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_JetSumTable
import Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_StandardKernelAtTorus
import Definitions.hex_46.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDivsOfMem
import Definitions.hex_03.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NarrowJetMoments
import Theorems.hex_df.hex_0f.Thm_GlobalTheory_Proof_NarrowJetMoments_jetSum_congr
import Theorems.hex_f9.hex_a6.Thm_GlobalTheory_Proof_NarrowJetMoments_ratIdx_congr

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
variable {X : Fields} (A : Amb X) (Pr : Primes X) (u : Pr.Word) {p : ℕ} [Fact p.Prime] (w : HeightOneSpectrum (𝓞 X.K))
  (ι : X.K →+* ℂ_[p]) (uu : X.Tau → ℂ_[p]) {a b : ℕ} (SB Sall : Finset (HeightOneSpectrum (𝓞 X.E)))
  {SG SG' : Finset (HeightOneSpectrum (𝓞 X.E))} (d : DecoSet X.E a (Pr.vT u) SG) (d' : DecoSet X.E b (Pr.vT u) SG')
namespace GlobalTheory.Proof.NarrowJetMoments
theorem _root_.solution (cA cB : ℕ) {Ξ Ξ' : HomE X.E a b → X.K} (h : ∀ x ∈ divLat cA (homAt Sall d.1.N d'.1.N), Ξ x = Ξ' x) :
    ConclA A Pr u w ι uu Sall d d' cA cB Ξ ↔ ConclA A Pr u w ι uu Sall d d' cA cB Ξ' := by
  have h' : ∀ x ∈ divLat cA (homAt Sall d.1.N d'.1.N), phiT X.K d.1 d'.1 x * Ξ x = phiT X.K d.1 d'.1 x * Ξ' x :=
    fun x hx => by rw [h x hx]
  unfold ConclA
  rw [jetSum_congr A cB h', ratIdx_congr A cB h']
end GlobalTheory.Proof.NarrowJetMoments
