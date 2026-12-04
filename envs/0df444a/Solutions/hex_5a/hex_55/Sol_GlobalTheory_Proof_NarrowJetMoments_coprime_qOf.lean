-- Prove2me | solution 1 for GlobalTheory.Proof.NarrowJetMoments.coprime_qOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:29:42.750393+00:00
-- url     : https://prove2.me/submissions/2c22a59d-45fb-4e39-9d91-dc627801c0a8

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_6a.hex_d7.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_ConjReal
import Definitions.hex_24.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_JetSumTable
import Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_StandardKernelAtTorus
import Definitions.hex_46.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDivsOfMem
import Definitions.hex_03.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NarrowJetMoments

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
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.Proof.NarrowJetMoments
theorem _root_.solution {T : ℕ} (hT : T.Prime) (P : HeightOneSpectrum (𝓞 E)) (h : (T : 𝓞 E) ∉ P.asIdeal) : Nat.Coprime (qOf P) T := by
  obtain ⟨q, n, hn, hq, hqp, hN⟩ := Ideal.exists_prime_and_absNorm_eq_pow P.asIdeal
  unfold qOf
  rw [hN]
  refine Nat.Coprime.pow_left _ ((Nat.coprime_primes hqp hT).2 ?_)
  rintro rfl
  exact h hq
end GlobalTheory.Proof.NarrowJetMoments
