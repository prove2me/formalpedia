-- Prove2me | solution 1 for GlobalTheory.Proof.NarrowJetMoments.induces_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:16:07.62942+00:00
-- url     : https://prove2.me/submissions/c2402d1b-a1e8-41c8-8bec-d7b5f4d3e9b7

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
variable {p : ℕ} [Fact p.Prime]
variable {X : Fields} {a b : ℕ}
namespace GlobalTheory.Proof.NarrowJetMoments
theorem _root_.solution (ι : X.K →+* ℂ_[p]) (w : HeightOneSpectrum (𝓞 X.K)) : JetSumTable.Induces ι w ↔ StandardKernelAtTorus.Induces ι w :=
  forall_congr' fun _ => Iff.comm
end GlobalTheory.Proof.NarrowJetMoments
