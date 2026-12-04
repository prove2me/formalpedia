-- Prove2me | solution 1 for GlobalTheory.Proof.NormalFormAtPrime.incl_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:54:20.041542+00:00
-- url     : https://prove2.me/submissions/83cb7c36-fbca-474d-b585-28c462eb6b0b

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_a3.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SandwichNormalForm
import Definitions.hex_08.hex_ac.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_NormalFormInclusion
import Definitions.hex_65.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalFormAtPrime
import Theorems.hex_9e.hex_12.Thm_GlobalTheory_Proof_NormalFormAtPrime_nf_iff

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
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.NormalFormAtPrime
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {X : Fields} {Pr : Primes X} {R : Ranks}
namespace GlobalTheory.Proof.NormalFormAtPrime
theorem _root_.solution : IndefiniteRowSideFullHecke.SandwichNormalForm.InclAt Pr R ↔ IndefiniteRowSideFullHecke.NormalFormInclusion.NFIncl X Pr R := by
  constructor
  · intro H j P hP h hh k hk
    obtain ⟨h1, h2⟩ := H j P hP h k ((nf_iff j P h).2 hh) hk
    exact ⟨fun x hx => h1 x hx, h2⟩
  · intro H j P hP h k hh hk
    obtain ⟨h1, h2⟩ := H j P hP h ((nf_iff j P h).1 hh) k hk
    exact ⟨fun x hx => h1 hx, h2⟩
end GlobalTheory.Proof.NormalFormAtPrime
