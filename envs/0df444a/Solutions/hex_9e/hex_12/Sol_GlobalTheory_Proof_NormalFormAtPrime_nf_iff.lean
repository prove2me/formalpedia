-- Prove2me | solution 1 for GlobalTheory.Proof.NormalFormAtPrime.nf_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:46:50.908829+00:00
-- url     : https://prove2.me/submissions/ad12942c-de0c-4d1a-81ea-1a168d5d4226

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_a3.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SandwichNormalForm
import Definitions.hex_08.hex_ac.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_NormalFormInclusion
import Definitions.hex_65.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalFormAtPrime
import Theorems.hex_5d.hex_dc.Thm_GlobalTheory_Proof_NormalFormAtPrime_nfLat_eq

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
theorem _root_.solution (j : ℕ) (P : HeightOneSpectrum (𝓞 X.E)) (h : AutY X R j) :
    IndefiniteRowSideFullHecke.SandwichNormalForm.NF Pr j P h ↔ IndefiniteRowSideFullHecke.NormalFormInclusion.NF Pr j P h := by
  refine exists_congr fun e => exists_congr fun z => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [nfLat_eq]
  exact SetLike.coe_set_eq (p := gmap h (lamYat (Pr := Pr) (R := R) j P))
end GlobalTheory.Proof.NormalFormAtPrime
