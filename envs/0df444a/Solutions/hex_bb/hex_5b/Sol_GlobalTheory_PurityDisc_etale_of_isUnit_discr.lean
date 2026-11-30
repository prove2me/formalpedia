-- Prove2me | solution 1 for GlobalTheory.PurityDisc.etale_of_isUnit_discr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:22:41.5423+00:00
-- url     : https://prove2.me/submissions/d2d8eb1b-aa4f-4be7-a2d4-9ac7db31ca4a

import Mathlib
import Definitions.hex_fe.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleOfEtaleAtHeightOnePrimes
import Theorems.hex_36.hex_d6.Thm_GlobalTheory_PurityDisc_exists_dual
import Theorems.hex_b1.hex_e5.Thm_GlobalTheory_PurityDisc_formallyUnramified_of_dual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.PurityDisc
open TensorProduct
namespace GlobalTheory.PurityDisc
theorem _root_.solution (R A : Type) [CommRing R] [CommRing A] [Algebra R A] {ι : Type}
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R A) (h : IsUnit (Algebra.discr R b)) :
    Algebra.Etale R A := by
  haveI := Module.Free.of_basis b
  haveI := Module.Finite.of_basis b
  obtain ⟨d, hd⟩ := exists_dual R A b h
  haveI := formallyUnramified_of_dual R A b d hd
  haveI : Module.FinitePresentation R A := Module.finitePresentation_of_projective R A
  haveI : Algebra.FinitePresentation R A := inferInstance
  exact Algebra.Etale.of_formallyUnramified_of_flat
end GlobalTheory.PurityDisc
