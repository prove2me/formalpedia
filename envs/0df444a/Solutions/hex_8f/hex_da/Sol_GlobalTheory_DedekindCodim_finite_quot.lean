-- Prove2me | solution 1 for GlobalTheory.DedekindCodim.finite_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:10:22.766611+00:00
-- url     : https://prove2.me/submissions/a628f226-afb1-46e5-a75d-9b3d192de09d

import Mathlib
import Definitions.hex_83.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DedekindFiniteTypeIdealCodimension
import Theorems.hex_0c.hex_e4.Thm_GlobalTheory_DedekindCodim_rank_quot_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory
open GlobalTheory.DedekindCodim
variable {k A : Type} [Field k] [IsAlgClosed k] [CommRing A] [IsDedekindDomain A] [Algebra k A]
  [Algebra.FiniteType k A]
namespace GlobalTheory.DedekindCodim
theorem _root_.solution (I : Ideal A) (hI : I ≠ ⊥) : Module.Finite k (A ⧸ I) :=
  Module.rank_lt_aleph0_iff.1 (rank_quot_lt I hI)
end GlobalTheory.DedekindCodim
