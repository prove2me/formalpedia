-- Prove2me | solution 3 for GlobalTheory.EtC.ConnectedGlobalSections.res_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:42:47.487858+00:00
-- url     : https://prove2.me/submissions/3a827bdb-a720-43aa-953b-a07fcc48d0ce

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d6.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyNegativeVanishingDegreeZeroStatement
import Definitions.hex_d1.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistSectionsLocallyGeneratedStatement
import Definitions.hex_34.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocallyIffAffineEtalePointCover
import Definitions.hex_f9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlue
import Definitions.hex_e9.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HZeroPullbackTwistBijective
import Theorems.hex_75.hex_c7.Thm_GlobalTheory_TwSec_res_nsmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.ConnectedGlobalSections
variable {q : ℕ} [NeZero q] {i : ℤ}
theorem solution {R : Type} [CommRing R] {F : Shv R} {V U : Scheme.{0}} (g : V ⟶ U) (n : ℕ) (t : Sec F U) :
    Sec.res g (n • t) = n • Sec.res g t := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Sec.res; first | rfl | omega | ring | norm_num | simp_all | grind)
