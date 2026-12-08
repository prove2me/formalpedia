-- Prove2me | solution 2 for GlobalTheory.EtC.GalSec.ofHom_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:52:55.028621+00:00
-- url     : https://prove2.me/submissions/17d2c526-9e81-40d7-82a4-5bf73a18bbdb

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_4e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeSheafHomValueAtCechNerveSimplexBijectiveStatement
import Definitions.hex_67.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantApply
import Definitions.hex_cc.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisLocallyConstantTupleRingTensorPowerUniversStatement
import Definitions.hex_8a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecWidePushoutIsLimitWidePullbackStatement
import Definitions.hex_27.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecLocallyConstantStatement
import Definitions.hex_d5.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisActionFinitarySheafSectionLocallyConstantStatement
import Definitions.hex_43.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisDescentFreeSheafCechLevelSepClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open Simplicial
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.GalSec
theorem solution (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] :
    CommRingCat.ofHom (((1 : Ω ≃ₐ[K] Ω) : Ω ≃ₐ[K] Ω) : Ω →+* Ω) = 𝟙 (CommRingCat.of Ω) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold CommRingCat.of; first | rfl | simp_all | ring | omega | grind | aesop)
