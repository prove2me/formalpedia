-- Prove2me | solution 1 for GlobalTheory.isUnramifiedAt_of_ramificationIdx_eq_one_of_isSeparable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:49:38.566432+00:00
-- url     : https://prove2.me/submissions/8c0b2122-f3f2-4d03-a766-587c48a1a3e4

import Mathlib
import Definitions.hex_cd.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjoinRootXPowSubUniformizerIsDomainStatement
import Definitions.hex_c4.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjoinRootUniformiserIsDVRStatement
import Definitions.hex_8c.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisationDvrTensorSeparableFiniteStatement
import Definitions.hex_76.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbhyankarRamificationIdxEqOneStatement
import Definitions.hex_31.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbhyankarResidueFieldIsSeparableStatement
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbhyankarDvrOfIsSeparable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {R S : Type*} [CommRing R]
    [CommRing S] [Algebra R S] (p : Ideal R) [p.IsMaximal] (q : Ideal S) [q.IsMaximal]
    [q.LiesOver p] [Algebra.EssFiniteType R S] (h : q.ramificationIdx R = 1)
    (hs : Algebra.IsSeparable (R ⧸ p) (S ⧸ q)) :
    Algebra.IsUnramifiedAt R q := by
  rw [Ideal.ramificationIdx_eq p q, ENat.toNat_eq_iff_eq_natCast, Nat.cast_one,
    Module.length_eq_one_iff, isSimpleModule_iff_isCoatom, ← Ideal.isMaximal_def,
    IsLocalRing.isMaximal_iff] at h
  let Rp := Localization.AtPrime p
  let Sq := Localization.AtPrime q
  let := Localization.AtPrime.algebraOfLiesOver p q
  have := Algebra.EssFiniteType.of_comp R Rp Sq
  suffices Algebra.FormallyUnramified Rp Sq from Algebra.FormallyUnramified.comp R Rp Sq
  rw [Algebra.FormallyUnramified.iff_map_maximalIdeal_eq,
    ← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  have : Algebra.IsSeparable p.ResidueField q.ResidueField := inferInstance
  exact ⟨this, h⟩
end GlobalTheory
