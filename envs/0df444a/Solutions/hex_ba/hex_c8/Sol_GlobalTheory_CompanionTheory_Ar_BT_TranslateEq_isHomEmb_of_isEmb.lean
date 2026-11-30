-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.TranslateEq.isHomEmb_of_isEmb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:53:29.243269+00:00
-- url     : https://prove2.me/submissions/0adf027e-b82c-41e2-bb5c-ac801be2c63c

import Mathlib
import Definitions.hex_96.hex_56.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NonemptyEquivOfCardHom
import Definitions.hex_b7.hex_3f.Def_Development_AutomorphicSpectrum_ParallelStatements_ParallelGeometry_TensorOrderReduction
import Definitions.hex_9f.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharacterSectionMultiplicative
import Definitions.hex_c5.hex_37.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderValueEval
import Definitions.hex_7a.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusPointOverFractionField
import Definitions.hex_5f.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsTensorOrderOfCover
import Theorems.hex_81.hex_d6.Thm_GlobalTheory_CompanionTheory_Ar_BT_TranslateEq_valAt_top
import Theorems.hex_06.hex_1a.Thm_GlobalTheory_CompanionTheory_Ar_BT_TranslateEq_sec_prod_zero
import Theorems.hex_42.hex_3a.Thm_GlobalTheory_CompanionTheory_Ar_BT_TranslateEq_valAt_pullSec
import Theorems.hex_83.hex_c2.Thm_GlobalTheory_CompanionTheory_Ar_BT_TranslateEq_hasValues_pullSec
import Theorems.hex_1d.hex_ce.Thm_GlobalTheory_CompanionTheory_Ar_BT_CharMul_appTop_pt
import Theorems.hex_c9.hex_a5.Thm_GlobalTheory_CompanionTheory_Ar_BT_CharMul_pull
import Theorems.hex_fd.hex_fe.Thm_GlobalTheory_CompanionTheory_Ar_BT_CharMul_sec_prod_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.TranslateEq
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.TensorOrderReduction
open scoped TensorProduct
variable {R : Type} [CommRing R] [IsDomain R] {T : Type} [CommGroup T]
namespace GlobalTheory.CompanionTheory.Ar.BT.TranslateEq
theorem _root_.solution [Finite T] (Γ : QFGroup R T) (A : Subalgebra R (T → R))
    (j : Γ.G.left ⟶ Spec (CommRingCat.of A)) (hj : Γ.IsEmb A j) : IsHomEmb Γ A j := by
  intro B _ β y z f m a b hf
  have univ : (fst Γ.G Γ.G * snd Γ.G Γ.G).left.appTop (pullSec j f) =
      ∑ k, (fst Γ.G Γ.G).left.appTop (pullSec j (a k)) * (snd Γ.G Γ.G).left.appTop (pullSec j (b k)) := by
    rw [← sub_eq_zero]
    refine sec_prod_zero Γ _ fun s t => ?_
    rw [map_sub, map_sum, CharMul.pull, comp_mul, lift_fst, lift_snd, ← map_mul,
      CharMul.appTop_pt Γ _ _ (hasValues_pullSec Γ hj f), hf, map_sum, map_sum, sub_eq_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_mul, map_mul, CharMul.pull, CharMul.pull, lift_fst, lift_snd,
      CharMul.appTop_pt Γ _ _ (hasValues_pullSec Γ hj (a k)), CharMul.appTop_pt Γ _ _ (hasValues_pullSec Γ hj (b k))]
  have h := congrArg (lift y z).left.appTop univ
  rw [CharMul.pull, comp_mul, lift_fst, lift_snd, map_sum] at h
  rw [← valAt_pullSec, valAt_top]
  refine (congrArg (Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom h).trans ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← valAt_pullSec, ← valAt_pullSec, valAt_top, valAt_top, ← map_mul]
  congr 1
  rw [map_mul, CharMul.pull, CharMul.pull, lift_fst, lift_snd]
end GlobalTheory.CompanionTheory.Ar.BT.TranslateEq
