-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.gIdx_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:04:24.433902+00:00
-- url     : https://prove2.me/submissions/e512f842-8bc9-4826-9f02-c38d4f266e0c

import Mathlib
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_b2.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_SemilocalProjection_HidaSetting
import Definitions.hex_8c.hex_b9.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ExistsIntSmulIsAdicIntegralInTensorBasis
import Definitions.hex_07.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PlaceEqOneOfNotMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField Matrix IsDedekindDomain
namespace GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
section Index
variable {W : Type} [AddCommGroup W]
private theorem gIdx_eq_lemma {X Y D : AddSubgroup W} (hD : D ≤ X ⊓ Y) (hX : D.relIndex X ≠ 0)
    (hY : D.relIndex Y ≠ 0) :
    gIdx X Y = Real.log (D.relIndex X : ℝ) - Real.log (D.relIndex Y : ℝ) := by
  have e1 : D.relIndex X = D.relIndex (X ⊓ Y) * Y.relIndex X := by
    rw [← AddSubgroup.inf_relIndex_left X Y, AddSubgroup.relIndex_mul_relIndex _ _ _ hD inf_le_left]
  have e2 : D.relIndex Y = D.relIndex (X ⊓ Y) * X.relIndex Y := by
    rw [← AddSubgroup.inf_relIndex_right X Y, AddSubgroup.relIndex_mul_relIndex _ _ _ hD inf_le_right]
  have hd : D.relIndex (X ⊓ Y) ≠ 0 := by
    intro h
    rw [e1, h, zero_mul] at hX
    exact hX rfl
  have h1 : Y.relIndex X ≠ 0 := by
    intro h
    rw [e1, h, mul_zero] at hX
    exact hX rfl
  have h2 : X.relIndex Y ≠ 0 := by
    intro h
    rw [e2, h, mul_zero] at hY
    exact hY rfl
  rw [gIdx, e1, e2]
  push_cast
  rw [Real.log_mul (by exact_mod_cast hd) (by exact_mod_cast h1),
    Real.log_mul (by exact_mod_cast hd) (by exact_mod_cast h2)]
  ring
end Index
variable {L : Type} [Field L] [NumberField L]
variable {n : ℕ}
end GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
end

set_option autoImplicit false
open NumberField Matrix IsDedekindDomain
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
variable {W : Type} [AddCommGroup W]
namespace GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
theorem _root_.solution {A B C : AddSubgroup W} (hAB : A.relIndex B ≠ 0) (hBA : B.relIndex A ≠ 0)
    (hBC : B.relIndex C ≠ 0) (hCB : C.relIndex B ≠ 0) : gIdx A C = gIdx A B + gIdx B C := by
  have hCA : C.relIndex A ≠ 0 := AddSubgroup.relIndex_ne_zero_trans hCB hBA
  have hAC : A.relIndex C ≠ 0 := AddSubgroup.relIndex_ne_zero_trans hAB hBC
  have hA : (A ⊓ B ⊓ C).relIndex A ≠ 0 :=
    AddSubgroup.relIndex_inf_ne_zero (AddSubgroup.relIndex_inf_ne_zero (by simp) hBA) hCA
  have hB : (A ⊓ B ⊓ C).relIndex B ≠ 0 :=
    AddSubgroup.relIndex_inf_ne_zero (AddSubgroup.relIndex_inf_ne_zero hAB (by simp)) hCB
  have hC : (A ⊓ B ⊓ C).relIndex C ≠ 0 :=
    AddSubgroup.relIndex_inf_ne_zero (AddSubgroup.relIndex_inf_ne_zero hAC hBC) (by simp)
  rw [gIdx_eq_lemma (le_inf (inf_le_left.trans inf_le_left) inf_le_right) hA hC,
    gIdx_eq_lemma (inf_le_left : A ⊓ B ⊓ C ≤ A ⊓ B) hA hB,
    gIdx_eq_lemma (le_inf (inf_le_left.trans inf_le_right) inf_le_right) hB hC]
  ring
end GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
