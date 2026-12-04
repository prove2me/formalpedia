-- Prove2me | solution 1 for Formalism.L2.GenusGluing.Gen.cayleyRational_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:10:16.097669+00:00
-- url     : https://prove2.me/submissions/4d0c301e-1afc-4fd6-9f1c-890a2aa8c38c

import Definitions.hex_68.hex_ad.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_FactsW
import Definitions.hex_36.hex_e8.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_IdempotentCalculationHolds
import Definitions.hex_b6.hex_3f.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_GlueSmulSame
import Definitions.hex_ed.hex_2b.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_Cayley
import Theorems.hex_79.hex_ce.Thm_Formalism_L2_GenusGluing_Gen_cay_cT_add
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GenusGluing Formalism.L2.GenusGluing.Gen
open NumberField IsDedekindDomain Matrix Formalism.L2.Col
open scoped TensorProduct
namespace Formalism.L2.GenusGluing.Gen
theorem _root_.solution : CayleyQ := by
  intro A _ σ _ n x hx P hP
  set X : Matrix (Fin n) (Fin n) A := x.val with hX
  set Xi : Matrix (Fin n) (Fin n) A := (x⁻¹).val with hXi
  set Pm : Matrix (Fin n) (Fin n) A := P.val with hPm
  set Pi : Matrix (Fin n) (Fin n) A := (P⁻¹).val with hPi
  have hxu : Formalism.UG.cT σ X * X = 1 := by
    have h : Formalism.UG.cT σ X * 1 * X = 1 := hx
    rwa [Matrix.mul_one] at h
  have hXX : X * Xi = 1 := by rw [hX, hXi, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hXiX : Xi * X = 1 := by rw [hX, hXi, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hPP : Pm * Pi = 1 := by rw [hPm, hPi, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hPiP : Pi * Pm = 1 := by rw [hPm, hPi, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hcX : Formalism.UG.cT σ X = Xi := by
    calc Formalism.UG.cT σ X = Formalism.UG.cT σ X * (X * Xi) := by rw [hXX, Matrix.mul_one]
      _ = (Formalism.UG.cT σ X * X) * Xi := by rw [Matrix.mul_assoc]
      _ = Xi := by rw [hxu, Matrix.one_mul]
  have hcP : Formalism.UG.cT σ Pm = Xi * Pm := by
    rw [hP, cay_cT_add, Formalism.UG.cT_one, hcX, Matrix.mul_add, Matrix.mul_one, hXiX, add_comm]
  have h3 : Formalism.UG.cT σ Pm * (Pi * X) = 1 := by
    rw [hcP, Matrix.mul_assoc, ← Matrix.mul_assoc Pm, hPP, Matrix.one_mul, hXiX]
  have key : Formalism.UG.cT σ Pi = Pi * X := by
    calc Formalism.UG.cT σ Pi = Formalism.UG.cT σ Pi * (Formalism.UG.cT σ Pm * (Pi * X)) := by rw [h3, Matrix.mul_one]
      _ = Formalism.UG.cT σ (Pm * Pi) * (Pi * X) := by rw [Formalism.UG.cT_mul, Matrix.mul_assoc]
      _ = Pi * X := by rw [hPP, Formalism.UG.cT_one, Matrix.one_mul]
  rw [key]
  calc Pi + Pi * X = Pi * (1 + X) := by rw [Matrix.mul_add, Matrix.mul_one]
    _ = 1 := by rw [← hP, hPiP]
end Formalism.L2.GenusGluing.Gen
