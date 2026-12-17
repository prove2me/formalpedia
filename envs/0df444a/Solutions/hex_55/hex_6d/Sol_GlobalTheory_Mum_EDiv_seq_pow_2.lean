-- Prove2me | solution 2 for GlobalTheory.Mum.EDiv.seq_pow
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T00:38:12.199382+00:00
-- url     : https://prove2.me/submissions/3d18019e-b691-4583-97b1-da2eb1a688e1

import Mathlib
import Definitions.hex_36.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OfFactorE
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_fe.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GtPtAct
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Definitions.hex_2f.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LamValTauAdd
import Definitions.hex_46.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleIsoOriginOneOfGenericOriginDomain
import Definitions.hex_03.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleIsoGenericOriginOneTautologicalBase
import Definitions.hex_16.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PulledBackPeriodConstantsMultiplicative
import Definitions.hex_9a.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFramesOnUniformisedModelFibre
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_8d.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticePointNthMultipleGaloisFixedPoint
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.TChart GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.EDiv
open GlobalTheory.TorusExt ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] gtGroup
theorem _root_.solution {U : Type} [CommGroup U] (A L W P c c' c₀ : ℕ → U)
    (hA : ∀ i, A (i + 1) * c' i = A i * A 1) (hL : ∀ i, L (i + 1) * c i = c' i * L i * L 1)
    (hW : ∀ i, W (i + 1) * c i = c₀ i * W i * W 1) (hP : ∀ i, P (i + 1) * c₀ i = P i * P 1) (n : ℕ) :
    A n * L n * (W n * P n)⁻¹ = (A 1 * L 1 * (W 1 * P 1)⁻¹) ^ n := by
  have step : ∀ i, A (i+1) * L (i+1) * (W (i+1) * P (i+1))⁻¹ =
      A i * L i * (W i * P i)⁻¹ * (A 1 * L 1 * (W 1 * P 1)⁻¹) := by
    intro i
    rw [eq_mul_inv_of_mul_eq (hA i), eq_mul_inv_of_mul_eq (hL i), eq_mul_inv_of_mul_eq (hW i),
      eq_mul_inv_of_mul_eq (hP i)]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  have h0 : A 0 * L 0 * (W 0 * P 0)⁻¹ = 1 := by
    have e1 := hA 0
    have e2 := hL 0
    have e3 := hW 0
    have e4 := hP 0
    simp only [zero_add] at e1 e2 e3 e4
    have a0 : c' 0 = A 0 := by rw [_root_.mul_comm (A 0)] at e1; exact _root_.mul_left_cancel e1
    have p0 : c₀ 0 = P 0 := by rw [_root_.mul_comm (P 0)] at e4; exact _root_.mul_left_cancel e4
    rw [a0] at e2
    rw [p0] at e3
    have c1 : c 0 = A 0 * L 0 := by rw [_root_.mul_comm (A 0 * L 0)] at e2; exact _root_.mul_left_cancel e2
    have c2 : c 0 = P 0 * W 0 := by rw [_root_.mul_comm (P 0 * W 0)] at e3; exact _root_.mul_left_cancel e3
    rw [mul_inv_eq_one, ← c1, c2, _root_.mul_comm]
  induction n with
  | zero => rw [h0, pow_zero]
  | succ k ih => rw [step, ih, pow_succ]
