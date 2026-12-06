-- Prove2me | solution 1 for GlobalTheory.SkewDetParity.parity_at
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:41:37.944803+00:00
-- url     : https://prove2.me/submissions/95e8ffed-e0cb-4994-8d5b-73de295d928d

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_be.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweDualityGL_c4f3064dc8a43034
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_56.hex_8a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ComplementaryThetaInert_f980e4d7288fd492
import Definitions.hex_24.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianFormFiniteZerosOnLineCmExt
import Definitions.hex_02.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationAlgHomEqOfInertPrimeStatement
import Definitions.hex_56.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationAlgebraMapEqOfInertPlaceStatement
import Definitions.hex_2a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInverseDifferentMaxValuationStatement
import Definitions.hex_a6.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalBasisAtPrimeOfIsLatticeStatement
import Definitions.hex_23.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegerDenominatorNotMemOfValuationLeOneStatement
import Definitions.hex_7f.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonDenominatorConjLocalCoordsLatticeStatement
import Definitions.hex_7f.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLatticeInverseGramLocalBasisIntegralStatement
import Definitions.hex_75.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianDetEqUnitMulNormAtInert
import Theorems.hex_a0.hex_0e.Thm_GlobalTheory_SkewDetParity_dual_bound
import Theorems.hex_4c.hex_63.Thm_GlobalTheory_SkewDetParity_exists_common_den
import Theorems.hex_41.hex_a3.Thm_GlobalTheory_SkewDetParity_exists_den
import Theorems.hex_b9.hex_15.Thm_GlobalTheory_SkewDetParity_exists_local_basis
import Theorems.hex_bb.hex_52.Thm_GlobalTheory_SkewDetParity_exists_max_dual
import Theorems.hex_85.hex_5d.Thm_GlobalTheory_SkewDetParity_form_cols
import Theorems.hex_49.hex_91.Thm_GlobalTheory_SkewDetParity_val_det_le
import Theorems.hex_65.hex_23.Thm_GlobalTheory_SkewDetParity_val_sigma
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.SkewDetParity
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution (σ : E →ₐ[F] E) (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 E))
    (hin : Formalism.UG.IsInertAt F E v w) (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (L : Submodule (𝓞 E) (Fin n → E))
    (hL : L.IsLattice E)
    (hdual : ∀ y, y ∈ L ↔ ∀ x ∈ L, ∀ o : 𝓞 E, IsIntegral ℤ (Algebra.trace ℚ E (o * form σ J y x)))
    (hn : Even n) (hJ : J.det ≠ 0) : ∃ a : E, a ≠ 0 ∧ w.valuation E J.det = w.valuation E a ^ 2 := by
  obtain ⟨e, he0, heD, hemax⟩ := exists_max_dual w
  obtain ⟨X, hXu, hXL, hXc⟩ := exists_local_basis w n L hL
  obtain ⟨s, hs, hsr⟩ := exists_common_den σ w (val_sigma σ v w hin) (exists_den w) n L hL.fg X hXc
  have hσdet : σ X.det = (X.map σ).det := by
    rw [AlgHom.map_det]; rfl
  have hdetG : (Xᵀ * J * X.map σ).det = X.det * J.det * σ X.det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hσdet]
  have hX0 : X.det ≠ 0 := hXu.ne_zero
  have hσX0 : σ X.det ≠ 0 := by
    intro h0; apply hX0; exact (map_eq_zero_iff σ σ.toRingHom.injective).1 h0
  have hG0 : (Xᵀ * J * X.map σ).det ≠ 0 := by
    rw [hdetG]; exact mul_ne_zero (mul_ne_zero hX0 hJ) hσX0
  have hGu : IsUnit (Xᵀ * J * X.map σ).det := isUnit_iff_ne_zero.2 hG0
  have hGij : ∀ i j, w.valuation E ((Xᵀ * J * X.map σ) i j) ≤ w.valuation E e := fun i j => by
    rw [form_cols]
    exact hemax _ fun o => (hdual _).1 (hXL i) _ (hXL j) o
  have hup := val_det_le w _ _ hGij
  have hinv := dual_bound σ n J L w hdual X hXu hGu hXc s hs hsr e heD
  have hlow := val_det_le w (e • (Xᵀ * J * X.map σ)⁻¹) 1 (fun i k => by
    simpa [Matrix.smul_apply] using hinv i k)
  rw [one_pow, Matrix.det_smul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Fintype.card_fin, map_mul,
    map_pow, map_inv₀] at hlow
  have hvG0 : w.valuation E (Xᵀ * J * X.map σ).det ≠ 0 := (Valuation.ne_zero_iff _).2 hG0
  have hlow' : w.valuation E e ^ n ≤ w.valuation E (Xᵀ * J * X.map σ).det := by
    first
      | rwa [mul_inv_le_iff₀ hvG0, one_mul] at hlow
      | rwa [mul_inv_le_iff₀ (zero_lt_iff.2 hvG0), one_mul] at hlow
  have hEq : w.valuation E (Xᵀ * J * X.map σ).det = w.valuation E e ^ n := le_antisymm hup hlow'
  rw [hdetG, map_mul, map_mul, val_sigma σ v w hin] at hEq
  obtain ⟨m, rfl⟩ := hn
  refine ⟨e ^ m / X.det, div_ne_zero (pow_ne_zero _ he0) hX0, ?_⟩
  have hvX0 : w.valuation E X.det ≠ 0 := (Valuation.ne_zero_iff _).2 hX0
  rw [map_div₀, map_pow, div_pow, ← pow_mul, mul_two, ← hEq]
  field_simp
