-- Prove2me | solution 1 for GlobalTheory.HeatLoc.symb_eq
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T23:40:16.434704+00:00
-- url     : https://prove2.me/submissions/585a1f2b-e343-4055-9c42-8ffb8dd3a7d6

import Mathlib
import Definitions.hex_23.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResV
import Definitions.hex_d1.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusInvariantHeatOperatorPreservesWeight
import Definitions.hex_7a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfForallField
import Definitions.hex_da.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointValueEqQuotientSectionByPowerAtFieldStatement
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_85.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeatSymbolRegularOnSectionNonvanishingLocus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.RigChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeatLoc
variable {F : Type} [Field F]
theorem _root_.solution {n : ℕ} (δ : Fin n → Derivation ℤ F F) (δ₀ : Derivation ℤ F F) (Λ : Matrix (Fin n) (Fin n) F)
    (x y β : F) (hβ : β ≠ 0) (k m : ℕ) :
    ((k * (m + 1) : ℕ) : F) * (x * β ^ (m + 1)) * (x * β ^ (m + 1) * δ₀ (y * β ^ (m + 1)) - y * β ^ (m + 1) * δ₀ (x * β ^ (m + 1))) -
      ∑ a, ∑ e, Λ a e * δ a (x * β ^ (m + 1)) *
        (x * β ^ (m + 1) * δ e (y * β ^ (m + 1)) - y * β ^ (m + 1) * δ e (x * β ^ (m + 1))) =
    β ^ (3 * (m + 1)) * (((k * (m + 1) : ℕ) : F) * x * (x * δ₀ y - y * δ₀ x) -
      ∑ a, ∑ e, Λ a e * (δ a x + ((m + 1 : ℕ) : F) * x * (δ a β / β)) * (x * δ e y - y * δ e x)) := by
  have hB : ∀ d : Derivation ℤ F F, d (β ^ (m+1)) = β ^ (m+1) * (((m+1 : ℕ) : F) * (d β / β)) := by
    intro d; rw [Derivation.leibniz_pow]; simp only [nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel]; field_simp; ring
  have hbr : ∀ d : Derivation ℤ F F, ∀ u w : F, u * β^(m+1) * d (w * β^(m+1)) - w * β^(m+1) * d (u * β^(m+1)) = β^(2*(m+1)) * (u * d w - w * d u) := by
    intro d u w; simp only [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]; ring
  have hx : ∀ d : Derivation ℤ F F, d (x * β^(m+1)) = β^(m+1) * (d x + ((m+1:ℕ):F) * x * (d β / β)) := by
    intro d; rw [Derivation.leibniz, hB, smul_eq_mul, smul_eq_mul]; ring
  simp only [hbr]
  simp only [hx]
  conv_rhs => rw [_root_.mul_sub, Finset.mul_sum]
  congr 1
  · ring
  · refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    ring
