-- Prove2me | solution 2 for GlobalTheory.ShiftUnitPart.nonneg_shift
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T02:13:15.597483+00:00
-- url     : https://prove2.me/submissions/85d006ee-3870-4e1b-808b-b1f3578f7275

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RigidForFan
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_d9.hex_85.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullGenPf
import Definitions.hex_75.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecLinOfSecScal
import Definitions.hex_8c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentFormsSymmOfIsUnitTauOnToricChartStatement
import Definitions.hex_1e.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsShiftedSectionDivMonomialOverChart
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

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
open GlobalTheory GlobalTheory.ShiftUnitPart
open ReciprocityTheory.ChartRestriction.G.DVR
theorem _root_.solution {X : Type} [AddCommGroup X] (g : LinearMap.BilinForm ℤ X) (mu α : X) (hs : g mu α = g α mu)
    (hnn : ∀ y, 0 ≤ g y y) (n : ℕ) (hn : g mu mu = 2 * n) (e : ℕ) (he : (g mu α).natAbs ≤ e) :
    0 ≤ (e : ℤ) * n + g mu α := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · have h0 : g mu mu = 0 := by simpa using hn
    have key := hnn ((-(g α α + 1) * g mu α) • mu + α)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h0] at key
    have hc := hnn α
    have hb : g mu α = 0 := by
      by_contra hb
      have h1 : 0 < g mu α ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hb))
      rw [← hs] at key
      nlinarith
    simp [hb]
  · have h3 : (g mu α).natAbs ≤ e * n := le_trans he (Nat.le_mul_of_pos_right e hn0)
    have h2 : -(g mu α) ≤ ((e * n : ℕ) : ℤ) := by omega
    push_cast at h2; linarith
