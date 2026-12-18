-- Prove2me | solution 1 for GlobalTheory.HeatEx.exists_basic_heat_polyDefect
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T04:03:18.059019+00:00
-- url     : https://prove2.me/submissions/12208769-257d-4951-9c56-c2868a156d58

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_9e.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConnectionMatrixInvariantBasisStatement
import Definitions.hex_b3.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeightZeroCocycleEqLogDerivativeCombAddCobStatement
import Definitions.hex_d3.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorusInvariantHeatOperatorOfSymmetricRelatStatement
import Definitions.hex_f0.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolynomialDefectHeatOperatorMonomialStatement
import Definitions.hex_84.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorusInvariantHeatOperatorPolynomialDefect
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_6d.hex_96.Thm_GlobalTheory_CechPoset_hle
import Theorems.hex_9e.hex_8d.Thm_GlobalTheory_T_exists_connection_matrix_invariant_basis
import Theorems.hex_a3.hex_fb.Thm_GlobalTheory_T_exists_polynomial_defect_heatOperator_monomial
import Theorems.hex_08.hex_07.Thm_GlobalTheory_T_exists_torus_invariant_heat_operator_of_symmetric_relation
import Theorems.hex_34.hex_86.Thm_GlobalTheory_T_exists_weightZeroCocycle_eq_logDerivative_comb_add_coboundary
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.LogKSChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeatEx
namespace GlobalTheory.HeatEx
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R] [Algebra ℚ R] (Dd : DegData R (maximalIdeal R)) (O : Type) [CommRing O] [StarRing O] [Module O Dd.toPre.X] (oa : Dd.toPre.OAct O) (Y : Ray oa) (n : ℕ) (v : Module.Basis (Fin n) R (TanM (𝟙 (Sp R)) Y.H)) (dd : Fin n → Fld Y.H.left), (∀ a, IsInv Y.H (v a) (dd a)) → ∀ (m : ℕ) (t : Fin m → R) (gam : Fin m → LinearMap.BilinForm ℤ Dd.toPre.X), IsMonomial Dd.toPre t gam → (∀ i, t i ≠ 0) → ∀ D : Derivation ℤ R R, (∀ i, D (t i) ∈ Ideal.span {t i}) → ∃ (h : Heat Y.H Y.q.left Dd.toPre.P.L dd ⇑D) (w : Dd.toPre.X → Dd.toPre.X →+ R) (π π' : Dd.toPre.X → R), IsBasic Y h ∧ HasDefect Y h (fun (k : ℕ) mu α => 2 * (k : R) * w mu α + 2 * (k : R) ^ 2 * π mu + 2 * (k : R) * π' mu) := by
  intro R _ _ _ _ _ _ Dd O _ _ _ oa Y n v dd hdd m t gam hmon ht D hD
  obtain ⟨Θ, J, V, j, d, hs, hc, hle, hl, hw, hks⟩ := GlobalTheory.T.exists_connection_matrix_invariant_basis R Dd O oa Y n v dd hdd D
  obtain ⟨h, hb⟩ := GlobalTheory.T.exists_torus_invariant_heat_operator_of_symmetric_relation R Dd O oa Y n v dd hdd D Θ J V j d hs hc hle hl hw hks
    (GlobalTheory.T.exists_weightZeroCocycle_eq_logDerivative_comb_add_coboundary R Dd O oa Y n v dd hdd J V j hc hle)
  obtain ⟨w, π, π', hdef⟩ := GlobalTheory.T.exists_polynomial_defect_heatOperator_monomial R Dd O oa Y n v dd hdd m t gam hmon ht D hD h hb
  exact ⟨h, w, π, π', hb, hdef⟩
end GlobalTheory.HeatEx
