-- Prove2me | solution 2 for GlobalTheory.FieldBC.deriv_eq_zero_of_closure
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T23:25:09.497995+00:00
-- url     : https://prove2.me/submissions/29c610e4-072e-402a-bb92-c8d7ccfc07df

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RigidForFan
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_94.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSpecVectorFieldOfDualNumberSection
import Definitions.hex_8c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVectorFieldAffineOpenTransport
import Definitions.hex_17.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDerivationFibreProductAffineCompatibleStatement
import Definitions.hex_c4.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreProductAffineOpenClosureLegsEqTopStatement
import Definitions.hex_3a.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorFieldsEqOnSubopensOfEqAffineStatement
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVectorFieldGluedOpenCoverStatement
import Definitions.hex_27.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVectorFieldPullbackBaseChangeDerivation
import Theorems.hex_1d.hex_5e.Thm_GlobalTheory_SS_OrdProd_InSpan_closure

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
noncomputable section
open GlobalTheory GlobalTheory.FieldBC
theorem _root_.solution {B : Type} [CommRing B] (Δ : Derivation ℤ B B) (S : Set B)
    (hS : Subring.closure S = ⊤) (h : ∀ x ∈ S, Δ x = 0) (x : B) : Δ x = 0 := by
  have hx : x ∈ Subring.closure S := hS ▸ Subring.mem_top x
  induction hx using Subring.closure_induction with
  | mem y hy => exact h y hy
  | zero => exact map_zero Δ
  | one => exact Δ.map_one_eq_zero
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | neg a _ ha => rw [map_neg, ha, neg_zero]
  | mul a b _ _ ha hb => rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
