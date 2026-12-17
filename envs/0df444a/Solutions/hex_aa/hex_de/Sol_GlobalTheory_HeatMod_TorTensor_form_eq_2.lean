-- Prove2me | solution 2 for GlobalTheory.HeatMod.TorTensor.form_eq
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T00:41:00.108479+00:00
-- url     : https://prove2.me/submissions/b82ce7dc-d01d-4e67-9376-d10f213a48e8

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_0c.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LeISupInfPreimage
import Definitions.hex_4c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorFieldZero
import Definitions.hex_93.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorusInvariantFieldConstCoeffsStatement
import Definitions.hex_01.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymmetricSecondOrderOperatorOfCharacterFor
import Theorems.hex_cf.hex_d2.Thm_GlobalTheory_Adelic_projSys_form_eq
import Theorems.hex_48.hex_c1.Thm_GlobalTheory_CuspBasis_form_eq
import Theorems.hex_cb.hex_9d.Thm_GlobalTheory_SharpWeil_form_eq
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.LogKSChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HeatMod GlobalTheory.HeatMod.TorTensor
theorem _root_.solution {R X : Type} [CommRing R] [AddCommGroup X] {κ : Type} [Fintype κ] (b : Module.Basis κ ℤ X)
    (w : X → X →+ R) (hw : ∀ mu mu' α, w (mu + mu') α = w mu α + w mu' α) (α : X) :
    ∑ s, ∑ t, w (b s) (b t) * ((b.repr α t : ℤ) : R) * ((b.repr α s : ℤ) : R) = w α α := by
  let W : X →+ X →+ R := AddMonoidHom.mk' w (fun a c => AddMonoidHom.ext (hw a c))
  have hW : ∀ x y, w x y = W x y := fun _ _ => rfl
  rw [hW α α]
  conv_rhs => rw [← b.sum_repr α]
  simp only [map_sum, map_zsmul, AddMonoidHom.finsetSum_apply, AddMonoidHom.coe_smul, Pi.smul_apply, zsmul_eq_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  rw [hW (b s) (b t)]
  try simp only [zsmul_eq_mul, smul_eq_mul]
  ring
