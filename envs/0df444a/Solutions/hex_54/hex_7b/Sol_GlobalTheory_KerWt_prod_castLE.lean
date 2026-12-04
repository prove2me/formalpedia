-- Prove2me | solution 1 for GlobalTheory.KerWt.prod_castLE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:19:22.277689+00:00
-- url     : https://prove2.me/submissions/1ff9e6e8-8d85-4f11-9b24-7a85fc2fb279

import Mathlib
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ee.hex_32.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_DualWeylPoint
import Definitions.hex_79.hex_7f.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_TensorBasis
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_ac.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ProdFinEqProdCastLE
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaDistributionUnfolded
import Theorems.hex_b7.hex_db.Thm_GlobalTheory_ProdFinCastLE_prod_fin_eq_prod_castLE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.KerWt
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Th1.H
open MvPolynomial Formalism.L2.DIV
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {a b n : ℕ}
namespace GlobalTheory.KerWt
theorem _root_.solution {M : Type} [CommMonoid M] (h : a ≤ b) (f : Fin b → M) (h0 : ∀ r : Fin b, a ≤ r.1 → f r = 1) :
    ∏ r, f r = ∏ r : Fin a, f (Fin.castLE h r) := by
  first
  | exact @_root_.GlobalTheory.ProdFinCastLE.prod_fin_eq_prod_castLE
  | exact _root_.GlobalTheory.ProdFinCastLE.prod_fin_eq_prod_castLE
  | (apply _root_.GlobalTheory.ProdFinCastLE.prod_fin_eq_prod_castLE <;> assumption)
  | (intros; apply _root_.GlobalTheory.ProdFinCastLE.prod_fin_eq_prod_castLE <;> assumption)
  | (intros; apply @_root_.GlobalTheory.ProdFinCastLE.prod_fin_eq_prod_castLE <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.ProdFinCastLE.prod_fin_eq_prod_castLE ..)
end GlobalTheory.KerWt
