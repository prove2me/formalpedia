-- Prove2me | solution 1 for GlobalTheory.SquareAgree.FinHeightBound.absFin_map_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T17:26:34.747212+00:00
-- url     : https://prove2.me/submissions/c315b562-7ec7-4440-bcbf-7e544cb64918

import Mathlib
import Definitions.hex_30.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaEqB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_b6.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FinprodFiniteHeightTransposeGramUnitaryLe
import Theorems.hex_1c.hex_7f.Thm_GlobalTheory_SquareAgree_FinHeightBound_sum_finCoord
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_c7.hex_9d.Thm_GlobalTheory_AdelicU_absFin_mul_le
import Theorems.hex_24.hex_51.Thm_GlobalTheory_AdelicU_absFin_sum_le
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm GlobalTheory.SquareAgree
noncomputable section
open GlobalTheory GlobalTheory.SquareAgree GlobalTheory.SquareAgree.FinHeightBound
open GlobalTheory.AdelicU
variable {D : D7}
namespace GlobalTheory.SquareAgree.FinHeightBound
theorem _root_.solution (v : HeightOneSpectrum (𝓞 D.host.F)) (y : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F ⊗[D.host.F] D.host.E) :
    absFin D.host.F v (Algebra.TensorProduct.map (evalV D.host.F v) (AlgHom.id D.host.F D.host.E) y) ≤
      cst D v * Finset.univ.sup fun k => ‖evalV D.host.F v (GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies.finCoord D y k)‖₊ := by
  conv_lhs => rw [← sum_finCoord y]
  rw [map_sum]
  refine absFin_sum_le _ v _ _ fun k _ => ?_
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  have e1 : evalV D.host.F v (GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies.finCoord D y k) ⊗ₜ[D.host.F] (Module.finBasis D.host.F D.host.E k) =
      (evalV D.host.F v (GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies.finCoord D y k) ⊗ₜ[D.host.F] (1 : D.host.E)) *
        ((1 : Fv D.host.F v) ⊗ₜ[D.host.F] (Module.finBasis D.host.F D.host.E k)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [e1]
  refine (absFin_mul_le _ v _ _).trans ?_
  rw [absFin_tmul_one, mul_comm]
  refine mul_le_mul' ?_ ?_
  · exact le_max_of_le_right (Finset.le_sup (f := fun k : Fin (Module.finrank D.host.F D.host.E) =>
      absFin D.host.F v ((1 : Fv D.host.F v) ⊗ₜ[D.host.F] (Module.finBasis D.host.F D.host.E k))) (Finset.mem_univ k))
  · exact Finset.le_sup (f := fun k => ‖evalV D.host.F v (GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies.finCoord D y k)‖₊) (Finset.mem_univ k)
end GlobalTheory.SquareAgree.FinHeightBound
