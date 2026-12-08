-- Prove2me | solution 2 for Formalism.MainNotions.G.CmpJ.oneChart_lev
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:49:39.733174+00:00
-- url     : https://prove2.me/submissions/b7881f1c-db11-403d-aa6c-ce429b9c9cef

import Definitions.hex_d1.hex_bf.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_StepIn
import Definitions.hex_3b.hex_65.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ExistsPrimeToLe
import Definitions.hex_0b.hex_b5.Def_Formalism_LocalToGlobal_HermitianForms_TiedSym
import Definitions.hex_e1.hex_aa.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsIdealDenominator
import Definitions.hex_b5.hex_6f.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_OneChartLev
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u : D.what₂.Word} {eV : (D.mem u).A.vT ≃ PlT D u} {i : ℕ} {hi : i ≤ D.R.m} {K : ClsTied u i hi}
theorem solution (K : ClsTied u i hi) (β : Unit) : (oneChart K β).lev = K.lev := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold oneChart; try unfold lev; try unfold K.lev; first | rfl | ring | abel | norm_num | simp_all | grind)
