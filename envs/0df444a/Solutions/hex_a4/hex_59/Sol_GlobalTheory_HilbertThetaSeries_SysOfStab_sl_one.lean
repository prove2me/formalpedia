-- Prove2me | solution 1 for GlobalTheory.HilbertThetaSeries.SysOfStab.sl_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T17:50:52.970587+00:00
-- url     : https://prove2.me/submissions/8843c001-818b-4bb5-a6ef-28d3c83fc8c0

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_29.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_HilbertSlashUnnormalizedConstMul
import Definitions.hex_ea.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_HilbertHolomorphicUnnormalizedSlashOfPos
import Definitions.hex_53.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_HilbertModerateGrowthUnnormalizedSlash
import Definitions.hex_b8.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_FormSystemOfFinitelyManyStabilizerForms
import Theorems.hex_16.hex_72.Thm_GlobalTheory_HilbertThetaSeries_SysOfStab_pos_iff
import Theorems.hex_9c.hex_64.Thm_GlobalTheory_HilbertThetaSeries_SysOfStab_tp_one
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_df.hex_42.Thm_GlobalTheory_FlagBundle_Mat_map_one
import Theorems.hex_fc.hex_0d.Thm_GlobalTheory_HilbertThetaSeries_SlashCocycle_slash_cocycle
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.SysOfStab
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
namespace GlobalTheory.HilbertThetaSeries.SysOfStab
theorem _root_.solution (k : ℕ) (f : Hn F → ℂ) : sl k (toInf (1 : GL (Fin 2) F)) f = f := by
  have h := (pos_iff (1 : GL (Fin 2) F)).2 tp_one
  rw [map_one]
  exact (SlashCocycle.slash_cocycle F k _ _ f h h).2.2.2.2.2
end GlobalTheory.HilbertThetaSeries.SysOfStab
