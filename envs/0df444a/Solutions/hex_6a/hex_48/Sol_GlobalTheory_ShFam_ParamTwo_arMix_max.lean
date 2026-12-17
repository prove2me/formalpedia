-- Prove2me | solution 1 for GlobalTheory.ShFam.ParamTwo.arMix_max
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:36:40.105792+00:00
-- url     : https://prove2.me/submissions/0cbc5321-f700-4c05-8903-939fd6ccbcae

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_2a.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticMixedVolumeParameterMaxTwo
import Theorems.hex_e0.hex_a7.Thm_GlobalTheory_ShFam_ParamTwo_numL_rename
import Theorems.hex_54.hex_79.Thm_GlobalTheory_ShFam_ParamTwo_numL_congr_supported
import Theorems.hex_f4.hex_cb.Thm_GlobalTheory_ShFam_ParamTwo_polar_map
import Theorems.hex_51.hex_56.Thm_GlobalTheory_ShFam_ParamTwo_support_sum
import Theorems.hex_ca.hex_bf.Thm_GlobalTheory_ShFam_ParamTwo_arTop_lift2
import Theorems.hex_4b.hex_2a.Thm_GlobalTheory_ShFam_ParamTwo_mixE_max
import Theorems.hex_d0.hex_ab.Thm_GlobalTheory_ShFam_ParamTwo_mixE_supported
import Theorems.hex_5c.hex_70.Thm_GlobalTheory_ShFam_ParamTwo_arMix_apply
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_f8.hex_f2.Thm_GlobalTheory_MatchCoord_mem_of_le
import Theorems.hex_b3.hex_5d.Thm_GlobalTheory_Published_ArCalc_arMix
import Theorems.hex_4e.hex_5e.Thm_GlobalTheory_Published_CycleHeights_arMix
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_a5.hex_a3.Thm_ReciprocityTheory_L2DbarEstimates_I_polar
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open MvPolynomial Formalism.BasicNotions.DV
open MvPolynomial Formalism.BasicNotions.DV
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.ParamTwo
open GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} (s : FinalTheorems S κ)
variable (fl : s.Flag) {C : CxSt D.what₂.LL} (hm : ∀ k, Mets (fl.C k) C)
namespace GlobalTheory.ShFam.ParamTwo
theorem _root_.solution (hR : ∀ k R, hm k (some (max R 2)) = hm k (some R)) (Sx : Finset ℕ) (R : ℝ) (p : ℕ) :
    (arIn s fl hm).arMix Sx (max R 2) p = (arIn s fl hm).arMix Sx R p := by
  refine LinearMap.ext fun Q => ?_
  rw [arMix_apply, arMix_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mixE_max, AlgHom.comp_apply, numL_rename]
  refine numL_congr_supported _ _ _ {w | HasPar R w} (fun M hM => ?_) _ (mixE_supported Sx R p Q)
  change polar (fun w => (adlOf (fl.C k) (hm k) w).arTop) (M.map (Finsupp.mapDomain.addMonoidHom lift2)) =
    polar (fun w => (adlOf (fl.C k) (hm k) w).arTop) M
  refine polar_map _ _ _ M fun T hT => ?_
  rw [Finsupp.mapDomain.addMonoidHom_apply]
  exact arTop_lift2 (fl.C k) (hm k) (hR k R)
    (support_sum _ T fun w hw => hM w (Multiset.mem_of_le hT hw))
end GlobalTheory.ShFam.ParamTwo
