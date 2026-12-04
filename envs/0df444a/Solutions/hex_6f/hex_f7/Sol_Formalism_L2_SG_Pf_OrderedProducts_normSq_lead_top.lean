-- Prove2me | solution 1 for Formalism.L2.SG.Pf.OrderedProducts.normSq_lead_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:25:02.794263+00:00
-- url     : https://prove2.me/submissions/3cfeaa8f-fc43-4b93-99bd-7a70ce717b2e

import Definitions.hex_63.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RowsConc
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_cc.hex_10.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ThmBUse
import Definitions.hex_ce.hex_82.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ThmBTies
import Theorems.hex_3e.hex_df.Thm_Formalism_L2_SG_Pf_OrderedProducts_fin_prod_list
import Theorems.hex_ca.hex_97.Thm_Formalism_L2_SG_Pf_OrderedProducts_blocksFun_toComp
import Theorems.hex_6f.hex_8a.Thm_Formalism_HermitianLatticeCounting_Final_ExpansionTerms_e4aValue
import Theorems.hex_b7.hex_73.Thm_Formalism_MainNotions_BesselShellMomentBounds_leadMinorK_eq
import Theorems.hex_a0.hex_c4.Thm_Formalism_MainNotions_BesselShellMomentBounds_ptMat_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.OrderedProducts
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.BesselShellMomentBounds Formalism.L2.SG.RowsConc Formalism.FourierDecayAlt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf.OrderedProducts
theorem _root_.solution {r : ℕ} (p : Point ℂ (r + 1)) :
    Complex.normSq (leadMinor (ptMat p) (r + 1) le_rfl) = pW p.1 := by
  have e1 : leadMinor (ptMat p) (r + 1) le_rfl = Formalism.HermitianLatticeCounting.ExpansionTerms.leadingPrincipalMinor (Formalism.HermitianLatticeCounting.ExpansionTerms.blockAntidiagonalMatrix (toComp p) (toT p)) (r + 1) := by
    rw [← ptMat_eq]; exact leadMinorK_eq _ _ _
  have v := Formalism.HermitianLatticeCounting.Final.ExpansionTerms.e4aValue ℂ (r + 1) (toComp p) (toT p) (toComp p).length
  rw [(toComp p).sizeUpTo_length] at v
  rw [e1, v, map_prod, Finset.filter_true_of_mem (fun a _ => a.2)]
  have h : ∀ a : Fin (toComp p).length, Complex.normSq ((-1) ^ ((toComp p).blocksFun a).choose 2 * toT p a ^ (toComp p).blocksFun a) =
      ‖(p.1[(a : ℕ)]'(lt_of_lt_of_eq a.2 (toComp_length p))).1‖ ^ (2 * (p.1[(a : ℕ)]'(lt_of_lt_of_eq a.2 (toComp_length p))).2) := by
    intro a
    rw [map_mul, map_pow, map_pow, Complex.normSq_neg, Complex.normSq_one, one_pow, one_mul,
      Complex.normSq_eq_norm_sq, ← pow_mul]
    rw [blocksFun_toComp]
    rfl
  rw [Finset.prod_congr rfl fun a _ => h a, pW, ← fin_prod_list]
  exact Fintype.prod_equiv (finCongr (toComp_length p)) _ _ fun a => rfl
end Formalism.L2.SG.Pf.OrderedProducts
