-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AlTieFD.typed_generator_product
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:03:29.766837+00:00
-- url     : https://prove2.me/submissions/8adf0da9-57e2-4fa8-9f27-cc4f33423c92

import Mathlib
import Definitions.hex_b9.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTiePl
import Definitions.hex_50.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcArith
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_e7.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TypedLoc
import Definitions.hex_02.hex_bd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_FieldDictionaryHolds
import Definitions.hex_b3.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeadingMinorIntegrality
import Definitions.hex_59.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTieFD
import Theorems.hex_2c.hex_91.Thm_Formalism_L2_SG_Pf_AlTieFD_finrank_eq
import Theorems.hex_17.hex_52.Thm_Formalism_L2_SG_Pf_AlTieFD_not_both
import Theorems.hex_62.hex_89.Thm_Formalism_L2_SG_Pf_AlTieFD_card_over
import Theorems.hex_48.hex_e6.Thm_Formalism_FourierDecayAlt_P_S6x5_finrank_eq
import Theorems.hex_25.hex_bf.Thm_Formalism_HermitianLattices_Ext_L3_HU_IsUnif0_ne_zero
import Theorems.hex_ff.hex_a9.Thm_Formalism_L2_SG_Pf_LocCP_not_both
import Theorems.hex_0d.hex_6a.Thm_Formalism_L2_SG_TypedSets_finite_over
import Theorems.hex_fe.hex_69.Thm_Formalism_L2_SG_TypedSets_mem_typSet
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_c4.hex_e4.Thm_UpperTheory_Reformulated_B_Qf52_not_both


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AlTieFD
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets
  Formalism.L2.SG.Pf.AlTie
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (u u' : D.what₂.Word)
namespace Formalism.L2.SG.Pf.AlTieFD
theorem _root_.solution : TypedGeneratorProduct X := by
  unfold TypedGeneratorProduct
  have hg0 := (D.host.g_prime 0).ne_zero
  have hg1 := (D.host.g_prime 1).ne_zero
  have hA0 := finite_over X.B.I.F (D.host.g 0) hg0
  have hA1 := finite_over X.B.I.F (D.host.g 1) hg1
  have hT : typSet X.B.I.F (D.host.g 0) (D.host.g 1) = hA0.toFinset ∪ hA1.toFinset := by
    ext v
    rw [mem_typSet _ _ _ hg0 hg1, Finset.mem_union, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
    rfl
  have hdisj : Disjoint hA0.toFinset hA1.toFinset :=
    Finset.disjoint_left.2 fun v h0 h1 =>
      not_both X v (hA0.mem_toFinset.1 h0) (hA1.mem_toFinset.1 h1)
  have hc0 : hA0.toFinset.card = Module.finrank ℚ D.host.F := by
    rw [← Set.ncard_eq_toFinset_card _ hA0, card_over X 0, finrank_eq X]
  have hc1 : hA1.toFinset.card = Module.finrank ℚ D.host.F := by
    rw [← Set.ncard_eq_toFinset_card _ hA1, card_over X 1, finrank_eq X]
  have hg0v : ∀ v ∈ hA0.toFinset, (gAt X v : ℝ) = (D.host.g 0 : ℝ) := by
    intro v hv
    rw [gAt, if_pos (show ((D.host.g 0 : ℕ) : 𝓞 X.B.I.F) ∈ v.asIdeal from hA0.mem_toFinset.1 hv)]
  have hg1v : ∀ v ∈ hA1.toFinset, (gAt X v : ℝ) = (D.host.g 1 : ℝ) := by
    intro v hv
    have h1 : ((D.host.g 1 : ℕ) : 𝓞 X.B.I.F) ∈ v.asIdeal := hA1.mem_toFinset.1 hv
    rw [gAt, if_neg (fun h0 => not_both X v h0 h1)]
  show ∏ p : ↥(typSet X.B.I.F (D.host.g 0) (D.host.g 1)), (gAt X p.1 : ℝ) = _
  rw [Finset.prod_coe_sort (typSet X.B.I.F (D.host.g 0) (D.host.g 1)) (fun v => (gAt X v : ℝ)), hT,
    Finset.prod_union hdisj, Finset.prod_congr rfl hg0v, Finset.prod_congr rfl hg1v, Finset.prod_const,
    Finset.prod_const, hc0, hc1, ← mul_pow]
  unfold Lat.gS
  push_cast
  rfl
end Formalism.L2.SG.Pf.AlTieFD
