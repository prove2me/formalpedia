-- Prove2me | solution 2 for UpperTheory.N.TwistK.tbe_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:24:53.850488+00:00
-- url     : https://prove2.me/submissions/d14b5f4a-87da-473a-84cc-f8170088f930

import Mathlib
import Definitions.hex_cd.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeightGoodReductionAtPrime
import Definitions.hex_50.hex_a8.Def_Development_AutomorphicArithmetic_ResidueCharacters_TwistDef
import Definitions.hex_e0.hex_73.Def_Development_AutomorphicArithmetic_ResidueCharacters_TwistK
import Theorems.hex_a2.hex_5a.Thm_UpperTheory_N_TwistK_tbe_of
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_79.hex_02.Thm_GlobalTheory_CocycleCount_cocycles_finite_ncard_le
import Theorems.hex_87.hex_df.Thm_GlobalTheory_Cyc_exists_mem_GK_chi_pow_ne_one
import Theorems.hex_6d.hex_25.Thm_GlobalTheory_LocalIntegers_good_integers
import Theorems.hex_06.hex_de.Thm_GlobalTheory_TwistTors_exists_unr
import Theorems.hex_34.hex_37.Thm_GlobalTheory_TwistTors_tbe_of
import Theorems.hex_8c.hex_95.Thm_GlobalTheory_exists_topologicalClosure_zpowers_sup_inertia


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc TensorProduct GlobalTheory.TwistTors
open UpperTheory UpperTheory.N UpperTheory.N.TwistK
namespace UpperTheory.N.TwistK
theorem _root_.solution (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (hA : admitted D HW F) (hB : Conclusion5 D)
    (l : ℕ) [Fact l.Prime] (K LL : FinExt l) : TBe ((D.loc l).PD K) ↥LL.1 ↥(OL LL) (IK K) := by
  obtain ⟨-, hA2, -, hA4, hA5, -, hA7, -, -⟩ := hA
  obtain ⟨hO, hfin⟩ := GlobalTheory.LocalIntegers.good_integers l LL
  haveI := K.2
  haveI hc : CompactSpace ↥(GK K) :=
    isCompact_iff_compactSpace.1 (IntermediateField.fixingSubgroup_isClosed K.1).isCompact
  obtain ⟨φ, hφ⟩ := GlobalTheory.exists_topologicalClosure_zpowers_sup_inertia l K
  obtain ⟨δ, hδ, hδI, hδ0⟩ := exists_unr D l K LL
  have hp : ((D.loc l).PD K).p = l := (D.loc l).PD_p K
  have hl0 : ((l : ℕ) : ↥(OL LL)) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  haveI : IsTopologicalRing ↥LL.1 := hO.2.2.2.1
  refine tbe_of _ _ hO ?_ ?_ (hA5 l K) (hA7 l K) (hB l K).2.1 ?_ ?_ φ hφ δ hδ hδI hδ0
  · rw [hp]; exact hfin
  · rw [hp]; exact hl0
  · rw [hp]; exact GlobalTheory.CocycleCount.cocycles_finite_ncard_le hA2 hA4 l K
  · intro e he
    obtain ⟨g, hg, hg1⟩ := GlobalTheory.Cyc.exists_mem_GK_chi_pow_ne_one l (D.loc l).χQ (D.loc l).χQ_cyc K e he
    refine ⟨⟨g, hg⟩, ?_⟩
    rw [(D.loc l).PD_χ K ⟨g, hg⟩]
    exact hg1
end UpperTheory.N.TwistK
