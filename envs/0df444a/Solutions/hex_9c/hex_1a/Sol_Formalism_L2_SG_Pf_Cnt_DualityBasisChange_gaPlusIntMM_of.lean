-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.DualityBasisChange.gaPlusIntMM_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:19:29.89303+00:00
-- url     : https://prove2.me/submissions/08421850-fbe5-47ad-84df-5c9ff4b79ef3

import Mathlib
import Definitions.hex_db.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DensEqZeroOfNotMem
import Definitions.hex_ea.hex_1b.Def_Lemmata_GeneralBFactThirdAltForm_Imports
import Definitions.hex_36.hex_8b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NotIntDensOfSteps
import Theorems.hex_4a.hex_8f.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_gaPlus_eq_gram
import Theorems.hex_06.hex_66.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_h_int_span
import Theorems.hex_ec.hex_5d.Thm_Formalism_L2_SG_CntLocal_gaPlus_eq_gram


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical ValuativeRel
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.DualityBasisChange
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf.Cnt.DualityBasisChange
theorem _root_.solution (hF : FrameBasisL) (hLG : LocGlobIntE) : GaPlusIntMM := by
  intro D δ M hA L u u' hT F0 what₂ hR Z F' hz hZ hP hInt
  subst hZ
  intro x hx y hy
  refine hLG D _ fun p => ?_
  obtain ⟨-, hsp⟩ := hF D δ M hA L u u' hT F0 what₂ hR F' hz hP p
  have hmem : ∀ v ∈ MMof D F0 F', L.bc p v ∈ Submodule.span (M p).L.O (Set.range (locFam L δ p F0 F')) :=
    fun v hv => hsp ▸ Submodule.subset_span ⟨v, hv, rfl⟩
  have e : (D.s.atP p).ιE ((VS D).hT x y) = (L.H p).h (L.bc p y) (L.bc p x) := (L.bc_form p y x).symm
  rw [e, ← (hA p).2.2.2.1]
  refine h_int_span (L.H p) (locFam L δ p F0 F') (fun a b => ?_) (hmem y hy) (hmem x hx)
  have := hInt p a b
  rw [gaPlus_eq_gram L δ p F0 F'] at this
  exact this
end Formalism.L2.SG.Pf.Cnt.DualityBasisChange
