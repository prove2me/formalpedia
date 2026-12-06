-- Prove2me | solution 1 for PositivityTheory.Pf1.CLGD.Bridge.iwahori_compatibility_of_chains
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:02:20.606488+00:00
-- url     : https://prove2.me/submissions/d5f51ffb-f5ea-4044-ac31-7fa9456af2a1

import Definitions.hex_d9.hex_51.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_TemperednessTransfer
import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WdParameterMonodromyZeroIffPotentiallyCrystallin
import Definitions.hex_f5.hex_75.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_Bridge
import Theorems.hex_19.hex_5e.Thm_PositivityTheory_Pf1_CLGD_Bridge_chain_of_sub
import Theorems.hex_70.hex_7b.Thm_PositivityTheory_Pf1_CLGD_Bridge_mono0_res
import Theorems.hex_34.hex_b9.Thm_PositivityTheory_Pf1_CLGD_Bridge_charPol_res
import Theorems.hex_a2.hex_f6.Thm_PositivityTheory_Pf1_CLGD_Bridge_lpDim_rc
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_eb.hex_83.Thm_GlobalTheory_PstLaws_lpDim_wdAt
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst
open PositivityTheory.Pf1.CLGD.DescRes
open scoped Topology commutatorElement
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.Bridge
namespace PositivityTheory.Pf1.CLGD.Bridge
theorem _root_.solution (H : K.Main) : LocalGlobalAboveLAlt.IwahoriBaseChange := by
  intro E Ω _ _ _ _ _ _ l _ ι a ha π hc hr r wt HT hG P AI hT w hw A hA O _ _ _ Bw hj σ hσ rc hrc
  have hx : (wdAt P ι Bw hA hj (r.comp (Dec (F := E) A).subtype)).lpDim = a :=
    GlobalTheory.PstLaws.lpDim_wdAt _ _ _ _ _ _
  have hy := lpDim_rc hrc σ
  refine ⟨hx.trans hy.symm, fun U hU htriv => ?_⟩
  obtain ⟨X, w', h', hrange, heq⟩ := H E Ω l ι a (by omega) π hc hr r wt HT hG P AI hT w hw A hA O Bw hj σ hσ rc hrc
    U (chain_of_sub hU) (fun t ht h0 => by have := htriv t ht h0; unfold LocalGlobalAboveLAlt.Triv at this; rwa [hy] at this)
  refine ⟨?_, fun g hg => ?_⟩
  · rw [← mono0_res hA h', heq, mono0_res hA h']
  · rw [← hrange] at hg
    obtain ⟨g', rfl⟩ := hg
    rw [← charPol_res hA h', heq, charPol_res hA h']
end PositivityTheory.Pf1.CLGD.Bridge
