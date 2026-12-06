-- Prove2me | solution 1 for PositivityTheory.Pf1.CLGD.Bridge.temperedness_of_restriction
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:37:39.267225+00:00
-- url     : https://prove2.me/submissions/327070c6-e622-4f5e-af10-df061a30e959

import Definitions.hex_d9.hex_51.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_TemperednessTransfer
import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WdParameterMonodromyZeroIffPotentiallyCrystallin
import Definitions.hex_f5.hex_75.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_Bridge
import Theorems.hex_19.hex_5e.Thm_PositivityTheory_Pf1_CLGD_Bridge_chain_of_sub
import Theorems.hex_a2.hex_f6.Thm_PositivityTheory_Pf1_CLGD_Bridge_lpDim_rc
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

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
theorem solution (H : K.Main) (hE : LocalGlobalAboveLAlt.ExSub) (hR : LocalGlobalAboveLAlt.TempRes) : LocalGlobalAboveLAlt.TemperednessTransfer := by
  intro E Ω _ _ _ _ _ _ l _ ι a ha π hc hr r wt HT hG P AI hT w hw A hA O _ _ _ Bw hj σ hσ rc hrc s hs
  obtain ⟨U, hU, -, htriv⟩ := hE E Ω A w hA (rc (algNorm σ))
  have hy := lpDim_rc hrc σ
  obtain ⟨X, w', h', -, heq⟩ := H E Ω l ι a (by omega) π hc hr r wt HT hG P AI hT w hw A hA O Bw hj σ hσ rc hrc
    U (chain_of_sub hU) (fun t ht h0 => by have := htriv t ht h0; unfold LocalGlobalAboveLAlt.Triv at this; rwa [hy] at this)
  have h1 := (hR E X.M Ω A w w' hA h' (rc (algNorm σ)) s).mpr hs
  rw [← heq] at h1
  exact (hR E X.M Ω A w w' hA h' _ s).mp h1
