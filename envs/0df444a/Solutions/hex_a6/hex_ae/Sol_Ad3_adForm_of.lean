-- Prove2me | solution 1 for Ad3.adForm_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:58:11.603048+00:00
-- url     : https://prove2.me/submissions/5c8db8c9-6eaa-48a7-b8af-3480fd32eb77

import Mathlib
import Definitions.hex_c6.hex_18.Def_GroundTheory_AutomorphicForms_FourierWhittaker
import Definitions.hex_af.hex_10.Def_GroundTheory_AutomorphicForms_MacdonaldWhittakerHecke
import Definitions.hex_1e.hex_f6.Def_GroundTheory_LocalFields_LocalZeta
import Definitions.hex_15.hex_c4.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalFinite
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_16.hex_37.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdFormOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped NumberField.AdeleRing ValuativeRel
open Ad3
namespace Ad3
theorem _root_.solution (h1 : LocF) (h2 : LocU) (h3 : LocR) (h4 : Mellin) (h5 : Glob) (h6 : ConvA) (h7 : Shim) (h8 : RS)
    (h9 : EulOf) (h10 : AnOf) : AdForm := by
  intro k N _ hk χ hχ f a hf ha hp
  obtain ⟨D, rfl, hs, hfe⟩ := h8 k N hk χ hχ f a hf ha hp
  rcases h10 a D hfe (h9 h7 N χ D f a hf ha hs) with h | h
  · exact Or.inl h
  obtain ⟨V, hV, hg⟩ := h5 h1 h2 h3 h4 D h
  exact Or.inr ⟨D, rfl, hs, V, hV, hg, h6 V hV hg.1⟩
end Ad3
