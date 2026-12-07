-- Prove2me | solution 1 for Ad3.K.adFormK_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:00:58.700874+00:00
-- url     : https://prove2.me/submissions/69ea6b67-102e-41c1-90ef-ab1643332576

import Definitions.hex_16.hex_37.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdFormOf
import Definitions.hex_8c.hex_08.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_ComplexMatrix3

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
open Ad3 Ad3.K
variable (K : Type) [Field K] [NumberField K]
variable {K}
namespace Ad3.K
theorem _root_.solution (h1 : LocFG) (h2 : LocU) (h3 : LocC) (h4 : MellinK K) (h5 : GlobK K) (h6 : ConvAK K) (h7 : ThK K) :
    AdFormK K := by
  intro hd hc D V hV hq
  obtain ⟨DK, hk, hb, ha⟩ := h7 hd hc D V hV hq
  obtain ⟨VK, hVK, hg⟩ := h5 hd hc h1 h2 h3 h4 DK ha
  exact ⟨DK, hk, hb, VK, hVK, hg, h6 VK hVK hg.1⟩
end Ad3.K
