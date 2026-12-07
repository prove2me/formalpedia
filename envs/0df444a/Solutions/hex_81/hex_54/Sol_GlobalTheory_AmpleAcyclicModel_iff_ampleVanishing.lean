-- Prove2me | solution 1 for GlobalTheory.AmpleAcyclicModel.iff_ampleVanishing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T19:34:52.924222+00:00
-- url     : https://prove2.me/submissions/85f6e761-dee0-43f2-8ecf-49bb059e671a

import Mathlib
import Definitions.hex_72.hex_96.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianAmpleAcyclic_f14d41647592b328
import Definitions.hex_b3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleLineBundleRelativelyAcyclic
import Definitions.hex_d6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulEllTheta
import Definitions.hex_64.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IffAmpleVanishing_932a67836d85ffee
import Theorems.hex_f2.hex_e8.Thm_GlobalTheory_AmpleAcyclicModel_of_ampleVanishing
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxForm (IsRelAcyclic)
open GlobalTheory GlobalTheory.AbLaw GlobalTheory.RelAcyclicAmple
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AmpleAcyclicModel
namespace GlobalTheory.AmpleAcyclicModel
theorem _root_.solution : GlobalTheory.Published.AbelianAmpleAcyclic ↔ GlobalTheory.Published.AmpleVanishing := by
  refine ⟨fun H K _ _ A _ hA L hL hamp => ?_, fun AV k _ S _ _ p A _ => of_ampleVanishing AV k S p A⟩
  have : ConnectedSpace (Sp K) := inferInstanceAs (ConnectedSpace (PrimeSpectrum K))
  have h := H K (Sp K) (𝟙 _) A hA L hL hamp
  rwa [Category.comp_id] at h
end GlobalTheory.AmpleAcyclicModel
