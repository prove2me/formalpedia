-- Prove2me | solution 1 for PositivityTheory.HtPt.Gd.omHT_fg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:30:20.55213+00:00
-- url     : https://prove2.me/submissions/8a87a2ff-9983-4407-b9f8-14f55fbed3b9

import Definitions.hex_c4.hex_03.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GdDual
import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_1f.hex_b8.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GdChart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT TensorProduct
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Gd
variable {A K : Type} [CommRing A] [Field K] [Algebra A K] {C O : Type} [Field C] [CommRing O]
  [Algebra O C] {E : Type} [Field E] [NumberField E]
variable {c : E ≃+* E} {p R N : ℕ}
  {Ω : Type} [AddCommGroup Ω] [Module K Ω] [Module A Ω] [IsScalarTower A K Ω]
  (D : HTChart A K c p R N Ω)
  {V : Type} [AddCommGroup V] [Module C V] [Module O V] [IsScalarTower O C V]
  {Ω' : Type} [AddCommGroup Ω'] [Module C Ω'] [Module O Ω'] [IsScalarTower O C Ω']
namespace PositivityTheory.HtPt.Gd
theorem _root_.solution [IsNoetherianRing A] (σ : E →+* K) : (D.omHT σ).FG := by
  refine Submodule.FG.map _ (Submodule.FG.of_le D.om_lat.fg (sup_le ?_ ?_))
  · rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    exact D.h_mem x
  · rintro _ ⟨x, hx, rfl⟩
    exact D.om.smul_mem _ hx
end PositivityTheory.HtPt.Gd
