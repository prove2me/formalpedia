-- Prove2me | solution 1 for PositivityTheory.HtPt.Ga.q_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:30:19.495916+00:00
-- url     : https://prove2.me/submissions/dcfe85af-935c-476e-9345-937e69aa4500

import Mathlib
import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_26.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RelatedPairsOrbitalTermEq
import Definitions.hex_17.hex_d6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GaSurj
import Theorems.hex_af.hex_1f.Thm_P2M_PositivityTheory_HtPt_Ga_h_mem_om__8f02510cf154
import Theorems.hex_20.hex_c8.Thm_PositivityTheory_HtPt_Ga_proj_mem_omHT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ga
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT TensorProduct
variable {A K : Type} [CommRing A] [Field K] [Algebra A K] {E : Type} [Field E] [NumberField E]
  {c : E ≃+* E} {p R N : ℕ}
  {Ω : Type} [AddCommGroup Ω] [Module K Ω] [Module A Ω] [IsScalarTower A K Ω]
  (D : HTChart A K c p R N Ω)
namespace PositivityTheory.HtPt.Ga
theorem _root_.solution (σ : E →+* K) (x : Fin N → A) : D.q σ x ∈ D.omHT σ := by
  unfold HTChart.q
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  exact proj_mem_omHT D σ (h_mem_om' D _)
end PositivityTheory.HtPt.Ga
