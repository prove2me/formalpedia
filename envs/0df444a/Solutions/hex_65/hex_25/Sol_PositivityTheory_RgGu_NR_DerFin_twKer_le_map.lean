-- Prove2me | solution 1 for PositivityTheory.RgGu.NR.DerFin.twKer_le_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T19:11:46.706582+00:00
-- url     : https://prove2.me/submissions/c3e1d024-4b17-4655-9a14-c9b0c31f6762

import Definitions.hex_f0.hex_0f.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_Complementary
import Definitions.hex_4a.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviIrreducibleTensorDecomposition
import Definitions.hex_b9.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothIterPhi
import Definitions.hex_a7.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HighestDerivativeOfProduct
import Definitions.hex_16.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicProductHasFiniteLengthGL
import Definitions.hex_74.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIrreducibleSubquotientTwoBlockConstituents
import Definitions.hex_c6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InductionFiniteLength
import Definitions.hex_42.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspProdCharTransport
import Definitions.hex_8f.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_BernsteinZelevinskyFiniteness
import Definitions.hex_9b.hex_7a.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_WhittakerCuspidal_WhitCuspOfSegCuspGeneric
import Definitions.hex_9b.hex_b9.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_DerFin
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil GlobalTheory.BZMir
open scoped TensorProduct
open PositivityTheory PositivityTheory.RgGu PositivityTheory.RgGu.NR PositivityTheory.RgGu.NR.DerFin
variable {G M V W X : Type} [Group G] [Group M] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] (N : Subgroup G) (θ : N →* ℂˣ) (s : M →* G)
  (hs : ∀ (m : M) (n : N), ∃ h : s m * (n : G) * (s m)⁻¹ ∈ N, θ ⟨_, h⟩ = θ n)
namespace PositivityTheory.RgGu.NR.DerFin
theorem _root_.solution {ρ : Representation ℂ G V} {σ : Representation ℂ G W} (p : ρ.IntertwiningMap σ)
    (hp : Function.Surjective p) : twKer σ N θ ≤ (twKer ρ N θ).map p.toLinearMap := by
  refine Submodule.span_le.2 ?_
  rintro w ⟨n, y, rfl⟩
  obtain ⟨v, rfl⟩ := hp y
  refine ⟨ρ (n : G) v - (θ n : ℂ) • v, Submodule.subset_span ⟨n, v, rfl⟩, ?_⟩
  show p (ρ (n : G) v - (θ n : ℂ) • v) = σ (n : G) (p v) - (θ n : ℂ) • p v
  rw [map_sub, map_smul, Representation.IntertwiningMap.isIntertwining]
end PositivityTheory.RgGu.NR.DerFin
