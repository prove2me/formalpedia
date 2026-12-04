-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ROsub_discrete
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:03:04.616712+00:00
-- url     : https://prove2.me/submissions/5d10c16c-921e-4da2-8a8f-1d3cc56fd19c

import Mathlib
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_3b.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ExplicitFormulaBoundHolds
import Definitions.hex_64.hex_a1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOp
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_29.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionA
import Definitions.hex_a2.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionB
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Theorems.hex_b5.hex_68.Thm_Formalism_L2_SG_Pf_ginf_disc_of_lat
import Theorems.hex_5d.hex_3f.Thm_Formalism_L2_SG_Pf_crd_lat
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_bd.hex_54.Thm_Formalism_MainNotions_BridgeCSB_Fil_sub
import Theorems.hex_30.hex_e5.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sub
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Topology Formalism.MainNotions.S Matrix
open scoped Pointwise
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp Formalism.L2.SG.HidaSetting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
variable {u u' : D.what₂.Word} (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
  (F0' : FlagG (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E))
namespace Formalism.L2.SG.Pf
theorem _root_.solution (Λ Λ' : Submodule (𝓞 D.host.E) (VS D).V) (hΛ : Submodule.IsLattice D.host.E Λ)
    (γ : (VS D).V ≃ₗ[D.host.E] (VS D).V) : DiscreteTopology (ROsub X F0 F0' Λ Λ' γ) := by
  obtain ⟨s, hsΛ, hspan, c, hc0, hc⟩ := crd_lat X Λ hΛ
  refine ginf_disc_of_lat X.B.I _ s hspan c hc0 ?_
  rintro _ ⟨x, n, ⟨M, -, h1, -, h3⟩, rfl, hn, -⟩
  refine ⟨M, h1, fun l hl i => ?_⟩
  obtain ⟨w, hw, rfl⟩ := hsΛ l hl
  have hnw : n w ∈ Λ := by
    have : n w ∈ Formalism.HermitianLatticesTheory.gmap n Λ := ⟨w, hw, rfl⟩
    rwa [hn.1.2] at this
  rw [← h3, mul_sub]
  exact (hc _ hnw i).sub (hc _ hw i)
end Formalism.L2.SG.Pf
