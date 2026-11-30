-- Prove2me | solution 1 for PositivityTheory.EqVol.neat_of_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:46:27.599063+00:00
-- url     : https://prove2.me/submissions/de17902b-b2ec-4a19-8184-295402fe05df

import Definitions.hex_42.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowEqOneOfIsIntegralOfMulComplexConjEqOneAlt
import Definitions.hex_63.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RootOfUnityEqOneOfSubOneMemSpan
import Definitions.hex_f2.hex_07.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemIdealSmulTopIffForallDual
import Definitions.hex_87.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IdealInfSmulTopOfProjective
import Definitions.hex_20.hex_d0.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_DiagMulVecTmul
import Definitions.hex_4d.hex_bc.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_InfSpanNeBot
import Definitions.hex_24.hex_fc.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_RmulScalOne
import Theorems.hex_a9.hex_9f.Thm_PositivityTheory_EqVol_neat_of_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.EqVol
open Matrix NumberField MeasureTheory GlobalTheory.CompanionTheory.Ar.Cmp ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up
  ReciprocityTheory.L2DbarEstimates
namespace PositivityTheory.EqVol
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsCMField E] (bar : 𝓞 E ≃+* 𝓞 E)
    (hbar : ∀ a : 𝓞 E, ((bar a : 𝓞 E) : E) = IsCMField.complexConj E (a : E)) (M : ℕ) (Mb : Ideal (𝓞 E)) (hM : 3 ≤ M)
    (h1 : Mb * Mb.map (bar : 𝓞 E →+* 𝓞 E) = Ideal.span {(M : 𝓞 E)}) (h2 : Mb ⊔ Mb.map (bar : 𝓞 E →+* 𝓞 E) = ⊤) :
    Neat (IsCMField.complexConj E) Mb := by
  intro z hz hz1
  refine neat_of_le E M _ hM le_rfl z hz ?_
  have hzz : z * bar z = 1 := by
    apply RingOfIntegers.ext
    rw [← hbar] at hz
    exact hz
  have h3 : z - 1 ∈ Mb.map (bar : 𝓞 E →+* 𝓞 E) := by
    have h4 : bar (z - 1) ∈ Mb.map (bar : 𝓞 E →+* 𝓞 E) := Ideal.mem_map_of_mem (bar : 𝓞 E →+* 𝓞 E) hz1
    have e : z - 1 = -z * bar (z - 1) := by
      rw [map_sub, map_one]
      linear_combination hzz
    rw [e]
    exact Ideal.mul_mem_left _ _ h4
  rw [← h1, Ideal.mul_eq_inf_of_coprime h2]
  exact ⟨hz1, h3⟩
end PositivityTheory.EqVol
