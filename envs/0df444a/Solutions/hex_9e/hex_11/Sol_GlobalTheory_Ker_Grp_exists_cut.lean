-- Prove2me | solution 1 for GlobalTheory.Ker.Grp.exists_cut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:09:53.661839+00:00
-- url     : https://prove2.me/submissions/0956e67f-f60d-4474-99c0-a0802db63306

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_c5.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_OneSubSmulPeirceCut
import Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalUnitaryGroupStructure
import Theorems.hex_8f.hex_29.Thm_GlobalTheory_Ker_Grp_cutM_unit
import Theorems.hex_d5.hex_9f.Thm_GlobalTheory_Ker_Grp_cutM_map
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.Grp
variable {D : D7}
namespace GlobalTheory.Ker.Grp
theorem _root_.solution (V : HSp D) (ε : AF D.host.F) (hε : ε * ε = ε) (f : GA D V) (hf : f ∈ GfC V) :
    ∃ (he : algebraMap _ (AE D) ε * algebraMap _ (AE D) ε = algebraMap _ (AE D) ε) (g : GA D V),
      g ∈ GfC V ∧ mt V g = cutM _ he (mt V f) := by
  have he : algebraMap _ (AE D) ε * algebraMap _ (AE D) ε = algebraMap _ (AE D) ε := by
    rw [← RingHom.map_mul, hε]
  have hs : cA D (algebraMap _ (AE D) ε) = algebraMap _ (AE D) ε := by
    change ε ⊗ₜ[D.host.F] D.sp.cm.sig 1 = ε ⊗ₜ[D.host.F] 1
    rw [map_one]
  have h0 : infHom V f = 1 := hf
  have h1 : (mt V f).map (infPart D) = 1 := congrArg Units.val h0
  have hu : Formalism.UG.cT (cA D) (mt V f) * JR (AF D.host.F) V.gram * mt V f = JR (AF D.host.F) V.gram := f.2
  have hu' := cutM_unit (cA D) _ he hs _ _ hu
  obtain ⟨u, hu1⟩ : ∃ u : GL (Fin V.rank) (AE D), u.1 = cutM _ he (mt V f) :=
    ⟨Units.map (cutM _ he) (matHom V f), rfl⟩
  have h2 := cutM_map (infPart D) _ he _ h1
  rw [← hu1] at hu' h2
  have h3 : infHom V ⟨u, hu'⟩ = 1 := Units.ext h2
  exact ⟨he, ⟨u, hu'⟩, h3, hu1⟩
end GlobalTheory.Ker.Grp
