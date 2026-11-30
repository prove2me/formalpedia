-- Prove2me | solution 1 for GlobalTheory.T.exists_rational_real_trivialAt_congruent_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:50:49.676133+00:00
-- url     : https://prove2.me/submissions/d4db6db1-f484-4835-8f5c-23cb3edaf5ff

import Mathlib
import Definitions.hex_b9.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsRationalRealTrivialAtCongruentFactor
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_f6.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsRationalRealTrivialAtCongruentFactorStatement
import Theorems.hex_5b.hex_7f.Thm_GlobalTheory_Ker_CutAt_exists_rat_real_trivAt_cong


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (V : HSp D) (L : Lt D.host.E V.rank) (I : Ideal (𝓞 D.host.F)) (M : ℕ), (L.FG ∧ Submodule.span D.host.E (L : Set (Fin V.rank → D.host.E)) = ⊤) → I ≠ ⊥ → 0 < M → ∀ g : GA D V, ∃ γ ∈ GQ V, ∃ a ∈ GinfC V, ∃ g' ∈ GfC V, ∃ k ∈ GfC V, g = γ * a * g' * k ∧ TrivAt V I g' ∧ TrivOff V I k ∧ CongK V L M k ∧ ∀ J : Ideal (𝓞 D.host.E), (M : 𝓞 D.host.E) ∈ J → ∀ u ∈ hatV L, fmt V k *ᵥ u - u ∈ hatV (J • L) := by
  first | exact @GlobalTheory.Ker.CutAt.exists_rat_real_trivAt_cong | exact GlobalTheory.Ker.CutAt.exists_rat_real_trivAt_cong | (intros; apply GlobalTheory.Ker.CutAt.exists_rat_real_trivAt_cong <;> assumption)
end _root_.GlobalTheory.T
