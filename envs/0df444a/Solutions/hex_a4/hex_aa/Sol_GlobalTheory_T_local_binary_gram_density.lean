-- Prove2me | solution 1 for GlobalTheory.T.local_binary_gram_density
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:27:38.780105+00:00
-- url     : https://prove2.me/submissions/387cccc3-d783-4ebb-a654-9ef2715b3232

import Mathlib
import Definitions.hex_cd.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalBinaryGramDensity
import Definitions.hex_1a.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BinaryMassMeans_MeanVal
import Definitions.hex_5c.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalBinaryGramDensityStatement
import Theorems.hex_74.hex_79.Thm_GlobalTheory_CompanionTheory_SW_StdLat_fibre_masses_standard_lattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.Mass
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter
open scoped TensorProduct ENNReal NNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ →
  ∀ (J : Matrix (Fin 2) (Fin 2) E), IsHermND σ J → ∀ (d : ℕ) (b : Module.Basis (Fin d) F E) (v : HeightOneSpectrum (𝓞 F))
  (lam : Measure (Fv F v)), IsStdV v lam → ∀ (m : HermR (Fv F v) σ 1 → Measure (Fin 1 → Fin 2 → Fv F v ⊗[F] E)),
  IsGramFib (Fv F v) σ J 1 (coordW (Fv F v) b lam 1 2) (coordHerm (Fv F v) σ b lam 1) m →
  ContinuousOn (fun s : Fv F v => (m (hermScal (Fv F v) σ s) (latV b v)).toReal) {0}ᶜ ∧
  ∫ s, (m (hermScal (Fv F v) σ s) (latV b v)).toReal ∂lam = 1 := by
  first | exact @GlobalTheory.CompanionTheory.SW.StdLat.fibre_masses_standard_lattice | exact GlobalTheory.CompanionTheory.SW.StdLat.fibre_masses_standard_lattice | (intros; apply GlobalTheory.CompanionTheory.SW.StdLat.fibre_masses_standard_lattice <;> assumption)
end _root_.GlobalTheory.T
