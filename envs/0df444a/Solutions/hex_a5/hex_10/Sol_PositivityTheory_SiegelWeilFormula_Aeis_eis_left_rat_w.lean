-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Aeis.eis_left_rat_w
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T04:32:36.13148+00:00
-- url     : https://prove2.me/submissions/bff1d5f5-9c0d-4f59-ab9f-337be3ee91e0

import Definitions.hex_7a.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactStandardMaximal
import Definitions.hex_d0.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightContinuousPos
import Definitions.hex_3f.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinSeriesConvergent
import Definitions.hex_19.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinHeckeFunctional
import Definitions.hex_b3.hex_12.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicEisensteinSeries_GodementSumW
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_30.hex_0f.Thm_GlobalTheory_CompanionTheory_EisRat_law_flat
import Theorems.hex_de.hex_61.Thm_GlobalTheory_ThK_Dbl_Law_eis_rat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open GlobalTheory.Doubling (absE)
open GlobalTheory.CompanionTheory.GodementH
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Aeis
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}
namespace PositivityTheory.SiegelWeilFormula.Aeis
theorem _root_.solution {K : Subgroup (G2 σ Y)} {a : G2 σ Y → ℝ} (hK : IsHgt K a) {χ : Chr F E} {s₁ : ℂ} {f : G2 σ Y → ℂ}
    (hf : IsSec K χ s₁ f) (hχ : IsHecke F E χ) (t : ℝ) (Ê : ℂ → G2 σ Y → ℂ)
    (hs : ∀ s : ℂ, t < s.re → ∀ x, HasSum (eisTerm (flat a f s₁ s) x) (Ê s x)) :
    ∀ s : ℂ, t < s.re → ∀ γ ∈ rat2 σ Y, ∀ x, Ê s (γ * x) = Ê s x := by
  intro s' hs' γ hγ x
  exact (GlobalTheory.CompanionTheory.EisRat.law_flat hK hf s').eis_rat hχ (hs s' hs') hγ x
end PositivityTheory.SiegelWeilFormula.Aeis
