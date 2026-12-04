-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.kfour.nF_cocompact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:48:31.676685+00:00
-- url     : https://prove2.me/submissions/428fe466-b442-42b4-aea4-d28da6f1a9a1

import Definitions.hex_34.hex_d1.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FourierCompactness_DoubledGroupTopologicalProperties
import Definitions.hex_1f.hex_a7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_G2HaarMeasure_CountableRationalPointsDoubled
import Definitions.hex_c5.hex_ac.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FourierCompactness_SigmaSigmaOfGood
import Theorems.hex_5e.hex_c6.Thm_PositivityTheory_SiegelWeilFormula_kfour_prj_mem
import Theorems.hex_19.hex_ef.Thm_PositivityTheory_SiegelWeilFormula_kfour_prj_of_mem
import Theorems.hex_1e.hex_78.Thm_PositivityTheory_SiegelWeilFormula_kfour_prj_add
import Theorems.hex_09.hex_85.Thm_PositivityTheory_SiegelWeilFormula_kfour_continuous_prj
import Theorems.hex_a3.hex_b4.Thm_PositivityTheory_SiegelWeilFormula_kfour_prj_incM
import Theorems.hex_20.hex_07.Thm_Formalism_HN_PlaceDecomposition_prj_mem
import Theorems.hex_0a.hex_35.Thm_Formalism_HN_PlaceDecomposition_prj_of_mem
import Theorems.hex_22.hex_44.Thm_PositivityTheory_SiegelWeilFormula_kfour_ratMx_cocompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl SiegelEisensteinSeries.Grp
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.kfour
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}
namespace PositivityTheory.SiegelWeilFormula.kfour
theorem _root_.solution {b : GL (Fin n ⊕ Fin n) E} (hσ : ∀ a, σ (σ a) = a) (hb : IsFrame2 σ Y b) :
    ∃ K : Set (nA σ Y b), IsCompact K ∧ ∀ x, ∃ γ ∈ nF σ Y b, γ + x ∈ K := by
  obtain ⟨⟨ε, hε⟩, -⟩ := hb
  obtain ⟨K, hK, hc⟩ := ratMx_cocompact (F := F) (E := E) n n
  let P : Matrix (Fin n) (Fin n) (AE F E) → nA σ Y b := fun x => ⟨prj σ ε x, (mem_nA_iff hσ hε _).2 (prj_mem hσ ε x)⟩
  have hP : Continuous P := (continuous_prj ε).subtype_mk _
  refine ⟨P '' K, hK.image hP, fun x => ?_⟩
  obtain ⟨γ, hγ, hγK⟩ := hc x.1
  obtain ⟨T, rfl⟩ := mem_ratMx.1 hγ
  refine ⟨P (incM F T), (mem_nF_iff _).2 ⟨_, prj_incM ε T⟩, incM F T + x.1, hγK, ?_⟩
  apply Subtype.ext
  show prj σ ε (incM F T + x.1) = prj σ ε (incM F T) + x.1
  rw [prj_add, prj_of_mem hσ ((mem_nA_iff hσ hε _).1 x.2)]
end PositivityTheory.SiegelWeilFormula.kfour
