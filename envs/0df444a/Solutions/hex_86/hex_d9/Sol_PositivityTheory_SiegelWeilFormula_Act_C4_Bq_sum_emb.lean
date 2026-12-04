-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Act.C4.Bq.sum_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T14:43:41.551246+00:00
-- url     : https://prove2.me/submissions/090aff06-598a-4e69-bea9-6d6a2e98fbe5

import Definitions.hex_a7.hex_c8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ParabolicBlockForms_NilpotentFramePartApplyZero
import Definitions.hex_9a.hex_36.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_MemStabiliserIffFrameLowerBlock
import Definitions.hex_59.hex_42.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicFormCongruences_ExistsGlCol
import Definitions.hex_64.hex_b7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnfoldingCompactness_FrameInvPf
import Definitions.hex_fc.hex_72.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ParabolicBlockForms_QE
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical ComplexOrder
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open GlobalTheory.Doubling (absE)
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.C4
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.SiegelWeilFormula.Act.C4.Bq
namespace PositivityTheory.SiegelWeilFormula.Act.C4.Bq
theorem _root_.solution {α β M : Type} [Fintype α] [Fintype β] [AddCommMonoid M] (e : α → β) (he : Function.Injective e)
    (f : β → M) (h : ∀ b, b ∉ Set.range e → f b = 0) : ∑ b, f b = ∑ a, f (e a) := by
  rw [← Finset.sum_image (fun a _ b _ hab => he hab)]
  refine (Finset.sum_subset (Finset.subset_univ _) fun b _ hb => h b ?_).symm
  rintro ⟨a, rfl⟩
  exact hb (Finset.mem_image_of_mem e (Finset.mem_univ a))
end PositivityTheory.SiegelWeilFormula.Act.C4.Bq
