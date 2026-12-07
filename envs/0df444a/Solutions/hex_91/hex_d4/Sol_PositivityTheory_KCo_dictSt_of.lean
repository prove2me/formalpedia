-- Prove2me | solution 1 for PositivityTheory.KCo.dictSt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:41:35.245484+00:00
-- url     : https://prove2.me/submissions/fada181c-4eb9-477b-98dc-72623a096574

import Definitions.hex_f3.hex_89.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_ActsFormula
import Definitions.hex_90.hex_34.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsUnitDetOfCartan
import Definitions.hex_df.hex_4b.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_LmOfLinBar
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open PositivityTheory PositivityTheory.KCo
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SplitFlip Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {v : Pl F}
  {t : E →ₐ[F] Fv F v} {sec : Fv F v × Fv F v → AE F E} {α β κ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype κ] {JA : Matrix α α (AE F E)} {JB : Matrix β β (AE F E)} {ψ : AddChar (AF F) ℂ}
variable {n d : ℕ} {X : Spc F E n} {W : Spc F E d} {M : Model σ X W}
namespace PositivityTheory.KCo
theorem _root_.solution (hX : DictX) (hS : SecSt) : DictSt := by
  intro F E _ _ _ _ _ σ n d B X W M om χX χW hB h1 h2 _ hom hχX hχW v t
  obtain ⟨e, s1, s2, k⟩ := hX F E σ n d B X W M om χX χW hB h1 h2 hom v t
  have hu := (hS F E σ hB.cm v t).2
  refine ⟨e, _, _, hu χW hχW, hu χX hχX, fun _ _ h => Or.inl h, fun ι hι => ⟨fun g hg => ⟨_, (k ι hι).1 g hg
    (GeneralLinearGroup.map (piW t) g.1) rfl⟩, fun g₀ => ?_, fun g hg => ⟨_, (k ι hι).2 g hg (GeneralLinearGroup.map (piW t) g.1) rfl⟩,
      fun g₀ => ?_⟩⟩
  · obtain ⟨g, hg, e⟩ := s1 g₀
    exact ⟨g, hg, (k ι hι).1 g hg g₀ e⟩
  · obtain ⟨g, hg, e⟩ := s2 g₀
    exact ⟨g, hg, (k ι hι).2 g hg g₀ e⟩
end PositivityTheory.KCo
