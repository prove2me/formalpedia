-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.PInfInd2A.tensorSp_of_tens2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T02:59:14.51103+00:00
-- url     : https://prove2.me/submissions/edce4171-2bd1-4647-8560-a3d43429c355

import Definitions.hex_c4.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_TwistedSlicesSquareIntegrable
import Definitions.hex_a2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasInfCharInfCharOfCommute
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_fb.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CommuteCapOfCommuteEop
import Definitions.hex_7b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteSpectrumOfResidual
import Definitions.hex_19.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InfinitesimalCharacterInduced
import Definitions.hex_1d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseChangeSpehOfDiscreteSeries
import Definitions.hex_e4.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliLeviFactorizationSum
import Definitions.hex_d0.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliConstantTermVanishing
import Definitions.hex_6e.hex_27.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_ExistsHasInfCharGL
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin GlobalTheory.BCWords
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.PInfInd2A
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
namespace PositivityTheory.Rg.Rs.PInfInd2A
theorem _root_.solution {n : Fin 2 → ℕ} (W₁ : Submodule ℂ (Sm E (n 0))) (W₂ : Submodule ℂ (Sm E (n 1)))
    {T : GA E (n 0) × GA E (n 1) → ℂ} (hT : T ∈ tens2 W₁ W₂) :
    (fun m : ∀ i, GA E (n i) => T (m 0, m 1)) ∈ tensorSp (blkV W₁ W₂) := by
  let L : (GA E (n 0) × GA E (n 1) → ℂ) →ₗ[ℂ] ((∀ i, GA E (n i)) → ℂ) :=
    { toFun := fun F m => F (m 0, m 1), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hle : tens2 W₁ W₂ ≤ (tensorSp (blkV W₁ W₂)).comap L := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨φ₁, h₁, φ₂, h₂, rfl⟩
    refine Submodule.subset_span ⟨blkE ⟨φ₁, h₁⟩ ⟨φ₂, h₂⟩, ?_⟩
    funext m
    change φ₁.1 (m 0) * φ₂.1 (m 1) = ∏ i : Fin 2, ((blkE (W₁ := W₁) (W₂ := W₂) ⟨φ₁, h₁⟩ ⟨φ₂, h₂⟩ i).1).1 (m i)
    rw [Fin.prod_univ_two]
    rfl
  exact hle hT
end PositivityTheory.Rg.Rs.PInfInd2A
