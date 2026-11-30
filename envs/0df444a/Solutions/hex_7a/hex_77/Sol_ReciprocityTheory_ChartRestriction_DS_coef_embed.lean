-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.coef_embed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T16:53:04.225164+00:00
-- url     : https://prove2.me/submissions/8ed4f32a-a81e-40aa-933c-b690b917fcd4

import Definitions.hex_82.hex_ab.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CoefOfEmb
import Definitions.hex_0a.hex_3d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_Transported
import Definitions.hex_61.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumEmbeddingMemHlam
import Definitions.hex_5e.hex_0b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_IsSmoothL2OfCasimirEigen
import Definitions.hex_fa.hex_3b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_OccATensWordMem
import Definitions.hex_e7.hex_11.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_OccDTensKStable
import Definitions.hex_e8.hex_80.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_OccDAdj
import Definitions.hex_af.hex_5c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CoefEmbed
import Theorems.hex_eb.hex_54.Thm_PI_WeylForKWork_DimensionInduction_Good_inner
import Theorems.hex_83.hex_23.Thm_ReciprocityTheory_ChartRestriction_DS_occA_coef_Eab
import Theorems.hex_a6.hex_56.Thm_ReciprocityTheory_ChartRestriction_DS_occA_coef_Eword
import Theorems.hex_f2.hex_6e.Thm_ReciprocityTheory_ChartRestriction_DS_occA_coef_memLp
import Theorems.hex_86.hex_33.Thm_ReciprocityTheory_ChartRestriction_DS_occA_coef_smooth
import Theorems.hex_99.hex_f3.Thm_ReciprocityTheory_ChartRestriction_DS_occA_tensGrp_mul
import Theorems.hex_3a.hex_6f.Thm_ReciprocityTheory_ChartRestriction_DS_occA_tensWord_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
open MeasureTheory
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (dual : Bool) {lam : Fin n → ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {ε : Fin n → Bool}
    {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ D}
    (hσ : IsURepOn (UJset ε) σ) (hD : IsDerivedOn ε σ D E) (hsm : ∀ v : D, IsSmoothVecU ε σ v)
    {V : Submodule ℂ D} (hgap : StdGap ε lam) (hV : IsKIrrHW ε E (lowK ε lam) V)
    (hc : ∀ v ∈ V, casimir E v = (casVal lam : ℂ) • v)
    (hVK : ∀ k ∈ Kset ε, ∀ v ∈ V, ∃ w ∈ V, (w : H) = σ k v) (hW : ∀ v ∈ genSub E V, ∀ w ∈ genSub E V, MemLp (fun g : Formalism.REAL.UJ ε =>
      ((Real.sqrt (S7.hs (Formalism.MainNotions.S.umat g)) : ℝ) : ℂ) * inner ℂ ((w : D) : H) (σ (Formalism.MainNotions.S.umat g) ((v : D) : H)))
      2 (Formalism.REAL.muG ε)) (η : Fin n → D) (hη : η ∈ tensSub (genSub E V)) :
    ∀ f ∈ tensSub (genSub E V),
      IsSmoothL2 ε (coefMap dual σ (fun c => ((η c : D) : H)) (fun c => ((f c : D) : H))) ∧
      (∀ a b, ∀ g, Formalism.REAL.inUJ ε g →
        Formalism.REAL.Eab ε a b (coefMap dual σ (fun c => ((η c : D) : H)) (fun c => ((f c : D) : H))) g =
          coefMap dual σ (fun c => ((η c : D) : H)) (fun c => ((tensF dual E a b f c : D) : H)) g) ∧
      ∀ k ∈ Kset ε, ∀ f' ∈ tensSub (genSub E V),
        (fun c => ((f' c : D) : H)) = kDiag dual σ k (fun c => ((f c : D) : H)) →
        ∀ g ∈ UJset ε, coefMap dual σ (fun c => ((η c : D) : H)) (fun c => ((f c : D) : H)) (g * k) =
          coefMap dual σ (fun c => ((η c : D) : H)) (fun c => ((f' c : D) : H)) g := by
  intro f hf
  refine ⟨⟨occA_coef_smooth dual hσ _ _ (fun d => hsm (f d)), fun w => ?_⟩,
    fun a b g hg => occA_coef_Eab dual hσ hD _ f a b hg, ?_⟩
  · refine (occA_coef_memLp dual hσ hW η (tensWord dual E w f) hη (occA_tensWord_mem dual w f hf)).ae_eq ?_
    exact Filter.Eventually.of_forall fun g => (occA_coef_Eword dual hσ hD _ w f g.2).symm
  · intro k hk f' _ hff g hg
    show ∑ c, _ = ∑ c, _
    rw [occA_tensGrp_mul dual hσ hg hk, ← hff]
end ReciprocityTheory.ChartRestriction.DS
