-- Prove2me | solution 1 for GlobalTheory.VanishLocCont.tendsto_locCo_uAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:01:57.5273+00:00
-- url     : https://prove2.me/submissions/697ddb96-fa39-43e1-85bd-0df189401e0a

import Mathlib
import Definitions.hex_a9.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UAtMemIsoB
import Definitions.hex_97.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCoefficientTendstoZero
import Theorems.hex_61.hex_19.Thm_GlobalTheory_HasQExpansion_tendsto
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB
open scoped TensorProduct GlobalTheory.VacAny
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.VanishLocCont
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {n n₁ d d₁ : ℕ}
variable {σ : E →ₐ[F] E} {X : Spc F E n} {W : Spc F E d}
namespace GlobalTheory.VanishLocCont
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {σ : E →ₐ[F] E} {n d n₁ d₁ : ℕ}
    {X : Spc F E n} {W : Spc F E d} (M : Model σ X W) (H : Plane E n n₁) (H' : Plane E d d₁) (v : Pl F),
    Tendsto (fun t : Fv F v ⊗[F] E => GlobalTheory.LatVac.locCo M.co v (GlobalTheory.VanishLoc.uAt H H' v t)) (nhds 0) (nhds 0) := by
  intro F E _ _ _ _ _ σ n d n₁ d₁ X W M H H' v
  haveI : IsModuleTopology (Fv F v) (Fv F v ⊗[F] E) := ⟨rfl⟩
  have hc : Continuous (locUAt M H H' v) := IsModuleTopology.continuous_of_linearMap _
  have h := hc.tendsto 0
  rw [map_zero] at h
  exact h
end GlobalTheory.VanishLocCont
