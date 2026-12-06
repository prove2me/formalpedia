-- Prove2me | solution 2 for GlobalTheory.RealAverage.isAutFunSm_gelf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T19:44:34.318911+00:00
-- url     : https://prove2.me/submissions/1f61a590-4d04-450f-abeb-46709e49f9c7

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Definitions.hex_2a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DifferentiableOneP
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionTranslateAtRealPlace
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_65.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RderMemAutFormsCuspForms
import Definitions.hex_ab.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GrowthSizeRWordNeTopOfLe
import Definitions.hex_78.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CompactAverageSmoothFamilyClosedUnderDerivativesStatement
import Definitions.hex_b2.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsSmoothAutomorphicFunctionCompactFamilyAverage
import Theorems.hex_a4.hex_e2.Thm_GlobalTheory_RealAverage_isAutFunSm_RderC
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_37.hex_97.Thm_GlobalTheory_Mem_AutSpace_mem_AFs_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RealAverage
open GlobalTheory.Mem.AutSpace GlobalTheory.PointAtPlaceHom GlobalTheory.Mem.RealTranslate
variable {D : D7} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {V : HSp D} {τ : D.what₂.Tau}
  {K : Type} [TopologicalSpace K] {κ : K → Matrix (Fin V.rank) (Fin V.rank) ℂ}
namespace GlobalTheory.RealAverage
theorem _root_.solution (hθ : IsInfFam θ) (τ' : D.what₂.Tau) (j : ℕ) {ψ : GA D V → ℂ} (h : IsAutFunSm θ V ψ) :
    IsAutFunSm θ V (gelf θ V τ' j ψ) := by
  have key : ∀ l : List ((GA D V → ℂ) → GA D V → ℂ), (∀ f ∈ l, ∀ ψ, IsAutFunSm θ V ψ → IsAutFunSm θ V (f ψ)) →
      IsAutFunSm θ V (l.foldr (fun f acc => f acc) ψ) := by
    intro l hl
    induction l with
    | nil => exact h
    | cons f l ih =>
      exact hl f List.mem_cons_self _ (ih fun g hg => hl g (List.mem_cons_of_mem _ hg))
  unfold gelf
  refine (mem_AFs_iff D θ hθ V _).1 (Submodule.sum_mem _ fun idx _ => (mem_AFs_iff D θ hθ V _).2 (key _ ?_))
  intro f hf
  obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hf
  exact fun ψ hψ => isAutFunSm_RderC hθ τ' _ hψ
end GlobalTheory.RealAverage
