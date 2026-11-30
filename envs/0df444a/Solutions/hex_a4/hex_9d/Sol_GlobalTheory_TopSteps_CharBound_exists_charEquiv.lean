-- Prove2me | solution 1 for GlobalTheory.TopSteps.CharBound.exists_charEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:44:39.294306+00:00
-- url     : https://prove2.me/submissions/98052cfb-592a-485f-8d8f-e5bb8fca73b1

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleCocycleNegCharPowerMemCoboundariesStatement
import Definitions.hex_71.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TrivialLineAdmissibleCocyclesNotIndependentStatement
import Definitions.hex_b4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrComplete
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_c3.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearIndependentOfIndepMod
import Theorems.hex_35.hex_48.Thm_GlobalTheory_TopSteps_CharBound_exists_resEquiv
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ff.hex_79.Thm_GlobalTheory_AdmLoc_SameSS_symm
import Theorems.hex_88.hex_4b.Thm_GlobalTheory_AdmLoc_SameSS_trans
import Theorems.hex_c6.hex_03.Thm_GlobalTheory_IndefiniteRowSideFullHecke_AdmissibleTwistedCharClasses_twCoef_Wchi
import Theorems.hex_9a.hex_27.Thm_GlobalTheory_Models_EPolyModel_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TopSteps GlobalTheory.TopSteps.CharBound
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries TensorProduct
open Formalism.MainNotions.N (twistRep coefRep)
open ReciprocityTheory.Def (Z1 H1)
namespace GlobalTheory.TopSteps.CharBound
theorem _root_.solution {G : Type} [Group G] [TopologicalSpace G] {Qp LL O k : Type} [Field Qp] [Field LL]
    [Algebra Qp LL] [CommRing O] [Algebra O LL] [TopologicalSpace LL] [Field k] [Algebra O k]
    (Γ : GalData G Qp LL O) (hs : Function.Surjective (algebraMap O k))
    (hk : ∀ x, algebraMap O k x = 0 ↔ Γ.lam ∣ x) (ω : G →* kˣ) (hω : ∀ σ, (ω σ : k) = algebraMap O k (Γ.ε σ))
    (c : ℕ) :
    ∃ q : (O ⊗[O] GlobalTheory.IndefiniteRowSideFullHecke.InvariantsVanishing.resK Γ) ≃ₗ[O] (Fin (chr (ω ^ (-((c : ℤ) - 1)))).m → k),
      ∀ g x, q (twCoef (Γ.Wchi c) Γ.χ₁ _ g x) = (chr (ω ^ (-((c : ℤ) - 1)))).ρ g (q x) := by
  obtain ⟨r, -⟩ := exists_resEquiv hs hk
  refine ⟨((TensorProduct.lid O _).trans r).trans (LinearEquiv.funUnique (Fin 1) O k).symm, fun g x => ?_⟩
  rw [GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleTwistedCharClasses.twCoef_Wchi, map_smul]
  have h : ω g = Units.map (algebraMap O k : O →* k) (Γ.ε g) := Units.ext (hω g)
  have h2 : (((ω ^ (-((c : ℤ) - 1))) g : kˣ) : k) = algebraMap O k ((Γ.ε g) ^ (-((c : ℤ) - 1)) : Oˣ) := by
    rw [MonoidHom.zpow_apply, h, ← map_zpow]; rfl
  have h3 : ∀ (θ : G →* kˣ) (v : Fin 1 → k), (chr θ).ρ g v = (θ g : k) • v := fun _ _ => rfl
  rw [h3, h2, algebraMap_smul]
end GlobalTheory.TopSteps.CharBound
