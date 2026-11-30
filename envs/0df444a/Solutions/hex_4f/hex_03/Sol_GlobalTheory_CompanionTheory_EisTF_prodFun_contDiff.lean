-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EisTF.prodFun_contDiff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T22:03:28.864566+00:00
-- url     : https://prove2.me/submissions/d719c17c-ac61-479d-baee-25a9f1520ff0

import Mathlib
import Definitions.hex_e0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_UnitTestFunctions_LiftUnit
import Definitions.hex_a6.hex_4e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelConj
import Definitions.hex_02.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProdFunHasCompactSupport
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing SchwartzMap Classical ContDiff
set_option synthInstance.maxSize 1000
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisTF
open PositivityTheory.RgEis PositivityTheory.RgEis.TF GroundTheory.Global GroundTheory.Automorphic GroundTheory.Global.IdeleGroup
variable {k : Type} [Field k] [NumberField k]
namespace GlobalTheory.CompanionTheory.EisTF
theorem _root_.solution {κ : Type} [Fintype κ] {F : {w : InfinitePlace k // w.IsReal} → (κ → ℝ) → ℝ}
    {G : (κ → ℂ) → ℝ} (hF : ∀ w, ContDiff ℝ (⊤ : ℕ∞) (F w)) (hG : ContDiff ℝ (⊤ : ℕ∞) G) :
    ContDiff ℝ (⊤ : ℕ∞) (prodFun F G) := by
  unfold prodFun
  refine ContDiff.mul (contDiff_prod fun w _ => ContDiff.comp (hF w) (f := fun x : κ → mixedSpace k => fun j => (x j).1 w) ?_)
    (contDiff_prod fun w _ => ContDiff.comp hG (f := fun x : κ → mixedSpace k => fun j => (x j).2 w) ?_)
  · fun_prop
  · fun_prop
end GlobalTheory.CompanionTheory.EisTF
