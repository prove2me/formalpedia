-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Dense.line_hl
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:32:40.697741+00:00
-- url     : https://prove2.me/submissions/667b5411-ed4b-4bbe-8189-c5af95c38052

import Mathlib
import Definitions.hex_ec.hex_00.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ExistsRealStructure
import Definitions.hex_7b.hex_ac.Def_Development_WeilBound_ThetaLifts_SchwartzMoments_SchwartzDqTendsto
import Definitions.hex_c0.hex_36.Def_Development_WeilBound_ThetaLifts_LatticeBasics_RealInvL
import Theorems.hex_33.hex_a0.Thm_GlobalTheory_ThK_Dbl_Dense_at_act
import Theorems.hex_95.hex_b6.Thm_GlobalTheory_ThK_Dbl_Dense_exists_sb_one
import Theorems.hex_52.hex_a3.Thm_GlobalTheory_ThK_Dbl_Dense_heisLine_tens
import Theorems.hex_d7.hex_9b.Thm_GlobalTheory_ThK_Dbl_Dense_pureA_pt
import Theorems.hex_c4.hex_1f.Thm_GlobalTheory_ThK_Dbl_Dense_rOf_add
import Theorems.hex_c1.hex_4f.Thm_GlobalTheory_ThK_Dbl_Dense_tens_rOf
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Dense
open scoped TensorProduct NNReal ENNReal Matrix SchwartzMap LineDeriv
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {κ : Type} [Fintype κ]
variable {F : Type} [Field F] [NumberField F]
variable {E : Type} [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d : ℕ} {Y : Spc F E n} {W : Spc F E d}
variable {M : Model σ Y W} {ψ : AddChar (AF F) ℂ} {om : Rep σ Y W} {k : UA σ Y.J × UA σ W.J}
open scoped Classical
theorem solution (hψ : IsStd ψ) (hs : IsSplitting (adeleClass F) ψ M.co (actAB (cA σ)) om)
    {A : SInf F (Fin n × Fin d) →L[ℂ] SInf F (Fin n × Fin d)} (hA : Impl om k A)
    {u : Matrix (Fin n) (Fin d) (AE F E)} (hu : At (evI F) u) (f G : SInf F (Fin n × Fin d)) (t : ℝ)
    (hG : ∀ x, G x = hl (aOf M u) (lOf M u) t f x) (x : Fin n × Fin d → mixedEmbedding.mixedSpace F) :
    A G x = hl (aOf M (actAB (cA σ) k u)) (lOf M (actAB (cA σ) k u)) t (A f) x := by
  obtain ⟨g, hg, h0⟩ := exists_sb_one (F := F) (κ := Fin n × Fin d)
  have hr : ∀ x z, At (evI F) z → rOf g (x + z) = rOf g x := fun x z hz => rOf_add g x z hz
  have hΦ : pureA F f g ∈ schA F (Fin n × Fin d) := Submodule.subset_span ⟨f, g, hg, rfl⟩
  have e1 : M.heisLine ψ u t (pureA F f g) = pureA F G g := by
    rw [← tens_rOf, heisLine_tens M hψ hu f hr t, tens_rOf]
    congr 1
    funext x
    exact (hG x).symm
  have e2 : om k (M.heisLine ψ u t (pureA F f g)) =
      M.heisLine ψ (actAB (cA σ) k u) t (om k (pureA F f g)) := by
    have := hs.impl k (realAd F t • u) _ hΦ
    rw [actAB, Matrix.mul_smul, Matrix.smul_mul] at this
    exact this
  rw [e1, hA G g hg, hA f g hg, ← tens_rOf, ← tens_rOf, heisLine_tens M hψ (at_act k hu) (A f) hr t] at e2
  have := congrFun e2 (pt x 0)
  simpa [tens_rOf, pureA_pt, h0] using this
