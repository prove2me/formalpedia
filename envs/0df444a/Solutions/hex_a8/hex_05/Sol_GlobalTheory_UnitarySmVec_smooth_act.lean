-- Prove2me | solution 1 for GlobalTheory.UnitarySmVec.smooth_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:05:30.215794+00:00
-- url     : https://prove2.me/submissions/798512c7-9b9d-4161-bf51-c9d0a25533d7

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_40.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothVectorsSubspaceStableSobolevFormDeriv
import Theorems.hex_b7.hex_b8.Thm_GlobalTheory_UnitarySmVec_det_unit
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_UnitarySmVec_lie_conj
import Theorems.hex_81.hex_b2.Thm_GlobalTheory_UnitarySmVec_pr_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.UnitarySmVec
open Filter Topology
variable {n : ℕ} {Hm : Mt n} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {σ : Mt n → (H →L[ℂ] H)}
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
namespace GlobalTheory.UnitarySmVec
theorem _root_.solution (hu : IsUnit Hm.det) (hσ : IsURepOn (Formalism.QuantumDeterminants.UH Hm) σ) {v : H} (hv : SmoothVec (lieH Hm) σ v)
    {g : Mt n} (hg : g ∈ Formalism.QuantumDeterminants.UH Hm) : SmoothVec (lieH Hm) σ (σ g v) := by
  intro k Xs h
  have h' : ∀ i, g⁻¹ * Xs i * g ∈ lieH Hm := fun i => lie_conj hu (h i) hg
  convert ((σ g).restrictScalars ℝ).contDiff.comp (hv k _ h') using 2 with t
  show (σ (pr Xs t) ∘L σ g) v = (σ g ∘L σ (pr (fun i => g⁻¹ * Xs i * g) t)) v
  rw [← hσ.1.2 _ (pr_mem hu _ h _) _ hg, ← hσ.1.2 _ hg _ (pr_mem hu _ h' _), pr_conj (det_unit hu hg)]
end GlobalTheory.UnitarySmVec
