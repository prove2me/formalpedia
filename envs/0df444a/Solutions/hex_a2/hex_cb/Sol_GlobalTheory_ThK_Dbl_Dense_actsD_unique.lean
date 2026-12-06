-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Dense.actsD_unique
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:56:51.525289+00:00
-- url     : https://prove2.me/submissions/c92cd10e-3dd8-4192-88e0-7b82bd0f5caf

import Mathlib
import Definitions.hex_bc.hex_ad.Def_Development_WeilBound_ThetaLifts_LatticeBasics_IsCompactIntV
import Definitions.hex_99.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_ExtensionEmbeddingEvInfRealAd
import Definitions.hex_98.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_EqZeroOfPiInf
import Definitions.hex_9e.hex_87.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_ExistsAdelePiInf
import Definitions.hex_ec.hex_00.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ExistsRealStructure
import Theorems.hex_23.hex_27.Thm_GlobalTheory_ThK_Dbl_Dense_hasDerivAt_dOp
import Theorems.hex_e2.hex_70.Thm_GlobalTheory_ThK_Dbl_Dense_pf_eq_prod
import Theorems.hex_ba.hex_f0.Thm_GlobalTheory_ThK_Dbl_Dense_pf_mem
import Theorems.hex_d7.hex_9b.Thm_GlobalTheory_ThK_Dbl_Dense_pureA_pt
import Theorems.hex_c4.hex_1f.Thm_GlobalTheory_ThK_Dbl_Dense_rOf_add
import Theorems.hex_a5.hex_b8.Thm_GlobalTheory_ThK_Dbl_Dense_stdF_mem
import Theorems.hex_c1.hex_4f.Thm_GlobalTheory_ThK_Dbl_Dense_tens_rOf
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.ThK.Dbl.Dense
open scoped TensorProduct NNReal Matrix SchwartzMap LineDeriv
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
section Tens
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
theorem good_std : Good (stdF (F := F) κ) := ⟨stdF_mem, .of_forall fun _ => rfl⟩
end Tens
end GlobalTheory.ThK.Dbl.Dense
end
end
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
open scoped TensorProduct NNReal Matrix SchwartzMap LineDeriv
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {X : Spc F E n} {W : Spc F E d}
open scoped Classical
theorem solution (M : Model σ X W) {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ)
    {u : Matrix (Fin n) (Fin d) (AE F E)} (hu : At (evI F) u) {f f₁ : SInf F (Fin n × Fin d)}
    (h : ActsD (evI F) (M.heisLine ψ u) f f₁) :
    f₁ = dOp (fun i => evI F ((M.co.e u).1 i)) (fun i => evI F ((M.co.e u).2 i)) f := by
  have hg := pf_mem (good_std (F := F) (κ := Fin n × Fin d))
  have h0 : pf (stdF (F := F) (Fin n × Fin d)) 0 = 1 := by
    rw [pf_eq_prod ∅ 0 fun u _ => ⟨rfl, fun i => by simp⟩, Finset.prod_empty]
  ext x
  have hr : Rest (evI F) f (rOf (pf (stdF (Fin n × Fin d)))) :=
    ⟨fun x z hz => rOf_add _ x z hz, Submodule.subset_span ⟨f, _, hg, rfl⟩⟩
  have hab : ∀ t, evI F t = 0 → t • M.co.e u = 0 := fun t ht => by rw [← map_smul, hu t ht, map_zero]
  have h1 := h _ hr (pt x 0)
  have h2 := hasDerivAt_dOp ψ hψ _ _ (fun t ht => congrArg Prod.fst (hab t ht)) (fun t ht => congrArg Prod.snd (hab t ht))
    f _ hr (pt x 0)
  simp only [Model.heisLine, Darboux.rho, map_smul] at h1
  have := h1.unique h2
  simpa [tens_rOf, pureA_pt, h0] using this
