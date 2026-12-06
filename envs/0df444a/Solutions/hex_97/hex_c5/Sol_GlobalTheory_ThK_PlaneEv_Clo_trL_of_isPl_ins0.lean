-- Prove2me | solution 1 for GlobalTheory.ThK.PlaneEv.Clo.trL_of_isPl_ins0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:29:29.98846+00:00
-- url     : https://prove2.me/submissions/d0f7659f-d829-4cef-85a3-bc259f957ff3

import Mathlib
import Definitions.hex_b9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordinatesInsertZero
import Definitions.hex_9f.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneEvaluationClosureDerivatives
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_1a.hex_98.Thm_GlobalTheory_ThK_PlaneEv_ins0_dotProduct
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneEv
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.PlaneEv GlobalTheory.ThK.PlaneEv.Clo
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
variable {n d d₁ : ℕ} (hd : d = d₁ + 2)
namespace GlobalTheory.ThK.PlaneEv.Clo
theorem _root_.solution (γ : Fin n × Fin d → mixedEmbedding.mixedSpace F) (hγ : IsPl hd γ)
    (b₁ : Fin n × Fin d₁ → mixedEmbedding.mixedSpace F) : trL (ins0 hd b₁) γ = 0 := by
  rw [trL_apply]
  have : (∑ i, γ i * ins0 hd b₁ i) = ins0 hd b₁ ⬝ᵥ γ := by rw [dotProduct_comm]; rfl
  rw [this, ins0_dotProduct]
  have h0 : (fun p => γ ((idx hd).symm (Sum.inl p))) = 0 := funext hγ
  rw [h0, dotProduct_zero, map_zero]
end GlobalTheory.ThK.PlaneEv.Clo
