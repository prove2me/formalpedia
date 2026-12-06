-- Prove2me | solution 1 for GlobalTheory.ThK.PlaneEv.ins0_mul_plane
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:31:28.836629+00:00
-- url     : https://prove2.me/submissions/43a9a4c3-e84a-46b2-a4b3-dff6738dcb2c

import Mathlib
import Definitions.hex_b9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordinatesInsertZero
import Definitions.hex_ca.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfPlaneDerivativeVanishing
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_05.hex_89.Thm_GlobalTheory_Mass_IsFinProj_surjective
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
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
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.PlaneEv
open scoped Classical
namespace GlobalTheory.ThK.PlaneEv
theorem _root_.solution {F : Type} [Field F] [NumberField F] {n d d₁ : ℕ} (hd : d = d₁ + 2)
    (x₁ : Fin n × Fin d₁ → mixedEmbedding.mixedSpace F) (β : Fin n × Fin d → mixedEmbedding.mixedSpace F)
    (hβ : IsPl hd β) (i : Fin n × Fin d) : ins0 hd x₁ i * β i = 0 := by
  obtain ⟨j, rfl⟩ := (idx hd).symm.surjective i
  rcases j with q | q
  · rw [hβ q, mul_zero]
  · rw [planeZeroInsertion_apply_inr, zero_mul]
end GlobalTheory.ThK.PlaneEv
