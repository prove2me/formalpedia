-- Prove2me | solution 1 for GlobalTheory.ThK.so_stable_arch
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:57:32.111281+00:00
-- url     : https://prove2.me/submissions/edcd12f8-c4ba-45d7-89c6-a58a84b8187e

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzPreservingOperatorLocalStructureStatement
import Definitions.hex_cb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SoTypeStableArchimedean
import Theorems.hex_15.hex_a4.Thm_GlobalTheory_ArchComm_weil_rho_comm
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_8f.hex_27.Thm_GlobalTheory_T_schwartz_preserving_operator_local_structure
import Theorems.hex_08.hex_d0.Thm_GlobalTheory_WeilM_IsUWeilPair_isUSplitting


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.ThK
namespace GlobalTheory.ThK
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W),
    IsTriple B G X om om' → ∀ g' ∈ UAt σ G.V' (evI F), ∀ h ∈ UAt σ G.W (evI F), ∀ Φ' ∈ G.M'.So B.ψ B.τ₁,
      om' (g', h) Φ' ∈ G.M'.So B.ψ B.τ₁ := by
  intro hK F E _ _ _ _ _ σ B a a' G X om om' hT g' hg' h hh Φ' hΦ'
  have hS := IsUWeilPair.isUSplitting hT.weil'
  unfold Model.So at hΦ' ⊢
  refine (Submodule.span_le (p := (Submodule.span ℂ _).comap (om' (g', h)))).2 ?_ hΦ'
  rintro _ ⟨f, φ, hφ, hcof, h1, rfl⟩
  obtain ⟨f₁, hf₁⟩ := GlobalTheory.T.schwartz_preserving_operator_local_structure hK.base F E σ B a' (a + a') G.V' G.W G.M' _ _ _ _ hT.base hT.geo.hV' hT.geo.hW hT.geo.hM'
    (om' (g', h)) (fun Φ hΦ => hS.pres (g', h) Φ hΦ)
    (fun v w hw Φ hΦ => GlobalTheory.ArchComm.weil_rho_comm hT.weil' hg' hh v w hw Φ hΦ) f φ hφ hcof
  rw [SetLike.mem_coe, Submodule.mem_comap, hf₁]
  exact Submodule.subset_span ⟨f₁, φ, hφ, hcof, h1, rfl⟩
end GlobalTheory.ThK
