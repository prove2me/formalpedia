-- Prove2me | solution 1 for GlobalTheory.UnipCocptHerm.cocompact_unip_eps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:56:16.967695+00:00
-- url     : https://prove2.me/submissions/3f61dc3b-be1e-47cf-885a-50ba86aabe2b

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_2e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneComplementDet
import Definitions.hex_00.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianPlaneUnipotentIdentity
import Theorems.hex_5e.hex_98.Thm_GlobalTheory_UnipCocptHerm_mem_unip_iff_h
import Theorems.hex_17.hex_f9.Thm_GlobalTheory_UnipCocptHerm_isHermND_one
import Theorems.hex_6d.hex_cb.Thm_GlobalTheory_UnipCocptHerm_eps_sq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_df.hex_65.Thm_GlobalTheory_SiegelSet_sigma_sigma
import Theorems.hex_eb.hex_11.Thm_GlobalTheory_UnipCocptForm_cocompact_of_mem
import Theorems.hex_c7.hex_40.Thm_GlobalTheory_UnipCocptForm_cocompact_unip_form
import Theorems.hex_9d.hex_9a.Thm_GlobalTheory_UnipCocptForm_isIsoCols_smul_map_of_isotropic_pair


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
noncomputable section
namespace GlobalTheory.UnipCocptHerm
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ →
    ∀ (n n₁ : ℕ) (W : Spc F E n) (W₁ : Spc F E n₁) (H : Plane E n n₁), n = n₁ + 2 → form σ W.J H.x H.x = 0 →
    form σ W.J H.y H.y = 0 → form σ W.J H.x H.y = 1 →
    (∀ u, form σ W.J (H.ι *ᵥ u) H.x = 0 ∧ form σ W.J (H.ι *ᵥ u) H.y = 0) → H.ιᵀ * W.J * H.ι.map σ = W₁.J →
    ∀ ε : F, (∀ i j, σ (W.J j i) = algebraMap F E ε * W.J i j) → W.J.det ≠ 0 → W₁.J.det ≠ 0 →
    ∃ K : Set (unip σ W H), IsCompact K ∧ ∀ u : unip σ W H, ∃ γ ∈ (ratU σ W.J).subgroupOf (unip σ W H), γ * u ∈ K := by
  intro F E _ _ _ _ _ σ hcm n n₁ W W₁ H hn hxx hyy hxy horth hg ε hε hJ hJ₁
  have hσ := GlobalTheory.SiegelSet.sigma_sigma hcm
  rcases mul_self_eq_one_iff.1 (GlobalTheory.UnipCocptHerm.eps_sq σ hσ W.J H.x H.y hxy ε hε) with h | h
  · subst h
    have hherm : ∀ i j, σ (W.J j i) = W.J i j := fun i j => by rw [hε, map_one, one_mul]
    exact GlobalTheory.UnipCocptForm.cocompact_of_mem σ hcm W H 1 one_ne_zero
      (GlobalTheory.UnipCocptHerm.isHermND_one σ W.J hherm hJ hσ)
      (GlobalTheory.UnipCocptForm.isIsoCols_smul_map_of_isotropic_pair σ W.J H.x H.y hxx hxy hσ 1)
      (GlobalTheory.UnipCocptHerm.mem_unip_iff_h σ hσ W W₁.J H hherm hn hxx hyy hxy horth hg hJ₁ 1 one_ne_zero)
  · subst h
    have hskew : ∀ i j, σ (W.J j i) = -W.J i j := fun i j => by rw [hε, map_neg, map_one, neg_one_mul]
    exact GlobalTheory.UnipCocptForm.cocompact_unip_form W W₁ H hcm hskew hn hxx hyy hxy horth hg hJ hJ₁
end GlobalTheory.UnipCocptHerm
