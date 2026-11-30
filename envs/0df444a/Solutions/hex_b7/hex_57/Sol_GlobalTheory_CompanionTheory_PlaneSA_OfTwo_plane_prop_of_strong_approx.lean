-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.OfTwo.plane_prop_of_strong_approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:56:13.180437+00:00
-- url     : https://prove2.me/submissions/367176a8-9a0d-48d8-ab57-760b4d6a756b

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_fc.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjMemSupp
import Definitions.hex_7f.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjTransposeFrameEmbedding
import Definitions.hex_27.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsOfConjEq
import Definitions.hex_b9.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlanePropOfAllStrongApprox
import Theorems.hex_ad.hex_4f.Thm_GlobalTheory_CompanionTheory_PlaneSA_OfTwo_continuous_iota
import Theorems.hex_36.hex_46.Thm_GlobalTheory_CompanionTheory_PlaneSA_OfTwo_iota_rat
import Theorems.hex_8d.hex_dc.Thm_GlobalTheory_CompanionTheory_PlaneSA_OfTwo_iota_supp
import Theorems.hex_05.hex_bc.Thm_GlobalTheory_CompanionTheory_PlaneSA_OfTwo_iota_surj
import Theorems.hex_9a.hex_be.Thm_GlobalTheory_CompanionTheory_PlaneSA_OfTwo_exists_frame


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology Sa2 Matrix
  GlobalTheory.CompanionTheory.StrongApproxSub
open Formalism.UG (UJ bc)
open scoped TensorProduct Quaternion
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.OfTwo
namespace GlobalTheory.CompanionTheory.PlaneSA.OfTwo
theorem _root_.solution : (∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E),
    IsCMExt F E σ → ∀ β : F, β ≠ 0 → HermitianPlaneStrongApprox σ β) → Sa2.PropPlane := by
  intro hSA F E _ _ _ _ _ σ hcm M J _ hJ S₁ S₂ ε hε u₀ u₁ hnd hnc T₁ T₂ δ hδ
  obtain ⟨β, a, V, P, hβ, ha, h, hP⟩ := exists_frame hcm hJ hnd
  have img : ∀ η : AF F, PlaneSupp σ J η u₀ u₁ = iota h '' SUSupp σ (J2 E β) η := by
    intro η
    ext g
    constructor
    · intro hg
      obtain ⟨y, hy, e⟩ := iota_surj h ha hJ.2 hP hg
      exact ⟨y, hy, e⟩
    · rintro ⟨y, hy, rfl⟩
      exact iota_supp h hP hy
  have hnc2 : ¬ IsCompact (SUSupp σ (J2 E β) ε) := fun hc =>
    hnc (by rw [img ε]; exact hc.image (continuous_iota h))
  have hcl := hSA F E σ hcm β hβ S₁ S₂ ε hε hnc2 T₁ T₂ δ hδ
  rw [img δ]
  rintro _ ⟨g, hg, rfl⟩
  refine closure_mono ?_ (image_closure_subset_closure_image (continuous_iota h) ⟨g, hcl hg, rfl⟩)
  rintro _ ⟨_, ⟨γ, hγ, k, hk, rfl⟩, rfl⟩
  exact ⟨iota h γ, iota_rat h hγ, iota h k, (iota_supp h hP hk).1, map_mul _ _ _⟩
end GlobalTheory.CompanionTheory.PlaneSA.OfTwo
