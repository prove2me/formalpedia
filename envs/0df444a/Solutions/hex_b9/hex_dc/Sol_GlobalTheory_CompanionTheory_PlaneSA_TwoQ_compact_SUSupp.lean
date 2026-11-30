-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.TwoQ.compact_SUSupp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:50:49.431856+00:00
-- url     : https://prove2.me/submissions/29f995f1-f7a1-4ca8-b34f-12c64658d070

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_4c.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AnisotropicQuaternionNormOneCompactStatement
import Definitions.hex_ee.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinitePlaceNormOneCompactSupportStatement
import Definitions.hex_df.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlaneApproxOfQuaternionApprox
import Theorems.hex_41.hex_87.Thm_GlobalTheory_CompanionTheory_PlaneSA_TwoQ_cont_toHA
import Theorems.hex_5f.hex_f1.Thm_GlobalTheory_CompanionTheory_PlaneSA_TwoQ_toHA_mem_supp
import Theorems.hex_30.hex_66.Thm_GlobalTheory_CompanionTheory_PlaneSA_TwoQ_exists_supp
import Theorems.hex_e3.hex_a8.Thm_GlobalTheory_CompanionTheory_PlaneSA_TwoQ_image_val_eq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open scoped TensorProduct Quaternion
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.TwoQ
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {d β : F}
namespace GlobalTheory.CompanionTheory.PlaneSA.TwoQ
theorem _root_.solution {b : Module.Basis (Fin 2) F E} {ξ : E} (hb0 : b 0 = 1) (hb1 : b 1 = ξ) (σ : E →ₐ[F] E)
    (hξ : ξ ^ 2 = algebraMap F E d) (hσ : σ ξ = -ξ)
    {T : Set (Pl F)} {ε : AF F} (hε1 : ∀ u ∈ T, proj u ε = 1) (hε0 : ∀ u, u ∉ T → proj u ε = 0)
    (hC : IsCompact (SuppAt d β T)) : IsCompact (SUSupp σ (J2 E β) ε) := by
  have hK : IsCompact (Subtype.val ⁻¹' SuppAt d β T : Set {x : Q d β (AF F) // qn x = 1}) := by
    refine Subtype.isCompact_iff.2 ?_
    rw [image_val_eq fun y hy => hy.1]
    exact hC
  convert hK.image (cont_toHA σ hξ hσ) using 1
  ext g
  constructor
  · intro hg
    obtain ⟨x, hx, hT, rfl⟩ := exists_supp hb0 hb1 σ hξ hσ hε0 hg
    exact ⟨⟨x, hx⟩, hT, rfl⟩
  · rintro ⟨⟨x, hx⟩, hT, rfl⟩
    exact toHA_mem_supp σ hξ hσ hε1 hT hx
end GlobalTheory.CompanionTheory.PlaneSA.TwoQ
