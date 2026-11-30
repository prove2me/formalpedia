-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.TwoQ.exists_split_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:02:02.930962+00:00
-- url     : https://prove2.me/submissions/b19079f9-6d10-4509-962c-831e1f21f99f

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_4c.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AnisotropicQuaternionNormOneCompactStatement
import Definitions.hex_ee.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinitePlaceNormOneCompactSupportStatement
import Definitions.hex_df.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlaneApproxOfQuaternionApprox
import Theorems.hex_e3.hex_31.Thm_GlobalTheory_CompanionTheory_PlaneSA_TwoQ_idem_proj
import Theorems.hex_b9.hex_dc.Thm_GlobalTheory_CompanionTheory_PlaneSA_TwoQ_compact_SUSupp
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_86.hex_ac.Thm_GlobalTheory_T_anisotropic_quaternion_norm_one_compact
import Theorems.hex_17.hex_c2.Thm_GlobalTheory_T_finite_place_norm_one_compact_support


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
theorem _root_.solution {ξ : E} {b : Module.Basis (Fin 2) F E} (hb0 : b 0 = 1) (hb1 : b 1 = ξ) (σ : E →ₐ[F] E)
    (hξ : ξ ^ 2 = algebraMap F E d) (hσ : σ ξ = -ξ)
    {S₁ : Finset (InfinitePlace F)} {S₂ : Finset (HeightOneSpectrum (𝓞 F))} {ε : AF F} (hε : IsPlacesIdem S₁ S₂ ε)
    (hnc : ¬ IsCompact (SUSupp σ (J2 E β) ε)) :
    ∃ s ∈ (S₁.disjSum S₂ : Finset (Pl F)), ∃ x : Q d β (Kp s), x ≠ 0 ∧ qn x = 0 := by
  have hε1 : ∀ u ∈ ((S₁.disjSum S₂ : Finset (Pl F)) : Set (Pl F)), proj u ε = 1 := fun u hu =>
    (idem_proj hε u).1 (Finset.mem_coe.1 hu)
  have hε0 : ∀ u, u ∉ ((S₁.disjSum S₂ : Finset (Pl F)) : Set (Pl F)) → proj u ε = 0 := fun u hu =>
    (idem_proj hε u).2 (fun h => hu (Finset.mem_coe.2 h))
  by_contra hno
  push_neg at hno
  refine hnc (compact_SUSupp hb0 hb1 σ hξ hσ hε1 hε0 (GlobalTheory.T.finite_place_norm_one_compact_support d β _ fun s hs => ?_))
  exact GlobalTheory.T.anisotropic_quaternion_norm_one_compact d β s fun x hx => by_contra fun h => hno s hs x h hx
end GlobalTheory.CompanionTheory.PlaneSA.TwoQ
