-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SaGen.NotCompact.exists_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:30:13.540977+00:00
-- url     : https://prove2.me/submissions/358886dd-8b96-4108-ad11-b7ecd9be85cb

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_24.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryLiftDetOneApproxPair
import Definitions.hex_7d.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorFieldOrSplitIdempotent
import Definitions.hex_3f.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryLiftDetOneAdelicApprox
import Theorems.hex_5a.hex_64.Thm_GlobalTheory_CompanionTheory_SaGen_NotCompact_qr_unitary
import Theorems.hex_8d.hex_fa.Thm_GlobalTheory_CompanionTheory_SaGen_LiftPlane_det_qr
import Theorems.hex_ea.hex_f6.Thm_GlobalTheory_CompanionTheory_SaGen_LiftPlane_hform_incV
import Theorems.hex_77.hex_97.Thm_GlobalTheory_CompanionTheory_SaGen_LiftPlane_iB_mul_one_tmul
import Theorems.hex_b4.hex_2d.Thm_GlobalTheory_CompanionTheory_SaGen_LiftPlane_qr_mulVec
import Theorems.hex_27.hex_45.Thm_GlobalTheory_CompanionTheory_SaGen_LiftPlane_sigR_incl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.NotCompact
open GlobalTheory.CompanionTheory.SaGen.LiftPlane (det_qr qr_mulVec iB_mul_one_tmul sigR_incl hform_incV)
variable {F E K : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [NontriviallyNormedField K] [Algebra F K]
variable {σ : E →ₐ[F] E} {M : ℕ} {J : Matrix (Fin M) (Fin M) E}
namespace GlobalTheory.CompanionTheory.SaGen.NotCompact
theorem _root_.solution (hc : ∀ t, sigR K σ (sigR K σ t) = t) (hJ : ∀ i j, σ (J j i) = J i j)
    (u : Fin M → K ⊗[F] E) (k : K ⊗[F] E) (hk : k + sigR K σ k = 0) (hu : hR K σ J u u = 0) :
    ∃ g : HA K σ J, ((HA.mat K σ J g).1 : Matrix (Fin M) (Fin M) (K ⊗[F] E)) = qr (sigR K σ) (JR K J) u k ∧
      ((HA.mat K σ J g).1 : Matrix (Fin M) (Fin M) (K ⊗[F] E)).det = 1 := by
  have hdet : (qr (sigR K σ) (JR K J) u k).det = 1 := by
    rw [det_qr]
    have hu' : Formalism.UG.hform (sigR K σ) (JR K J) u u = 0 := hu
    rw [hu', mul_zero, add_zero]
  have hJ' : ∀ i j, sigR K σ (JR K J j i) = JR K J i j := fun i j => map_mem_HermR K σ J hJ i j
  refine ⟨(⟨Matrix.GeneralLinearGroup.mk'' _ (isUnit_iff_exists_inv.2 ⟨1, (mul_one _).trans hdet⟩),
    qr_unitary _ hc _ hJ' u k hk hu⟩ : HR K σ J), rfl, hdet⟩
end GlobalTheory.CompanionTheory.SaGen.NotCompact
