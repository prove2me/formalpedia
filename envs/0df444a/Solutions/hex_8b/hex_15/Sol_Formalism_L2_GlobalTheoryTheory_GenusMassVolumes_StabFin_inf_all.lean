-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.StabFin.inf_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T08:59:59.95509+00:00
-- url     : https://prove2.me/submissions/baa6e1e1-7545-4a10-a416-eb436fa3633c

import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_2a.hex_8b.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_ExistsDenOfIsCompact
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_aa.hex_59.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EmbeddingTypeJumps
import Definitions.hex_1b.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassDecomp
import Theorems.hex_56.hex_6c.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_StabFin_infMat_unitary
import Theorems.hex_ac.hex_1b.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_StabFin_Jpq_zero
import Theorems.hex_4d.hex_68.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_StabFin_upq_of_unitary
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_cc.hex_63.Thm_Formalism_UG_P_Jpq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.StabFin
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
open Formalism.L2.GlobalTheoryTheory.FiltrationBoundaryCriterion.CompactFixesLatticeTheory (SS intOE intAd)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E]
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.StabFin
theorem _root_.solution (σ : E →ₐ[F] E) (hσ : ∀ a, σ a = star a)
    (hfix : ∀ x : F, star (algebraMap F E x) = algebraMap F E x)
    (W : Formalism.BasicNotions.HSpace E) (hW : W.SigOK) (τ : E →+* ℂ) (hτs : ∀ a, τ (star a) = starRingEnd ℂ (τ a))
    (hsig : W.sig τ = (W.rank, 0)) (θ : Ainf F ⊗[F] E →+* ℂ) (hθ : IsInfEmb τ θ)
    (A : Matrix (Fin W.rank ⊕ Fin 0) (Fin W.rank) ℂ)
    (hA : A.conjTranspose * Formalism.UG.Jpq W.rank 0 * A = W.gram.map τ) (h : HA (AF F) σ W.gram) :
    ∃ b ∈ (Set.univ : Set (Formalism.BasicNotions.UpqT W.rank 0)),
      Formalism.BasicNotions.UpqT.mat b * A = A * infMat σ W.gram θ h := by
  have hJ : IsUnit (W.gram.map τ).det := by
    have h0 := hW τ
    rw [hsig] at h0
    obtain ⟨e, P', hP⟩ := h0
    have hd := congrArg Matrix.det hP
    rw [Jpq_zero, Matrix.det_one, Matrix.det_mul, Matrix.det_mul, Matrix.det_reindex_self] at hd
    refine isUnit_iff_ne_zero.mpr fun h0 => ?_
    rw [h0, mul_zero, zero_mul] at hd
    exact zero_ne_one hd
  obtain ⟨b, hb⟩ := upq_of_unitary A _ _ hJ hA (infMat_unitary σ hσ hfix τ hτs θ hθ W.gram h)
  exact ⟨b, Set.mem_univ _, hb⟩
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.StabFin
