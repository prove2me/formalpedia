-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.OfTwo.exists_of_conj_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:04:34.877997+00:00
-- url     : https://prove2.me/submissions/f302e90d-2466-409c-89aa-961e01c8b05d

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_fc.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjMemSupp
import Definitions.hex_7f.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjTransposeFrameEmbedding
import Definitions.hex_27.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsOfConjEq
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Formalism.UG Sa2 Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.OfTwo
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
namespace GlobalTheory.CompanionTheory.PlaneSA.OfTwo
theorem _root_.solution [NumberField E] {σ : E →ₐ[F] E} (h : IsCMExt F E σ) {x : E} (hx : σ x = x) :
    ∃ t : F, algebraMap F E t = x := by
  haveI := Subalgebra.isSimpleOrder_of_finrank h.2.2.1
  haveI := h.2.1
  rcases eq_bot_or_eq_top (AlgHom.equalizer σ (AlgHom.id F E)) with h1 | h1
  · have : x ∈ AlgHom.equalizer σ (AlgHom.id F E) := hx
    rw [h1] at this
    exact Algebra.mem_bot.1 this
  · exfalso
    obtain ⟨τ⟩ : Nonempty (E →+* ℂ) := inferInstance
    apply IsTotallyComplex.complexEmbedding_not_isReal τ
    rw [ComplexEmbedding.isReal_iff]
    ext y
    have hy : y ∈ AlgHom.equalizer σ (AlgHom.id F E) := h1 ▸ Algebra.mem_top
    have hy' : σ y = y := hy
    have := h.2.2.2 τ y
    rw [hy'] at this
    exact this.symm
end GlobalTheory.CompanionTheory.PlaneSA.OfTwo
