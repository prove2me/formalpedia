-- Prove2me | solution 1 for PI.OmLocU.Orb.adj_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:16:31.219442+00:00
-- url     : https://prove2.me/submissions/853119d0-2f18-4337-83f1-02f0230fb701

import Mathlib
import Definitions.hex_8a.hex_db.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_ProdEta
import Definitions.hex_16.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_OrbAllOfOrthoB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU PI.OmLocU.Orb
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F)) (Λ : Set (Fin n → E))
namespace PI.OmLocU.Orb
theorem _root_.solution (hS : OSub (E := E) v) {a : ℕ} (T : Matrix (Fin a) (Fin a) (Fv F v ⊗[F] E))
    (hT : ∀ i j, T i j ∈ OEv (E := E) v) (i j : Fin a) : T.adjugate i j ∈ OEv (E := E) v := by
  let T' : Matrix (Fin a) (Fin a) (oRing v hS) := fun i j => ⟨T i j, hT i j⟩
  have h2 : ((oRing v hS).subtype.mapMatrix T').adjugate i j = (oRing v hS).subtype (T'.adjugate i j) := by
    rw [← RingHom.map_adjugate]; rfl
  have h3 : (oRing v hS).subtype.mapMatrix T' = T := rfl
  rw [← h3, h2]
  exact (T'.adjugate i j).2
end PI.OmLocU.Orb
