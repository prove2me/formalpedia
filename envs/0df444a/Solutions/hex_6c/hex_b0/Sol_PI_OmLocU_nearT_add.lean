-- Prove2me | solution 1 for PI.OmLocU.nearT_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:34:44.018769+00:00
-- url     : https://prove2.me/submissions/abf026b1-8fa6-4f43-9ae3-e51d7909e4cf

import Mathlib
import Definitions.hex_26.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_OmAtComplZero
import Definitions.hex_31.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_MeasureImageCosets
import Definitions.hex_14.hex_9f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensHI
import Definitions.hex_91.hex_ff.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_HRAddSmul
import Theorems.hex_27.hex_dc.Thm_PI_OmLocU_hR_add_smul
import Theorems.hex_d2.hex_c2.Thm_PI_OmLocU_sigR_sc
import Theorems.hex_e1.hex_29.Thm_PI_OmLocU_unif_int
import Theorems.hex_eb.hex_27.Thm_PI_OmLocU_sc_mul_mem
import Theorems.hex_33.hex_d2.Thm_PI_OmLocU_oev_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain MeasureTheory
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F)) (Λ : Set (Fin n → E))
namespace PI.OmLocU
theorem _root_.solution {a : ℕ} (hSD : IsSDLoc σ J v Λ) {ϖ : Fv F v} (hϖ : IsUnif v ϖ)
    (T : Matrix (Fin a) (Fin a) (Fv F v ⊗[F] E)) (X Z : TupV (E := E) v n a)
    (hX : X ∈ LamT v Λ a) (hZ : Z ∈ LamT v Λ a) (hN : X ∈ NearT v σ J ϖ T) :
    X + sc (E := E) v ϖ • Z ∈ NearT v σ J ϖ T := by
  intro i j
  obtain ⟨c, hc, hce⟩ := hN i j
  have hh : ∀ p q : Fin a, ∀ P Q : TupV (E := E) v n a, P ∈ LamT v Λ a → Q ∈ LamT v Λ a →
      hR (Fv F v) σ J (P p) (Q q) ∈ OEv (E := E) v :=
    fun p q P Q hP hQ => (hSD (Q q)).1 (hQ q) (P p) (hP p)
  have hi := unif_int v hϖ
  refine ⟨c + (hR (Fv F v) σ J (X i) (Z j) + hR (Fv F v) σ J (Z i) (X j) +
      sc (E := E) v ϖ * hR (Fv F v) σ J (Z i) (Z j)), ?_, ?_⟩
  · exact oev_add v hc (oev_add v (oev_add v (hh i j X Z hX hZ) (hh i j Z X hZ hX))
      (sc_mul_mem v hi (hh i j Z Z hZ hZ)))
  · have e1 : gramR (Fv F v) σ J (X + sc (E := E) v ϖ • Z) i j =
        hR (Fv F v) σ J (X i + sc (E := E) v ϖ • Z i) (X j + sc (E := E) v ϖ • Z j) := rfl
    have e2 : gramR (Fv F v) σ J X i j = hR (Fv F v) σ J (X i) (X j) := rfl
    rw [e1, hR_add_smul, sigR_sc]
    rw [e2] at hce
    linear_combination hce
end PI.OmLocU
