-- Prove2me | solution 1 for GlobalTheory.MulVecTensorResolution.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:54:50.336364+00:00
-- url     : https://prove2.me/submissions/fb19bbbb-deca-45e5-8318-4daa69f6cf64

import Mathlib
import Definitions.hex_be.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SphericalEisensteinSeriesOnGroup
import Definitions.hex_d8.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StabiliserEqCentraliserCartan
import Definitions.hex_72.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ArchimedeanMajorantStabilisersConjugate
import Definitions.hex_2b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsPolynomialFockThetaVectorWeilOperatorCartan
import Definitions.hex_7e.hex_7d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LowerLiftsZeroOfWittIdxEqZero
import Definitions.hex_57.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MulVecMapResolution
import Theorems.hex_a7.hex_e3.Thm_GlobalTheory_MulVecTensorResolution_map_mem_latLoc
import Theorems.hex_fc.hex_f9.Thm_GlobalTheory_MulVecTensorResolution_mulVec_map_resolution
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.MulVecTensorResolution
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
namespace GlobalTheory.MulVecTensorResolution
theorem _root_.solution : ∀ {F E : Type} [inst : Field F] [inst_1 : NumberField F] [inst_2 : Field E] [inst_3 : Algebra F E] {n m t : ℕ} {e e' : Matrix (Fin n) (Fin t) E} {i₀ : Matrix (Fin n) (Fin m) E} {qX qY : Matrix (Fin t) (Fin n) E} {q0 : Matrix (Fin m) (Fin n) E}, e * qX + i₀ * q0 + e' * qY = (1 : Matrix (Fin n) (Fin n) E) → qX * e = (1 : Matrix (Fin t) (Fin t) E) → qX * i₀ = (0 : Matrix (Fin t) (Fin m) E) → qX * e' = (0 : Matrix (Fin t) (Fin t) E) → q0 * e = (0 : Matrix (Fin m) (Fin t) E) → q0 * i₀ = (1 : Matrix (Fin m) (Fin m) E) → q0 * e' = (0 : Matrix (Fin m) (Fin t) E) → qY * e = (0 : Matrix (Fin t) (Fin t) E) → qY * i₀ = (0 : Matrix (Fin t) (Fin m) E) → qY * e' = (1 : Matrix (Fin t) (Fin t) E) → ∀ {L : Submodule (NumberField.RingOfIntegers E) (Fin n → E)} {L' : Submodule (NumberField.RingOfIntegers E) (Fin m → E)} {L₁ : Submodule (NumberField.RingOfIntegers E) (Fin t → E)}, (∀ (z : Fin n → E), z ∈ L ↔ Matrix.mulVec qX z ∈ L₁ ∧ Matrix.mulVec q0 z ∈ L' ∧ Matrix.mulVec qY z ∈ L₁) → ∀ (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) (y : Fin n → TensorProduct F (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv F v) E), y ∈ GlobalTheory.AdelicU.latLoc F L v ↔ Matrix.mulVec (Matrix.map qX fun (x : E) ↦ (1 : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv F v) ⊗ₜ[F] x) y ∈ GlobalTheory.AdelicU.latLoc F L₁ v ∧ Matrix.mulVec (Matrix.map q0 fun (x : E) ↦ (1 : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv F v) ⊗ₜ[F] x) y ∈ GlobalTheory.AdelicU.latLoc F L' v ∧ Matrix.mulVec (Matrix.map qY fun (x : E) ↦ (1 : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv F v) ⊗ₜ[F] x) y ∈ GlobalTheory.AdelicU.latLoc F L₁ v := by
  intro F E _ _ _ _ n m t e e' i₀ qX qY q0 hsum hXe hXi hXe' h0e h0i h0e' hYe hYi hYe' L L' L₁ hL v y
  have mX : ∀ x ∈ L, Matrix.mulVec qX x ∈ L₁ := fun x hx => ((hL x).1 hx).1
  have m0 : ∀ x ∈ L, Matrix.mulVec q0 x ∈ L' := fun x hx => ((hL x).1 hx).2.1
  have mY : ∀ x ∈ L, Matrix.mulVec qY x ∈ L₁ := fun x hx => ((hL x).1 hx).2.2
  have me : ∀ x ∈ L₁, Matrix.mulVec e x ∈ L := fun x hx => (hL _).2
    ⟨by rw [Matrix.mulVec_mulVec, hXe, Matrix.one_mulVec]; exact hx,
     by rw [Matrix.mulVec_mulVec, h0e, Matrix.zero_mulVec]; exact zero_mem _,
     by rw [Matrix.mulVec_mulVec, hYe, Matrix.zero_mulVec]; exact zero_mem _⟩
  have mi : ∀ x ∈ L', Matrix.mulVec i₀ x ∈ L := fun x hx => (hL _).2
    ⟨by rw [Matrix.mulVec_mulVec, hXi, Matrix.zero_mulVec]; exact zero_mem _,
     by rw [Matrix.mulVec_mulVec, h0i, Matrix.one_mulVec]; exact hx,
     by rw [Matrix.mulVec_mulVec, hYi, Matrix.zero_mulVec]; exact zero_mem _⟩
  have me' : ∀ x ∈ L₁, Matrix.mulVec e' x ∈ L := fun x hx => (hL _).2
    ⟨by rw [Matrix.mulVec_mulVec, hXe', Matrix.zero_mulVec]; exact zero_mem _,
     by rw [Matrix.mulVec_mulVec, h0e', Matrix.zero_mulVec]; exact zero_mem _,
     by rw [Matrix.mulVec_mulVec, hYe', Matrix.one_mulVec]; exact hx⟩
  constructor
  · intro hy
    exact ⟨map_mem_latLoc qX mX hy, map_mem_latLoc q0 m0 hy, map_mem_latLoc qY mY hy⟩
  · rintro ⟨h1, h2, h3⟩
    have key : y = Matrix.mulVec (Matrix.map e fun x : E ↦ (1 : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv F v) ⊗ₜ[F] x)
          (Matrix.mulVec (Matrix.map qX fun x : E ↦ (1 : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv F v) ⊗ₜ[F] x) y) +
        Matrix.mulVec (Matrix.map i₀ fun x : E ↦ (1 : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv F v) ⊗ₜ[F] x)
          (Matrix.mulVec (Matrix.map q0 fun x : E ↦ (1 : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv F v) ⊗ₜ[F] x) y) +
        Matrix.mulVec (Matrix.map e' fun x : E ↦ (1 : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv F v) ⊗ₜ[F] x)
          (Matrix.mulVec (Matrix.map qY fun x : E ↦ (1 : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv F v) ⊗ₜ[F] x) y) :=
      mulVec_map_resolution
        (Algebra.TensorProduct.includeRight : E →ₐ[F] Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv F v ⊗[F] E).toRingHom hsum y
    rw [key]
    exact add_mem (add_mem (map_mem_latLoc e me h1) (map_mem_latLoc i₀ mi h2)) (map_mem_latLoc e' me' h3)
end GlobalTheory.MulVecTensorResolution
