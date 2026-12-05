-- Prove2me | solution 1 for PositivityTheory.Mix.Adapt.mask_mem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:44:22.697112+00:00
-- url     : https://prove2.me/submissions/2ad7bbfc-6c06-4cc4-93e4-fff81e80756c

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_1f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianTensorSkewHermitianLatticeOpenCompact
import Definitions.hex_60.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAddCharSymplecticLocalLatticeEqOne
import Definitions.hex_8d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallySelfDualLatticeIndicatorIsVacuum
import Definitions.hex_e2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AddCharHalfTraceTensorLatticeHeisenbergCocycle
import Definitions.hex_66.hex_20.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_AdaptC
import Theorems.hex_d0.hex_85.Thm_PositivityTheory_Mix_Adapt_frame_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open PositivityTheory PositivityTheory.Mix PositivityTheory.Mix.Adapt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d n₁ d₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁} {κ₀ : Type} [Fintype κ₀]
  (ε : Fin n × Fin d ≃ κ₀ ⊕ Fin n₁ × Fin d₁)
variable {m m₁ i₀ i₁ : ℕ} {Y : Spc F E m} {Y₁ : Spc F E m₁} {B : Base F E} {H : Plane E m m₁}
theorem solution (hH : H.IsAdapted σ B Y Y₁ i₀ i₁) {Q : Matrix (Fin m₁ ⊕ Fin 2) (Fin m) E} (hQ : ∀ u ∈ Y.L,
    (fun i => (Q *ᵥ u) (.inl i)) ∈ Y₁.L ∧ (Q *ᵥ u) (.inr 0) • H.x ∈ Y.L ∧ (Q *ᵥ u) (.inr 1) • H.y ∈ Y.L) (c s t : ℤ) :
    ∀ u ∈ Y.L, (frame H * mask E m₁ c s t * Q) *ᵥ u ∈ Y.L := by
  exact fun u hu => by
    obtain ⟨h1, h2, h3⟩ := hQ u hu
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, frame_mulVec]
    refine add_mem (add_mem ?_ ((hH.low _).1 ?_)) ?_
    · convert zsmul_mem h2 s using 1
      simp [mask, Matrix.mulVec_diagonal, mul_smul, Int.cast_smul_eq_zsmul]
    · convert zsmul_mem h1 c using 1
      funext i
      simp [mask, Matrix.mulVec_diagonal]
    · convert zsmul_mem h3 t using 1
      simp [mask, Matrix.mulVec_diagonal, mul_smul, Int.cast_smul_eq_zsmul]
