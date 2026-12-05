-- Prove2me | solution 1 for PositivityTheory.Mix.Adapt.hTens_plane_right
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:34:49.429717+00:00
-- url     : https://prove2.me/submissions/0b9d4f9e-7c76-4549-a0af-508d7cd00f30

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_1f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianTensorSkewHermitianLatticeOpenCompact
import Definitions.hex_60.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAddCharSymplecticLocalLatticeEqOne
import Definitions.hex_8d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallySelfDualLatticeIndicatorIsVacuum
import Definitions.hex_e2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AddCharHalfTraceTensorLatticeHeisenbergCocycle
import Definitions.hex_66.hex_20.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_AdaptC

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
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (c : S →ₐ[R] S) {α β α' β' : Type} [Fintype α] [Fintype β]
  [Fintype α'] [Fintype β']
theorem solution (J : Matrix α α S) (η : S) (J' : Matrix β β S) (z z' : Matrix α (β ⊕ Fin 2) S) :
    hTens c J (Matrix.fromBlocks J' 0 0 !![0, 1; η, 0]) z z' =
      η * ∑ i, ∑ k, z i (.inr 1) * J i k * c (z' k (.inr 0)) + ∑ i, ∑ k, z i (.inr 0) * J i k * c (z' k (.inr 1)) +
        hTens c J J' (z.submatrix id .inl) (z'.submatrix id .inl) := by
  simp [hTens, Fintype.sum_sum_type, Fin.sum_univ_two, Finset.mul_sum, Finset.sum_add_distrib]
  simp only [mul_assoc, mul_left_comm η]
  ring
