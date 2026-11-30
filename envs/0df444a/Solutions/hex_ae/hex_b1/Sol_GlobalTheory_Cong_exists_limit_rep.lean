-- Prove2me | solution 1 for GlobalTheory.Cong.exists_limit_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:47:39.94303+00:00
-- url     : https://prove2.me/submissions/c654786a-9152-45a9-83bb-353a49cd29f1

import Mathlib
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Definitions.hex_ae.hex_23.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPsCharOne
import Definitions.hex_2c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteSemisimple
import Definitions.hex_a9.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfContinuousTrace
import Definitions.hex_30.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExtendOfLocallyCauchy
import Definitions.hex_5a.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PolyApproxOfDenseRange
import Definitions.hex_0f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPseudoCharacterOfApproximatedByTracesStatement
import Definitions.hex_72.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ApproximatedTraceSystemLocallyCauchyStatement
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLimitRep
import Theorems.hex_c5.hex_a5.Thm_GlobalTheory_Cong_extend_of_locallyCauchy
import Theorems.hex_2b.hex_a3.Thm_GlobalTheory_Cong_polyApprox_of_denseRange
import Theorems.hex_e0.hex_36.Thm_GlobalTheory_PsChar_exists_ssRep
import Theorems.hex_25.hex_d4.Thm_GlobalTheory_SSCont_continuous_of_continuous_trace
import Theorems.hex_04.hex_58.Thm_GlobalTheory_T_approximatedTraceSystem_locally_cauchy
import Theorems.hex_08.hex_27.Thm_GlobalTheory_T_isPseudoCharacter_of_approximatedByTraces


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.N GlobalTheory.Cong GlobalTheory.PsChar
open GlobalTheory GlobalTheory.Cong
namespace GlobalTheory.Cong
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] (a : ℕ) (J : Type) (x : J → Γ), DenseRange x → ∀ (θ : J → PadicAlgCl l) (L : IntermediateField ℚ_[l] (PadicAlgCl l)), FiniteDimensional ℚ_[l] L → (∀ j, θ j ∈ L) → ∀ (C : Set (Γ →* GL (Fin a) (PadicAlgCl l))), (∀ ρ ∈ C, Continuous ρ) → PolyApprox θ ((fun ρ j => trc ρ (x j)) '' C) → ∃ r : Γ →* GL (Fin a) (PadicAlgCl l), Continuous r ∧ IsSSRep r ∧ (∀ j, trc r (x j) = θ j) ∧ PolyApprox (trc r) (trc '' C) := by
  intro l _ Γ _ _ _ _ a J x hx θ L hL hθL C hC hA
  have hU := GlobalTheory.T.approximatedTraceSystem_locally_cauchy l Γ a J x θ C hC hA
  obtain ⟨T, hTc, hTx⟩ := GlobalTheory.Cong.extend_of_locallyCauchy l Γ J x hx θ L hL hθL hU
  have hA' : PolyApprox (fun j => T (x j)) ((fun ρ j => trc ρ (x j)) '' C) := by
    have : (fun j => T (x j)) = θ := funext hTx
    rw [this]; exact hA
  have hT : PolyApprox T (trc '' C) := GlobalTheory.Cong.polyApprox_of_denseRange l Γ a J x hx T hTc C hC hA'
  have hP : IsPsChar a T := GlobalTheory.T.isPseudoCharacter_of_approximatedByTraces l Γ a T C hT
  obtain ⟨r, hr, htr⟩ := GlobalTheory.PsChar.exists_ssRep Γ (PadicAlgCl l) a T hP
  have htrc : trc r = T := funext fun g => htr g
  refine ⟨r, ?_, hr, fun j => by rw [htrc]; exact hTx j, by rw [htrc]; exact hT⟩
  refine GlobalTheory.SSCont.continuous_of_continuous_trace Γ (PadicAlgCl l) a r hr ?_
  have : (fun g => ((r g : GL (Fin a) (PadicAlgCl l)) : Matrix (Fin a) (Fin a) (PadicAlgCl l)).trace) = T := htrc
  rw [this]; exact hTc
end GlobalTheory.Cong
