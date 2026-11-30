-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JN.regulator_quotient_case_a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:15:07.967089+00:00
-- url     : https://prove2.me/submissions/1df5db74-dbd5-4dde-9392-161b43ffc659

import Definitions.hex_43.hex_9b.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_StatementA
import Definitions.hex_4f.hex_25.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_ShortExactSequenceHolds
import Definitions.hex_fe.hex_24.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_RegulatorQuotientCaseA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JN
open Formalism.CoboundaryTransfers Formalism.RepresentationBoundsCohomology.N1 Formalism.RepresentationBoundsCohomology.N2
namespace Formalism.RepresentationBoundsCohomology.JN
theorem _root_.solution : StatRegLQA := by
  intro ℓ _ A A₀ _ _ _ _ S B Δ _ _ _ IB ι pr D _ _ _ _ W ρ M₀ D' _ _ _ _ V J hℓ hL
  obtain ⟨-, -, hsat, -⟩ := hL
  have hl : ∀ d : D, (ℓ : ℤ_[ℓ]) • d = (S.ℓ : A) • d := by
    intro d; rw [hℓ, ← algebraMap_smul A (ℓ : ℤ_[ℓ]) d, map_natCast]
  refine ⟨?_, ?_⟩
  · rintro n hn ⟨m, hm, h⟩
    obtain ⟨m', hm'⟩ := V.Q_bij.2 m
    have hm'' : B.Q • m' = m := hm'
    have hn' : n = (ℓ : ℤ_[ℓ]) • m' := by
      apply V.Q_bij.1
      show B.Q • n = B.Q • ((ℓ : ℤ_[ℓ]) • m')
      rw [smul_comm, hm'', h]
    refine ⟨m', (J.j_N _).2 fun i => hsat i _ ?_, hn'⟩
    have h1 := (J.j_N n).1 hn i
    rw [hn', map_smul, Pi.smul_apply, hl] at h1
    exact h1
  · intro h x hx
    apply J.j_inj
    rw [map_zero]
    funext i
    apply h
    rw [← Pi.smul_apply, ← map_smul, hx, map_zero]
    rfl
end Formalism.RepresentationBoundsCohomology.JN
