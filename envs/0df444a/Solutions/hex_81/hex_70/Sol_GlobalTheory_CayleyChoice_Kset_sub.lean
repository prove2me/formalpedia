-- Prove2me | solution 1 for GlobalTheory.CayleyChoice.Kset_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T05:24:17.490299+00:00
-- url     : https://prove2.me/submissions/1836ec53-229a-4d9a-8deb-b24f305b2231

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_03.hex_31.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ExistsIsCayleyUIff
import Definitions.hex_3d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CayleyExistsAndAny

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CayleyChoice
open PI.UpqRep
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ σ' : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
open Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ σ' : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace GlobalTheory.CayleyChoice
namespace _root_.GlobalTheory.CayleyChoice
theorem _root_.solution {g : Matrix (Fin n) (Fin n) ℂ}
    (hg : g ∈ _root_.PI.UpqRep.Kset ε) : g ∈ _root_.PI.UpqRep.UJset ε := by
  have hg' : g ∈ unitaryGroup (Fin n) ℂ ∧ g * _root_.PI.UpqRep.Jm ε = _root_.PI.UpqRep.Jm ε * g := hg
  obtain ⟨hu, hc⟩ := hg'
  show gᴴ * _root_.PI.UpqRep.Jm ε * g = _root_.PI.UpqRep.Jm ε
  rw [Matrix.mul_assoc, ← hc, ← Matrix.mul_assoc, ← star_eq_conjTranspose,
    (mem_unitaryGroup_iff').mp hu, Matrix.one_mul]
end _root_.GlobalTheory.CayleyChoice
end GlobalTheory.CayleyChoice
