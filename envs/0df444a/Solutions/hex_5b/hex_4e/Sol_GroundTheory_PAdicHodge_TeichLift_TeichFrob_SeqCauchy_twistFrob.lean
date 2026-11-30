-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.TeichFrob.SeqCauchy.twistFrob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:34:45.676056+00:00
-- url     : https://prove2.me/submissions/e90401ef-6713-448f-bfec-2ad7ce20b3c3

import Mathlib
import Definitions.hex_c0.hex_3d.Def_GroundTheory_PAdicHodge_ExtRobbaEigenStep
import Definitions.hex_31.hex_0f.Def_GroundTheory_PAdicHodge_ExtRobbaEigen
import Theorems.hex_3d.hex_6b.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_twistFrob_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable (F : T.TeichFrob) {n : ℕ}
variable {F}
variable {ρ : Set.Ioo (0 : ℝ) 1} (A : Matrix (Fin n) (Fin n) (T.RobbaExt ρ)) (N : ℕ)
namespace GroundTheory.PAdicHodge.TeichLift.TeichFrob
namespace SeqCauchy
theorem _root_.solution {τ : Set.Ioo (0 : ℝ) 1}
    (hτ : ((F.powRadius τ : Set.Ioo (0 : ℝ) 1) : ℝ) ≤ ρ) {x : ℕ → Fin n → T.RobbaExt τ}
    {r : Set.Ioc (0 : ℝ) τ} (hx : SeqCauchy x r) :
    SeqCauchy (fun J => F.twistFrob A N τ hτ (x J)) (F.powRad r) := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := twistFrob_small A N hτ r hε
  obtain ⟨J₀, hJ₀⟩ := hx δ hδ
  refine ⟨J₀, fun J hJ K hK i => ?_⟩
  have := h (x J - x K) (fun j => hJ₀ J hJ K hK j) i
  rwa [twistFrob_sub] at this
end SeqCauchy
end GroundTheory.PAdicHodge.TeichLift.TeichFrob
