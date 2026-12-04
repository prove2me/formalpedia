-- Prove2me | solution 1 for Formalism.L2.G.Pend.sum_parity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:48:47.437325+00:00
-- url     : https://prove2.me/submissions/61508e78-af63-4359-9d73-7674bef8b34a

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_82.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SubstZOfXCoordZA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
open scoped Kronecker Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
variable (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc]
variable {X} {j : ℕ} {La : X.Lt j} {La' : X.Lt (j + 1)} (φ : Frm X j La La')
namespace Formalism.L2.G.Pend
theorem _root_.solution {M : Type*} [AddCommMonoid M] {n' : ℕ} (he : Even n') (ε : ℕ) (hε : ε < 2)
    (P : Fin n' → Prop) [DecidablePred P] (hP : ∀ s, P s ↔ s.val % 2 = ε) (f : ℕ → M) :
    ∑ s ∈ univ.filter P, f s.val = ∑ i : Fin (n' / 2), f (ε + 2 * i.val) := by
  obtain ⟨h, rfl⟩ := he
  refine Finset.sum_bij' (fun s _ => (⟨s.val / 2, by have := s.isLt; omega⟩ : Fin ((h + h) / 2)))
    (fun i _ => (⟨ε + 2 * i.val, by have := i.isLt; omega⟩ : Fin (h + h))) ?_ ?_ ?_ ?_ ?_
  · intro s _
    exact Finset.mem_univ _
  · intro i _
    rw [Finset.mem_filter, hP]
    exact ⟨Finset.mem_univ _, by show (ε + 2 * i.val) % 2 = ε; omega⟩
  · intro s hs
    have := (hP s).1 (Finset.mem_filter.1 hs).2
    apply Fin.ext
    show ε + 2 * (s.val / 2) = s.val
    omega
  · intro i _
    apply Fin.ext
    show (ε + 2 * i.val) / 2 = i.val
    omega
  · intro s hs
    have := (hP s).1 (Finset.mem_filter.1 hs).2
    congr 1
    show s.val = ε + 2 * (s.val / 2)
    omega
end Formalism.L2.G.Pend
