-- Prove2me | solution 1 for CycSplitWork.transportRep_irreducible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:19:37.0789+00:00
-- url     : https://prove2.me/submissions/5e976950-8412-4428-9c42-de463c5aadd1

import Mathlib
import Definitions.hex_70.hex_de.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CyclicSplitting_IrrDecomp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CycSplitWork
open scoped BigOperators
variable {G : Type} [Group G] [Fintype G] {L : Type} [Field L] [CharZero L]
namespace CycSplitWork
theorem _root_.solution {V : Type} [AddCommGroup V] [Module L V] {n : ℕ}
    (e : V ≃ₗ[L] (Fin n → L)) (σ : Representation L G V) (hσ : σ.IsIrreducible) :
    (transportRep e σ).IsIrreducible := by
  have he : ∀ (g : G) (v : V), e (σ g v) = transportRep e σ g (e v) := fun g v => by
    show _ = (e.conj (σ g)) (e v)
    simp [LinearEquiv.conj_apply]
  have he' : ∀ (g : G) (x : Fin n → L), e.symm (transportRep e σ g x) = σ g (e.symm x) := fun g x => by
    rw [LinearEquiv.symm_apply_eq, he, LinearEquiv.apply_symm_apply]
  let φ : Subrepresentation (transportRep e σ) ≃o Subrepresentation σ :=
    { toFun := fun U => ⟨U.toSubmodule.comap (e : V →ₗ[L] (Fin n → L)), by
          intro g v hv
          show e (σ g v) ∈ U.toSubmodule
          rw [he]
          exact U.apply_mem_toSubmodule g hv⟩
      invFun := fun W => ⟨W.toSubmodule.comap (e.symm : (Fin n → L) →ₗ[L] V), by
          intro g x hx
          show e.symm (transportRep e σ g x) ∈ W.toSubmodule
          rw [he']
          exact W.apply_mem_toSubmodule g hx⟩
      left_inv := fun U => Subrepresentation.ext (Submodule.ext fun x => by simp)
      right_inv := fun W => Subrepresentation.ext (Submodule.ext fun x => by simp)
      map_rel_iff' := fun {U U'} => by
        show U.toSubmodule.comap (e : V →ₗ[L] (Fin n → L)) ≤
            U'.toSubmodule.comap (e : V →ₗ[L] (Fin n → L)) ↔ U.toSubmodule ≤ U'.toSubmodule
        constructor
        · intro h x hx
          have h1 : e.symm x ∈ U.toSubmodule.comap (e : V →ₗ[L] (Fin n → L)) := by
            simpa [Submodule.mem_comap] using hx
          simpa [Submodule.mem_comap] using h h1
        · intro h x hx
          exact h hx }
  haveI : IsSimpleOrder (Subrepresentation σ) := hσ
  exact OrderIso.isSimpleOrder φ
end CycSplitWork
