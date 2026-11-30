-- Prove2me | solution 1 for SP4TauCeti.HEP_isClosed
-- status  : ACCEPTED   (prove)
-- author  : @furkandotpy
-- created : 2026-11-28T20:36:52.84913+00:00
-- url     : https://prove2.me/submissions/3bed0985-e51b-47b5-8d2a-112e909deca3

import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.CWComplex.Classical.Basic
import Definitions.hex_4b.hex_37.Def_SP4TauCetiHEP

set_option autoImplicit false

open scoped ContinuousMap unitInterval
open ContinuousMap Metric Set Topology Topology.RelCWComplex unitInterval

universe u

theorem solution {X : Type u} [TopologicalSpace X] [T2Space X] {A : Set X}
    (h : SP4TauCeti.HasHomotopyExtensionProperty A) : IsClosed A := by
  -- The subspace `M = {0} × X ∪ I × A` of the cylinder `I × X`.
  let M : Set (I × X) := {p | p.1 = 0 ∨ p.2 ∈ A}
  -- The inclusion of the base and the identity homotopy of `A`, both landing in `M`.
  let f : C(X, M) := ⟨fun x => ⟨((0 : I), x), Or.inl rfl⟩,
    (continuous_const.prodMk continuous_id).subtype_mk _⟩
  let H : C(I × A, M) := ⟨fun p => ⟨(p.1, (p.2 : X)), Or.inr p.2.2⟩,
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  -- HEP extends them to a map `G : I × X → M`, a retraction of the cylinder onto `M`.
  obtain ⟨G, -, hGA⟩ := h f H (fun _ => rfl)
  -- `A` is exactly the set of `x` with `G (1, x) = (1, x)`.
  have key : A = {x | ((G ((1 : I), x) : M) : I × X) = ((1 : I), x)} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hx
      exact congrArg Subtype.val (hGA 1 ⟨x, hx⟩)
    · intro hfix
      have hmem : ((G ((1 : I), x) : M) : I × X) ∈ M := (G ((1 : I), x)).2
      rw [hfix] at hmem
      rcases hmem with h0 | hA
      · exfalso
        have h1 : ((1 : I) : ℝ) = ((0 : I) : ℝ) := congrArg Subtype.val h0
        norm_num at h1
      · exact hA
  rw [key]
  exact isClosed_eq
    (continuous_subtype_val.comp (G.continuous.comp (continuous_const.prodMk continuous_id)))
    (continuous_const.prodMk continuous_id)
