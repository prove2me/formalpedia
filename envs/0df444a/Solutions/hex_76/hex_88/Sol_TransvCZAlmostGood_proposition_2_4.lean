-- Prove2me | solution 1 for TransvCZAlmostGood.proposition_2_4
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-07T15:12:22.836585+00:00
-- url     : https://prove2.me/submissions/5c6ae57e-50eb-4206-bd54-2e56d4ddcd38

import Mathlib
import Definitions.hex_da.hex_fc.Def_TransvCZAlmostGood_Alexandrov

open Topology

open TransvCZAlmostGood in
theorem solution {X Y : Type} [PartialOrder X] [PartialOrder Y] (f : X → Y) :
    @Continuous X Y (alexandrov X) (alexandrov Y) f ↔ Monotone f := by
  have key : ∀ (Z : Type) [PartialOrder Z] (s : Set Z), IsOpen[alexandrov Z] s ↔ IsUpperSet s := by
    intro Z _ s
    constructor
    · intro hs
      induction hs with
      | basic u hu => obtain ⟨σ, rfl⟩ := hu; exact isUpperSet_Ici σ
      | univ => exact isUpperSet_univ
      | inter u v _ _ hu hv => exact hu.inter hv
      | sUnion S _ ih => exact isUpperSet_sUnion ih
    · intro hs
      have : s = ⋃ σ ∈ s, Set.Ici σ := by
        ext x; simp only [Set.mem_iUnion, Set.mem_Ici]
        exact ⟨fun hx => ⟨x, hx, le_rfl⟩, fun ⟨σ, hσ, h⟩ => hs h hσ⟩
      rw [this]
      refine @isOpen_biUnion Z Z (alexandrov Z) s _ ?_
      intro σ _
      exact TopologicalSpace.GenerateOpen.basic _ ⟨σ, rfl⟩
  constructor
  · intro hc x y hxy
    have ho : IsOpen[alexandrov X] (f ⁻¹' Set.Ici (f x)) :=
      @IsOpen.preimage X Y (alexandrov X) (alexandrov Y) f hc _ ((key Y _).2 (isUpperSet_Ici _))
    exact ((key X _).1 ho) hxy (show f x ≤ f x from le_rfl)
  · intro hm
    refine (continuous_generateFrom_iff (t := alexandrov X) (f := f) (b := Set.range (fun σ : Y => Set.Ici σ))).2 ?_
    rintro _ ⟨τ, rfl⟩
    exact (key X _).2 (fun a b hab ha => le_trans ha (hm hab))
