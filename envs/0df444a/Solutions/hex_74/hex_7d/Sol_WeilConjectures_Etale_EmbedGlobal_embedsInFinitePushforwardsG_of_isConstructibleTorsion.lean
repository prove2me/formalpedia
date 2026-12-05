-- Prove2me | solution 1 for WeilConjectures.Etale.EmbedGlobal.embedsInFinitePushforwardsG_of_isConstructibleTorsion
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T18:23:14.729236+00:00
-- url     : https://prove2.me/submissions/fd63977d-d29d-45d5-a39c-30083120e7b2

import Mathlib
import Definitions.hex_66.hex_3c.Def_WeilConjectures_Etale_FinitePushforwardEmbeddingHeavy1
import Definitions.hex_7b.hex_c0.Def_WeilConjectures_Etale_StalkInjectivitySpreadHeavy2
import Theorems.hex_9c.hex_d2.Thm_WeilConjectures_Etale_EmbedGlobal_exists_epi_genTot_small
import Theorems.hex_37.hex_a0.Thm_WeilConjectures_Etale_EmbedGlobal_exists_finset_of_local_closeds
import Theorems.hex_70.hex_87.Thm_WeilConjectures_Etale_EmbedGlobal_exists_point_embedding_global

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.EmbedGlobal.embedsInFinitePushforwardsG_of_isConstructibleTorsion`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

attribute [local instance] WeilConjectures.Etale.EmbedGlobal.hasFiniteBiproducts_smallEtaleAbelianSheaf

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale.TorsionColim

namespace WeilConjectures.Etale.EmbedGlobal

open WeilConjectures.Etale.Embed (InjOver injOver_spread)

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}}

/-- Constructible torsion sheaves on a noetherian scheme embed into finite pushforwards -/
theorem _root_.solution [IsNoetherian X] (G : SmallEtaleAbelianSheaf X)
    (hG : IsConstructibleTorsion G) : EmbedsInFinitePushforwardsG G := by
  classical
  obtain ⟨S, hSs, hepi⟩ := exists_epi_genTot_small hG
  let ι := Σ d : GDatum X, (G ⟶ d.sheaf)
  let P : ι → X → Prop := fun i y ↦ Finite (ToType i.1.M) ∧ InjOver i.2 y
  have hloc : ∀ x : X, ∃ i : ι, ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ ∀ y ∈ O, x ⤳ y → P i y := by
    intro x
    obtain ⟨d, χ, hfin, hχ⟩ := exists_point_embedding_global hG S hSs x
    obtain ⟨O, hO, hxO, hspread⟩ := injOver_spread hG χ hχ
    exact ⟨⟨d, χ⟩, O, hO, hxO, fun y hyO hxy ↦ ⟨hfin, hspread y hyO hxy⟩⟩
  obtain ⟨s, hs⟩ := exists_finset_of_local_closeds P hloc
  let s' := s.filter fun i ↦ Finite (ToType i.1.M)
  let e := s'.equivFin
  refine embedsInFinitePushforwardsG_of_family (fun l ↦ (e.symm l).1.1) (fun l ↦ (e.symm l).1.2)
    (fun l ↦ (Finset.mem_filter.1 (e.symm l).2).2) fun x ↦ ?_
  obtain ⟨i, hi, hfin, hx⟩ := hs x
  have hi' : i ∈ s' := Finset.mem_filter.2 ⟨hi, hfin⟩
  refine ⟨e ⟨i, hi'⟩, ?_⟩
  rw [Equiv.symm_apply_apply]
  exact hx

end WeilConjectures.Etale.EmbedGlobal
end

end
