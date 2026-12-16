-- Prove2me | solution 1 for Sublemma.MO.mo_216030_v2
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T20:59:52.406003+00:00
-- url     : https://prove2.me/submissions/7d83e75a-597f-4ad8-bde7-752268d7569b

import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Definitions.hex_a8.hex_92.Def_Sublemma_Defs_mo_216030

set_option autoImplicit false

open Sublemma.Defs.mo_216030

private def e1_216030 {G : Type} [Group G] (S : Finset G) :
    {ab : G × G // (ab.1 * ab.2)⁻¹ ∈ S} ≃ G × S where
  toFun p := (p.1.1, ⟨(p.1.1 * p.1.2)⁻¹, p.2⟩)
  invFun q := ⟨(q.1, q.1⁻¹ * (q.2.1)⁻¹), by simp⟩
  left_inv p := by
    apply Subtype.ext
    simp
  right_inv q := by
    ext <;> simp

private def e2_216030 {G : Type} [Group G] (S : Finset G) :
    {ab : G × G // ab.1⁻¹ * ab.2 ∈ S} ≃ G × S where
  toFun p := (p.1.1, ⟨p.1.1⁻¹ * p.1.2, p.2⟩)
  invFun q := ⟨(q.1, q.1 * q.2.1), by simp⟩
  left_inv p := by
    apply Subtype.ext
    simp
  right_inv q := by
    ext <;> simp

theorem solution : ∀ (α N : ℕ) [NeZero α],
    Fintype.card {ab : ((ZMod α)ˣ) × ((ZMod α)ˣ) //
       (ab.1 * ab.2)⁻¹ ∈ smallResidueUnits α N} =
        Fintype.card ((ZMod α)ˣ) * (smallResidueUnits α N).card
    ∧
    Fintype.card {ab : ((ZMod α)ˣ) × ((ZMod α)ˣ) //
       ab.1⁻¹ * ab.2 ∈ smallResidueUnits α N} =
        Fintype.card ((ZMod α)ˣ) * (smallResidueUnits α N).card := by
  intro α N _
  constructor
  · rw [Fintype.card_congr (e1_216030 _), Fintype.card_prod, Fintype.card_coe]
  · rw [Fintype.card_congr (e2_216030 _), Fintype.card_prod, Fintype.card_coe]
