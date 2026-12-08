-- Prove2me | solution 2 for MazurTransfer.original_representation_canonical_distrib_mul_action
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:05:02.388202+00:00
-- url     : https://prove2.me/submissions/c3b53dfd-da3b-4d8c-a6a2-0b9ca28780ae

import Definitions.hex_64.hex_a5.Def_MazurTransfer_OriginalRepresentationCanonicalDistribMulActionData20261020
noncomputable section

open MazurTransfer.RepresentationCanonicalDistribMulAction
universe u v w
theorem solution : (∀ {k : Type u} [Semiring k] {G : Type v} [Monoid G] {V : Type w} [AddCommMonoid V] [Module k V] (ρ : Representation k G V) (g : G) (v : V), letI : DistribMulAction G V := ofRepresentation ρ; g • v = ρ g v) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold ofRepresentation; first | rfl | ring | abel | norm_num | simp_all | grind)
