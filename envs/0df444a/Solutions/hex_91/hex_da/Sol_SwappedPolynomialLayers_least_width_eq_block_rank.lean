-- Prove2me | solution 1 for SwappedPolynomialLayers.least_width_eq_block_rank
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:19:48.789268+00:00
-- url     : https://prove2.me/submissions/d94a4c1f-e9b7-41bc-9268-e2430e182130

import Definitions.hex_b9.hex_74.Def_B66P0605
open SwappedPolynomialLayers

private theorem factor {F I J : Type} [Field F] [Fintype I] [Fintype J] (M : Matrix I J F) :
    ∃ (U : Matrix I (Fin M.rank) F) (H : Matrix (Fin M.rank) J F), U*H=M := by
  classical
  let W := Submodule.span F (Set.range M.col)
  let bs := Module.finBasisOfFinrankEq F W M.rank_eq_finrank_span_cols.symm
  let col (j : J) : W := ⟨M.col j,Submodule.subset_span ⟨j,rfl⟩⟩
  let U : Matrix I (Fin M.rank) F := fun i k => (bs k).val i
  let H : Matrix (Fin M.rank) J F := fun k j => bs.repr (col j) k
  refine ⟨U,H,?_⟩
  ext i j
  let ev : W →ₗ[F] F := (LinearMap.proj (R:=F) i).comp W.subtype
  have h := congrArg ev (bs.sum_repr (col j))
  simp only [map_sum,map_smul,smul_eq_mul] at h
  change (∑ k, ev (bs k) * (bs.repr (col j)) k) = ev (col j)
  simpa only [mul_comm] using h

theorem solution {F : Type} [Field F] {nx ny rows mid cols : Nat}
    (A : Fin nx → Matrix (Fin rows) (Fin mid) F) (B : Fin ny → Matrix (Fin mid) (Fin cols) F) :
    IsLeast {w : Nat | SwappedPolynomialLayers.fits A B w} (SwappedPolynomialLayers.flattened A B).rank := by
  classical
  let M := flattened A B
  constructor
  · obtain ⟨U,H,fac⟩ := factor M
    refine ⟨fun j r t => U (j,r) t,fun i t c => H t (i,c),?_⟩
    intro i j; ext r c
    exact congrArg (fun m : Matrix _ _ F => m (j,r) (i,c)) fac
  · rintro w ⟨P,Q,eq⟩
    let U : Matrix (Fin ny × Fin rows) (Fin w) F := fun jr t => P jr.1 jr.2 t
    let H : Matrix (Fin w) (Fin nx × Fin cols) F := fun t ic => Q ic.1 t ic.2
    have fac : U*H=M := by
      ext ⟨j,r⟩ ⟨i,c⟩; exact congrArg (fun m : Matrix _ _ F => m r c) (eq i j)
    change M.rank ≤ w; rw [← fac]; simpa using (Matrix.rank_mul_le_left U H).trans U.rank_le_card_width
