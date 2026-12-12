-- Prove2me | solution 1 for GaloisQudits.Review.dual_basis_props
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-12T08:55:45.522063+00:00
-- url     : https://prove2.me/submissions/7c80062b-39e1-4940-a369-2340bb7b3dce

import Definitions.hex_4a.hex_88.Def_GaloisQudits_Review_FieldTrace

set_option autoImplicit false

open GaloisQudits.Review

section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
variable {n s : ℕ}

private theorem dual_coord (B : Module.Basis (Fin s) (ZMod 2) F) (x : F) (i : Fin s) :
    DB (dualBasis B) x i = tr F (B i * x) := by
  change B.traceDual.repr x i = _
  rw [Module.Basis.traceDual_repr_apply, Algebra.traceForm_apply, mul_comm]
  rfl

private theorem dual_entry (B : Module.Basis (Fin s) (ZMod 2) F) (i j : Fin s) :
    tr F (B i * dualBasis B j) = if i = j then 1 else 0 :=
  B.trace_mul_traceDual i j

private theorem trace_coords (B : Module.Basis (Fin s) (ZMod 2) F) (x y : F) :
    tr F (x * y) = DB B x ⬝ᵥ DB (dualBasis B) y := by
  let form := Algebra.traceForm (ZMod 2) F
  calc
    tr F (x * y) = form.flip y (∑ i, B.repr x i • B i) := by rw [B.sum_repr]; rfl
    _ = DB B x ⬝ᵥ DB (dualBasis B) y := by
      rw [map_sum, dotProduct]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul]
      change B.repr x i * tr F (B i * y) = DB B x i * DB (dualBasis B) y i
      rw [← dual_coord]
      rfl

private theorem trace_vec_coords (B : Fin n → Module.Basis (Fin s) (ZMod 2) F)
    (v w : Fin n → F) :
    tr F (v ⬝ᵥ w) = DBvec B v ⬝ᵥ DBvec (dualColl B) w := by
  simp only [dotProduct, map_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => trace_coords (B i) (v i) (w i)

private noncomputable def coordsEquiv (B : Fin n → Module.Basis (Fin s) (ZMod 2) F) :
    (Fin n → F) ≃ₗ[ZMod 2] (Fin n × Fin s → ZMod 2) :=
  { DBvec B with
    invFun := fun y i => (B i).equivFun.symm (fun j => y (i, j))
    left_inv := fun x => funext fun i => by
      change (B i).equivFun.symm ((B i).equivFun (x i)) = x i
      exact (B i).equivFun.symm_apply_apply _
    right_inv := fun y => funext fun ⟨i, j⟩ => by
      change (B i).equivFun ((B i).equivFun.symm (fun k => y (i, k))) j = y (i, j)
      rw [(B i).equivFun.apply_symm_apply] }

private theorem coordsEquiv_apply (B : Fin n → Module.Basis (Fin s) (ZMod 2) F) (x : Fin n → F) :
    coordsEquiv B x = DBvec B x := rfl

end

theorem solution {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {s : ℕ} (B : Module.Basis (Fin s) (ZMod 2) F) :
    (∃! Bs : Fin s → F, ∀ i j, tr F (B i * Bs j) = if i = j then 1 else 0) ∧
    (∀ i j, tr F (B i * dualBasis B j) = if i = j then 1 else 0) ∧
    (∀ β γ : F, tr F (β * γ) = DB B β ⬝ᵥ DB (dualBasis B) γ) ∧
    (IsSelfDual B → ∀ (η : F) (i : Fin s), DB B η i = tr F (η * B i)) := by
  refine ⟨⟨dualBasis B, dual_entry B, ?_⟩, dual_entry B, trace_coords B, ?_⟩
  · intro Bs hBs
    funext j
    apply (dualBasis B).ext_elem_iff.mpr
    intro i
    change DB (dualBasis B) (Bs j) i = DB (dualBasis B) (dualBasis B j) i
    rw [dual_coord, dual_coord, hBs, dual_entry]
  · intro h η i
    have hdual : dualBasis B = B := by
      apply DFunLike.coe_injective
      funext j
      apply (dualBasis B).ext_elem_iff.mpr
      intro k
      change DB (dualBasis B) (dualBasis B j) k = DB (dualBasis B) (B j) k
      rw [dual_coord, dual_coord, dual_entry, h]
    calc
      DB B η i = DB (dualBasis B) η i := by rw [hdual]
      _ = tr F (η * B i) := by rw [dual_coord, mul_comm]
