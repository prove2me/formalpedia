-- Prove2me | solution 1 for GlobalTheory.Col.ev_normOp_eq_nrm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:02:47.261922+00:00
-- url     : https://prove2.me/submissions/f7c98b89-b828-4a29-871b-f604a47a5e09

import Mathlib
import Definitions.hex_c2.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CyclotomicDvdExpandOfCoprime
import Definitions.hex_98.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBasisOneAddXPow
import Definitions.hex_c1.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvNormOpEqNrm
import Theorems.hex_33.hex_63.Thm_GlobalTheory_Col_exists_basis_one_add_X_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Col PowerSeries
open GlobalTheory GlobalTheory.Col
namespace GlobalTheory.Col
theorem _root_.solution (R : Type) [CommRing R] (p m : ℕ) [hp : Fact p.Prime] (hm : 1 ≤ m)
    (hR : IsAdicComplete (Ideal.span {(p : R)}) R) (h : PowerSeries R) :
    ev R p m (normOp p h) = nrm p m hm (ev R p (m + 1) h) := by
  obtain ⟨b, hb⟩ := GlobalTheory.Col.exists_basis_one_add_X_pow R p hR
  letI iA : Algebra (PowerSeries R) (PowerSeries R) := (phi (R := R) p hp.out.pos).toRingHom.toAlgebra
  letI iM : Module (PowerSeries R) (PowerSeries R) := @Algebra.toModule _ _ _ _ iA
  letI iS : SMul (PowerSeries R) (PowerSeries R) := iM.toSMul
  have F1 : ∀ x : PowerSeries R, ∑ i, phi (R := R) p hp.out.pos (b.repr x i) * (1 + X) ^ (i : ℕ) = x := by
    intro x
    conv_rhs => rw [← b.sum_repr x]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hb i]; rfl
  have F3 : ∀ (d : Fin p → PowerSeries R) (i : Fin p),
      b.repr (∑ j, phi (R := R) p hp.out.pos (d j) * (1 + X) ^ (j : ℕ)) i = d i := by
    intro d i
    have h1 : (∑ j, phi (R := R) p hp.out.pos (d j) * (1 + X) ^ (j : ℕ)) = b.equivFun.symm d := by
      rw [Module.Basis.equivFun_symm_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hb j]; rfl
    rw [h1, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  have F2 : ∀ (a x : PowerSeries R) (i : Fin p),
      b.repr (phi (R := R) p hp.out.pos a * x) i = a * b.repr x i := by
    intro a x i
    have : phi (R := R) p hp.out.pos a * x = a • x := rfl
    rw [this, LinearEquiv.map_smul]; rfl

  letI iU : Algebra (lev R p m) (lev R p (m + 1)) := (up (R := R) p m hm).toAlgebra
  have hup : ∀ a : PowerSeries R, up (R := R) p m hm (ev R p m a) = ev R p (m + 1) (phi (R := R) p hp.out.pos a) :=
    fun a => rfl
  have hsm : ∀ (a : PowerSeries R) (y : PowerSeries R),
      ev R p (m + 1) (phi (R := R) p hp.out.pos a * y) = (ev R p m a) • ev R p (m + 1) y := by
    intro a y
    rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, hup, map_mul]
  let v : Fin p → lev R p (m + 1) := fun i => ev R p (m + 1) ((1 + X) ^ (i : ℕ))
  have hli : LinearIndependent (lev R p m) v := by
    refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
    choose d hd using fun i => Ideal.Quotient.mk_surjective (g i)
    have hx : ev R p (m + 1) (∑ j, phi (R := R) p hp.out.pos (d j) * (1 + X) ^ (j : ℕ)) = 0 := by
      rw [← hg, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hsm, ← hd j]
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 hx)
    rw [← phi_cyc (R := R) p m hm, mul_comm] at ha
    have := F3 d i
    rw [← ha, F2] at this
    rw [← hd i, ← this, map_mul]
    have h0 : ev R p m (cyc R p m) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
    rw [h0, zero_mul]
  have hsp : ⊤ ≤ Submodule.span (lev R p m) (Set.range v) := by
    intro z _
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    show ev R p (m + 1) y ∈ _
    rw [← F1 y, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [hsm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let b' : Module.Basis (Fin p) (lev R p m) (lev R p (m + 1)) := Module.Basis.mk hli hsp
  have G : ∀ (y : PowerSeries R) (i : Fin p), b'.repr (ev R p (m + 1) y) i = ev R p m (b.repr y i) := by
    intro y i
    have e1 : ev R p (m + 1) y = b'.equivFun.symm (fun i => ev R p m (b.repr y i)) := by
      rw [Module.Basis.equivFun_symm_apply]
      conv_lhs => rw [← F1 y]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Module.Basis.mk_apply, hsm]
    rw [e1, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  unfold nrm normOp
  rw [Algebra.norm_eq_matrix_det b', Algebra.norm_eq_matrix_det b, RingHom.map_det]
  congr 1
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul,
    Algebra.leftMulMatrix_eq_repr_mul, Module.Basis.mk_apply, ← map_mul, G, hb]
end GlobalTheory.Col
