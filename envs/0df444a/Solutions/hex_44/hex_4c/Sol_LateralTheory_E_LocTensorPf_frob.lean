-- Prove2me | solution 1 for LateralTheory.E.LocTensorPf.frob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T15:40:15.30508+00:00
-- url     : https://prove2.me/submissions/b6e02cc8-8aed-4012-8bb6-05d1de314f3c

import Definitions.hex_a0.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_SHTensorPf
import Definitions.hex_24.hex_91.Def_Development_EtaleCohomology_EtaleSheaves_LocTensorPf
import Theorems.hex_48.hex_1b.Thm_LateralTheory_E_LocTensorPf_locHom_of_int
import Theorems.hex_cb.hex_fa.Thm_LateralTheory_E_LocTensorPf_resInt
import Theorems.hex_d2.hex_22.Thm_LateralTheory_E_LocTensorPf_frobAdd
import Theorems.hex_d5.hex_1a.Thm_LateralTheory_E_LocTensorPf_gen
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_26.hex_33.Thm_LateralTheory_E_t_E3Cut_RE_comp
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LocTensorPf
open IsLocalRing
namespace LateralTheory.E.LocTensorPf
theorem _root_.solution {A X B Z : CommRingCat.{0}} (x : A ⟶ X) (b : A ⟶ B) (u : X ⟶ Z) (v : B ⟶ Z) (hp : IsPushout x b u v)
    [IsLocalRing A] [IsLocalRing X] [IsLocalRing B] [IsSepClosed (ResidueField A)]
    (hx : IsLocalHom x.hom) (hb : b.hom.IsIntegral) (z : Z) : ∃ N : ℕ, 0 < N ∧ ∃ y : X,
      z ^ N - u.hom y ∈ Ideal.map u.hom (maximalIdeal X) ⊔ Ideal.map v.hom (maximalIdeal B) := by
  have : IsLocalHom b.hom := locHom_of_int b.hom hb
  set J := Ideal.map u.hom (maximalIdeal X) ⊔ Ideal.map v.hom (maximalIdeal B) with hJ
  have hw : u.hom.comp x.hom = v.hom.comp b.hom := by
    have := congrArg CommRingCat.Hom.hom hp.w; simpa using this
  have hwa : ∀ a, u.hom (x.hom a) = v.hom (b.hom a) := fun a => by
    have := congrArg (fun f => f a) hw; simpa using this
  have huJ : ∀ y ∈ maximalIdeal X, u.hom y ∈ J := fun y hy =>
    Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hy)
  have hvJ : ∀ y ∈ maximalIdeal B, v.hom y ∈ J := fun y hy =>
    Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hy)
  set q := ringExpChar (ResidueField A) with hqdef
  have hexp : ExpChar (ResidueField A) q := ringExpChar.expChar _
  have key : ∀ r : ℕ, ExpChar (ResidueField A) r → r = 1 ∨ (r.Prime ∧ ((r : ℕ) : Z ⧸ J) = 0) := by
    intro q hexp
    rcases hexp with _ | ⟨hpr⟩
    · left; rfl
    · right; refine ⟨hpr, ?_⟩
      have h1 : ((q : A)) ∈ maximalIdeal A := by
        rw [← IsLocalRing.residue_eq_zero_iff, map_natCast]; exact CharP.cast_eq_zero _ q
      have h2 : x.hom (q : A) ∈ maximalIdeal X := map_nonunit x.hom _ h1
      have h3 := huJ _ h2
      rw [map_natCast, map_natCast] at h3
      rw [← map_natCast (Ideal.Quotient.mk J)]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr h3
  have hq := key q hexp
  have hq1 : 0 < q := by rcases hq with h | ⟨h, _⟩; · omega
                         · exact h.pos
  let mk := Ideal.Quotient.mk J
  let P : Z → Prop := fun z => ∃ n : ℕ, ∃ y : X, mk (z ^ (q ^ n)) = mk (u.hom y)
  have lift : ∀ z n k y, mk (z ^ (q ^ n)) = mk (u.hom y) → mk (z ^ (q ^ (n + k))) = mk (u.hom (y ^ (q ^ k))) := by
    intro z n k y h
    rw [pow_add, pow_mul, map_pow, h, ← map_pow, ← map_pow]
  have hadd : ∀ z w, P z → P w → P (z + w) := by
    rintro z w ⟨n, y, hy⟩ ⟨m, y', hy'⟩
    refine ⟨n + m, y ^ (q ^ m) + y' ^ (q ^ n), ?_⟩
    rw [map_pow, map_add, frobAdd q _ hq, ← map_pow, ← map_pow, lift z n m y hy, add_comm n m,
      lift w m n y' hy', map_add, map_add]
  have hmul : ∀ z w, P z → P w → P (z * w) := by
    rintro z w ⟨n, y, hy⟩ ⟨m, y', hy'⟩
    refine ⟨n + m, y ^ (q ^ m) * y' ^ (q ^ n), ?_⟩
    rw [mul_pow, map_mul, lift z n m y hy, add_comm n m, lift w m n y' hy', map_mul, map_mul]
  have hu : ∀ y, P (u.hom y) := fun y => ⟨0, y, by simp⟩
  have hv : ∀ y, P (v.hom y) := by
    intro y
    let _ : Algebra (ResidueField A) (ResidueField B) := (ResidueField.map b.hom).toAlgebra
    have : Algebra.IsIntegral (ResidueField A) (ResidueField B) := ⟨resInt b.hom hb⟩
    have : Algebra.IsAlgebraic (ResidueField A) (ResidueField B) := inferInstance
    have : IsPurelyInseparable (ResidueField A) (ResidueField B) :=
      Algebra.IsAlgebraic.isPurelyInseparable_of_isSepClosed
    obtain ⟨n, c, hc⟩ := IsPurelyInseparable.pow_mem (ResidueField A) q (residue B y)
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective c
    refine ⟨n, x.hom a, ?_⟩
    have h1 : y ^ (q ^ n) - b.hom a ∈ maximalIdeal B := by
      rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_pow, ← hc]
      change ResidueField.map b.hom (residue A a) - _ = 0
      rw [ResidueField.map_residue, sub_self]
    have h2 := hvJ _ h1
    rw [map_sub, map_pow, ← hwa] at h2
    exact Ideal.Quotient.eq.mpr h2
  have hz : P z := by
    have hg := gen hp z
    induction hg using Subring.closure_induction with
    | mem w hw' => rcases hw' with ⟨y, rfl⟩ | ⟨y, rfl⟩; exacts [hu y, hv y]
    | zero => exact ⟨0, 0, by simp⟩
    | one => exact ⟨0, 1, by simp⟩
    | add _ _ _ _ h1 h2 => exact hadd _ _ h1 h2
    | neg w _ h =>
      have : -w = u.hom (-1) * w := by simp
      rw [this]; exact hmul _ _ (hu _) h
    | mul _ _ _ _ h1 h2 => exact hmul _ _ h1 h2
  obtain ⟨n, y, hy⟩ := hz
  exact ⟨q ^ n, pow_pos hq1 n, y, Ideal.Quotient.eq.mp hy⟩
end LateralTheory.E.LocTensorPf
