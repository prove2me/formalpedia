-- Prove2me | solution 1 for GlobalTheory.SiegelTor.cycAway_galois
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:48:59.192563+00:00
-- url     : https://prove2.me/submissions/140397ad-a5b4-402c-a5e3-e554ddd3d66e

import Mathlib
import Definitions.hex_3f.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SRelOneOneIff
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_72.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCycAwayHomComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SiegelTor Polynomial
open GlobalTheory GlobalTheory.SiegelTor

theorem solution : ∀ N : ℕ, N ≠ 0 → (∀ m : ℕ, m.Coprime N → ∃ σ : cycAway N ≃+* cycAway N, σ (zetaAway N) = zetaAway N ^ m) ∧ (∀ (R : Type) [CommRing R] (β β' : cycAway N →+* R), β (zetaAway N) = β' (zetaAway N) → β = β') ∧ ∀ (R : Type) [CommRing R] [IsLocalRing R] (β β' : cycAway N →+* R), ∃ m : ℕ, m.Coprime N ∧ β' (zetaAway N) = β (zetaAway N) ^ m := by
  intro N hN
  have hpos : 0 < N := Nat.pos_of_ne_zero hN
  haveI : NeZero N := ⟨hN⟩
  have hprim : IsPrimitiveRoot (zetaAway N) N :=
    IsPrimitiveRoot.of_map_of_injective (f := (cycAway N).subtype) (Complex.isPrimitiveRoot_exp N hN)
      Subtype.val_injective
  have hinvmem : ((N : ℂ)⁻¹) ∈ cycAway N := Subring.subset_closure (Or.inr rfl)
  have hind : ∀ (p : (w : ℂ) → w ∈ cycAway N → Prop),
      p ((zetaAway N : cycAway N) : ℂ) (zetaAway N).2 → p ((N : ℂ)⁻¹) hinvmem →
      p 0 (zero_mem _) → p 1 (one_mem _) →
      (∀ x y hx hy, p x hx → p y hy → p (x + y) (add_mem hx hy)) →
      (∀ x hx, p x hx → p (-x) (neg_mem hx)) →
      (∀ x y hx hy, p x hx → p y hy → p (x * y) (mul_mem hx hy)) →
      ∀ w hw, p w hw := by
    intro p h1 h2 h0 h1' hadd hneg hmul w hw
    induction hw using Subring.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact h1
      · exact h2
    | zero => exact h0
    | one => exact h1'
    | add x y hx hy ihx ihy => exact hadd x y hx hy ihx ihy
    | neg x hx ih => exact hneg x hx ih
    | mul x y hx hy ihx ihy => exact hmul x y hx hy ihx ihy
  have huniq : ∀ (R : Type) [CommRing R] (β β' : cycAway N →+* R),
      β (zetaAway N) = β' (zetaAway N) → β = β' := by
    intro R _ β β' h
    ext ⟨w, hw⟩
    refine hind (fun w hw => β ⟨w, hw⟩ = β' ⟨w, hw⟩) h ?_ ?_ ?_ ?_ ?_ ?_ w hw
    · have hu : (⟨(N : ℂ)⁻¹, hinvmem⟩ : cycAway N) * (N : cycAway N) = 1 := by
        apply Subtype.ext
        rw [Subring.coe_mul, SubringClass.coe_natCast, Subring.coe_one]
        exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 hN)
      have e1 : β ⟨(N : ℂ)⁻¹, hinvmem⟩ * (N : R) = 1 := by
        rw [← _root_.map_natCast β N, ← _root_.map_mul, hu, _root_.map_one]
      have e2 : (N : R) * β' ⟨(N : ℂ)⁻¹, hinvmem⟩ = 1 := by
        rw [← _root_.map_natCast β' N, ← _root_.map_mul, mul_comm, hu, _root_.map_one]
      calc β ⟨(N : ℂ)⁻¹, hinvmem⟩ = β ⟨(N : ℂ)⁻¹, hinvmem⟩ * ((N : R) * β' ⟨(N : ℂ)⁻¹, hinvmem⟩) := by
            rw [e2, mul_one]
        _ = β' ⟨(N : ℂ)⁻¹, hinvmem⟩ := by rw [← mul_assoc, e1, one_mul]
    · show β 0 = β' 0
      rw [_root_.map_zero, _root_.map_zero]
    · show β 1 = β' 1
      rw [_root_.map_one, _root_.map_one]
    · intro x y hx hy ihx ihy
      show β (⟨x, hx⟩ + ⟨y, hy⟩) = β' (⟨x, hx⟩ + ⟨y, hy⟩)
      rw [_root_.map_add, _root_.map_add, ihx, ihy]
    · intro x hx ih
      show β (-⟨x, hx⟩) = β' (-⟨x, hx⟩)
      rw [_root_.map_neg, _root_.map_neg, ih]
    · intro x y hx hy ihx ihy
      show β (⟨x, hx⟩ * ⟨y, hy⟩) = β' (⟨x, hx⟩ * ⟨y, hy⟩)
      rw [_root_.map_mul, _root_.map_mul, ihx, ihy]
  have hcon : ∀ m : ℕ, m.Coprime N → ∃ σ : cycAway N →+* cycAway N, σ (zetaAway N) = zetaAway N ^ m := by
    intro m hm
    have hzprim : IsPrimitiveRoot ((zetaAway N : cycAway N) : ℂ) N := Complex.isPrimitiveRoot_exp N hN
    have hint : IsIntegral ℚ ((zetaAway N : cycAway N) : ℂ) := (hzprim.isIntegral hpos).tower_top
    have hroot : ((zetaAway N : cycAway N) : ℂ) ^ m ∈ (minpoly ℚ ((zetaAway N : cycAway N) : ℂ)).aroots ℂ := by
      rw [← Polynomial.cyclotomic_eq_minpoly_rat hzprim hpos, Polynomial.mem_aroots]
      refine ⟨Polynomial.cyclotomic_ne_zero N ℚ, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
      exact (hzprim.pow_of_coprime m hm).isRoot_cyclotomic hpos
    obtain ⟨φ, hφgen⟩ : ∃ φ : (IntermediateField.adjoin ℚ ({((zetaAway N : cycAway N) : ℂ)} : Set ℂ)) →ₐ[ℚ] ℂ,
        φ (IntermediateField.AdjoinSimple.gen ℚ ((zetaAway N : cycAway N) : ℂ)) =
          ((zetaAway N : cycAway N) : ℂ) ^ m :=
      ⟨(IntermediateField.algHomAdjoinIntegralEquiv ℚ hint).symm ⟨((zetaAway N : cycAway N) : ℂ) ^ m, hroot⟩,
        IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hint ⟨((zetaAway N : cycAway N) : ℂ) ^ m, hroot⟩⟩
    have hle : ∀ w ∈ cycAway N, w ∈ IntermediateField.adjoin ℚ ({((zetaAway N : cycAway N) : ℂ)} : Set ℂ) := by
      intro w hw
      refine hind (fun w _ => w ∈ IntermediateField.adjoin ℚ ({((zetaAway N : cycAway N) : ℂ)} : Set ℂ))
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ w hw
      · exact IntermediateField.mem_adjoin_simple_self ℚ _
      · exact inv_mem (natCast_mem _ N)
      · exact zero_mem _
      · exact one_mem _
      · intro x y _ _ hx hy
        exact add_mem hx hy
      · intro x _ hx
        exact neg_mem hx
      · intro x y _ _ hx hy
        exact mul_mem hx hy
    have hmem : ∀ w (hw : w ∈ cycAway N), φ ⟨w, hle w hw⟩ ∈ cycAway N := by
      intro w hw
      refine hind (fun w hw => φ ⟨w, hle w hw⟩ ∈ cycAway N) ?_ ?_ ?_ ?_ ?_ ?_ ?_ w hw
      · show φ (IntermediateField.AdjoinSimple.gen ℚ ((zetaAway N : cycAway N) : ℂ)) ∈ cycAway N
        rw [hφgen]
        exact pow_mem (zetaAway N).2 m
      · have hq : (⟨(N : ℂ)⁻¹, hle _ hinvmem⟩ :
            IntermediateField.adjoin ℚ ({((zetaAway N : cycAway N) : ℂ)} : Set ℂ)) =
            ((N : IntermediateField.adjoin ℚ ({((zetaAway N : cycAway N) : ℂ)} : Set ℂ)))⁻¹ := by
          apply Subtype.ext
          first
            | rfl
            | simp
            | rw [IntermediateField.coe_inv, IntermediateField.coe_natCast]
        show φ ⟨(N : ℂ)⁻¹, hle _ hinvmem⟩ ∈ cycAway N
        rw [hq, _root_.map_inv₀, _root_.map_natCast]
        exact hinvmem
      · show φ 0 ∈ cycAway N
        rw [_root_.map_zero]
        exact zero_mem _
      · show φ 1 ∈ cycAway N
        rw [_root_.map_one]
        exact one_mem _
      · intro x y hx hy ihx ihy
        show φ (⟨x, hle x hx⟩ + ⟨y, hle y hy⟩) ∈ cycAway N
        rw [_root_.map_add]
        exact add_mem ihx ihy
      · intro x hx ih
        show φ (-⟨x, hle x hx⟩) ∈ cycAway N
        rw [_root_.map_neg]
        exact neg_mem ih
      · intro x y hx hy ihx ihy
        show φ (⟨x, hle x hx⟩ * ⟨y, hle y hy⟩) ∈ cycAway N
        rw [_root_.map_mul]
        exact mul_mem ihx ihy
    let σ : cycAway N →+* cycAway N :=
      { toFun := fun w => ⟨φ ⟨w.1, hle w.1 w.2⟩, hmem w.1 w.2⟩
        map_one' := Subtype.ext (_root_.map_one φ)
        map_mul' := fun x y => Subtype.ext (_root_.map_mul φ ⟨x.1, hle x.1 x.2⟩ ⟨y.1, hle y.1 y.2⟩)
        map_zero' := Subtype.ext (_root_.map_zero φ)
        map_add' := fun x y => Subtype.ext (_root_.map_add φ ⟨x.1, hle x.1 x.2⟩ ⟨y.1, hle y.1 y.2⟩) }
    refine ⟨σ, Subtype.ext ?_⟩
    show φ (IntermediateField.AdjoinSimple.gen ℚ ((zetaAway N : cycAway N) : ℂ)) =
      ((zetaAway N ^ m : cycAway N) : ℂ)
    rw [SubmonoidClass.coe_pow]
    exact hφgen
  refine ⟨?_, huniq, ?_⟩
  · intro m hm
    obtain ⟨σ, hσ⟩ := hcon m hm
    obtain ⟨j, -, hj⟩ := (hprim.pow_of_coprime m hm).eq_pow_of_pow_eq_one hprim.pow_eq_one
    have hjc : j.Coprime N := ((hprim.pow_of_coprime m hm).pow_iff_coprime hpos j).1 (by rw [hj]; exact hprim)
    obtain ⟨τ, hτ⟩ := hcon j hjc
    have h1 : σ.comp τ = RingHom.id _ := by
      apply huniq
      rw [RingHom.comp_apply, hτ, _root_.map_pow, hσ, hj, RingHom.id_apply]
    have h2 : τ.comp σ = RingHom.id _ := by
      apply huniq
      rw [RingHom.comp_apply, hσ, _root_.map_pow, hτ, ← pow_mul, mul_comm, pow_mul, hj, RingHom.id_apply]
    exact ⟨RingEquiv.ofRingHom σ τ h1 h2, hσ⟩
  · intro R _ _ β β'
    have h1 := GlobalTheory.SiegelTor.isPrimitiveRoot_map hN ((IsLocalRing.residue R).comp β)
    have h2 := GlobalTheory.SiegelTor.isPrimitiveRoot_map hN ((IsLocalRing.residue R).comp β')
    obtain ⟨i, -, hi⟩ := h1.eq_pow_of_pow_eq_one h2.pow_eq_one
    have hcop : i.Coprime N := (h1.pow_iff_coprime hpos i).1 (hi ▸ h2)
    refine ⟨i, hcop, ?_⟩
    have ha : (β (zetaAway N) ^ i) ^ N = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, ← _root_.map_pow, hprim.pow_eq_one, _root_.map_one, one_pow]
    have hb : (β' (zetaAway N)) ^ N = 1 := by
      rw [← _root_.map_pow, hprim.pow_eq_one, _root_.map_one]
    have hab : IsLocalRing.residue R (β (zetaAway N) ^ i) = IsLocalRing.residue R (β' (zetaAway N)) := by
      rw [_root_.map_pow]
      exact hi
    have hgeom := geom_sum₂_mul (β (zetaAway N) ^ i) (β' (zetaAway N)) N
    rw [ha, hb, sub_self] at hgeom
    have hNk : (N : IsLocalRing.ResidueField R) ≠ 0 := by
      have := ((GlobalTheory.SiegelTor.isUnit_natCast hN).map ((IsLocalRing.residue R).comp β)).ne_zero
      rwa [_root_.map_natCast] at this
    have hbk : IsLocalRing.residue R (β' (zetaAway N)) ≠ 0 := by
      intro h0
      have hk : IsLocalRing.residue R (β' (zetaAway N)) ^ N = 1 := by
        rw [← _root_.map_pow, hb, _root_.map_one]
      rw [h0, zero_pow hN] at hk
      exact zero_ne_one hk
    have hS : IsUnit (∑ j ∈ Finset.range N, (β (zetaAway N) ^ i) ^ j * (β' (zetaAway N)) ^ (N - 1 - j)) := by
      rw [← IsLocalRing.residue_ne_zero_iff_isUnit, _root_.map_sum]
      have hsum : ∀ j ∈ Finset.range N,
          IsLocalRing.residue R ((β (zetaAway N) ^ i) ^ j * (β' (zetaAway N)) ^ (N - 1 - j)) =
            IsLocalRing.residue R (β' (zetaAway N)) ^ (N - 1) := by
        intro j hj
        have hj' : j < N := Finset.mem_range.1 hj
        rw [_root_.map_mul, _root_.map_pow, hab, _root_.map_pow, ← pow_add]
        congr 1
        omega
      rw [Finset.sum_congr rfl hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact mul_ne_zero hNk (pow_ne_zero _ hbk)
    have hzero : β (zetaAway N) ^ i - β' (zetaAway N) = 0 := (hS.mul_right_eq_zero).1 hgeom
    exact (sub_eq_zero.1 hzero).symm
