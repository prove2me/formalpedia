-- Prove2me | solution 1 for SymCircMM.lemma_4_6_orbit_sums
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T01:16:19.099491+00:00
-- url     : https://prove2.me/submissions/909d100a-b9ff-4f7e-ac12-8ab691a9b409

import Mathlib
import Definitions.hex_83.hex_fd.Def_SymCircMM_util

section
set_option autoImplicit false

namespace SymCircMM.Dev.Lem46

open SymCircMM

open Classical in
/-- Sum over the group of `h (σ • m)` equals `|Stab m|` times the sum over the orbit. -/
theorem sum_group_eq {ι : Type} (G : Subgroup (Equiv.Perm ι)) [Fintype G] {M : Type} [Fintype M]
    [MulAction G M] {A : Type} [AddCommMonoid A] (h : M → A) (m : M) :
    ∑ σ : G, h (σ • m) =
      Nat.card (MulAction.stabilizer G m) •
        ∑ m' ∈ Finset.univ.filter (fun m' => m' ∈ MulAction.orbit G m), h m' := by
  rw [Finset.smul_sum]
  have key : ∀ m' ∈ Finset.univ.filter (fun m' => m' ∈ MulAction.orbit G m),
      (Finset.univ.filter (fun σ : G => σ • m = m')).card = Nat.card (MulAction.stabilizer G m) := by
    intro m' hm'
    obtain ⟨τ, rfl⟩ := (Finset.mem_filter.1 hm').2
    rw [← Nat.card_eq_finsetCard]
    refine Nat.card_congr
      { toFun := fun σ => ⟨τ⁻¹ * σ.1, ?_⟩
        invFun := fun s => ⟨τ * s.1, ?_⟩
        left_inv := ?_
        right_inv := ?_ }
    · have := σ.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      rw [MulAction.mem_stabilizer_iff, mul_smul, this, inv_smul_smul]
    · have := s.2
      rw [MulAction.mem_stabilizer_iff] at this
      simp [mul_smul, this]
    · intro σ; ext; simp
    · intro s; ext; simp
  calc ∑ σ : G, h (σ • m)
      = ∑ m' ∈ Finset.univ.filter (fun m' => m' ∈ MulAction.orbit G m),
          ∑ σ ∈ Finset.univ.filter (fun σ : G => σ • m = m'), h (σ • m) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : G => σ • m)
          (t := Finset.univ.filter (fun m' => m' ∈ MulAction.orbit G m))]
        intro σ _
        simp [MulAction.mem_orbit]
    _ = _ := by
        refine Finset.sum_congr rfl fun m' hm' => ?_
        rw [Finset.sum_congr rfl (g := fun _ => h m') (fun σ hσ => by
          rw [(Finset.mem_filter.1 hσ).2]), Finset.sum_const, key m' hm']

theorem card_mul {ι : Type} (G : Subgroup (Equiv.Perm ι)) {M : Type} [MulAction G M] (m : M) :
    Nat.card (MulAction.orbit G m) * Nat.card (MulAction.stabilizer G m) = Nat.card G := by
  rw [← Nat.card_prod]
  exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G m)

end SymCircMM.Dev.Lem46

namespace SymCircMM

open SymCircMM.Dev.Lem46 in
theorem chk_lemma_4_6_orbit_sums {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    (G : Subgroup (Equiv.Perm ι)) (hG : (Nat.card G : F) ≠ 0)
    {M : Type} [Fintype M] [MulAction G M] (L R : M → Module.Dual F (Matrix ι ι F))
    (hL : ∀ (σ : G) (m : M), L (σ • m) = (L m).comp (colPerm (σ : Equiv.Perm ι)))
    (hR : ∀ (σ : G) (m : M), R (σ • m) = (R m).comp (rowPerm (σ : Equiv.Perm ι)))
    (f : Matrix ι ι F → Matrix ι ι F → F)
    (hf_inv : ∀ σ ∈ G, ∀ X Y, f (colPerm σ X) (rowPerm σ Y) = f X Y)
    (hf : f ∈ Submodule.span F (Set.range (gateForm L R))) :
    f ∈ Submodule.span F (Set.range (orbitSum G L R)) := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hf
  -- k m := |Stab m|, nonzero in F
  have hk : ∀ m : M, ((Nat.card (MulAction.stabilizer G m) : ℕ) : F) ≠ 0 := by
    intro m h0
    apply hG
    rw [← card_mul G m]
    push_cast
    rw [h0, mul_zero]
  set N : F := (Nat.card G : F) with hN
  have main : ∀ X Y, N * (∑ m, c m • gateForm L R m) X Y =
      ∑ m, c m * (((Nat.card (MulAction.stabilizer G m) : ℕ) : F) * orbitSum G L R m X Y) := by
    intro X Y
    have h1 : ∀ σ : G, (∑ m, c m • gateForm L R m) X Y =
        ∑ m, c m * gateForm L R (σ • m) X Y := by
      intro σ
      rw [← hf_inv σ σ.2 X Y]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, gateForm, hL, hR,
        LinearMap.comp_apply]
    have h2 : N * (∑ m, c m • gateForm L R m) X Y =
        ∑ σ : G, ∑ m, c m * gateForm L R (σ • m) X Y := by
      rw [Finset.sum_congr rfl (fun σ _ => (h1 σ).symm)]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN, Nat.card_eq_fintype_card]
    rw [h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    have := sum_group_eq G (fun m' => gateForm L R m' X Y) m
    rw [this, orbitSum]
    simp only [Finset.sum_apply, nsmul_eq_mul]
  have hfeq : (∑ m, c m • gateForm L R m) =
      ∑ m, (N⁻¹ * (c m * ((Nat.card (MulAction.stabilizer G m) : ℕ) : F))) • orbitSum G L R m := by
    funext X Y
    have := main X Y
    have h3 : (∑ m, c m • gateForm L R m) X Y = N⁻¹ * (N * (∑ m, c m • gateForm L R m) X Y) := by
      rw [← mul_assoc, inv_mul_cancel₀ hG, one_mul]
    rw [h3, this]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [hfeq]
  exact Submodule.sum_mem _ fun m _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)

end SymCircMM
end

theorem solution : type_of% @SymCircMM.chk_lemma_4_6_orbit_sums := @SymCircMM.chk_lemma_4_6_orbit_sums
