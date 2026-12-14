-- Prove2me | solution 1 for AutLimits.proposition_6
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:39:31.193862+00:00
-- url     : https://prove2.me/submissions/6317677b-6d08-4b6b-b5c0-e8b676d409a0

import Mathlib
import Definitions.hex_17.hex_2a.Def_AutLimits_Codes

set_option autoImplicit false

open Matrix Pointwise

open AutLimits

set_option linter.unusedSectionVars false

namespace P2M_5d401e88

variable {Q : Type} [Fintype Q] [DecidableEq Q]

lemma dotForm_apply (x y : Q → ZMod 2) : dotForm Q x y = x ⬝ᵥ y := by
  simp [dotForm, Matrix.toBilin'_apply']

lemma mem_dotPerp {W : Submodule (ZMod 2) (Q → ZMod 2)} {y : Q → ZMod 2} :
    y ∈ dotPerp W ↔ ∀ w ∈ W, w ⬝ᵥ y = 0 := by
  simp [dotPerp, dotForm_apply]

lemma dotForm_nondeg : (dotForm Q).Nondegenerate := by
  unfold dotForm
  exact LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' _ (by simp)

lemma dotForm_refl : (dotForm Q).IsRefl := by
  intro x y h
  rw [dotForm_apply] at *
  rw [dotProduct_comm]; exact h

lemma finrank_dotPerp (W : Submodule (ZMod 2) (Q → ZMod 2)) :
    Module.finrank (ZMod 2) (dotPerp W) = Fintype.card Q - Module.finrank (ZMod 2) W := by
  unfold dotPerp
  rw [LinearMap.BilinForm.finrank_orthogonal dotForm_nondeg]
  simp

lemma dotPerp_dotPerp (W : Submodule (ZMod 2) (Q → ZMod 2)) :
    dotPerp (dotPerp W) = W := by
  unfold dotPerp
  exact LinearMap.BilinForm.orthogonal_orthogonal dotForm_nondeg dotForm_refl W

lemma symp_eq (u w : BVec Q) :
    symp u w = xPart u ⬝ᵥ zPart w + zPart u ⬝ᵥ xPart w := by
  simp only [symp, sympForm, omegaMat, Matrix.toBilin'_apply']
  rw [Matrix.fromBlocks_mulVec]
  simp [dotProduct, Fintype.sum_sum_type, xPart, zPart]

@[simp] lemma xPart_elim (x z : Q → ZMod 2) : xPart (Sum.elim x z : BVec Q) = x := rfl
@[simp] lemma zPart_elim (x z : Q → ZMod 2) : zPart (Sum.elim x z : BVec Q) = z := rfl

lemma finrank_space {k : ℕ} (C : CSSCode Q k) :
    Module.finrank (ZMod 2) C.space =
      Module.finrank (ZMod 2) C.cx + Module.finrank (ZMod 2) C.cz := by
  let e : C.space ≃ₗ[ZMod 2] (C.cx × C.cz) :=
    { toFun := fun v => (⟨xPart v.1, ((C.space_eq v.1).1 v.2).1⟩,
        ⟨zPart v.1, ((C.space_eq v.1).1 v.2).2⟩)
      invFun := fun p => ⟨Sum.elim p.1.1 p.2.1, (C.space_eq _).2 ⟨p.1.2, p.2.2⟩⟩
      map_add' := by intro a b; rfl
      map_smul' := by intro a b; rfl
      left_inv := by intro v; ext p; cases p <;> rfl
      right_inv := by intro p; rfl }
  rw [e.finrank_eq, Module.finrank_prod]

lemma cx_selfOrth {k : ℕ} (C : CSSCode Q k) (hC : IsSSD C) {x y : Q → ZMod 2}
    (hx : x ∈ C.cx) (hy : y ∈ C.cx) : x ⬝ᵥ y = 0 := by
  have h1 : (Sum.elim x 0 : BVec Q) ∈ C.space := (C.space_eq _).2 ⟨hx, C.cz.zero_mem⟩
  have h2 : (Sum.elim 0 y : BVec Q) ∈ C.space := (C.space_eq _).2 ⟨C.cx.zero_mem, hC ▸ hy⟩
  have := C.isotropic _ h1 _ h2
  rw [symp_eq] at this
  simpa using this

lemma cx_le_perp {k : ℕ} (C : CSSCode Q k) (hC : IsSSD C) : C.cx ≤ dotPerp C.cx :=
  fun _ hy => mem_dotPerp.2 fun _ hw => cx_selfOrth C hC hw hy

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

lemma hweight_cast (x : Q → ZMod 2) : (hweight x : ZMod 2) = ∑ i, x i := by
  unfold hweight
  rw [Finset.natCast_card_filter]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rcases zmod2_cases (x i) with h | h <;> simp [h]

lemma hweight_cast' (x : Q → ZMod 2) : (hweight x : ZMod 2) = x ⬝ᵥ onesVec Q := by
  rw [hweight_cast]; simp [dotProduct, onesVec]

lemma even_hweight_iff (x : Q → ZMod 2) : Even (hweight x) ↔ x ⬝ᵥ onesVec Q = 0 := by
  rw [← hweight_cast', ZMod.natCast_eq_zero_iff_even]

lemma weight_cast (v : BVec Q) :
    (weight v : ZMod 2) = ∑ i, (xPart v i + zPart v i + xPart v i * zPart v i) := by
  unfold weight bsupp
  rw [Finset.natCast_card_filter]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [xPart, zPart]
  rcases zmod2_cases (v (Sum.inl i)) with h | h <;>
    rcases zmod2_cases (v (Sum.inr i)) with h' | h' <;> simp [h, h'] <;> decide

lemma sum_self (x : Q → ZMod 2) : ∑ i, x i = x ⬝ᵥ x := by
  simp only [dotProduct]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rcases zmod2_cases (x i) with h | h <;> simp [h]

lemma part1 {k : ℕ} (C : CSSCode Q k) (hC : IsSSD C) : ∀ v ∈ C.space, Even (weight v) := by
  intro v hv
  obtain ⟨hx, hz⟩ := (C.space_eq v).1 hv
  have hz' : zPart v ∈ C.cx := hC ▸ hz
  rw [← ZMod.natCast_eq_zero_iff_even, weight_cast, Finset.sum_add_distrib,
    Finset.sum_add_distrib, sum_self, sum_self]
  have e1 := cx_selfOrth C hC hx hx
  have e2 := cx_selfOrth C hC hz' hz'
  have e3 := cx_selfOrth C hC hx hz'
  simp only [dotProduct] at e3
  rw [e1, e2, e3]; simp

lemma even_perp_iff (W : Submodule (ZMod 2) (Q → ZMod 2)) :
    (∀ x ∈ dotPerp W, Even (hweight x)) ↔ onesVec Q ∈ W := by
  constructor
  · intro h
    rw [← dotPerp_dotPerp W, mem_dotPerp]
    intro w hw
    exact (even_hweight_iff w).1 (h w hw)
  · intro h1 x hx
    rw [even_hweight_iff, dotProduct_comm]
    exact (mem_dotPerp.1 hx) _ h1

lemma even_sInf_of_all_even (S : Set ℕ) (h : ∀ n ∈ S, Even n) : Even (sInf S) := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [hS]
  · exact h _ (Nat.sInf_mem hS)

lemma mem_sympPerp_css {k : ℕ} (C : CSSCode Q k) (v : BVec Q) :
    v ∈ sympPerp C.space ↔ xPart v ∈ dotPerp C.cz ∧ zPart v ∈ dotPerp C.cx := by
  simp only [sympPerp, LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro h
    refine ⟨mem_dotPerp.2 fun z hz => ?_, mem_dotPerp.2 fun x hx => ?_⟩
    · have := h (Sum.elim 0 z) ((C.space_eq _).2 ⟨C.cx.zero_mem, hz⟩)
      change symp _ _ = 0 at this
      rw [symp_eq] at this; simpa using this
    · have := h (Sum.elim x 0) ((C.space_eq _).2 ⟨hx, C.cz.zero_mem⟩)
      change symp _ _ = 0 at this
      rw [symp_eq] at this; simpa using this
  · rintro ⟨h1, h2⟩ u hu
    obtain ⟨hux, huz⟩ := (C.space_eq u).1 hu
    change symp _ _ = 0
    rw [symp_eq, (mem_dotPerp.1 h2) _ hux, (mem_dotPerp.1 h1) _ huz, add_zero]

lemma weight_elim_left (x : Q → ZMod 2) : weight (Sum.elim x 0 : BVec Q) = hweight x := by
  simp [weight, bsupp, hweight]

lemma weight_elim_right (z : Q → ZMod 2) : weight (Sum.elim 0 z : BVec Q) = hweight z := by
  simp [weight, bsupp, hweight]

lemma weight_le_of {u v : BVec Q}
    (h : ∀ i, (u (Sum.inl i) ≠ 0 ∨ u (Sum.inr i) ≠ 0) → (v (Sum.inl i) ≠ 0 ∨ v (Sum.inr i) ≠ 0)) :
    weight u ≤ weight v := by
  unfold weight bsupp
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact h i hi

lemma even_distance {k : ℕ} (C : CSSCode Q k) (hC : IsSSD C) (h1 : onesVec Q ∈ C.cx) :
    Even (distance C.toStabilizerCode) := by
  have hev : ∀ x ∈ dotPerp C.cx, Even (hweight x) := (even_perp_iff C.cx).2 h1
  have hev' : ∀ x ∈ dotPerp C.cz, Even (hweight x) := by rw [← hC]; exact hev
  unfold distance
  set S := {w | ∃ v ∈ sympPerp C.space, v ∉ C.space ∧ weight v = w} with hS
  rcases S.eq_empty_or_nonempty with hE | hNE
  · rw [hE, Nat.sInf_empty]; exact ⟨0, rfl⟩
  · obtain ⟨v, hvP, hvN, hvw⟩ := Nat.sInf_mem hNE
    rw [mem_sympPerp_css] at hvP
    have hnot : xPart v ∉ C.cx ∨ zPart v ∉ C.cz := by
      by_cases hx : xPart v ∈ C.cx
      · right; intro hz; exact hvN ((C.space_eq v).2 ⟨hx, hz⟩)
      · left; exact hx
    rcases hnot with hx | hz
    · have hu : weight (Sum.elim (xPart v) 0 : BVec Q) ∈ S :=
        ⟨Sum.elim (xPart v) 0, (mem_sympPerp_css C _).2 ⟨hvP.1, by simp⟩,
          fun h => hx ((C.space_eq _).1 h).1, rfl⟩
      have hle : sInf S ≤ weight (Sum.elim (xPart v) 0 : BVec Q) := Nat.sInf_le hu
      have hwle : weight (Sum.elim (xPart v) 0 : BVec Q) ≤ weight v := by
        apply weight_le_of
        intro i hi
        simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, ne_eq, not_true_eq_false,
          or_false] at hi
        exact Or.inl hi
      rw [weight_elim_left] at hle hwle
      have : sInf S = hweight (xPart v) := by omega
      rw [this]; exact hev' _ hvP.1
    · have hu : weight (Sum.elim 0 (zPart v) : BVec Q) ∈ S :=
        ⟨Sum.elim 0 (zPart v), (mem_sympPerp_css C _).2 ⟨by simp, hvP.2⟩,
          fun h => hz ((C.space_eq _).1 h).2, rfl⟩
      have hle : sInf S ≤ weight (Sum.elim 0 (zPart v) : BVec Q) := Nat.sInf_le hu
      have hwle : weight (Sum.elim 0 (zPart v) : BVec Q) ≤ weight v := by
        apply weight_le_of
        intro i hi
        simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, ne_eq, not_true_eq_false,
          false_or] at hi
        exact Or.inr hi
      rw [weight_elim_right] at hle hwle
      have : sInf S = hweight (zPart v) := by omega
      rw [this]; exact hev _ hvP.2

lemma even_k {k : ℕ} (C : CSSCode Q k) (hC : IsSSD C) (h1 : onesVec Q ∈ C.cx) : Even k := by
  have h := cx_selfOrth C hC h1 h1
  have hn : ((Fintype.card Q : ℕ) : ZMod 2) = 0 := by
    rw [← h]; simp [dotProduct, onesVec]
  rw [ZMod.natCast_eq_zero_iff_even] at hn
  have hf := C.finrank_add
  rw [finrank_space, ← hC] at hf
  obtain ⟨m, hm⟩ := hn
  exact ⟨m - Module.finrank (ZMod 2) C.cx, by omega⟩

lemma part2 {k : ℕ} (C : CSSCode Q k) (hC : IsSSD C) (L : LogicalBasis C.toStabilizerCode)
    (hL : IsCSSBasis L) : overlapX L * overlapZ L = 1 ∧ overlapZ L * overlapX L = 1 := by
  have hCs : C.cz = C.cx := hC.symm
  have hLxD : ∀ i, Lx L i ∈ dotPerp C.cx := by
    intro i
    have := ((mem_sympPerp_css C _).1 (L.mem_perp (Sum.inl i))).1
    rw [hCs] at this
    exact this
  have hLzD : ∀ j, Lz L j ∈ dotPerp C.cx := fun j =>
    ((mem_sympPerp_css C _).1 (L.mem_perp (Sum.inr j))).2
  have F3' : ∀ i j, Lx L i ⬝ᵥ Lz L j = (1 : Matrix (Fin k) (Fin k) (ZMod 2)) i j := by
    intro i j
    have h := L.symp_vec (Sum.inl i) (Sum.inr j)
    rw [symp_eq, (hL i).1, (hL j).2] at h
    have e1 : Lx L i = xPart (L.vec (Sum.inl i)) := rfl
    have e2 : Lz L j = zPart (L.vec (Sum.inr j)) := rfl
    rw [e1, e2]
    simpa [omegaMat] using h
  have hF3 : Lx L * (Lz L)ᵀ = 1 := by
    ext i j
    rw [← F3' i j, Matrix.mul_apply]
    rfl
  set lz : Fin k → Q → ZMod 2 := fun j => Lz L j with hlz
  set S := Submodule.span (ZMod 2) (Set.range lz) with hSdef
  have F3'' : ∀ i j, Lx L i ⬝ᵥ lz j = (1 : Matrix (Fin k) (Fin k) (ZMod 2)) i j := F3'
  have hli : LinearIndependent (ZMod 2) lz := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have := congrArg (fun y => Lx L i ⬝ᵥ y) hg
    simp only [dotProduct_sum, dotProduct_smul, F3'', dotProduct_zero, smul_eq_mul] at this
    simpa [Matrix.one_apply] using this
  have hdisj : C.cx ⊓ S = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    obtain ⟨hyC, hyS⟩ := Submodule.mem_inf.1 hy
    obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hyS
    have hg : ∀ i, g i = 0 := by
      intro i
      have h1 := (mem_dotPerp.1 (hLxD i)) _ hyC
      rw [dotProduct_comm] at h1
      simp only [dotProduct_sum, dotProduct_smul, F3'', smul_eq_mul] at h1
      simpa [Matrix.one_apply] using h1
    simp [hg]
  have hfS : Module.finrank (ZMod 2) S = k := by
    rw [finrank_span_eq_card hli]; simp
  have hle : C.cx ⊔ S ≤ dotPerp C.cx :=
    sup_le (cx_le_perp C hC) (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => hLzD j))
  have hfin : Module.finrank (ZMod 2) (C.cx ⊔ S : Submodule (ZMod 2) (Q → ZMod 2)) =
      Module.finrank (ZMod 2) (dotPerp C.cx) := by
    have := Submodule.finrank_sup_add_finrank_inf_eq C.cx S
    rw [hdisj, finrank_bot, hfS] at this
    rw [finrank_dotPerp]
    have hf := C.finrank_add
    rw [finrank_space, hCs] at hf
    omega
  have hEq : C.cx ⊔ S = dotPerp C.cx := Submodule.eq_of_le_of_finrank_eq hle hfin
  have hdec : ∀ i, ∃ c ∈ C.cx, ∃ a : Fin k → ZMod 2, c + ∑ j, a j • lz j = Lx L i := by
    intro i
    have : Lx L i ∈ C.cx ⊔ S := hEq ▸ hLxD i
    obtain ⟨c, hc, s, hs, hcs⟩ := Submodule.mem_sup.1 this
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hs
    exact ⟨c, hc, a, hcs⟩
  choose c hc a ha using hdec
  have hLx : Lx L = Matrix.of c + Matrix.of a * Lz L := by
    ext i q
    have := congrFun (ha i) q
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [Matrix.add_apply, Matrix.mul_apply, ← this]
    rfl
  have hCLx : Matrix.of c * (Lx L)ᵀ = 0 := by
    ext i l
    rw [Matrix.mul_apply]
    have := (mem_dotPerp.1 (hLxD l)) _ (hc i)
    simpa [dotProduct] using this
  have hCLz : Matrix.of c * (Lz L)ᵀ = 0 := by
    ext i l
    rw [Matrix.mul_apply]
    have := (mem_dotPerp.1 (hLzD l)) _ (hc i)
    simpa [dotProduct] using this
  have hLzLx : Lz L * (Lx L)ᵀ = 1 := by
    have := congrArg Matrix.transpose hF3
    simpa [Matrix.transpose_mul] using this
  have hMx : overlapX L = Matrix.of a := by
    calc overlapX L = Lx L * (Lx L)ᵀ := rfl
      _ = (Matrix.of c + Matrix.of a * Lz L) * (Lx L)ᵀ := by rw [← hLx]
      _ = Matrix.of c * (Lx L)ᵀ + Matrix.of a * (Lz L * (Lx L)ᵀ) := by
        rw [Matrix.add_mul, Matrix.mul_assoc]
      _ = Matrix.of a := by rw [hCLx, hLzLx, zero_add, Matrix.mul_one]
  have hAL : Matrix.of a * Lz L = Lx L - Matrix.of c := by
    rw [hLx, add_sub_cancel_left]
  have h1 : overlapX L * overlapZ L = 1 := by
    rw [hMx]
    calc Matrix.of a * overlapZ L = Matrix.of a * (Lz L * (Lz L)ᵀ) := rfl
      _ = (Matrix.of a * Lz L) * (Lz L)ᵀ := by rw [Matrix.mul_assoc]
      _ = (Lx L - Matrix.of c) * (Lz L)ᵀ := by rw [hAL]
      _ = 1 := by rw [Matrix.sub_mul, hF3, hCLz, sub_zero]
  exact ⟨h1, mul_eq_one_comm.1 h1⟩

end P2M_5d401e88

open P2M_5d401e88 in
theorem solution {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ} (C : CSSCode Q k)
    (hC : IsSSD C) :
    (∀ v ∈ C.space, Even (weight v)) ∧
    (∀ L : LogicalBasis C.toStabilizerCode, IsCSSBasis L →
      overlapX L * overlapZ L = 1 ∧ overlapZ L * overlapX L = 1) ∧
    ((∀ x ∈ dotPerp C.cx, Even (hweight x)) ↔ onesVec Q ∈ C.cx) ∧
    ((∀ z ∈ dotPerp C.cz, Even (hweight z)) ↔ onesVec Q ∈ C.cz) ∧
    (onesVec Q ∈ C.cx → Even (distX C) ∧ Even (distZ C) ∧ Even (distance C.toStabilizerCode)) ∧
    (onesVec Q ∈ C.cx → Even k) := by
  refine ⟨part1 C hC, fun L hL => part2 C hC L hL, even_perp_iff C.cx, even_perp_iff C.cz,
    fun h1 => ⟨?_, ?_, even_distance C hC h1⟩, even_k C hC⟩
  · have hev' : ∀ x ∈ dotPerp C.cz, Even (hweight x) := by
      rw [← hC]; exact (even_perp_iff C.cx).2 h1
    apply even_sInf_of_all_even
    rintro n ⟨x, hx, -, rfl⟩
    exact hev' x hx
  · have hev : ∀ x ∈ dotPerp C.cx, Even (hweight x) := (even_perp_iff C.cx).2 h1
    apply even_sInf_of_all_even
    rintro n ⟨x, hx, -, rfl⟩
    exact hev x hx
