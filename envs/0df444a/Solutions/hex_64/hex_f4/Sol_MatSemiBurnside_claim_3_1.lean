-- Prove2me | solution 1 for MatSemiBurnside.claim_3_1
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:45:44.468372+00:00
-- url     : https://prove2.me/submissions/4abbb3a4-8be4-432b-9344-9565c832417f

import Mathlib
import Definitions.hex_75.hex_f0.Def_MatSemiBurnside_IsStableSet
set_option autoImplicit false

open MatSemiBurnside

namespace P2M_64f4d275

open Module

variable {d : ℕ}

/-- rank via the row action -/
lemma vecMulLinear_eq_mulVecLin_transpose (M : Matrix (Fin d) (Fin d) ℚ) :
    Matrix.vecMulLinear M = (M.transpose).mulVecLin := by
  ext x i
  simp

lemma rank_eq_finrank_range (M : Matrix (Fin d) (Fin d) ℚ) :
    M.rank = finrank ℚ (LinearMap.range (Matrix.vecMulLinear M)) := by
  rw [vecMulLinear_eq_mulVecLin_transpose, ← Matrix.rank_transpose]
  rfl

lemma finrank_ker (M : Matrix (Fin d) (Fin d) ℚ) :
    finrank ℚ (LinearMap.ker (Matrix.vecMulLinear M)) + M.rank = d := by
  rw [rank_eq_finrank_range, add_comm, LinearMap.finrank_range_add_finrank_ker]
  simp

lemma range_mul (X Y : Matrix (Fin d) (Fin d) ℚ) :
    LinearMap.range (Matrix.vecMulLinear (X * Y)) =
      (LinearMap.range (Matrix.vecMulLinear X)).map (Matrix.vecMulLinear Y) := by
  have : Matrix.vecMulLinear (X * Y) = Matrix.vecMulLinear Y ∘ₗ Matrix.vecMulLinear X := by
    refine LinearMap.ext fun x => ?_
    simp [Matrix.vecMul_vecMul]
  rw [this, LinearMap.range_comp]

lemma finrank_map_eq_of_ker_eq (W : Submodule ℚ (Fin d → ℚ)) {f g : (Fin d → ℚ) →ₗ[ℚ] (Fin d → ℚ)}
    (h : LinearMap.ker f = LinearMap.ker g) :
    finrank ℚ (W.map f) = finrank ℚ (W.map g) := by
  have hf := LinearMap.finrank_range_add_finrank_ker (f.domRestrict W)
  have hg := LinearMap.finrank_range_add_finrank_ker (g.domRestrict W)
  rw [LinearMap.range_domRestrict] at hf hg
  rw [LinearMap.ker_domRestrict, h] at hf
  rw [LinearMap.ker_domRestrict] at hg
  omega

lemma rank_mul_congr {X X' Y Y' : Matrix (Fin d) (Fin d) ℚ}
    (hX : LinearMap.range (Matrix.vecMulLinear X) = LinearMap.range (Matrix.vecMulLinear X'))
    (hY : LinearMap.ker (Matrix.vecMulLinear Y) = LinearMap.ker (Matrix.vecMulLinear Y')) :
    (X * Y).rank = (X' * Y').rank := by
  rw [rank_eq_finrank_range, rank_eq_finrank_range, range_mul, range_mul, hX]
  exact finrank_map_eq_of_ker_eq _ hY

/-! ### Plücker-type vectors and functionals -/

noncomputable def wB (r : ℕ) (u : Matrix (Fin d) (Fin d) ℚ) : Fin r → (Fin d → ℚ) :=
  if h : finrank ℚ (LinearMap.range (Matrix.vecMulLinear u)) = r then
    fun i => ((Module.finBasisOfFinrankEq ℚ _ h) i : Fin d → ℚ)
  else 0

noncomputable def piK (r : ℕ) (v : Matrix (Fin d) (Fin d) ℚ) : (Fin d → ℚ) →ₗ[ℚ] (Fin r → ℚ) :=
  if h : finrank ℚ (LinearMap.range (Matrix.vecMulLinear v)) = r then
    (Module.finBasisOfFinrankEq ℚ _ h).equivFun.toLinearMap ∘ₗ
      (Matrix.vecMulLinear v).rangeRestrict
  else 0

noncomputable def omega (r : ℕ) (u : Matrix (Fin d) (Fin d) ℚ) : ⋀[ℚ]^r (Fin d → ℚ) :=
  exteriorPower.ιMulti ℚ r (wB r u)

noncomputable def phi (r : ℕ) (v : Matrix (Fin d) (Fin d) ℚ) : ⋀[ℚ]^r (Fin d → ℚ) →ₗ[ℚ] ℚ :=
  exteriorPower.alternatingMapLinearEquiv
    ((Matrix.detRowAlternating (n := Fin r) (R := ℚ)).compLinearMap (piK r v))

lemma phi_omega (r : ℕ) (u v : Matrix (Fin d) (Fin d) ℚ) :
    phi r v (omega r u) = (Matrix.of fun i => piK r v (wB r u i)).det := by
  simp only [phi, omega, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    AlternatingMap.compLinearMap_apply]
  rfl

lemma key (r : ℕ) (u v : Matrix (Fin d) (Fin d) ℚ) (hu : u.rank = r) (hv : v.rank = r) :
    phi r v (omega r u) ≠ 0 ↔ (u * v).rank = r := by
  have hu' : finrank ℚ (LinearMap.range (Matrix.vecMulLinear u)) = r := by
    rw [← rank_eq_finrank_range]; exact hu
  have hv' : finrank ℚ (LinearMap.range (Matrix.vecMulLinear v)) = r := by
    rw [← rank_eq_finrank_range]; exact hv
  set bu := Module.finBasisOfFinrankEq ℚ _ hu' with hbu
  set bv := Module.finBasisOfFinrankEq ℚ _ hv' with hbv
  have hw : wB r u = fun i => (bu i : Fin d → ℚ) := by
    simp only [wB, dif_pos hu', hbu]
  have hpi : piK r v = bv.equivFun.toLinearMap ∘ₗ (Matrix.vecMulLinear v).rangeRestrict := by
    simp only [piK, dif_pos hv', hbv]
  rw [phi_omega, hw, hpi]
  have e1 : LinearIndependent ℚ (fun i => Matrix.vecMul (bu i : Fin d → ℚ) v) ↔
      LinearIndependent ℚ (fun i => (Matrix.vecMulLinear v).rangeRestrict (bu i : Fin d → ℚ)) := by
    rw [← LinearMap.linearIndependent_iff (LinearMap.range (Matrix.vecMulLinear v)).subtype
      (Submodule.ker_subtype _)]
    rfl
  have e2 : LinearIndependent ℚ (fun i => (Matrix.vecMulLinear v).rangeRestrict (bu i : Fin d → ℚ)) ↔
      LinearIndependent ℚ
        (fun i => bv.equivFun ((Matrix.vecMulLinear v).rangeRestrict (bu i : Fin d → ℚ))) := by
    rw [← LinearMap.linearIndependent_iff bv.equivFun.toLinearMap (LinearEquiv.ker _)]
    rfl
  have h1 : (Matrix.of fun i => (bv.equivFun.toLinearMap ∘ₗ (Matrix.vecMulLinear v).rangeRestrict)
      (bu i : Fin d → ℚ)).det ≠ 0 ↔ LinearIndependent ℚ (fun i => Matrix.vecMul (bu i : Fin d → ℚ) v) := by
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
      ← Matrix.linearIndependent_rows_iff_isUnit, e1, e2]
    rfl
  have hspan : Submodule.span ℚ (Set.range fun i => (bu i : Fin d → ℚ)) =
      LinearMap.range (Matrix.vecMulLinear u) := by
    have := congrArg (Submodule.map (LinearMap.range (Matrix.vecMulLinear u)).subtype) bu.span_eq
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype] at this
    exact this
  have h2 : (LinearMap.range (Matrix.vecMulLinear u)).map (Matrix.vecMulLinear v) =
      Submodule.span ℚ (Set.range fun i => Matrix.vecMul (bu i : Fin d → ℚ) v) := by
    have : Submodule.span ℚ (Set.range fun i => Matrix.vecMul (bu i : Fin d → ℚ) v) =
        (Submodule.span ℚ (Set.range fun i => (bu i : Fin d → ℚ))).map (Matrix.vecMulLinear v) := by
      rw [Submodule.map_span, ← Set.range_comp]; rfl
    rw [this, hspan]
  rw [h1, linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, rank_eq_finrank_range,
    range_mul, h2, Set.finrank]
  exact eq_comm

/-! ### Combinatorics -/

def Good (r : ℕ) (b : List (Matrix (Fin d) (Fin d) ℚ)) : Prop :=
  b ≠ [] ∧ (b.length = 1 ∨ ∃ x y, b.head? = some x ∧ b.getLast? = some y ∧ (y * x).rank = r)

lemma split_greedy (r : ℕ) (a : Matrix (Fin d) (Fin d) ℚ) (rest : List (Matrix (Fin d) (Fin d) ℚ)) :
    ∃ p q, a :: rest = p ++ q ∧ Good r p ∧ ∀ z ∈ q, (z * a).rank ≠ r := by
  induction rest using List.reverseRecOn with
  | nil => exact ⟨[a], [], rfl, ⟨by simp, Or.inl rfl⟩, by simp⟩
  | append_singleton rest x ih =>
    by_cases hx : (x * a).rank = r
    · refine ⟨a :: (rest ++ [x]), [], by simp, ⟨by simp, Or.inr ⟨a, x, rfl, ?_, hx⟩⟩, by simp⟩
      rw [← List.cons_append, List.getLast?_append]
      simp
    · obtain ⟨p, q, hpq, hp, hq⟩ := ih
      refine ⟨p, q ++ [x], ?_, hp, ?_⟩
      · rw [← List.append_assoc, ← hpq]; rfl
      · intro z hz
        rcases List.mem_append.mp hz with h | h
        · exact hq z h
        · simp at h; subst h; exact hx

noncomputable def Dim (r : ℕ) (l : List (Matrix (Fin d) (Fin d) ℚ)) : ℕ :=
  finrank ℚ (Submodule.span ℚ (omega r '' {a | a ∈ l}))

lemma main (r : ℕ) : ∀ (n : ℕ) (l : List (Matrix (Fin d) (Fin d) ℚ)), l.length ≤ n →
    (∀ x ∈ l, x.rank = r) → l.IsChain (fun x y => (x * y).rank = r) →
    ∃ ls : List (List (Matrix (Fin d) (Fin d) ℚ)), ls.flatten = l ∧
      ls.length ≤ 2 * Dim r l + 1 ∧ ∀ b ∈ ls, Good r b := by
  intro n
  induction n with
  | zero =>
    intro l hl _ _
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    exact ⟨[], rfl, by simp, by simp⟩
  | succ n ih =>
    intro l hl hr hc
    match l, hl, hr, hc with
    | [], _, _, _ => exact ⟨[], rfl, by simp, by simp⟩
    | [a], _, _, _ => exact ⟨[[a]], by simp, by simp, by simp [Good]⟩
    | a :: b :: rest, hl, hr, hc =>
      obtain ⟨p, q, hpq, hp, hq⟩ := split_greedy r b rest
      have hab : (a * b).rank = r := (List.isChain_cons_cons.mp hc).1
      have hcb : (b :: rest).IsChain (fun x y => (x * y).rank = r) :=
        (List.isChain_cons_cons.mp hc).2
      have hpne : p ≠ [] := hp.1
      have hsub : ∀ z ∈ q, z ∈ a :: b :: rest := fun z hz =>
        List.mem_cons_of_mem a (by rw [hpq]; exact List.mem_append_right p hz)
      have hqlen : q.length ≤ n := by
        have h1 := congrArg List.length hpq
        simp only [List.length_cons, List.length_append] at h1 hl
        have : 1 ≤ p.length := List.length_pos_iff.mpr hpne
        omega
      have hqr : ∀ x ∈ q, x.rank = r := fun x hx => hr x (hsub x hx)
      have hqc : q.IsChain (fun x y => (x * y).rank = r) :=
        hcb.infix (by rw [hpq]; exact (List.suffix_append p q).isInfix)
      obtain ⟨lsq, hflat, hlen, hgood⟩ := ih q hqlen hqr hqc
      have hra : a.rank = r := hr a (by simp)
      have hrb : b.rank = r := hr b (by simp)
      have hlt : Dim r q < Dim r (a :: b :: rest) := by
        unfold Dim
        apply Submodule.finrank_lt_finrank_of_lt
        rw [SetLike.lt_iff_le_and_exists]
        refine ⟨Submodule.span_mono (Set.image_mono fun z hz => hsub z hz), omega r a,
          Submodule.subset_span ⟨a, by simp, rfl⟩, ?_⟩
        intro hmem
        have hle : Submodule.span ℚ (omega r '' {x | x ∈ q}) ≤ LinearMap.ker (phi r b) := by
          rw [Submodule.span_le]
          rintro _ ⟨z, hz, rfl⟩
          simp only [SetLike.mem_coe, LinearMap.mem_ker]
          by_contra hne
          exact hq z hz ((key r z b (hqr z hz) hrb).mp hne)
        exact (key r a b hra hrb).mpr hab (hle hmem)
      refine ⟨[a] :: p :: lsq, ?_, ?_, ?_⟩
      · simp [hflat, hpq]
      · simp only [List.length_cons]
        omega
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | hx
        · exact ⟨by simp, Or.inl rfl⟩
        · exact hp
        · exact hgood x hx

lemma Dim_le (r : ℕ) (l : List (Matrix (Fin d) (Fin d) ℚ)) : Dim r l ≤ 2 ^ d := by
  unfold Dim
  calc finrank ℚ (Submodule.span ℚ (omega r '' {a | a ∈ l}))
      ≤ finrank ℚ (⋀[ℚ]^r (Fin d → ℚ)) := Submodule.finrank_le _
    _ = d.choose r := by rw [exteriorPower.finrank_eq]; simp
    _ ≤ 2 ^ d := Nat.choose_le_two_pow d r

/-- the rank facts for an infix of the product list -/
lemma infix_rank {l b : List (Matrix (Fin d) (Fin d) ℚ)} (hb : b <:+: l) (hne : b ≠ [])
    (hrank : ∀ a ∈ l, l.prod.rank = a.rank) : b.prod.rank = l.prod.rank := by
  obtain ⟨s, t, hst⟩ := hb
  obtain ⟨h, b', rfl⟩ := List.exists_cons_of_ne_nil hne
  have hmem : h ∈ l := by rw [← hst]; simp
  apply le_antisymm
  · rw [hrank h hmem, List.prod_cons]
    exact Matrix.rank_mul_le_left _ _
  · rw [← hst, List.prod_append, List.prod_append]
    calc (s.prod * (h :: b').prod * t.prod).rank ≤ (s.prod * (h :: b').prod).rank :=
          Matrix.rank_mul_le_left _ _
      _ ≤ (h :: b').prod.rank := Matrix.rank_mul_le_right _ _

lemma good_stable {l b : List (Matrix (Fin d) (Fin d) ℚ)} (hb : b <:+: l)
    (hrank : ∀ a ∈ l, l.prod.rank = a.rank) (hg : Good l.prod.rank b) :
    b.length = 1 ∨ IsRankStable b.prod := by
  obtain ⟨hne, h1 | ⟨x, y, hx, hy, hyx⟩⟩ := hg
  · exact Or.inl h1
  · right
    have hbr : b.prod.rank = l.prod.rank := infix_rank hb hne hrank
    have hxl : x ∈ l := hb.subset (List.mem_of_mem_head? hx)
    have hyl : y ∈ l := hb.subset (List.mem_of_mem_getLast? hy)
    have hxr : x.rank = l.prod.rank := (hrank x hxl).symm
    have hyr : y.rank = l.prod.rank := (hrank y hyl).symm
    have hR : LinearMap.range (Matrix.vecMulLinear b.prod) =
        LinearMap.range (Matrix.vecMulLinear y) := by
      obtain ⟨b', hb'⟩ := List.getLast?_eq_some_iff.mp hy
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [hb', List.prod_append, List.prod_singleton, range_mul]
        exact LinearMap.map_le_range
      · rw [← rank_eq_finrank_range, ← rank_eq_finrank_range, hbr, hyr]
    have hK : LinearMap.ker (Matrix.vecMulLinear b.prod) =
        LinearMap.ker (Matrix.vecMulLinear x) := by
      obtain ⟨b'', hb''⟩ := List.head?_eq_some_iff.mp hx
      symm
      apply Submodule.eq_of_le_of_finrank_eq
      · intro v hv
        simp only [LinearMap.mem_ker, Matrix.vecMulLinear_apply] at hv ⊢
        rw [hb'', List.prod_cons, ← Matrix.vecMul_vecMul, hv, Matrix.zero_vecMul]
      · have e1 := finrank_ker x
        have e2 := finrank_ker b.prod
        rw [hxr] at e1; rw [hbr] at e2; omega
    unfold IsRankStable
    rw [sq, rank_mul_congr hR hK, hyx, hbr]

lemma chain_of_infix {α : Type*} (P : List α → Prop) :
    ∀ l : List α, (∀ b, b <:+: l → P b) → l.IsChain (fun x y => P [x, y]) := by
  intro l
  induction l with
  | nil => intro _; exact List.IsChain.nil
  | cons x t ih =>
    intro h
    cases t with
    | nil => exact List.IsChain.singleton x
    | cons y t' =>
      rw [List.isChain_cons_cons]
      refine ⟨h [x, y] ?_, ih (fun b hb => h b (List.infix_cons hb))⟩
      exact (List.prefix_append [x, y] t').isInfix

end P2M_64f4d275

open P2M_64f4d275 in
theorem solution {d : ℕ} (hd : 0 < d) (l : List (Matrix (Fin d) (Fin d) ℚ)) (hl : l ≠ [])
    (hrank : ∀ a ∈ l, l.prod.rank = a.rank) :
    ∃ ls : List (List (Matrix (Fin d) (Fin d) ℚ)), ls.flatten = l ∧ ls.length ≤ 2 ^ (d + 2) ∧
      ∀ b ∈ ls, b ≠ [] ∧ (b.length = 1 ∨ IsRankStable b.prod) := by
  have h1 : ∀ x ∈ l, x.rank = l.prod.rank := fun x hx => (hrank x hx).symm
  have h2 : l.IsChain (fun x y => (x * y).rank = l.prod.rank) := by
    have := chain_of_infix (fun b => b ≠ [] → b.prod.rank = l.prod.rank) l
      (fun b hb hne => infix_rank hb hne hrank)
    refine this.imp ?_
    intro x y hxy
    simpa using hxy (by simp)
  obtain ⟨ls, hflat, hlen, hgood⟩ := main l.prod.rank l.length l le_rfl h1 h2
  refine ⟨ls, hflat, ?_, ?_⟩
  · have := Dim_le l.prod.rank l
    calc ls.length ≤ 2 * Dim l.prod.rank l + 1 := hlen
      _ ≤ 2 * 2 ^ d + 1 := by omega
      _ ≤ 2 ^ (d + 2) := by
        have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
        rw [pow_add]; omega
  · intro b hb
    have hinf : b <:+: l := hflat ▸ List.infix_of_mem_flatten hb
    exact ⟨(hgood b hb).1, good_stable hinf hrank (hgood b hb)⟩
