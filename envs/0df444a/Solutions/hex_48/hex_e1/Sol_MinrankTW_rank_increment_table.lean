-- Prove2me | solution 1 for MinrankTW.rank_increment_table
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:18:48.482835+00:00
-- url     : https://prove2.me/submissions/c5acc1cd-afd3-42f2-8d7b-8de9e115baa5

import Mathlib
import Definitions.hex_7d.hex_31.Def_MinrankTW_LinRel
import Definitions.hex_f5.hex_29.Def_MinrankTW_relOfPartial
import Definitions.hex_5a.hex_12.Def_MinrankTW_interiorRank

open MinrankTW Matrix

section
variable {F : Type} [Field F] {m n : ℕ}

theorem ri_H {V W : Type} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    [FiniteDimensional F V] (S : Submodule F V) (f : V →ₗ[F] W) :
    Module.finrank F (S.map f) + Module.finrank F (S ⊓ LinearMap.ker f : Submodule F V) =
      Module.finrank F S := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict S)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  rw [← h]
  congr 1
  rw [← Submodule.finrank_map_subtype_eq S, Submodule.map_comap_subtype]

/-- restriction to rows in `B` of `M w`. -/
def riψ (M : Matrix (Fin m) (Fin n) F) (B : Finset (Fin m)) : (Fin n → F) →ₗ[F] (Fin m → F) where
  toFun w k := if k ∈ B then (M *ᵥ w) k else 0
  map_add' w w' := by
    funext k; by_cases h : k ∈ B <;> simp [h, mulVec_add]
  map_smul' r w := by
    funext k; by_cases h : k ∈ B <;> simp [h, mulVec_smul]

def riπ (B : Finset (Fin n)) : (Fin n → F) →ₗ[F] (Fin n → F) where
  toFun w j := if j ∈ B then w j else 0
  map_add' w w' := by
    funext k; by_cases h : k ∈ B <;> simp [h]
  map_smul' r w := by
    funext k; by_cases h : k ∈ B <;> simp [h]

def riS (M : Matrix (Fin m) (Fin n) F) (I : Finset (Fin m)) (C : Finset (Fin n)) :
    Submodule F (Fin n → F) :=
  LinearMap.ker (riπ (F := F) Cᶜ) ⊓ LinearMap.ker (riψ M I)

theorem ri_mem_kerψ (M : Matrix (Fin m) (Fin n) F) (B : Finset (Fin m)) (w : Fin n → F) :
    w ∈ LinearMap.ker (riψ M B) ↔ ∀ k ∈ B, (M *ᵥ w) k = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h k hk
    have := congrFun h k
    simpa [riψ, hk] using this
  · intro h; funext k
    by_cases hk : k ∈ B
    · simp [riψ, hk, h k hk]
    · simp [riψ, hk]

theorem ri_mem_kerπ (B : Finset (Fin n)) (w : Fin n → F) :
    w ∈ LinearMap.ker (riπ (F := F) B) ↔ ∀ k ∈ B, w k = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h k hk
    have := congrFun h k
    simpa [riπ, hk] using this
  · intro h; funext k
    by_cases hk : k ∈ B
    · simp [riπ, hk, h k hk]
    · simp [riπ, hk]

theorem ri_mem_S (M : Matrix (Fin m) (Fin n) F) (I : Finset (Fin m)) (C : Finset (Fin n))
    (w : Fin n → F) :
    w ∈ riS M I C ↔ (∀ j ∉ C, w j = 0) ∧ ∀ k ∈ I, (M *ᵥ w) k = 0 := by
  unfold riS
  rw [Submodule.mem_inf, ri_mem_kerψ, ri_mem_kerπ]
  simp

def riρ (C : Finset (Fin n)) : (C → F) →ₗ[F] (Fin n → F) where
  toFun v j := if h : j ∈ C then v ⟨j, h⟩ else 0
  map_add' w w' := by
    funext k; by_cases h : k ∈ C <;> simp [h]
  map_smul' r w := by
    funext k; by_cases h : k ∈ C <;> simp [h]

theorem ri_ρ_inj (C : Finset (Fin n)) : Function.Injective (riρ (F := F) C) := by
  intro v v' h
  funext ⟨j, hj⟩
  have := congrFun h j
  simpa [riρ, hj] using this

theorem ri_mulρ (M : Matrix (Fin m) (Fin n) F) (C : Finset (Fin n)) (v : C → F) (k : Fin m) :
    (M *ᵥ riρ C v) k = ∑ j : C, M k j * v j := by
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.sum_subset (Finset.subset_univ C) (fun j _ hj => by simp [riρ, hj]),
    ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [riρ]

theorem ri_N (M : Matrix (Fin m) (Fin n) F) (I : Finset (Fin m)) (C : Finset (Fin n)) :
    Module.finrank F (riS M I C) + interiorRank M I C = C.card := by
  set N := M.submatrix (fun i : I => (i : Fin m)) (fun j : C => (j : Fin n)) with hN
  have hS : riS M I C = (LinearMap.ker N.mulVecLin).map (riρ C) := by
    ext w
    rw [ri_mem_S, Submodule.mem_map]
    constructor
    · rintro ⟨h1, h2⟩
      have hw : riρ C (fun j : C => w j) = w := by
        funext j; by_cases hj : j ∈ C
        · simp [riρ, hj]
        · simp [riρ, hj, h1 j hj]
      refine ⟨fun j : C => w j, ?_, hw⟩
      rw [LinearMap.mem_ker]
      funext ⟨k, hk⟩
      have := h2 k hk
      rw [← hw, ri_mulρ] at this
      simpa [hN, Matrix.mulVec, dotProduct] using this
    · rintro ⟨v, hv, rfl⟩
      refine ⟨fun j hj => by simp [riρ, hj], fun k hk => ?_⟩
      rw [ri_mulρ]
      rw [LinearMap.mem_ker] at hv
      have := congrFun hv ⟨k, hk⟩
      simpa [hN, Matrix.mulVec, dotProduct] using this
  have h3 := LinearMap.finrank_range_add_finrank_ker N.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h3
  rw [hS, (Submodule.equivMapOfInjective (riρ C) (ri_ρ_inj C) _).finrank_eq.symm]
  unfold interiorRank Matrix.rank
  rw [← hN]
  omega
end

section
variable {F : Type} [Field F] {m n : ℕ}

theorem ri_Z (M : Matrix (Fin m) (Fin n) F) (I B : Finset (Fin m)) (Ic Bc : Finset (Fin n)) :
    relZero (relOfPartial M I B Ic Bc) = (riS M I Ic).map (riψ M B) := by
  ext y
  rw [Submodule.mem_map]
  change (0, y) ∈ relOfPartial M I B Ic Bc ↔ _
  constructor
  · rintro ⟨_, hy, u, hu, h0, h1⟩
    simp only [add_zero] at h0 h1 hy
    refine ⟨u, (ri_mem_S M I Ic u).2 ⟨hu, h0⟩, ?_⟩
    funext k
    by_cases hk : k ∈ B
    · simp [riψ, hk, h1 k hk]
    · simp [riψ, hk, hy k hk]
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨h1, h2⟩ := (ri_mem_S M I Ic u).1 hu
    refine ⟨fun _ _ => rfl, fun i hi => by simp [riψ, hi], u, h1, fun i hi => ?_, fun i hi => ?_⟩
    · simpa using h2 i hi
    · simp [riψ, hi]

theorem ri_G (M : Matrix (Fin m) (Fin n) F) (Ir Br : Finset (Fin m)) (C B : Finset (Fin n))
    (hd : Disjoint C B) :
    relDom (relOfPartial M Ir Br C B) = (riS M Ir (C ∪ B)).map (riπ B) := by
  ext x
  unfold relDom
  rw [Submodule.mem_map, Submodule.mem_map]
  constructor
  · rintro ⟨⟨x', y⟩, ⟨hx, hy, u, hu, h0, h1⟩, rfl⟩
    simp only [LinearMap.fst_apply] at hx h0 h1 ⊢
    refine ⟨u + x', (ri_mem_S _ _ _ _).2 ⟨fun j hj => ?_, h0⟩, ?_⟩
    · have a : j ∉ C := fun h => hj (Finset.mem_union_left _ h)
      have b : j ∉ B := fun h => hj (Finset.mem_union_right _ h)
      simp [hu j a, hx j b]
    · funext j
      by_cases hj : j ∈ B
      · have a : j ∉ C := fun h => Finset.disjoint_left.1 hd h hj
        simp [riπ, hj, hu j a]
      · simp [riπ, hj, hx j hj]
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨h1, h2⟩ := (ri_mem_S _ _ _ _).1 hw
    have e : (fun j => if j ∈ B then 0 else w j) + riπ B w = w := by
      funext j; by_cases hj : j ∈ B <;> simp [riπ, hj]
    refine ⟨(riπ B w, fun i => if i ∈ Br then (M *ᵥ w) i else 0),
      ⟨fun j hj => by simp [riπ, hj], fun i hi => by simp [hi],
        fun j => if j ∈ B then 0 else w j, fun j hj => ?_, fun i hi => ?_, fun i hi => ?_⟩, rfl⟩
    · by_cases hjB : j ∈ B
      · simp [hjB]
      · simp [hjB, h1 j (by simp [hj, hjB])]
    · dsimp only; rw [e]; exact h2 i hi
    · dsimp only; rw [e]; simp [hi]

def rif (M : Matrix (Fin m) (Fin n) F) (i : Fin m) : (Fin n → F) →ₗ[F] F :=
  (LinearMap.proj i) ∘ₗ M.mulVecLin

theorem ri_le_one {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (S : Submodule F V) (f : V →ₗ[F] F) :
    Module.finrank F S ≤ Module.finrank F (S ⊓ LinearMap.ker f : Submodule F V) + 1 := by
  have h := ri_H S f
  have h1 : Module.finrank F (S.map f) ≤ 1 := by
    have := Submodule.finrank_le (S.map f)
    simpa using this
  omega

end

theorem solution {F : Type} [Field F] [Fintype F] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) F) (Ir Br : Finset (Fin m)) (Ic Bc : Finset (Fin n))
    (hr : Disjoint Ir Br) (hc : Disjoint Ic Bc) :
    (∀ (i : Fin m) (j : Fin n) (α : F), i ∈ Br → j ∈ Bc →
      interiorRank (M + Matrix.single i j α) Ir Ic = interiorRank M Ir Ic) ∧
    (∀ i : Fin m, i ∈ Br →
      ((interiorRank M (insert i Ir) Ic : ℤ) - interiorRank M Ir Ic =
        (Module.finrank F (relZero (relOfPartial M Ir Br Ic Bc)) : ℤ) -
          Module.finrank F (relZero (relOfPartial M (insert i Ir) (Br.erase i) Ic Bc))) ∧
      (interiorRank M (insert i Ir) Ic = interiorRank M Ir Ic ∨
        interiorRank M (insert i Ir) Ic = interiorRank M Ir Ic + 1)) ∧
    (∀ j : Fin n, j ∈ Bc →
      ((interiorRank M Ir (insert j Ic) : ℤ) - interiorRank M Ir Ic =
        1 + (Module.finrank F (relDom (relOfPartial M Ir Br (insert j Ic) (Bc.erase j))) : ℤ) -
          Module.finrank F (relDom (relOfPartial M Ir Br Ic Bc))) ∧
      (interiorRank M Ir (insert j Ic) = interiorRank M Ir Ic ∨
        interiorRank M Ir (insert j Ic) = interiorRank M Ir Ic + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j α hi hj
    unfold interiorRank
    congr 1
    ext ⟨a, ha⟩ ⟨b, hb⟩
    have hai : i ≠ a := fun h => Finset.disjoint_left.1 hr ha (h ▸ hi)
    simp [Matrix.single_apply, hai]
  · intro i hi
    have hZ := ri_H (riS M Ir Ic) (riψ M Br)
    have hZ' := ri_H (riS M (insert i Ir) Ic) (riψ M (Br.erase i))
    rw [← ri_Z M Ir Br Ic Bc] at hZ
    rw [← ri_Z M (insert i Ir) (Br.erase i) Ic Bc] at hZ'
    have hK2 : (riS M Ir Ic ⊓ LinearMap.ker (riψ M Br) : Submodule F (Fin n → F)) =
        riS M (insert i Ir) Ic ⊓ LinearMap.ker (riψ M (Br.erase i)) := by
      ext w
      simp only [Submodule.mem_inf, ri_mem_S, ri_mem_kerψ]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨⟨h1, fun k hk => ?_⟩, fun k hk => h3 k (Finset.mem_of_mem_erase hk)⟩
        rcases Finset.mem_insert.1 hk with rfl | hk
        · exact h3 k hi
        · exact h2 k hk
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨⟨h1, fun k hk => h2 k (Finset.mem_insert_of_mem hk)⟩, fun k hk => ?_⟩
        by_cases hki : k = i
        · subst hki; exact h2 k (Finset.mem_insert_self _ _)
        · exact h3 k (Finset.mem_erase.2 ⟨hki, hk⟩)
    rw [hK2] at hZ
    have hN := ri_N M Ir Ic
    have hN' := ri_N M (insert i Ir) Ic
    have hK3 : riS M (insert i Ir) Ic =
        (riS M Ir Ic ⊓ LinearMap.ker (rif M i) : Submodule F (Fin n → F)) := by
      ext w
      simp only [Submodule.mem_inf, ri_mem_S, LinearMap.mem_ker, rif, LinearMap.comp_apply,
        LinearMap.proj_apply, Matrix.mulVecLin_apply]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, fun k hk => h2 k (Finset.mem_insert_of_mem hk)⟩,
          h2 i (Finset.mem_insert_self _ _)⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h1, fun k hk => ?_⟩
        rcases Finset.mem_insert.1 hk with rfl | hk
        · exact h3
        · exact h2 k hk
    have hle := ri_le_one (riS M Ir Ic) (rif M i)
    rw [← hK3] at hle
    have hmono : Module.finrank F (riS M (insert i Ir) Ic) ≤ Module.finrank F (riS M Ir Ic) := by
      apply Submodule.finrank_mono
      rw [hK3]; exact inf_le_left
    constructor
    · omega
    · omega
  · intro j hj
    have hjI : j ∉ Ic := fun h => Finset.disjoint_left.1 hc h hj
    have hd' : Disjoint (insert j Ic) (Bc.erase j) := by
      rw [Finset.disjoint_left]
      intro k hk hk'
      rcases Finset.mem_insert.1 hk with rfl | hk
      · exact Finset.notMem_erase _ _ hk'
      · exact Finset.disjoint_left.1 hc hk (Finset.mem_of_mem_erase hk')
    have hun : insert j Ic ∪ Bc.erase j = Ic ∪ Bc := by
      ext k
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ((rfl | h) | ⟨_, h⟩)
        · exact Or.inr hj
        · exact Or.inl h
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl (Or.inr h)
        · by_cases hk : k = j
          · exact Or.inl (Or.inl hk)
          · exact Or.inr ⟨hk, h⟩
    have hK1 : ∀ (C B : Finset (Fin n)), Disjoint C B →
        (riS M Ir (C ∪ B) ⊓ LinearMap.ker (riπ (F := F) B) : Submodule F (Fin n → F)) =
          riS M Ir C := by
      intro C B hd
      ext w
      simp only [Submodule.mem_inf, ri_mem_S, ri_mem_kerπ]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨fun k hk => ?_, h2⟩
        by_cases hkB : k ∈ B
        · exact h3 k hkB
        · exact h1 k (by simp [hk, hkB])
      · rintro ⟨h1, h2⟩
        exact ⟨⟨fun k hk => h1 k fun h => hk (Finset.mem_union_left _ h), h2⟩,
          fun k hk => h1 k fun h => Finset.disjoint_left.1 hd h hk⟩
    have hG := ri_H (riS M Ir (Ic ∪ Bc)) (riπ (F := F) Bc)
    rw [← ri_G M Ir Br Ic Bc hc, hK1 Ic Bc hc] at hG
    have hG' := ri_H (riS M Ir (insert j Ic ∪ Bc.erase j)) (riπ (F := F) (Bc.erase j))
    rw [← ri_G M Ir Br (insert j Ic) (Bc.erase j) hd', hK1 _ _ hd', hun] at hG'
    have hN := ri_N M Ir Ic
    have hN' := ri_N M Ir (insert j Ic)
    rw [Finset.card_insert_of_notMem hjI] at hN'
    have hK4 : riS M Ir Ic =
        (riS M Ir (insert j Ic) ⊓ LinearMap.ker (LinearMap.proj (R := F) (φ := fun _ : Fin n => F) j) :
          Submodule F (Fin n → F)) := by
      ext w
      simp only [Submodule.mem_inf, ri_mem_S, LinearMap.mem_ker, LinearMap.proj_apply]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨fun k hk => h1 k fun h => hk (Finset.mem_insert_of_mem h), h2⟩, h1 j hjI⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨fun k hk => ?_, h2⟩
        by_cases hkj : k = j
        · subst hkj; exact h3
        · exact h1 k (by simp [hkj, hk])
    have hle := ri_le_one (riS M Ir (insert j Ic))
      (LinearMap.proj (R := F) (φ := fun _ : Fin n => F) j)
    rw [← hK4] at hle
    have hmono : Module.finrank F (riS M Ir Ic) ≤ Module.finrank F (riS M Ir (insert j Ic)) := by
      apply Submodule.finrank_mono
      rw [hK4]; exact inf_le_left
    constructor
    · omega
    · omega
