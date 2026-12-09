-- Prove2me | solution 1 for AdvFTQC.Codes.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T20:26:59.846254+00:00
-- url     : https://prove2.me/submissions/32975589-e4f8-4d37-ac2b-9c276896d06f

import Mathlib
import Definitions.hex_2b.hex_5d.Def_AdvFTQC_Codes_PolyEvalProductCode
import Definitions.hex_63.hex_78.Def_AdvFTQC_Codes_LinearCode
import Definitions.hex_f9.hex_4b.Def_AdvFTQC_Codes_PolyEvaluation


open Polynomial

theorem adv36_polySpace {F : Type*} [Field F] (k : ℕ) :
    AdvFTQC.Codes.polySpace1 F (Set.Ico (0 : ℝ) (k : ℝ)) = Polynomial.degreeLT F k := by
  classical
  rw [AdvFTQC.Codes.polySpace1, Polynomial.degreeLT_eq_span_X_pow]
  congr 1
  ext p
  simp [Set.mem_Ico]

theorem adv36_finrank_map {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (f : V →ₗ[F] W) (S : Submodule F V)
    (hf : ∀ x ∈ S, f x = 0 → x = 0) :
    Module.finrank F (S.map f) = Module.finrank F S := by
  have hinj : Function.Injective (f.comp S.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact Subtype.ext (hf x x.2 hx)
  rw [← LinearMap.finrank_range_of_inj hinj, LinearMap.range_comp, Submodule.range_subtype]

theorem adv36_finrank_dual {F N : Type*} [Field F] [Fintype N] (C : Submodule F (N → F)) :
    Module.finrank F (AdvFTQC.Codes.dual C) = Fintype.card N - Module.finrank F C := by
  classical
  have hB : (Matrix.toBilin' (1 : Matrix N N F)).Nondegenerate :=
    (Matrix.nondegenerate_toBilin'_iff).2 (Matrix.nondegenerate_of_det_ne_zero (by simp))
  have h : AdvFTQC.Codes.dual C = (Matrix.toBilin' (1 : Matrix N N F)).orthogonal C := by
    ext x
    simp only [LinearMap.BilinForm.mem_orthogonal_iff,
      Matrix.toBilin'_apply', Matrix.one_mulVec]
    constructor
    · intro hx c hc; rw [dotProduct_comm]; exact hx c hc
    · intro hx c hc; rw [dotProduct_comm]; exact hx c hc
  rw [h, LinearMap.BilinForm.finrank_orthogonal hB, Module.finrank_fintype_fun_eq_card]

theorem adv36_finrank_ev {F : Type*} [Field F] (E : Finset F) (k : ℕ) (hk : k ≤ E.card) :
    Module.finrank F ((Polynomial.degreeLT F k).map (AdvFTQC.Codes.evalOn1 F E)) = k := by
  rw [adv36_finrank_map, (Polynomial.degreeLTEquiv F k).finrank_eq, Module.finrank_fin_fun]
  intro p hp h0
  refine Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero E ?_ ?_
  · exact lt_of_lt_of_le (Polynomial.mem_degreeLT.1 hp) (by exact_mod_cast hk)
  · intro x hx
    exact congrFun h0 ⟨x, hx⟩

theorem adv36_finrank_weight {F P : Type*} [Field F] (β : P → F) (hβ : ∀ x, β x ≠ 0)
    (C : Submodule F (P → F)) :
    Module.finrank F (AdvFTQC.Codes.weightCode β C) = Module.finrank F C := by
  rw [AdvFTQC.Codes.weightCode, adv36_finrank_map]
  intro x _ h
  funext p
  have := congrFun h p
  simp only [AdvFTQC.Codes.hadamardMul, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
    mul_eq_zero] at this
  exact this.resolve_left (hβ p)

theorem adv36_mul_mem {F : Type*} [Field F] {n ℓ : ℕ} (hℓ : ℓ ≤ n) (hn : 1 ≤ n) {f g : F[X]}
    (hf : f ∈ Polynomial.degreeLT F ℓ) (hg : g ∈ Polynomial.degreeLT F (n - ℓ)) :
    g * f ∈ Polynomial.degreeLT F (n - 1) := by
  by_cases f0 : f = 0
  · simp [f0]
  by_cases g0 : g = 0
  · simp [g0]
  rw [Polynomial.mem_degreeLT] at hf hg ⊢
  rw [← Polynomial.natDegree_lt_iff_degree_lt f0] at hf
  rw [← Polynomial.natDegree_lt_iff_degree_lt g0] at hg
  rw [← Polynomial.natDegree_lt_iff_degree_lt (mul_ne_zero g0 f0), Polynomial.natDegree_mul g0 f0]
  omega

theorem adv36_w {F : Type*} [Field F] (E : Finset F) (hn : 1 ≤ E.card) :
    ∃ w : E → F, (∀ x, w x ≠ 0) ∧
      ∀ p ∈ Polynomial.degreeLT F (E.card - 1), w ⬝ᵥ AdvFTQC.Codes.evalOn1 F E p = 0 := by
  classical
  set C := (Polynomial.degreeLT F (E.card - 1)).map (AdvFTQC.Codes.evalOn1 F E) with hC
  have hdim : Module.finrank F (AdvFTQC.Codes.dual C) = 1 := by
    rw [adv36_finrank_dual, hC, adv36_finrank_ev E _ (Nat.sub_le _ _), Fintype.card_coe]
    omega
  have hne : AdvFTQC.Codes.dual C ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at hdim; exact zero_ne_one hdim
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have horth : ∀ p ∈ Polynomial.degreeLT F (E.card - 1),
      w ⬝ᵥ AdvFTQC.Codes.evalOn1 F E p = 0 :=
    fun p hp => hw _ (Submodule.mem_map_of_mem hp)
  refine ⟨w, ?_, horth⟩
  intro x0 hx0
  apply hw0
  funext x1
  by_cases h10 : x1 = x0
  · rw [h10, hx0]; rfl
  set s : Finset F := ((E.erase x0.1).erase x1.1) with hs
  have hsc : s.card = E.card - 2 := by
    rw [hs, Finset.card_erase_of_mem, Finset.card_erase_of_mem x0.2]
    · omega
    · exact Finset.mem_erase.2 ⟨fun h => h10 (Subtype.ext h), x1.2⟩
  have hmem : Lagrange.nodal s id ∈ Polynomial.degreeLT F (E.card - 1) := by
    rw [Polynomial.mem_degreeLT, Lagrange.degree_nodal, hsc]
    have : 2 ≤ E.card := by
      have h2 : ({x0.1, x1.1} : Finset F) ⊆ E := by
        intro y hy
        rcases Finset.mem_insert.1 hy with rfl | hy
        · exact x0.2
        · rw [Finset.mem_singleton.1 hy]; exact x1.2
      have := Finset.card_le_card h2
      rwa [Finset.card_pair (fun h => h10 (Subtype.ext h.symm))] at this
    exact_mod_cast (by omega : E.card - 2 < E.card - 1)
  have h := horth _ hmem
  rw [dotProduct, Finset.sum_eq_single x1] at h
  · have hev : (AdvFTQC.Codes.evalOn1 F E (Lagrange.nodal s id)) x1 ≠ 0 := by
      show (Lagrange.nodal s id).eval x1.1 ≠ 0
      rw [Lagrange.eval_nodal]
      refine Finset.prod_ne_zero_iff.2 fun y hy => sub_ne_zero.2 ?_
      intro h'
      rw [hs] at hy
      simp only [id] at h'
      rw [← h'] at hy
      simp at hy
    exact (mul_eq_zero.1 h).resolve_right hev
  · intro b _ hb
    by_cases hb0 : b = x0
    · rw [hb0, hx0, zero_mul]
    · have : b.1 ∈ s := by
        rw [hs]
        exact Finset.mem_erase.2 ⟨fun h => hb (Subtype.ext h),
          Finset.mem_erase.2 ⟨fun h => hb0 (Subtype.ext h), b.2⟩⟩
      show w b * (Lagrange.nodal s id).eval b.1 = 0
      rw [Lagrange.eval_nodal, Finset.prod_eq_zero this (by simp), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem adv43_memV {F : Type*} [Field F] (m : ℕ) (A : Finset F) (p : F[X]) :
    p ∈ AdvFTQC.Codes.polySpace1Vanishing F (Set.Ico (0 : ℝ) (m : ℝ)) (A : Set F) ↔
      p ∈ Polynomial.degreeLT F m ∧ ∀ a ∈ A, p.eval a = 0 := by
  rw [AdvFTQC.Codes.polySpace1Vanishing, adv36_polySpace, Submodule.mem_inf]
  simp [Submodule.mem_iInf, LinearMap.mem_ker]

theorem adv43_finrankV {F : Type*} [Field F] (m : ℕ) (A : Finset F) :
    m - A.card ≤ Module.finrank F
      (AdvFTQC.Codes.polySpace1Vanishing F (Set.Ico (0 : ℝ) (m : ℝ)) (A : Set F)) := by
  classical
  let π : F[X] := Lagrange.nodal A id
  let S := (Polynomial.degreeLT F (m - A.card)).map (LinearMap.mulLeft F π)
  have hS : S ≤ AdvFTQC.Codes.polySpace1Vanishing F (Set.Ico (0 : ℝ) (m : ℝ)) (A : Set F) := by
    rintro _ ⟨q, hq, rfl⟩
    rw [adv43_memV]
    refine ⟨?_, fun a ha => ?_⟩
    · show π * q ∈ _
      rw [SetLike.mem_coe] at hq
      by_cases q0 : q = 0
      · simp [q0]
      rw [Polynomial.mem_degreeLT] at hq ⊢
      rw [← Polynomial.natDegree_lt_iff_degree_lt q0] at hq
      rw [← Polynomial.natDegree_lt_iff_degree_lt (mul_ne_zero Lagrange.nodal_ne_zero q0),
        Polynomial.natDegree_mul Lagrange.nodal_ne_zero q0, Lagrange.natDegree_nodal]
      omega
    · show (π * q).eval a = 0
      rw [Polynomial.eval_mul]
      have : π.eval a = 0 := by
        have := Lagrange.eval_nodal_at_node (v := (id : F → F)) ha
        simpa using this
      rw [this, zero_mul]
  have h1 : Module.finrank F S = m - A.card := by
    rw [adv36_finrank_map, (Polynomial.degreeLTEquiv F _).finrank_eq, Module.finrank_fin_fun]
    intro q _ h
    exact (mul_eq_zero.1 h).resolve_left Lagrange.nodal_ne_zero
  have hle : AdvFTQC.Codes.polySpace1Vanishing F (Set.Ico (0 : ℝ) (m : ℝ)) (A : Set F) ≤
      Polynomial.degreeLT F m := fun p hp => ((adv43_memV m A p).1 hp).1
  have : Module.Finite F (Polynomial.degreeLT F m) :=
    Module.Finite.equiv (Polynomial.degreeLTEquiv F m).symm
  have : Module.Finite F
      (AdvFTQC.Codes.polySpace1Vanishing F (Set.Ico (0 : ℝ) (m : ℝ)) (A : Set F)) :=
    Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective _)
  rw [← h1]
  exact Submodule.finrank_mono hS

theorem adv43_W {F : Type*} [Field F] (S : Finset F) (hS : 1 ≤ S.card) :
    ∃ W : F → F, (∀ x ∈ S, W x ≠ 0) ∧
      ∀ p ∈ Polynomial.degreeLT F (S.card - 1), ∑ x ∈ S, W x * p.eval x = 0 := by
  classical
  obtain ⟨w, hw, horth⟩ := adv36_w S hS
  refine ⟨fun x => if h : x ∈ S then w ⟨x, h⟩ else 1, fun x hx => by simp [hx, hw], ?_⟩
  intro p hp
  rw [← Finset.sum_coe_sort S]
  have := horth p hp
  rw [dotProduct] at this
  rw [← this]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [x.2, AdvFTQC.Codes.evalOn1]

theorem adv43_sumE {F : Type*} [Field F] [DecidableEq F] (E A : Finset F) (hdis : Disjoint A E) (W : F → F)
    (hW : ∀ p ∈ Polynomial.degreeLT F ((E ∪ A).card - 1), ∑ x ∈ E ∪ A, W x * p.eval x = 0)
    (p : F[X]) (hp : p ∈ Polynomial.degreeLT F ((E ∪ A).card - 1)) (hA : ∀ a ∈ A, p.eval a = 0) :
    ∑ x : E, W x * p.eval (x : F) = 0 := by
  classical
  rw [Finset.sum_coe_sort E (fun x => W x * p.eval x)]
  have h := hW p hp
  rw [Finset.sum_union hdis.symm, Finset.sum_eq_zero (s := A) (fun a ha => by rw [hA a ha, mul_zero]),
    add_zero] at h
  exact h

open AdvFTQC.Codes in
theorem adv43_factor {F : Type*} [Field F] (ℓ : ℕ) (A E : Finset F) (β : E → F)
    (hpos : 0 < ℓ) (hdis : Disjoint A E) (hkl : A.card ≤ ℓ) (hln : ℓ ≤ E.card)
    (hβ : ∀ x, β x ≠ 0) :
    ∃ β' : E → F, (∀ x, β' x ≠ 0) ∧
      weightCode β' ((polySpace1 F (Set.Ico (0 : ℝ) ((E.card + A.card - ℓ : ℕ) : ℝ))).map
          (evalOn1 F E)) =
        dual (weightCode β
          ((polySpace1Vanishing F (Set.Ico (0 : ℝ) (ℓ : ℝ)) (A : Set F)).map (evalOn1 F E))) ∧
      dual (weightCode β'
          ((polySpace1Vanishing F (Set.Ico (0 : ℝ) ((E.card + A.card - ℓ : ℕ) : ℝ))
            (A : Set F)).map (evalOn1 F E))) =
        weightCode β ((polySpace1 F (Set.Ico (0 : ℝ) (ℓ : ℝ))).map (evalOn1 F E)) := by
  classical
  have hcard : (E ∪ A).card = E.card + A.card := Finset.card_union_of_disjoint hdis.symm
  obtain ⟨W, hW0, hW⟩ := adv43_W (E ∪ A) (by omega)
  have hWE : ∀ x : E, W x ≠ 0 := fun x => hW0 x (Finset.mem_union_left _ x.2)
  have hβ' : ∀ x : E, W (x : F) / β x ≠ 0 := fun x => div_ne_zero (hWE x) (hβ x)
  -- the key orthogonality
  have key : ∀ f g : F[X], f ∈ Polynomial.degreeLT F ℓ →
      g ∈ Polynomial.degreeLT F (E.card + A.card - ℓ) → (∀ a ∈ A, (g * f).eval a = 0) →
      (hadamardMul (fun x : E => W (x : F) / β x) (evalOn1 F E g)) ⬝ᵥ (hadamardMul β (evalOn1 F E f)) = 0 := by
    intro f g hf hg hA
    have hm := adv36_mul_mem (n := E.card + A.card) (by omega) (by omega) hf hg
    rw [← hcard] at hm
    have h := adv43_sumE E A hdis W hW _ hm hA
    rw [← h, dotProduct]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hadamardMul, evalOn1, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.eval_mul]
    field_simp [hβ x]
  have hVℓ := adv43_finrankV ℓ A
  have hVm := adv43_finrankV (E.card + A.card - ℓ) A
  have hinjV : ∀ m, m ≤ E.card → ∀ p ∈ polySpace1Vanishing F (Set.Ico (0 : ℝ) (m : ℝ)) (A : Set F),
      evalOn1 F E p = 0 → p = 0 := by
    intro m hm p hp h0
    refine Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero E ?_ ?_
    · exact lt_of_lt_of_le (Polynomial.mem_degreeLT.1 ((adv43_memV m A p).1 hp).1)
        (by exact_mod_cast hm)
    · intro x hx
      exact congrFun h0 ⟨x, hx⟩
  refine ⟨fun x : E => W (x : F) / β x, hβ', ?_, ?_⟩
  · apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩ _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      rw [SetLike.mem_coe, adv36_polySpace] at hg
      rw [SetLike.mem_coe, adv43_memV] at hf
      exact key f g hf.1 hg fun a ha => by rw [Polynomial.eval_mul, hf.2 a ha, mul_zero]
    · rw [adv36_finrank_dual, adv36_finrank_weight _ hβ, adv36_finrank_map _ _ (hinjV ℓ hln),
        adv36_finrank_weight _ hβ', adv36_polySpace, adv36_finrank_ev _ _ (by omega),
        Fintype.card_coe]
      omega
  · symm
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩ _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      rw [SetLike.mem_coe, adv36_polySpace] at hf
      rw [SetLike.mem_coe, adv43_memV] at hg
      rw [dotProduct_comm]
      exact key f g hf hg.1 fun a ha => by rw [Polynomial.eval_mul, hg.2 a ha, zero_mul]
    · rw [adv36_finrank_dual, adv36_finrank_weight _ hβ', adv36_finrank_map _ _ (hinjV _ (by omega)),
        adv36_finrank_weight _ hβ, adv36_polySpace, adv36_finrank_ev _ _ hln, Fintype.card_coe]
      omega

open AdvFTQC.Codes in
theorem adv43_main {F : Type*} [Field F] [Fintype F] (u : ℕ)
    (D : PolyEvalData F (Fin u)) (hD : D.WellDefined) :
    ∃ β' : ∀ i, D.E i → F, (∀ i x, β' i x ≠ 0) ∧
      ({ D with ℓ := fun i => (D.E i).card + (D.A i).card - D.ℓ i, β := β' } :
          PolyEvalData F (Fin u)).code = ⟨D.code.CZ, D.code.CX⟩ := by
  have hf := fun i => adv43_factor (D.ℓ i) (D.A i) (D.E i) (D.β i) (hD i).1 (hD i).2.1
    (hD i).2.2.1 (hD i).2.2.2.1 (hD i).2.2.2.2
  choose β' hβ' h1 h2 using hf
  refine ⟨β', hβ', ?_⟩
  simp only [PolyEvalData.code, CSSCode.subsystemProduct, CSSCode.mk.injEq]
  constructor
  · congr 1
    funext i
    exact h2 i
  · congr 1
    funext i
    exact h1 i

open AdvFTQC.Codes in
theorem solution {F : Type*} [Field F] [Fintype F] (u : ℕ) (_hu : 0 < u)
    (D : PolyEvalData F (Fin u)) (hD : D.WellDefined) :
    ∃ β' : ∀ i, D.E i → F, (∀ i x, β' i x ≠ 0) ∧
      ({ D with ℓ := fun i => (D.E i).card + (D.A i).card - D.ℓ i, β := β' } :
          PolyEvalData F (Fin u)).code = ⟨D.code.CZ, D.code.CX⟩ :=
  adv43_main u D hD
