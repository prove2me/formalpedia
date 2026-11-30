-- Prove2me | solution 1 for ZamirInversion581.Mult.Supplement.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:34:42.773449+00:00
-- url     : https://prove2.me/submissions/b382f44b-9f38-4c67-8753-d09862a0799a

import Mathlib
import Definitions.hex_0a.hex_e9.Def_ZamirInversion581_Mult_Supplement_Statistics

set_option autoImplicit false

open Module ZamirInversion581.Mult ZamirInversion581.Mult.Supplement

namespace F34

lemma sumExtend_inl {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] (v : ι → V)
    (hs : LinearIndependent K v) (i : ι) : Basis.sumExtend hs (Sum.inl i) = v i := by
  simp only [Basis.sumExtend, Basis.coe_reindex, Function.comp_apply, Basis.coe_extend]
  rfl

lemma exists_equiv_li {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    {r : ℕ} (f f' : Fin r → E) (hf : LinearIndependent K f) (hf' : LinearIndependent K f') :
    ∃ g : E ≃ₗ[K] E, ∀ i, g (f i) = f' i := by
  classical
  let b := Basis.sumExtend hf
  let b' := Basis.sumExtend hf'
  have : Finite (Fin r ⊕ Basis.sumExtendIndex hf) := Module.Finite.finite_basis b
  have : Finite (Fin r ⊕ Basis.sumExtendIndex hf') := Module.Finite.finite_basis b'
  have : Finite (Basis.sumExtendIndex hf) := Finite.of_injective _ (Sum.inr_injective (α := Fin r))
  have : Finite (Basis.sumExtendIndex hf') := Finite.of_injective _ (Sum.inr_injective (α := Fin r))
  have h1 := Module.finrank_eq_nat_card_basis b
  have h2 := Module.finrank_eq_nat_card_basis b'
  rw [Nat.card_sum] at h1 h2
  have hc : Nat.card (Basis.sumExtendIndex hf) = Nat.card (Basis.sumExtendIndex hf') := by omega
  obtain ⟨e⟩ := Finite.card_eq.mp hc
  refine ⟨b.equiv b' (Equiv.sumCongr (Equiv.refl _) e), fun i => ?_⟩
  have := b.equiv_apply (Sum.inl i) b' (Equiv.sumCongr (Equiv.refl _) e)
  simpa [b, b', sumExtend_inl] using this

variable {F : Type*} [Field F] [Fintype F]

lemma mem_subspaces {n k : ℕ} (W : Submodule F (Fin n → F)) :
    W ∈ subspaces F n k ↔ finrank F W = k := by
  classical
  unfold subspaces
  simp

open Classical in
noncomputable def cnt (n k r : ℕ) (f : Fin r → (Fin n → F)) : ℕ :=
  ((subspaces F n k).filter (fun W => ∀ i, f i ∈ W)).card

lemma cnt_eq {n k r : ℕ} (f f' : Fin r → (Fin n → F)) (hf : LinearIndependent F f)
    (hf' : LinearIndependent F f') : cnt n k r f = cnt n k r f' := by
  classical
  obtain ⟨g, hg⟩ := exists_equiv_li f f' hf hf'
  unfold cnt
  apply Finset.card_nbij' (fun W => W.map (g : (Fin n → F) →ₗ[F] (Fin n → F)))
    (fun W => W.map (g.symm : (Fin n → F) →ₗ[F] (Fin n → F)))
  · intro W hW
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_subspaces] at hW ⊢
    refine ⟨by rw [LinearEquiv.finrank_map_eq]; exact hW.1, fun i => ?_⟩
    rw [Submodule.mem_map_equiv, ← hg i, LinearEquiv.symm_apply_apply]
    exact hW.2 i
  · intro W hW
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_subspaces] at hW ⊢
    refine ⟨by rw [LinearEquiv.finrank_map_eq]; exact hW.1, fun i => ?_⟩
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_symm, hg i]
    exact hW.2 i
  · intro W _
    ext x
    simp [Submodule.mem_map_equiv]
  · intro W _
    ext x
    simp [Submodule.mem_map_equiv]

lemma card_li_eq {U : Type*} [AddCommGroup U] [Module F U] [Finite U] (r : ℕ) :
    Nat.card { s : Fin r → U // LinearIndependent F s } =
      ∏ i : Fin r, (Fintype.card F ^ finrank F U - Fintype.card F ^ i.val) := by
  by_cases hr : r ≤ finrank F U
  · exact card_linearIndependent hr
  · push Not at hr
    have h0 : Nat.card { s : Fin r → U // LinearIndependent F s } = 0 := by
      rw [Nat.card_eq_zero]
      left
      refine ⟨fun s => ?_⟩
      have := s.2.fintype_card_le_finrank
      simp at this
      omega
    rw [h0, eq_comm]
    exact Finset.prod_eq_zero (i := ⟨finrank F U, hr⟩) (Finset.mem_univ _) (by simp)

open Classical in
lemma card_li_sub {n r : ℕ} (U : Submodule F (Fin n → F)) :
    Nat.card { s : Fin r → U // LinearIndependent F s } =
      (Finset.univ.filter (fun f : Fin r → (Fin n → F) =>
        LinearIndependent F f ∧ ∀ i, f i ∈ U)).card := by
  classical
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  have hker : (U.subtype).ker = ⊥ := Submodule.ker_subtype U
  exact
  { toFun := fun s => ⟨fun i => (s.1 i : Fin n → F),
      ⟨(LinearMap.linearIndependent_iff U.subtype hker).mpr s.2, fun i => (s.1 i).2⟩⟩
    invFun := fun f => ⟨fun i => ⟨f.1 i, f.2.2 i⟩,
      (LinearMap.linearIndependent_iff U.subtype hker).mp f.2.1⟩
    left_inv := fun s => rfl
    right_inv := fun f => rfl }

lemma double_count {n k r : ℕ} (V : Submodule F (Fin n → F)) (f0 : Fin r → (Fin n → F))
    (hf0 : LinearIndependent F f0) :
    ∑ W ∈ subspaces F n k, Nat.card { s : Fin r → (V ⊓ W : Submodule F (Fin n → F)) //
        LinearIndependent F s } =
      Nat.card { s : Fin r → V // LinearIndependent F s } * cnt n k r f0 := by
  classical
  simp_rw [card_li_sub]
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  by_cases hf : LinearIndependent F f ∧ ∀ i, f i ∈ V
  · rw [if_pos hf, one_mul, cnt_eq f0 f hf0 hf.1, cnt, Finset.card_filter]
    refine Finset.sum_congr rfl (fun W _ => ?_)
    simp only [Submodule.mem_inf]
    by_cases hW : ∀ i, f i ∈ W
    · rw [if_pos ⟨hf.1, fun i => ⟨hf.2 i, hW i⟩⟩, if_pos hW]
    · rw [if_neg (fun h => hW (fun i => (h.2 i).2)), if_neg hW]
  · rw [if_neg hf, zero_mul]
    refine Finset.sum_eq_zero (fun W _ => ?_)
    rw [if_neg]
    simp only [Submodule.mem_inf]
    exact fun h => hf ⟨h.1, fun i => (h.2 i).1⟩

lemma exists_li (n r : ℕ) (hr : r ≤ n) : ∃ f : Fin r → (Fin n → F), LinearIndependent F f :=
  ⟨fun i => Pi.basisFun F (Fin n) (Fin.castLE hr i),
    (Pi.basisFun F (Fin n)).linearIndependent.comp _ (Fin.castLE_injective hr)⟩

lemma moment_nat {n k r : ℕ} (hr : r ≤ n) (V : Submodule F (Fin n → F)) :
    (∑ W ∈ subspaces F n k, ∏ i : Fin r,
      (Fintype.card F ^ finrank F (V ⊓ W : Submodule F (Fin n → F)) - Fintype.card F ^ i.val)) *
      ∏ i : Fin r, (Fintype.card F ^ n - Fintype.card F ^ i.val)
    = (subspaces F n k).card * (∏ i : Fin r, (Fintype.card F ^ k - Fintype.card F ^ i.val)) *
      (∏ i : Fin r, (Fintype.card F ^ finrank F V - Fintype.card F ^ i.val)) := by
  obtain ⟨f0, hf0⟩ := exists_li (F := F) n r hr
  have h1 := double_count (k := k) V f0 hf0
  have h2 := double_count (k := k) ⊤ f0 hf0
  simp_rw [card_li_eq] at h1 h2
  have h3 : ∑ W ∈ subspaces F n k, ∏ i : Fin r,
      (Fintype.card F ^ finrank F ((⊤ : Submodule F (Fin n → F)) ⊓ W : Submodule F (Fin n → F)) -
        Fintype.card F ^ i.val) =
      (subspaces F n k).card * (∏ i : Fin r, (Fintype.card F ^ k - Fintype.card F ^ i.val)) := by
    rw [Finset.card_eq_sum_ones, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun W hW => ?_)
    have e : finrank F ((⊤ : Submodule F (Fin n → F)) ⊓ W : Submodule F (Fin n → F)) =
        finrank F W := by rw [top_inf_eq]
    rw [e, (mem_subspaces W).mp hW, one_mul]
  rw [h3, finrank_top, Module.finrank_fin_fun] at h2
  calc _ = (∏ i : Fin r, (Fintype.card F ^ finrank F V - Fintype.card F ^ i.val)) *
        ((∏ i : Fin r, (Fintype.card F ^ n - Fintype.card F ^ i.val)) * cnt n k r f0) := by
          rw [h1]; ring
    _ = _ := by rw [← h2]; ring

lemma exists_subspace (n k : ℕ) (hk : k ≤ n) : (subspaces F n k).Nonempty := by
  obtain ⟨f0, hf0⟩ := exists_li (F := F) n k hk
  refine ⟨Submodule.span F (Set.range f0), ?_⟩
  rw [mem_subspaces, finrank_span_eq_card hf0, Fintype.card_fin]

lemma inter_bounds {n : ℕ} (V W : Submodule F (Fin n → F)) :
    finrank F (V ⊓ W : Submodule F (Fin n → F)) ≤ finrank F W ∧
    finrank F (V ⊓ W : Submodule F (Fin n → F)) ≤ finrank F V ∧
    finrank F V + finrank F W ≤ n + finrank F (V ⊓ W : Submodule F (Fin n → F)) := by
  refine ⟨Submodule.finrank_mono inf_le_right, Submodule.finrank_mono inf_le_left, ?_⟩
  have h := Submodule.finrank_sup_add_finrank_inf_eq V W
  have h2 := Submodule.finrank_le (V ⊔ W)
  rw [Module.finrank_fin_fun] at h2
  omega

lemma cast_ps (q a b : ℕ) (hq : 1 ≤ q) (h : b ≤ a) : ((q ^ a - q ^ b : ℕ) : ℝ) = (q : ℝ) ^ a - (q : ℝ) ^ b := by
  rw [Nat.cast_sub (Nat.pow_le_pow_right hq h)]
  push_cast; ring

lemma cast_two (q a : ℕ) (hq : 1 ≤ q) :
    ((q ^ a - q ^ 0 : ℕ) : ℝ) * ((q ^ a - q ^ 1 : ℕ) : ℝ) = ((q : ℝ) ^ a - 1) * ((q : ℝ) ^ a - q) := by
  rcases Nat.eq_zero_or_pos a with h | h
  · subst h; simp
  · rw [cast_ps q a 0 hq (Nat.zero_le _), cast_ps q a 1 hq h]
    simp

lemma mom1 {n k : ℕ} (hn : 1 ≤ n) (V : Submodule F (Fin n → F)) :
    (∑ W ∈ subspaces F n k, (((Fintype.card F : ℝ) ^ finrank F (V ⊓ W : Submodule F (Fin n → F))) - 1)) *
      ((Fintype.card F : ℝ) ^ n - 1)
    = ((subspaces F n k).card : ℝ) * ((Fintype.card F : ℝ) ^ k - 1) *
      ((Fintype.card F : ℝ) ^ finrank F V - 1) := by
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  have h := congrArg (Nat.cast : ℕ → ℝ) (moment_nat (F := F) (k := k) (r := 1) hn V)
  simp only [Fin.prod_univ_one, Fin.val_zero, Nat.cast_mul, Nat.cast_sum] at h
  rw [cast_ps _ _ _ hq (Nat.zero_le _), cast_ps _ _ _ hq (Nat.zero_le _),
    cast_ps _ _ _ hq (Nat.zero_le _)] at h
  simp only [pow_zero] at h
  rw [← h]
  congr 1
  refine Finset.sum_congr rfl (fun W _ => ?_)
  rw [Nat.cast_sub (Nat.one_le_pow _ _ hq)]
  push_cast; ring

lemma mom2 {n k : ℕ} (hn : 2 ≤ n) (V : Submodule F (Fin n → F)) :
    (∑ W ∈ subspaces F n k, (((Fintype.card F : ℝ) ^ finrank F (V ⊓ W : Submodule F (Fin n → F))) - 1) *
        (((Fintype.card F : ℝ) ^ finrank F (V ⊓ W : Submodule F (Fin n → F))) - Fintype.card F)) *
      (((Fintype.card F : ℝ) ^ n - 1) * ((Fintype.card F : ℝ) ^ n - Fintype.card F))
    = ((subspaces F n k).card : ℝ) * (((Fintype.card F : ℝ) ^ k - 1) * ((Fintype.card F : ℝ) ^ k - Fintype.card F)) *
      (((Fintype.card F : ℝ) ^ finrank F V - 1) * ((Fintype.card F : ℝ) ^ finrank F V - Fintype.card F)) := by
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  have h := congrArg (Nat.cast : ℕ → ℝ) (moment_nat (F := F) (k := k) (r := 2) hn V)
  simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_mul, Nat.cast_sum] at h
  rw [cast_two _ _ hq, cast_two _ _ hq, cast_two _ _ hq] at h
  rw [← h]
  congr 1
  refine Finset.sum_congr rfl (fun W _ => ?_)
  rw [cast_two _ _ hq]

end F34

namespace F34

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

lemma card_ker_mat {n : ℕ} (X : Matrix (Fin n) (Fin n) F) :
    ((Finset.univ.filter (fun v : Fin n → F => X.mulVec v = 0)).card : ℝ) =
      (Fintype.card F : ℝ) ^ (n - X.rank) := by
  classical
  have h1 := LinearMap.finrank_range_add_finrank_ker X.mulVecLin
  rw [Module.finrank_fin_fun] at h1
  have h2 : X.rank = finrank F (LinearMap.range X.mulVecLin) := rfl
  have h3 := Module.natCard_eq_pow_finrank (K := F) (V := LinearMap.ker X.mulVecLin)
  have h4 : Nat.card (LinearMap.ker X.mulVecLin) =
      (Finset.univ.filter (fun v : Fin n → F => X.mulVec v = 0)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext v
    simp [LinearMap.mem_ker]
  rw [← h4, h3, Nat.card_eq_fintype_card]
  push_cast
  congr 1
  omega

lemma card_mulVec_zero {n : ℕ} (v : Fin n → F) (hv : v ≠ 0) :
    ((Finset.univ.filter (fun X : Matrix (Fin n) (Fin n) F => X.mulVec v = 0)).card : ℝ) *
      (Fintype.card F : ℝ) ^ n = (Fintype.card (Matrix (Fin n) (Fin n) F) : ℝ) := by
  classical
  let φ : Matrix (Fin n) (Fin n) F →ₗ[F] (Fin n → F) :=
    { toFun := fun X => X.mulVec v
      map_add' := fun X Y => Matrix.add_mulVec X Y v
      map_smul' := fun c X => by simp [Matrix.smul_mulVec] }
  have hsurj : Function.Surjective φ := by
    obtain ⟨l, hl⟩ : ∃ l, v l ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext h)
    intro y
    refine ⟨fun i k => if k = l then y i / v l else 0, ?_⟩
    ext i
    simp [φ, Matrix.mulVec, dotProduct, hl]
  have hr : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have h1 := LinearMap.finrank_range_add_finrank_ker φ
  rw [hr, finrank_top, Module.finrank_fin_fun] at h1
  have h3 := Module.natCard_eq_pow_finrank (K := F) (V := LinearMap.ker φ)
  have h4 : Nat.card (LinearMap.ker φ) =
      (Finset.univ.filter (fun X : Matrix (Fin n) (Fin n) F => X.mulVec v = 0)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext X
    simp [LinearMap.mem_ker, φ]
  have h5 := Module.card_eq_pow_finrank (K := F) (V := Matrix (Fin n) (Fin n) F)
  rw [← h4, h3, h5, Nat.card_eq_fintype_card, ← h1]
  push_cast
  rw [← pow_add, add_comm]

lemma sum_ker_le {n : ℕ} :
    (∑ X : Matrix (Fin n) (Fin n) F, (Fintype.card F : ℝ) ^ (n - X.rank)) ≤
      2 * (Fintype.card (Matrix (Fin n) (Fin n) F) : ℝ) := by
  classical
  set Q : ℝ := (Fintype.card (Matrix (Fin n) (Fin n) F) : ℝ)
  have hq : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  simp_rw [← card_ker_mat]
  have hsw : (∑ X : Matrix (Fin n) (Fin n) F,
      ((Finset.univ.filter (fun v : Fin n → F => X.mulVec v = 0)).card : ℝ)) =
      ∑ v : Fin n → F, ((Finset.univ.filter (fun X : Matrix (Fin n) (Fin n) F => X.mulVec v = 0)).card : ℝ) := by
    simp_rw [Finset.card_filter]
    push_cast
    exact Finset.sum_comm
  rw [hsw]
  have hb : ∀ v : Fin n → F,
      ((Finset.univ.filter (fun X : Matrix (Fin n) (Fin n) F => X.mulVec v = 0)).card : ℝ) ≤
        (if v = 0 then Q else 0) + Q / (Fintype.card F : ℝ) ^ n := by
    intro v
    have hpos : (0 : ℝ) < (Fintype.card F : ℝ) ^ n := pow_pos hq n
    by_cases hv : v = 0
    · rw [if_pos hv]
      have : ((Finset.univ.filter (fun X : Matrix (Fin n) (Fin n) F => X.mulVec v = 0)).card : ℝ) ≤ Q := by
        have h0 := Finset.card_filter_le (Finset.univ : Finset (Matrix (Fin n) (Fin n) F))
          (fun X => X.mulVec v = 0)
        rw [Finset.card_univ] at h0
        show _ ≤ (Fintype.card (Matrix (Fin n) (Fin n) F) : ℝ)
        exact_mod_cast h0
      have : 0 ≤ Q / (Fintype.card F : ℝ) ^ n := by positivity
      linarith
    · rw [if_neg hv, zero_add, le_div_iff₀ hpos, card_mulVec_zero v hv]
  calc _ ≤ ∑ v : Fin n → F, ((if v = 0 then Q else 0) + Q / (Fintype.card F : ℝ) ^ n) :=
        Finset.sum_le_sum (fun v _ => hb v)
    _ = Q + (Fintype.card (Fin n → F) : ℝ) * (Q / (Fintype.card F : ℝ) ^ n) := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (0 : Fin n → F)]
        simp
    _ = 2 * Q := by
        have hpos : (0 : ℝ) < (Fintype.card F : ℝ) ^ n := pow_pos hq n
        rw [Fintype.card_fun, Fintype.card_fin]
        push_cast
        field_simp
        ring

lemma group_rank {n : ℕ} (w : ℕ → ℝ) :
    ∑ j ∈ Finset.range (n + 1), corankMass F n j * w j =
      (∑ X : Matrix (Fin n) (Fin n) F, w (n - X.rank)) /
        (Fintype.card (Matrix (Fin n) (Fin n) F) : ℝ) := by
  classical
  unfold corankMass rankMass unifProb
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  simp_rw [Finset.card_filter]
  push_cast
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun X _ => ?_)
  have hX : X.rank ≤ n := by
    have := Matrix.rank_le_width X
    simpa using this
  rw [Finset.sum_eq_single (n - X.rank)]
  · rw [if_pos (by omega), one_mul]
  · intro j hj hne
    rw [Finset.mem_range] at hj
    rw [if_neg (by omega), zero_mul]
  · intro h
    exfalso; apply h; rw [Finset.mem_range]; omega

lemma pi_weighted {n : ℕ} :
    ∑ j ∈ Finset.Icc 1 n, corankMass F n j * (Fintype.card F : ℝ) ^ j ≤ 2 := by
  have hnn : ∀ j, 0 ≤ corankMass F n j := by
    intro j; unfold corankMass rankMass unifProb; positivity
  calc _ ≤ ∑ j ∈ Finset.range (n + 1), corankMass F n j * (Fintype.card F : ℝ) ^ j := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro j hj; simp only [Finset.mem_Icc] at hj; simp only [Finset.mem_range]; omega
        · intro j _ _; exact mul_nonneg (hnn j) (by positivity)
    _ = (∑ X : Matrix (Fin n) (Fin n) F, (Fintype.card F : ℝ) ^ (n - X.rank)) /
        (Fintype.card (Matrix (Fin n) (Fin n) F) : ℝ) := group_rank _
    _ ≤ 2 := by
        have hQ : (0 : ℝ) < (Fintype.card (Matrix (Fin n) (Fin n) F) : ℝ) := by
          exact_mod_cast Fintype.card_pos
        rw [div_le_iff₀ hQ]
        exact sum_ker_le

lemma pi_nonneg (n j : ℕ) : 0 ≤ corankMass F n j := by
  unfold corankMass rankMass unifProb; positivity

end F34

namespace F34

lemma tele (q M : ℝ) (hq : 1 ≤ q) (n d : ℕ) (c : ℕ → ℝ)
    (hc : ∀ t, d ≤ t → t < n → |c (t+1) - c t| ≤ M * q ^ t) (t0 : ℕ) (ht0 : d ≤ t0) :
    ∀ L, t0 + L ≤ n → (q - 1) * |c (t0 + L) - c t0| ≤ M * (q ^ (t0 + L) - q ^ t0) := by
  intro L
  induction L with
  | zero => intro _; simp
  | succ L ih =>
    intro hL
    have h1 := ih (by omega)
    have h2 := hc (t0 + L) (by omega) (by omega)
    have h3 : |c (t0 + (L+1)) - c t0| ≤ |c (t0 + L + 1) - c (t0 + L)| + |c (t0 + L) - c t0| := by
      rw [show t0 + (L+1) = t0 + L + 1 by ring]; exact abs_sub_le _ _ _
    have hq1 : 0 ≤ q - 1 := by linarith
    calc (q - 1) * |c (t0 + (L+1)) - c t0|
        ≤ (q - 1) * (|c (t0 + L + 1) - c (t0 + L)| + |c (t0 + L) - c t0|) :=
          mul_le_mul_of_nonneg_left h3 hq1
      _ = (q - 1) * |c (t0 + L + 1) - c (t0 + L)| + (q - 1) * |c (t0 + L) - c t0| := by ring
      _ ≤ (q - 1) * (M * q ^ (t0 + L)) + M * (q ^ (t0 + L) - q ^ t0) :=
          add_le_add (mul_le_mul_of_nonneg_left h2 hq1) h1
      _ = M * (q ^ (t0 + (L + 1)) - q ^ t0) := by ring

lemma pointwise_g (q : ℝ) (hq : 2 ≤ q) (k : ℕ) :
    (q ^ 2 - 1) * ((q - 1) * (if k = 0 then (0:ℝ) else 1) - (if k = 0 then (0:ℝ) else q ^ k - q)) ≥
      (q ^ 2 - 1) * (q ^ k - 1) - 2 * ((q ^ k - 1) * (q ^ k - q)) := by
  rcases Nat.lt_or_ge k 2 with hk | hk
  · interval_cases k
    · simp
    · simp
  · have hk0 : k ≠ 0 := by omega
    simp only [if_neg hk0]
    have hx : q ^ 2 ≤ q ^ k := pow_le_pow_right₀ (by linarith) hk
    have hq2 : q ≤ q ^ 2 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr (le_trans hq2 hx)) (sub_nonneg.mpr hx)]

lemma key_arith (q s M D A1 A2 G u w P N : ℝ) (hq : 2 ≤ q) (hs : 0 < s) (hM : 0 ≤ M)
    (hNPu : N = P * u) (hu1 : q ≤ u) (hw1 : q ≤ w) (hPw : w ≤ P)
    (hm1 : A1 * (N - 1) = s * (u - 1) * (w - 1))
    (hm2 : A2 * ((N - 1) * (N - q)) = s * ((u - 1) * (u - q)) * ((w - 1) * (w - q)))
    (hg : (q ^ 2 - 1) * G ≥ (q ^ 2 - 1) * A1 - 2 * A2)
    (hmain : M * P * G ≤ (q - 1) * (s * D)) : M ≤ 6 * D := by
  have hq1 : (1:ℝ) ≤ q := by linarith
  have hP1 : 1 ≤ P := by linarith
  have hN1 : q * q ≤ N := by
    rw [hNPu]; exact mul_le_mul (le_trans hw1 hPw) hu1 (by linarith) (by linarith)
  have hqq : q < q * q := by nlinarith
  have hNq : 0 < N - q := by linarith
  have hN1' : 0 < N - 1 := by linarith
  have hA1nn : 0 ≤ A1 := by
    have h0 : 0 ≤ s * (u - 1) * (w - 1) :=
      mul_nonneg (mul_nonneg hs.le (by linarith)) (by linarith)
    have : 0 ≤ A1 * (N - 1) := by rw [hm1]; exact h0
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_neg_of_pos hneg hN1'
    linarith
  have hratio : (u - q) * (w - q) ≤ N - q := by
    have h1 : u * w ≤ P * u := by
      rw [mul_comm u w]; exact mul_le_mul_of_nonneg_right hPw (by linarith)
    have h2 : q * 1 ≤ q * (u + w - q) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    rw [hNPu]
    nlinarith
  have hA2le : A2 ≤ A1 := by
    have e2 : A2 * ((N - 1) * (N - q)) = A1 * (N - 1) * ((u - q) * (w - q)) := by
      rw [hm2, hm1]; ring
    have : A2 * (N - q) ≤ A1 * (N - q) := by
      have h3 : A2 * (N - q) * (N - 1) = A1 * ((u - q) * (w - q)) * (N - 1) := by
        rw [mul_assoc, mul_comm (N - q), e2]; ring
      have h4 : A2 * (N - q) = A1 * ((u - q) * (w - q)) :=
        mul_right_cancel₀ (ne_of_gt hN1') h3
      rw [h4]; exact mul_le_mul_of_nonneg_left hratio hA1nn
    exact le_of_mul_le_mul_right this hNq
  have hA1low : s * (q - 1) ≤ 2 * P * A1 := by
    have h6 : s * (q - 1) * (N - 1) ≤ 2 * P * A1 * (N - 1) := by
      rw [show 2 * P * A1 * (N - 1) = 2 * P * (A1 * (N - 1)) by ring, hm1]
      have h7 : N - 1 ≤ 2 * P * (u - 1) := by
        have ha : P * q ≤ P * u := mul_le_mul_of_nonneg_left hu1 (by linarith)
        have hb : P * 2 ≤ P * q := mul_le_mul_of_nonneg_left hq (by linarith)
        rw [hNPu]; linarith
      have h8 : q - 1 ≤ w - 1 := by linarith
      have h9 : 0 ≤ u - 1 := by linarith
      calc s * (q - 1) * (N - 1) ≤ s * (q - 1) * (2 * P * (u - 1)) :=
            mul_le_mul_of_nonneg_left h7 (mul_nonneg hs.le (by linarith))
        _ ≤ s * (w - 1) * (2 * P * (u - 1)) := by
            apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by linarith) h9)
            exact mul_le_mul_of_nonneg_left h8 hs.le
        _ = 2 * P * (s * (u - 1) * (w - 1)) := by ring
    exact le_of_mul_le_mul_right h6 hN1'
  have hG3 : A1 ≤ 3 * G := by
    have hq4 : 4 ≤ q ^ 2 := by nlinarith
    have hx : 0 ≤ (q ^ 2 - 4) * A1 := mul_nonneg (by linarith) hA1nn
    have : (q ^ 2 - 1) * A1 ≤ (q ^ 2 - 1) * (3 * G) := by linarith
    exact le_of_mul_le_mul_left this (by linarith)
  have hfin : M * (s * (q - 1)) ≤ 6 * D * (s * (q - 1)) := by
    calc M * (s * (q - 1)) ≤ M * (2 * P * A1) := mul_le_mul_of_nonneg_left hA1low hM
      _ ≤ M * (2 * P * (3 * G)) := by
          apply mul_le_mul_of_nonneg_left _ hM
          exact mul_le_mul_of_nonneg_left hG3 (by linarith)
      _ = 6 * (M * P * G) := by ring
      _ ≤ 6 * ((q - 1) * (s * D)) := by linarith
      _ = 6 * D * (s * (q - 1)) := by ring
  exact le_of_mul_le_mul_right hfin (mul_pos hs (by linarith))

lemma key {ι : Type*} (q : ℝ) (hq : 2 ≤ q) (n d j : ℕ) (hd : 1 ≤ d) (hdj : d ≤ j) (hjn : j < n)
    (S : Finset ι) (hS : S.Nonempty) (K : ι → ℕ) (hK : ∀ W ∈ S, K W ≤ n - j)
    (hm1 : (∑ W ∈ S, (q ^ K W - 1)) * (q ^ n - 1) = S.card * (q ^ (n - j) - 1) * (q ^ d - 1))
    (hm2 : (∑ W ∈ S, (q ^ K W - 1) * (q ^ K W - q)) * ((q ^ n - 1) * (q ^ n - q)) =
      S.card * ((q ^ (n - j) - 1) * (q ^ (n - j) - q)) * ((q ^ d - 1) * (q ^ d - q)))
    (c : ℕ → ℝ) (M D : ℝ) (hM : 0 ≤ M)
    (hc : ∀ t, d ≤ t → t < n → |c (t+1) - c t| ≤ M * q ^ t)
    (hcj : |c (j+1) - c j| = M * q ^ j)
    (hD : |(∑ W ∈ S, c (j + K W)) / S.card - c j| ≤ D) : M ≤ 6 * D := by
  set s : ℝ := (S.card : ℝ) with hs_def
  have hs : 0 < s := by rw [hs_def]; exact_mod_cast hS.card_pos
  set e := c (j+1) - c j with he
  set ind : ℕ → ℝ := fun k => if k = 0 then 0 else 1 with hind
  set hh : ℕ → ℝ := fun k => if k = 0 then 0 else q ^ k - q with hhh
  have hq1 : (1:ℝ) ≤ q := by linarith
  have hW : ∀ W ∈ S, (q - 1) * |c (j + K W) - c j - ind (K W) * e| ≤ M * q ^ j * hh (K W) := by
    intro W hW
    rcases Nat.eq_zero_or_pos (K W) with h0 | hpos
    · simp [ind, hh, h0]
    · obtain ⟨L, hL⟩ : ∃ L, K W = L + 1 := ⟨K W - 1, by omega⟩
      have := tele q M hq1 n d c hc (j+1) (by omega) L (by have := hK W hW; omega)
      simp only [ind, hh, hL, if_neg (Nat.succ_ne_zero L), one_mul]
      have e1 : c (j + (L+1)) - c j - e = c (j + 1 + L) - c (j+1) := by
        simp only [e]; rw [show j + (L+1) = j + 1 + L by ring]; ring
      rw [e1]
      calc _ ≤ M * (q ^ (j + 1 + L) - q ^ (j+1)) := this
        _ = M * q ^ j * (q ^ (L+1) - q) := by ring
  have hsum : (q - 1) * |(∑ W ∈ S, c (j + K W)) - s * c j - (∑ W ∈ S, ind (K W)) * e| ≤
      M * q ^ j * ∑ W ∈ S, hh (K W) := by
    have : (∑ W ∈ S, c (j + K W)) - s * c j - (∑ W ∈ S, ind (K W)) * e =
        ∑ W ∈ S, (c (j + K W) - c j - ind (K W) * e) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_const,
        nsmul_eq_mul]
    rw [this, Finset.mul_sum]
    calc (q - 1) * |∑ W ∈ S, (c (j + K W) - c j - ind (K W) * e)|
        ≤ (q - 1) * ∑ W ∈ S, |c (j + K W) - c j - ind (K W) * e| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by linarith)
      _ = ∑ W ∈ S, (q - 1) * |c (j + K W) - c j - ind (K W) * e| := by rw [Finset.mul_sum]
      _ ≤ _ := Finset.sum_le_sum hW
  have hDs : |(∑ W ∈ S, c (j + K W)) - s * c j| ≤ s * D := by
    have : (∑ W ∈ S, c (j + K W)) / s - c j = ((∑ W ∈ S, c (j + K W)) - s * c j) / s := by
      field_simp
    rw [this, abs_div, abs_of_pos hs, div_le_iff₀ hs] at hD
    linarith
  have hind0 : 0 ≤ ∑ W ∈ S, ind (K W) := Finset.sum_nonneg (fun W _ => by
    simp only [ind]; split_ifs <;> norm_num)
  have hmain : M * q ^ j * ((q - 1) * (∑ W ∈ S, ind (K W)) - ∑ W ∈ S, hh (K W)) ≤ (q - 1) * (s * D) := by
    have h1 : |(∑ W ∈ S, ind (K W)) * e| ≤ |(∑ W ∈ S, c (j + K W)) - s * c j| +
        |(∑ W ∈ S, c (j + K W)) - s * c j - (∑ W ∈ S, ind (K W)) * e| := by
      have := abs_sub (((∑ W ∈ S, c (j + K W)) - s * c j))
        ((∑ W ∈ S, c (j + K W)) - s * c j - (∑ W ∈ S, ind (K W)) * e)
      rw [show ((∑ W ∈ S, c (j + K W)) - s * c j) -
        ((∑ W ∈ S, c (j + K W)) - s * c j - (∑ W ∈ S, ind (K W)) * e) =
          (∑ W ∈ S, ind (K W)) * e by ring] at this
      exact this
    rw [abs_mul, abs_of_nonneg hind0, hcj] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ q - 1)
    have h3 : (q - 1) * |∑ W ∈ S, c (j + K W) - s * c j| ≤ (q - 1) * (s * D) :=
      mul_le_mul_of_nonneg_left hDs (by linarith)
    have h4 : M * q ^ j * ((q - 1) * (∑ W ∈ S, ind (K W)) - ∑ W ∈ S, hh (K W)) =
      (q - 1) * ((∑ W ∈ S, ind (K W)) * (M * q ^ j)) - M * q ^ j * ∑ W ∈ S, hh (K W) := by ring
    rw [h4]
    linarith
  set A1 := ∑ W ∈ S, (q ^ K W - 1) with hA1
  set A2 := ∑ W ∈ S, (q ^ K W - 1) * (q ^ K W - q) with hA2
  have hg : (q ^ 2 - 1) * ((q - 1) * (∑ W ∈ S, ind (K W)) - ∑ W ∈ S, hh (K W)) ≥
      (q ^ 2 - 1) * A1 - 2 * A2 := by
    have eq1 : (q ^ 2 - 1) * A1 - 2 * A2 =
        ∑ W ∈ S, ((q ^ 2 - 1) * (q ^ K W - 1) - 2 * ((q ^ K W - 1) * (q ^ K W - q))) := by
      rw [hA1, hA2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have eq2 : (q ^ 2 - 1) * ((q - 1) * (∑ W ∈ S, ind (K W)) - ∑ W ∈ S, hh (K W)) =
        ∑ W ∈ S, (q ^ 2 - 1) * ((q - 1) * ind (K W) - hh (K W)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    rw [eq1, eq2, ge_iff_le]
    exact Finset.sum_le_sum (fun W _ => pointwise_g q hq (K W))
  have hNPu : q ^ n = q ^ j * q ^ (n - j) := by rw [← pow_add]; congr 1; omega
  have hu1 : q ≤ q ^ (n - j) := by
    calc q = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ (n - j) := pow_le_pow_right₀ hq1 (by omega)
  have hw1 : q ≤ q ^ d := by
    calc q = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ d := pow_le_pow_right₀ hq1 hd
  have hPw : q ^ d ≤ q ^ j := pow_le_pow_right₀ hq1 hdj
  exact key_arith q s M D A1 A2 _ (q ^ (n - j)) (q ^ d) (q ^ j) (q ^ n) hq hs hM hNPu hu1 hw1 hPw
    hm1 hm2 hg hmain

lemma lowcase {ι : Type*} (q : ℝ) (hq : 2 ≤ q) (n d j : ℕ) (hdn : d ≤ n) (hjd : j < d)
    (S : Finset ι) (hS : S.Nonempty) (K : ι → ℕ)
    (hK : ∀ W ∈ S, K W ≤ n - j ∧ d + (n - j) ≤ n + K W)
    (hm1 : (∑ W ∈ S, (q ^ K W - 1)) * (q ^ n - 1) = S.card * (q ^ (n - j) - 1) * (q ^ d - 1))
    (c : ℕ → ℝ) (M0 : ℝ) (hM0 : 0 ≤ M0)
    (hc : ∀ t, d ≤ t → t < n → |c (t+1) - c t| ≤ M0 * q ^ t) :
    |(∑ W ∈ S, c (j + K W)) / S.card - c d| ≤ M0 * q ^ j := by
  have hq1 : (1:ℝ) ≤ q := by linarith
  set s : ℝ := (S.card : ℝ) with hs_def
  have hs : 0 < s := by rw [hs_def]; exact_mod_cast hS.card_pos
  have hW : ∀ W ∈ S, |c (j + K W) - c d| ≤ M0 * (q ^ j * q ^ K W - q ^ d) := by
    intro W hW
    obtain ⟨h1, h2⟩ := hK W hW
    have := tele q M0 hq1 n d c hc d le_rfl (j + K W - d) (by omega)
    rw [show d + (j + K W - d) = j + K W by omega] at this
    rw [pow_add] at this
    have hpos : 0 ≤ |c (j + K W) - c d| := abs_nonneg _
    have : |c (j + K W) - c d| ≤ (q - 1) * |c (j + K W) - c d| := by nlinarith
    linarith
  have hsum : |(∑ W ∈ S, c (j + K W)) - s * c d| ≤
      M0 * (q ^ j * ∑ W ∈ S, (q ^ K W - 1) + s * q ^ j - s * q ^ d) := by
    have e1 : (∑ W ∈ S, c (j + K W)) - s * c d = ∑ W ∈ S, (c (j + K W) - c d) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have e2 : M0 * (q ^ j * ∑ W ∈ S, (q ^ K W - 1) + s * q ^ j - s * q ^ d) =
        ∑ W ∈ S, M0 * (q ^ j * q ^ K W - q ^ d) := by
      have : ∑ W ∈ S, M0 * (q ^ j * q ^ K W - q ^ d) =
          M0 * (q ^ j * ∑ W ∈ S, q ^ K W - (S.card : ℝ) * q ^ d) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
          nsmul_eq_mul]
      rw [this, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hs_def]
      ring
    rw [e1, e2]
    exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hW)
  set A1 := ∑ W ∈ S, (q ^ K W - 1) with hA1
  clear_value A1 s
  have hNPu : q ^ n = q ^ j * q ^ (n - j) := by rw [← pow_add]; congr 1; omega
  have hw1 : 1 ≤ q ^ d := one_le_pow₀ hq1
  have hwN : q ^ d ≤ q ^ n := pow_le_pow_right₀ hq1 hdn
  have hP1 : 1 ≤ q ^ j := one_le_pow₀ hq1
  have hN : 2 ≤ q ^ n := by
    have : q ^ 1 ≤ q ^ n := pow_le_pow_right₀ hq1 (by omega)
    rw [pow_one] at this; linarith
  have hA1 : q ^ j * A1 ≤ s * q ^ d := by
    have h1 : (q ^ j * A1) * (q ^ n - 1) ≤ (s * q ^ d) * (q ^ n - 1) := by
      rw [mul_assoc, hm1]
      have h2 : q ^ j * ((q ^ (n - j)) - 1) = q ^ n - q ^ j := by rw [hNPu]; ring
      have h3 : (q ^ n - q ^ j) * (q ^ d - 1) ≤ q ^ d * (q ^ n - 1) := by
        nlinarith [mul_le_mul_of_nonneg_left hw1 (by linarith : (0:ℝ) ≤ q ^ j)]
      calc q ^ j * (s * (q ^ (n - j) - 1) * (q ^ d - 1))
          = s * ((q ^ j * ((q ^ (n - j)) - 1)) * (q ^ d - 1)) := by ring
        _ = s * ((q ^ n - q ^ j) * (q ^ d - 1)) := by rw [h2]
        _ ≤ s * (q ^ d * (q ^ n - 1)) := mul_le_mul_of_nonneg_left h3 hs.le
        _ = s * q ^ d * (q ^ n - 1) := by ring
    exact le_of_mul_le_mul_right h1 (by linarith)
  have hfin : |(∑ W ∈ S, c (j + K W)) - s * c d| ≤ s * (M0 * q ^ j) := by
    refine le_trans hsum ?_
    have : M0 * (q ^ j * A1 + s * q ^ j - s * q ^ d) ≤ M0 * (s * q ^ j) :=
      mul_le_mul_of_nonneg_left (by linarith) hM0
    linarith
  have e3 : (∑ W ∈ S, c (j + K W)) / s - c d = ((∑ W ∈ S, c (j + K W)) - s * c d) / s := by
    field_simp
  rw [e3, abs_div, abs_of_pos hs, div_le_iff₀ hs]
  linarith

lemma scalar_main {ι : Type*} (q : ℝ) (hq : 2 ≤ q) (n d J : ℕ) (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (hJn : J < n) (S : ℕ → Finset ι) (K : ι → ℕ) (hS : ∀ j ≤ J, (S j).Nonempty)
    (hK : ∀ j ≤ J, ∀ W ∈ S j, K W ≤ n - j ∧ K W ≤ d ∧ d + (n - j) ≤ n + K W)
    (hm1 : ∀ j ≤ J, (∑ W ∈ S j, (q ^ K W - 1)) * (q ^ n - 1) =
      (S j).card * (q ^ (n - j) - 1) * (q ^ d - 1))
    (hm2 : ∀ j ≤ J, d ≤ j → (∑ W ∈ S j, (q ^ K W - 1) * (q ^ K W - q)) * ((q ^ n - 1) * (q ^ n - q)) =
      (S j).card * ((q ^ (n - j) - 1) * (q ^ (n - j) - q)) * ((q ^ d - 1) * (q ^ d - q)))
    (c : ℕ → ℝ) (hc01 : ∀ t ≤ n, 0 ≤ c t ∧ c t ≤ 1) (D : ℝ) (hD0 : 0 ≤ D)
    (hD : ∀ j ≤ J, |(∑ W ∈ S j, c (j + K W)) / (S j).card - c j| ≤ D) :
    ∀ j ≤ J, |c j - c 0| ≤ 2 * D + max (6 * D) (1 / q ^ (J + 1)) * q ^ j := by
  have hq1 : (1:ℝ) ≤ q := by linarith
  set M0 := max (6 * D) (1 / q ^ (J + 1)) with hM0def
  have hM0 : 0 ≤ M0 := le_trans (by linarith) (le_max_left _ _)
  have hd0 : |c d - c 0| ≤ D := by
    have h := hD 0 (Nat.zero_le _)
    have hsum : (∑ W ∈ S 0, c (0 + K W)) = (S 0).card * c d := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun W hW => ?_)
      have := hK 0 (Nat.zero_le _) W hW
      rw [show 0 + K W = d by omega]; simp
    have hs : (0:ℝ) < (S 0).card := by exact_mod_cast (hS 0 (Nat.zero_le _)).card_pos
    rwa [hsum, mul_div_cancel_left₀ _ (ne_of_gt hs)] at h
  have hc : ∀ t, d ≤ t → t < n → |c (t+1) - c t| ≤ M0 * q ^ t := by
    intro t ht1 ht2
    obtain ⟨ts, hts, hmax⟩ := Finset.exists_max_image (Finset.Ico d n)
      (fun t => |c (t+1) - c t| / q ^ t) ⟨t, by simp; omega⟩
    simp only [Finset.mem_Ico] at hts
    set M := |c (ts+1) - c ts| / q ^ ts with hMdef
    have hqpos : ∀ t : ℕ, 0 < q ^ t := fun t => pow_pos (by linarith) t
    have hcM : ∀ t, d ≤ t → t < n → |c (t+1) - c t| ≤ M * q ^ t := by
      intro t h1 h2
      have := hmax t (by simp; omega)
      rwa [div_le_iff₀ (hqpos t)] at this
    have hMnn : 0 ≤ M := div_nonneg (abs_nonneg _) (hqpos ts).le
    have hMle : M ≤ M0 := by
      by_cases htJ : ts ≤ J
      · have hcj : |c (ts+1) - c ts| = M * q ^ ts := by
          rw [hMdef, div_mul_cancel₀ _ (ne_of_gt (hqpos ts))]
        have := key q hq n d ts hd1 hts.1 hts.2 (S ts) (hS ts htJ) K
          (fun W hW => (hK ts htJ W hW).1) (hm1 ts htJ) (hm2 ts htJ hts.1) c M D hMnn hcM hcj
          (hD ts htJ)
        exact le_trans this (le_max_left _ _)
      · have h1 : |c (ts+1) - c ts| ≤ 1 := by
          have a := hc01 (ts+1) (by omega)
          have b := hc01 ts (by omega)
          rw [abs_le]; constructor <;> linarith
        have h2 : q ^ (J+1) ≤ q ^ ts := pow_le_pow_right₀ hq1 (by omega)
        have h3 : M ≤ 1 / q ^ (J+1) := by
          rw [hMdef, div_le_div_iff₀ (hqpos ts) (hqpos (J+1))]
          calc |c (ts+1) - c ts| * q ^ (J+1) ≤ 1 * q ^ (J+1) :=
                mul_le_mul_of_nonneg_right h1 (hqpos _).le
            _ ≤ 1 * q ^ ts := by linarith
        exact le_trans h3 (le_max_right _ _)
    exact le_trans (hcM t ht1 ht2) (mul_le_mul_of_nonneg_right hMle (hqpos t).le)
  intro j hj
  have hPj : 0 ≤ q ^ j := pow_nonneg (by linarith) j
  by_cases hjd : d ≤ j
  · have := tele q M0 hq1 n d c hc d le_rfl (j - d) (by omega)
    rw [show d + (j - d) = j by omega] at this
    have h1 : |c j - c d| ≤ (q - 1) * |c j - c d| := by
      have := abs_nonneg (c j - c d); nlinarith
    have h2 : M0 * (q ^ j - q ^ d) ≤ M0 * q ^ j :=
      mul_le_mul_of_nonneg_left (by have := pow_nonneg (by linarith : (0:ℝ) ≤ q) d; linarith) hM0
    have h3 := abs_sub_le (c j) (c d) (c 0)
    linarith
  · push Not at hjd
    have hl := lowcase q hq n d j hdn hjd (S j) (hS j hj) K
      (fun W hW => ⟨(hK j hj W hW).1, (hK j hj W hW).2.2⟩) (hm1 j hj) c M0 hM0 hc
    have hDj := hD j hj
    have h3 : |c j - c 0| ≤ |c j - (∑ W ∈ S j, c (j + K W)) / (S j).card| +
        |(∑ W ∈ S j, c (j + K W)) / (S j).card - c d| + |c d - c 0| := by
      have a := abs_sub_le (c j) ((∑ W ∈ S j, c (j + K W)) / (S j).card) (c 0)
      have b := abs_sub_le ((∑ W ∈ S j, c (j + K W)) / (S j).card) (c d) (c 0)
      linarith
    have e := abs_sub_comm (c j) ((∑ W ∈ S j, c (j + K W)) / (S j).card)
    linarith

end F34

namespace F34

lemma le_maxNorm {m : ℕ} (x : Fin m → ℝ) (i : Fin m) : |x i| ≤ maxNorm x := by
  unfold maxNorm
  exact Finset.le_sup' (s := insert 0 (Finset.univ.image (fun i => |x i|))) id
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem (fun i => |x i|) (Finset.mem_univ i)))

lemma maxNorm_le {m : ℕ} (x : Fin m → ℝ) (C : ℝ) (hC : 0 ≤ C) (h : ∀ i, |x i| ≤ C) :
    maxNorm x ≤ C := by
  unfold maxNorm
  apply Finset.sup'_le
  intro y hy
  rcases Finset.mem_insert.mp hy with h0 | h1
  · rw [h0]; exact hC
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
    exact h i

lemma maxNorm_nonneg {m : ℕ} (x : Fin m → ℝ) : 0 ≤ maxNorm x := by
  unfold maxNorm
  exact Finset.le_sup' id (Finset.mem_insert_self 0 _)

end F34

open F34 in
theorem solution (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n m : ℕ) (η : ℝ) (b : Fin (n + 1) → Fin m → ℝ)
    (hη : 0 < η) (hη₁ : η ≤ 1)
    (hb : ∀ j i, 0 ≤ b j i ∧ b j i ≤ 1)
    (hn : cutoff F η < n)
    (hsep : η ≤ ∑ j ∈ Finset.Icc 1 n,
      corankMass F n j * maxNorm (profileAt b j - profileAt b 0)) :
    ∀ d : ℕ, 1 ≤ d → d ≤ n → ∀ V : Submodule F (Fin n → F),
      Module.finrank F V = d →
      ∃ j : ℕ, j ≤ cutoff F η ∧
        η / 100 < maxNorm (maskedProfile b V j - profileAt b j) := by
  intro d hd1 hdn V hV
  by_contra hcon
  push Not at hcon
  set J := cutoff F η with hJ
  set q : ℝ := (Fintype.card F : ℝ) with hqdef
  have hq : 2 ≤ q := by
    have : 1 < Fintype.card F := Fintype.one_lt_card
    rw [hqdef]; exact_mod_cast this
  have hq1 : (1:ℝ) ≤ q := by linarith
  set D : ℝ := η / 100 with hDdef
  have hD0 : 0 ≤ D := by positivity
  have hB01 : ∀ t ≤ n, ∀ i, 0 ≤ profileAt b t i ∧ profileAt b t i ≤ 1 := by
    intro t ht i
    unfold profileAt
    rw [dif_pos (by omega)]
    exact hb _ i
  have hcoord : ∀ i, ∀ j ≤ J, |profileAt b j i - profileAt b 0 i| ≤
      2 * D + max (6 * D) (1 / q ^ (J + 1)) * q ^ j := by
    intro i
    refine scalar_main q hq n d J hd1 hdn hn (fun j => subspaces F n (n - j))
      (fun W => Module.finrank F (V ⊓ W : Submodule F (Fin n → F)))
      (fun j hj => exists_subspace n (n - j) (by omega)) ?_ ?_ ?_
      (fun t => profileAt b t i) (fun t ht => hB01 t ht i) D hD0 ?_
    · intro j hj W hW
      have hW' := (mem_subspaces W).mp hW
      have := inter_bounds V W
      rw [hW', hV] at this
      exact this
    · intro j hj
      have := mom1 (F := F) (k := n - j) (by omega) V
      rw [hV] at this
      exact this
    · intro j hj hdj
      have := mom2 (F := F) (k := n - j) (by omega) V
      rw [hV] at this
      exact this
    · intro j hj
      have h1 := hcon j hj
      have h2 := le_maxNorm (maskedProfile b V j - profileAt b j) i
      simp only [Pi.sub_apply, maskedProfile] at h2
      linarith
  set τ : ℝ := 1 / q ^ (J + 1) with hτ
  set M0 := max (6 * D) τ with hM0
  have hτpos : 0 < τ := by positivity
  have hτle : τ ≤ η / 200 := by
    have hlogq : 0 < Real.log q := Real.log_pos (by linarith)
    have hc : Real.log (100 / η) / Real.log q ≤ (J : ℝ) := by
      rw [hJ]; unfold cutoff; exact Nat.le_ceil _
    have h1 : Real.log (100 / η) ≤ Real.log (q ^ J) := by
      rw [Real.log_pow]
      rwa [div_le_iff₀ hlogq] at hc
    have h2 : 100 / η ≤ q ^ J :=
      (Real.log_le_log_iff (by positivity) (by positivity)).mp h1
    have h3 : 200 / η ≤ q ^ (J + 1) := by
      rw [pow_succ]
      have : 200 / η = 100 / η * 2 := by ring
      rw [this]
      exact mul_le_mul h2 hq (by norm_num) (by positivity)
    rw [hτ, div_le_div_iff₀ (by positivity) (by norm_num)]
    rw [div_le_iff₀ hη] at h3
    linarith
  have hM0le : M0 ≤ 6 * η / 100 := by
    rw [hM0]; apply max_le
    · rw [hDdef]; linarith
    · linarith
  have hM0nn : 0 ≤ M0 := le_trans hτpos.le (le_max_right _ _)
  have hnorm : ∀ j ∈ Finset.Icc 1 n, maxNorm (profileAt b j - profileAt b 0) ≤
      2 * D + (M0 + τ) * q ^ j := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hqj : 0 ≤ q ^ j := by positivity
    apply maxNorm_le _ _ (by positivity)
    intro i
    simp only [Pi.sub_apply]
    by_cases hjJ : j ≤ J
    · have := hcoord i j hjJ
      have : 0 ≤ τ * q ^ j := by positivity
      nlinarith
    · have a := hB01 j hj.2 i
      have b0 := hB01 0 (Nat.zero_le _) i
      have h1 : |profileAt b j i - profileAt b 0 i| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      have h2 : q ^ (J + 1) ≤ q ^ j := pow_le_pow_right₀ hq1 (by omega)
      have h3 : 1 ≤ τ * q ^ j := by
        rw [hτ, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), one_mul]
        exact h2
      have : 0 ≤ M0 * q ^ j := by positivity
      linarith
  have hpi := pi_weighted (F := F) (n := n)
  have hpi1 : ∑ j ∈ Finset.Icc 1 n, corankMass F n j ≤ 1 := by
    have : ∑ j ∈ Finset.Icc 1 n, corankMass F n j ≤
        ∑ j ∈ Finset.Icc 1 n, corankMass F n j * (Fintype.card F : ℝ) ^ j / 2 := by
      apply Finset.sum_le_sum
      intro j hj
      rw [Finset.mem_Icc] at hj
      have h1 : q ^ 1 ≤ q ^ j := pow_le_pow_right₀ hq1 hj.1
      have h0 := pi_nonneg (F := F) n j
      rw [← hqdef]
      rw [pow_one] at h1
      nlinarith
    rw [← Finset.sum_div] at this
    linarith
  have hsum : ∑ j ∈ Finset.Icc 1 n, corankMass F n j * maxNorm (profileAt b j - profileAt b 0) ≤
      2 * D * (∑ j ∈ Finset.Icc 1 n, corankMass F n j) +
      (M0 + τ) * ∑ j ∈ Finset.Icc 1 n, corankMass F n j * q ^ j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j hj
    have := mul_le_mul_of_nonneg_left (hnorm j hj) (pi_nonneg (F := F) n j)
    linarith
  have hpi' : ∑ j ∈ Finset.Icc 1 n, corankMass F n j * q ^ j ≤ 2 := hpi
  have hfin : 2 * D * (∑ j ∈ Finset.Icc 1 n, corankMass F n j) +
      (M0 + τ) * ∑ j ∈ Finset.Icc 1 n, corankMass F n j * q ^ j ≤ 2 * D + (M0 + τ) * 2 := by
    have a := mul_le_mul_of_nonneg_left hpi1 (by positivity : (0:ℝ) ≤ 2 * D)
    have b' := mul_le_mul_of_nonneg_left hpi' (by positivity : (0:ℝ) ≤ M0 + τ)
    linarith
  linarith

