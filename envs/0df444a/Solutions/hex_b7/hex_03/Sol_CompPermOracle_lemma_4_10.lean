-- Prove2me | solution 1 for CompPermOracle.lemma_4_10
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:10:15.112485+00:00
-- url     : https://prove2.me/submissions/f746d896-3462-4ba6-b1e1-e205d3be054d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_41.hex_0c.Thm_CompPermOracle_lemma_4_9

open CompPermOracle

set_option autoImplicit false

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace W31P

lemma ket_apply {X : Type} [DecidableEq X] (x y : X) :
    (ket x : Hil X) y = if y = x then 1 else 0 := by
  unfold ket; rw [PiLp.single_apply]

lemma ketBra_apply {X Y : Type} [Fintype X] [Fintype Y] (u : Hil Y) (v w : Hil X) :
    ketBra u v w = inner ℂ v w • u := by
  unfold ketBra
  rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]

lemma inner_ket_left {X : Type} [Fintype X] [DecidableEq X] (x : X) (w : Hil X) :
    inner ℂ (ket x) w = w x := by
  unfold ket; rw [EuclideanSpace.inner_single_left]; simp

lemma ketTensor_apply {A X : Type} (u : Hil A) (v : Hil X) (p : A × X) :
    ketTensor u v p = u p.1 * v p.2 := rfl

lemma sum_apply' {X : Type} {I : Type} (s : Finset I) (f : I → Hil X) (x : X) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, ih]

lemma expand {X : Type} [Fintype X] [DecidableEq X] (v : Hil X) :
    v = ∑ x, v x • ket x := by
  ext y
  rw [sum_apply']
  simp only [PiLp.smul_apply, ket_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

lemma clm_apply_eq_sum {X Y : Type} [Fintype X] [DecidableEq X]
    (S : Hil X →L[ℂ] Hil Y) (v : Hil X) : S v = ∑ x, v x • S (ket x) := by
  conv_lhs => rw [expand v]
  rw [map_sum]
  simp only [map_smul]

lemma opTensor_apply {A B X Y : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    [DecidableEq A] [DecidableEq X] (S : Hil A →L[ℂ] Hil B) (T : Hil X →L[ℂ] Hil Y)
    (Φ : Hil (A × X)) (b : B) (y : Y) :
    opTensor S T Φ (b, y) = ∑ p : A × X, Φ p * (S (ket p.1) b * T (ket p.2) y) := by
  unfold opTensor
  rw [ContinuousLinearMap.sum_apply, sum_apply']
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [ketBra_apply, inner_ket_left, PiLp.smul_apply, ketTensor_apply, smul_eq_mul]

/-- Slice along the first register: `(sliceL Φ r) a = Φ (a, r)`. -/
noncomputable def sliceL {C R : Type} (Φ : Hil (C × R)) (r : R) : Hil C :=
  WithLp.toLp 2 fun a => Φ (a, r)

lemma opTensor_one_right_apply {A B X : Type} [Fintype A] [Fintype B] [Fintype X]
    [DecidableEq A] [DecidableEq X] (S : Hil A →L[ℂ] Hil B) (Φ : Hil (A × X)) (b : B) (y : X) :
    opTensor S (1 : Hil X →L[ℂ] Hil X) Φ (b, y) = S (sliceL Φ y) b := by
  rw [opTensor_apply, clm_apply_eq_sum S (sliceL Φ y), sum_apply', Fintype.sum_prod_type]
  simp only [ContinuousLinearMap.one_apply, ket_apply]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_eq_single y]
  · simp [sliceL]
  · intro x _ hx; simp [Ne.symm hx]
  · simp

lemma norm_sq_eq_sum {X : Type} [Fintype X] (v : Hil X) : ‖v‖ ^ 2 = ∑ x, ‖v x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]

lemma norm_sq_prod' {C R : Type} [Fintype C] [Fintype R] (Φ : Hil (C × R)) :
    ‖Φ‖ ^ 2 = ∑ r, ‖sliceL Φ r‖ ^ 2 := by
  rw [norm_sq_eq_sum, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [norm_sq_eq_sum]
  rfl

end W31P

namespace W31P
lemma sqrt_eq_of_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) : a = b := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]


lemma norm_ket {X : Type} [DecidableEq X] [Fintype X] (x : X) : ‖(ket x : Hil X)‖ = 1 := by
  unfold ket; rw [EuclideanSpace.norm_single]; simp
end W31P

namespace W31P

variable {N : ℕ}

lemma norm_sq_sum_orth {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι : Type}
    (s : Finset ι) (a : ι → E) (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → inner ℂ (a i) (a j) = 0) :
    ‖∑ i ∈ s, a i‖ ^ 2 = ∑ i ∈ s, ‖a i‖ ^ 2 := by
  have h1 : inner ℂ (∑ i ∈ s, a i) (∑ i ∈ s, a i) = ∑ i ∈ s, inner ℂ (a i) (a i) := by
    rw [sum_inner]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [inner_sum, Finset.sum_eq_single i]
    · intro j hj hji; exact h i hi j hj (Ne.symm hji)
    · intro hi'; exact absurd hi hi'
  have h2 := congrArg Complex.re h1
  rw [inner_self_eq_norm_sq_to_K, Complex.re_sum] at h2
  simp only [inner_self_eq_norm_sq_to_K] at h2
  exact_mod_cast h2

lemma Hle_mono (r : ℕ) : Hle N r ≤ Hle N (r + 1) := by
  unfold Hle
  apply Submodule.span_mono
  rintro v ⟨f, hf, rfl⟩
  exact ⟨f, by omega, rfl⟩

lemma Hle_mono' {r s : ℕ} (h : r ≤ s) : Hle N r ≤ Hle N s := by
  induction s with
  | zero => have : r = 0 := by omega
            subst this; exact le_rfl
  | succ s ih =>
    rcases Nat.lt_or_ge r (s + 1) with h' | h'
    · exact le_trans (ih (by omega)) (Hle_mono s)
    · have : r = s + 1 := by omega
      subst this; exact le_rfl

lemma Hlevel_le_Hle (r : ℕ) : Hlevel N r ≤ Hle N r := by
  cases r with
  | zero => exact le_rfl
  | succ r => exact inf_le_left

/-- `Π_{≤ r+1} = Π_{≤ r} + Π_{r+1}`. -/
lemma ProjLe_succ (r : ℕ) : ProjLe N (r + 1) = ProjLe N r + ProjLevel N (r + 1) := by
  ext1 v
  rw [ContinuousLinearMap.add_apply]
  unfold ProjLe ProjLevel Hlevel
  have hK : (Hle N r).starProjection v ∈ Hle N (r + 1) :=
    Hle_mono r (Submodule.starProjection_apply_mem _ _)
  have key : (Hle N (r + 1) ⊓ (Hle N r)ᗮ).starProjection v =
      (Hle N (r + 1)).starProjection v - (Hle N r).starProjection v := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · refine ⟨Submodule.sub_mem _ (Submodule.starProjection_apply_mem _ _) hK, ?_⟩
      show _ ∈ (Hle N r)ᗮ
      rw [Submodule.mem_orthogonal]
      intro k hk
      rw [inner_sub_right, ← Submodule.inner_starProjection_left_eq_right,
        ← Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr (Hle_mono r hk),
        Submodule.starProjection_eq_self_iff.mpr hk, sub_self]
    · intro w hw
      rw [inner_eq_zero_symm]
      obtain ⟨hw1, hw2⟩ := hw
      have e1 : inner ℂ w (v - (Hle N (r + 1)).starProjection v) = 0 := by
        rw [inner_sub_right, ← Submodule.inner_starProjection_left_eq_right,
          Submodule.starProjection_eq_self_iff.mpr hw1, sub_self]
      have e2 : inner ℂ w ((Hle N r).starProjection v) = 0 :=
        (Submodule.mem_orthogonal' _ _).mp hw2 _ (Submodule.starProjection_apply_mem _ _)
      have : v - ((Hle N (r + 1)).starProjection v - (Hle N r).starProjection v) =
          (v - (Hle N (r + 1)).starProjection v) + (Hle N r).starProjection v := by abel
      rw [this, inner_add_right, e1, e2, add_zero]
  rw [key]
  abel

lemma ProjLe_eq_sum (t : ℕ) : ProjLe N t = ∑ s ∈ Finset.range (t + 1), ProjLevel N s := by
  induction t with
  | zero => simp [ProjLe, ProjLevel, Hlevel]
  | succ t ih => rw [ProjLe_succ, ih, Finset.sum_range_succ _ (t + 1)]

end W31P

namespace W31P

variable {N : ℕ}

/-- The restriction of a permutation to all points except `x₀`. -/
def dropOne (φ : Equiv.Perm (Fin N)) (x₀ : Fin N) : PartialPerm N where
  toFun x := if x = x₀ then none else some (φ x)
  invFun y := if y = φ x₀ then none else some (φ.symm y)
  inv := by
    intro x y
    by_cases hx : x = x₀
    · subst hx
      simp only [if_true, reduceCtorEq, iff_false]
      split_ifs with hy
      · simp
      · intro h
        apply hy
        have := Option.some_injective _ h
        rw [← this]; simp
    · simp only [hx, if_false, Option.some.injEq]
      split_ifs with hy
      · simp only [reduceCtorEq, false_iff]
        intro h
        apply hx
        exact φ.injective (h.trans hy)
      · constructor
        · intro h
          have h' := Option.some_injective _ h
          rw [← h']; simp
        · intro h; rw [← h]; simp

lemma dropOne_apply (φ : Equiv.Perm (Fin N)) (x₀ x : Fin N) :
    dropOne φ x₀ x = if x = x₀ then none else some (φ x) := rfl

lemma size_dropOne (φ : Equiv.Perm (Fin N)) (x₀ : Fin N) : size (dropOne φ x₀) = N - 1 := by
  unfold size
  have : (Finset.univ.filter fun x => ¬ NotInDom (dropOne φ x₀) x) = Finset.univ.erase x₀ := by
    ext x
    rw [Finset.mem_filter, Finset.mem_erase]
    unfold NotInDom
    rw [dropOne_apply]
    by_cases h : x = x₀ <;> simp [h]
  rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

lemma completion_dropOne (φ : Equiv.Perm (Fin N)) (x₀ : Fin N) :
    completion (dropOne φ x₀) = ket φ := by
  unfold completion
  have hset : (Finset.univ.filter fun ψ : Equiv.Perm (Fin N) =>
      ∀ x y, dropOne φ x₀ x = some y → ψ x = y) = {φ} := by
    ext ψ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      have hne : ∀ x, x ≠ x₀ → ψ x = φ x := by
        intro x hx; apply h x; rw [dropOne_apply, if_neg hx]
      ext1 x
      by_cases hx : x = x₀
      · subst hx
        obtain ⟨w, hw⟩ := φ.surjective (ψ x)
        by_cases hwx : w = x
        · rw [← hw, hwx]
        · have := hne w hwx
          rw [hw] at this
          exact absurd (ψ.injective this) hwx
      · exact hne x hx
    · rintro rfl x y hxy
      rw [dropOne_apply] at hxy
      split_ifs at hxy
      exact Option.some_injective _ hxy
  rw [hset, Finset.sum_singleton, size_dropOne]
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact Fin.elim0 x₀)
  have : N - (N - 1) = 1 := by omega
  rw [this]
  simp

lemma Hle_top (hN : 1 ≤ N) : Hle N (N - 1) = ⊤ := by
  rw [eq_top_iff]
  rintro v -
  rw [expand v]
  refine Submodule.sum_mem _ (fun φ _ => Submodule.smul_mem _ _ ?_)
  have x₀ : Fin N := ⟨0, by omega⟩
  rw [← completion_dropOne φ x₀]
  exact Submodule.subset_span ⟨dropOne φ x₀, by rw [size_dropOne], rfl⟩

lemma ProjLe_top (hN : 1 ≤ N) : ProjLe N (N - 1) = 1 := by
  ext1 v
  unfold ProjLe
  rw [ContinuousLinearMap.one_apply, Submodule.starProjection_eq_self_iff, Hle_top hN]
  trivial

lemma sum_ProjLevel (hN : 1 ≤ N) : ∑ s ∈ Finset.range N, ProjLevel N s = 1 := by
  have h := ProjLe_eq_sum (N := N) (N - 1)
  rw [ProjLe_top hN, show N - 1 + 1 = N by omega] at h
  exact h.symm

lemma Hlevel_bot {r : ℕ} (hr : N ≤ r) (hN : 1 ≤ N) : Hlevel N r = ⊥ := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  show Hle N (r' + 1) ⊓ (Hle N r')ᗮ = ⊥
  have : Hle N r' = ⊤ := by
    rw [eq_top_iff, ← Hle_top hN]; exact Hle_mono' (by omega)
  rw [this, Submodule.top_orthogonal_eq_bot, inf_bot_eq]

end W31P

namespace W31P

variable {N : ℕ}

lemma level_orth {r s : ℕ} (h : r < s) {ψ φ : Hil (Equiv.Perm (Fin N))} (hψ : ψ ∈ Hlevel N r)
    (hφ : φ ∈ Hlevel N s) : inner ℂ ψ φ = 0 := by
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  have hφ' : φ ∈ (Hle N s')ᗮ := hφ.2
  have hψ' : ψ ∈ Hle N s' := Hle_mono' (by omega) (Hlevel_le_Hle r hψ)
  rw [inner_eq_zero_symm]
  exact (Submodule.mem_orthogonal' _ _).mp hφ' ψ hψ'

lemma level_orth' {r s : ℕ} (h : r ≠ s) {ψ φ : Hil (Equiv.Perm (Fin N))} (hψ : ψ ∈ Hlevel N r)
    (hφ : φ ∈ Hlevel N s) : inner ℂ ψ φ = 0 := by
  rcases Nat.lt_or_gt_of_ne h with h' | h'
  · exact level_orth h' hψ hφ
  · rw [inner_eq_zero_symm]; exact level_orth h' hφ hψ

lemma ProjLevel_mem (r : ℕ) (v : Hil (Equiv.Perm (Fin N))) : ProjLevel N r v ∈ Hlevel N r :=
  Submodule.starProjection_apply_mem _ _

lemma ProjLevel_idem (r : ℕ) (v : Hil (Equiv.Perm (Fin N))) :
    ProjLevel N r (ProjLevel N r v) = ProjLevel N r v := by
  unfold ProjLevel
  rw [Submodule.starProjection_eq_self_iff]
  exact Submodule.starProjection_apply_mem _ _

lemma ProjLevel_of_mem {r : ℕ} {v : Hil (Equiv.Perm (Fin N))} (hv : v ∈ Hlevel N r) :
    ProjLevel N r v = v := by
  unfold ProjLevel; rw [Submodule.starProjection_eq_self_iff]; exact hv

lemma ProjLevel_of_mem_ne {r s : ℕ} (h : r ≠ s) {v : Hil (Equiv.Perm (Fin N))}
    (hv : v ∈ Hlevel N r) : ProjLevel N s v = 0 := by
  unfold ProjLevel
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.zero_mem _)
  intro u hu
  rw [sub_zero]
  exact level_orth' h hv hu

lemma Lsub_coord {r : ℕ} {a : Hil (PartialPerm N)} (ha : a ∈ Lsub N r) (g : PartialPerm N)
    (hg : size g ≠ r) : a g = 0 := by
  unfold Lsub at ha
  induction ha using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨f, hf, rfl⟩ := hv
    rw [ket_apply, if_neg]
    intro h; subst h; exact hg hf
  | zero => simp
  | add x y _ _ hx hy => rw [PiLp.add_apply, hx, hy, add_zero]
  | smul c x _ hx => rw [PiLp.smul_apply, hx, smul_zero]

lemma Lsub_orth {r s : ℕ} (h : r ≠ s) {a b : Hil (PartialPerm N)} (ha : a ∈ Lsub N r)
    (hb : b ∈ Lsub N s) : inner ℂ a b = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero (fun g _ => ?_)
  by_cases hg : size g = r
  · rw [Lsub_coord hb g (by omega)]; simp
  · rw [Lsub_coord ha g hg]; simp

lemma synth_ket (r : ℕ) (g : PartialPerm N) :
    synth N r (ket g) = if size g = r then completion g else 0 := by
  unfold synth
  rw [ContinuousLinearMap.sum_apply]
  simp only [ketBra_apply, inner_ket_left, ket_apply]
  by_cases hg : size g = r
  · rw [if_pos hg, Finset.sum_eq_single g]
    · simp
    · intro f _ hf; simp [hf]
    · intro hg'; simp [levelSet, hg] at hg'
  · rw [if_neg hg, Finset.sum_eq_zero]
    intro f hf
    have hf' : size f = r := by simpa [levelSet] using hf
    have : g ≠ f := by intro h; subst h; exact hg hf'
    simp [this, Ne.symm this]

lemma adjSynth_mem (r : ℕ) (w : Hil (Equiv.Perm (Fin N))) :
    ContinuousLinearMap.adjoint (synth N r) w ∈ Lsub N r := by
  set u := ContinuousLinearMap.adjoint (synth N r) w
  rw [expand u]
  refine Submodule.sum_mem _ (fun g _ => ?_)
  by_cases hg : size g = r
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, hg, rfl⟩)
  · have : u g = 0 := by
      rw [← inner_ket_left, ContinuousLinearMap.adjoint_inner_right, synth_ket, if_neg hg,
        inner_zero_left]
    rw [this, zero_smul]
    exact Submodule.zero_mem _

lemma adjGam_mem (r : ℕ) (w : Hil (Equiv.Perm (Fin N))) :
    ContinuousLinearMap.adjoint (Gam N r) w ∈ Lsub N r := by
  unfold Gam
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply]
  exact adjSynth_mem r _

lemma Vtr_mem (r : ℕ) (w : Hil (Equiv.Perm (Fin N))) : Vtr N r w ∈ Lsub N r := by
  unfold Vtr; rw [ContinuousLinearMap.comp_apply]; exact adjGam_mem r _

lemma Vr_mem (r : ℕ) (w : Hil (Equiv.Perm (Fin N))) : Vr N r w ∈ Lsub N r := by
  unfold Vr; rw [ContinuousLinearMap.comp_apply]; exact adjGam_mem r _

lemma Vtmap_apply (ψ : Hil (Equiv.Perm (Fin N))) :
    Vtmap N ψ = ∑ r ∈ Finset.range N, Vtr N r (ProjLevel N r ψ) := by
  unfold Vtmap; rw [ContinuousLinearMap.sum_apply]; rfl

lemma Vmap_apply (ψ : Hil (Equiv.Perm (Fin N))) :
    Vmap N ψ = ∑ r ∈ Finset.range N, Vr N r (ProjLevel N r ψ) := by
  unfold Vmap; rw [ContinuousLinearMap.sum_apply]; rfl

lemma norm_sq_levels (hN : 1 ≤ N) (ψ : Hil (Equiv.Perm (Fin N))) :
    ∑ r ∈ Finset.range N, ‖ProjLevel N r ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  have h1 : ψ = ∑ r ∈ Finset.range N, ProjLevel N r ψ := by
    rw [← ContinuousLinearMap.sum_apply, sum_ProjLevel hN]; rfl
  conv_rhs => rw [h1]
  rw [norm_sq_sum_orth]
  intro i _ j _ hij
  exact level_orth' hij (ProjLevel_mem i ψ) (ProjLevel_mem j ψ)

end W31P

namespace W31P

open scoped ComplexOrder

variable {N : ℕ}

lemma size_eq_zero_iff (f : PartialPerm N) : size f = 0 ↔ f = ⊥ := by
  constructor
  · intro h
    unfold size at h
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
    ext1 x
    have := h (Finset.mem_univ x)
    unfold NotInDom at this
    push Not at this
    rw [this]; rfl
  · rintro rfl
    unfold size
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _
    unfold NotInDom
    simp

lemma completion_bot : completion (⊥ : PartialPerm N) = uniformPerm N := by
  unfold completion uniformPerm
  rw [(size_eq_zero_iff (⊥ : PartialPerm N)).mpr rfl, Nat.sub_zero]
  congr 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext φ
  simp

lemma uniformPerm_mem : uniformPerm N ∈ Hlevel N 0 := by
  rw [← completion_bot]
  exact Submodule.subset_span ⟨⊥, by rw [(size_eq_zero_iff _).mpr rfl], rfl⟩

lemma norm_uniformPerm : ‖uniformPerm N‖ = 1 := by
  apply sqrt_eq_of_sq (norm_nonneg _) zero_le_one
  unfold uniformPerm
  rw [norm_smul, mul_pow, norm_sq_eq_sum]
  have h1 : ∀ φ : Equiv.Perm (Fin N), ‖(∑ ψ : Equiv.Perm (Fin N), (ket ψ : Hil (Equiv.Perm (Fin N)))) φ‖ ^ 2 = 1 := by
    intro φ
    rw [sum_apply']
    simp only [ket_apply]
    rw [Finset.sum_ite_eq]
    simp
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  have hf : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt hf.le, one_pow, inv_mul_cancel₀ hf.ne']

lemma Lsub_zero_eq {a : Hil (PartialPerm N)} (ha : a ∈ Lsub N 0) : a = a ⊥ • ket ⊥ := by
  conv_lhs => rw [expand a]
  rw [Finset.sum_eq_single ⊥]
  · intro g _ hg
    rw [Lsub_coord ha g (fun h => hg ((size_eq_zero_iff g).mp h)), zero_smul]
  · simp

end W31P

namespace W31P
variable {N : ℕ}
lemma mem_domF (f : PartialPerm N) (x : Fin N) :
    x ∈ Finset.univ.filter (fun x => ¬ NotInDom f x) ↔ f x ≠ none := by
  rw [Finset.mem_filter]; unfold NotInDom; simp

end W31P

namespace W31P
variable {N : ℕ}
lemma completion_apply (f : PartialPerm N) (ψ : Equiv.Perm (Fin N)) :
    completion f ψ = ((Real.sqrt ((N - size f).factorial : ℝ))⁻¹ : ℂ) *
      (if ∀ x y, f x = some y → ψ x = y then 1 else 0) := by
  unfold completion
  rw [PiLp.smul_apply, sum_apply', smul_eq_mul]
  congr 1
  simp only [ket_apply]
  rw [Finset.sum_ite_eq]
  simp

end W31P

namespace W31P

variable {N : ℕ}

/-- left translation `L_σ |π⟩ = |σπ⟩` on `𝒫` -/
noncomputable def Lt (σ : Equiv.Perm (Fin N)) :
    Hil (Equiv.Perm (Fin N)) →L[ℂ] Hil (Equiv.Perm (Fin N)) :=
  ∑ π : Equiv.Perm (Fin N), ketBra (ket (σ * π)) (ket π)

lemma Lt_apply (σ : Equiv.Perm (Fin N)) (ψ : Hil (Equiv.Perm (Fin N))) (ρ : Equiv.Perm (Fin N)) :
    Lt σ ψ ρ = ψ (σ⁻¹ * ρ) := by
  unfold Lt
  rw [ContinuousLinearMap.sum_apply, sum_apply']
  simp only [ketBra_apply, inner_ket_left, PiLp.smul_apply, ket_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_eq_single (σ⁻¹ * ρ)]
  · simp
  · intro b _ hb
    have : ρ ≠ σ * b := by
      intro h; apply hb; rw [h, ← mul_assoc, inv_mul_cancel, one_mul]
    simp [this]
  · simp

lemma trans_toPEquiv_apply (g : PartialPerm N) (σ : Equiv.Perm (Fin N)) (x : Fin N) :
    (g.trans σ.toPEquiv) x = (g x).map σ := by
  show (g x).bind σ.toPEquiv = _
  cases g x <;> simp

lemma toPEquiv_trans_apply (g : PartialPerm N) (σ : Equiv.Perm (Fin N)) (x : Fin N) :
    (σ.toPEquiv.trans g) x = g (σ x) := by
  show (σ.toPEquiv x).bind g = _
  simp

lemma size_trans_toPEquiv (g : PartialPerm N) (σ : Equiv.Perm (Fin N)) :
    size (g.trans σ.toPEquiv) = size g := by
  unfold size
  congr 1
  ext x
  rw [mem_domF, mem_domF, trans_toPEquiv_apply]
  cases g x <;> simp

lemma size_toPEquiv_trans (g : PartialPerm N) (σ : Equiv.Perm (Fin N)) :
    size (σ.toPEquiv.trans g) = size g := by
  unfold size
  apply Finset.card_bij (fun x _ => σ x)
  · intro x hx
    rw [mem_domF] at hx ⊢
    rwa [toPEquiv_trans_apply] at hx
  · intro x _ y _ h; exact σ.injective h
  · intro y hy
    refine ⟨σ.symm y, ?_, by simp⟩
    rw [mem_domF, toPEquiv_trans_apply]; simp only [Equiv.apply_symm_apply]
    rwa [mem_domF] at hy

lemma Lt_completion (σ : Equiv.Perm (Fin N)) (g : PartialPerm N) :
    Lt σ (completion g) = completion (g.trans σ.toPEquiv) := by
  ext ρ
  rw [Lt_apply, completion_apply, completion_apply, size_trans_toPEquiv]
  congr 1
  have : (∀ x y, g x = some y → (σ⁻¹ * ρ) x = y) ↔
      (∀ x y, (g.trans σ.toPEquiv) x = some y → ρ x = y) := by
    constructor
    · intro h x y hxy
      rw [trans_toPEquiv_apply] at hxy
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hxy
      have := h x z hz
      rw [Equiv.Perm.mul_apply] at this
      rw [← this]; simp
    · intro h x y hxy
      have := h x (σ y) (by rw [trans_toPEquiv_apply, hxy]; rfl)
      rw [Equiv.Perm.mul_apply, this]; simp
  by_cases hc : ∀ x y, g x = some y → (σ⁻¹ * ρ) x = y
  · rw [if_pos hc, if_pos (this.mp hc)]
  · rw [if_neg hc, if_neg (fun h => hc (this.mpr h))]

lemma Lt_Hle (σ : Equiv.Perm (Fin N)) (k : ℕ) {ψ : Hil (Equiv.Perm (Fin N))} (hψ : ψ ∈ Hle N k) :
    Lt σ ψ ∈ Hle N k := by
  unfold Hle at hψ ⊢
  induction hψ using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨f, hf, rfl⟩ := hw
    rw [Lt_completion]
    exact Submodule.subset_span ⟨_, by rw [size_trans_toPEquiv]; exact hf, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

/-- the frame operator `F_r = ∑_{f ∈ ℐ_r} |T_f⟩⟨T_f|` -/
noncomputable def Fr (N r : ℕ) : Hil (Equiv.Perm (Fin N)) →L[ℂ] Hil (Equiv.Perm (Fin N)) :=
  ∑ f ∈ levelSet N r, ketBra (completion f) (completion f)

lemma completion_re (f : PartialPerm N) (π : Equiv.Perm (Fin N)) :
    (starRingEnd ℂ) (completion f π) = completion f π := by
  rw [completion_apply]
  split_ifs <;> simp

lemma Fr_ket_apply (r : ℕ) (π ρ : Equiv.Perm (Fin N)) :
    Fr N r (ket π) ρ = ∑ f ∈ levelSet N r, completion f π * completion f ρ := by
  unfold Fr
  rw [ContinuousLinearMap.sum_apply, sum_apply']
  refine Finset.sum_congr rfl (fun f _ => ?_)
  rw [ketBra_apply, PiLp.smul_apply, smul_eq_mul, ← inner_conj_symm, inner_ket_left,
    completion_re]

lemma ite_iff_eq {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) (a b : ℂ) :
    (if P then a else b) = (if Q then a else b) := by
  by_cases hp : P
  · rw [if_pos hp, if_pos (h.mp hp)]
  · rw [if_neg hp, if_neg (fun hq => hp (h.mpr hq))]

lemma Fr_ket_translate (r : ℕ) (π ρ : Equiv.Perm (Fin N)) :
    Fr N r (ket π) ρ = Fr N r (ket 1) (ρ * π⁻¹) := by
  rw [Fr_ket_apply, Fr_ket_apply]
  apply Finset.sum_nbij' (fun f => (π⁻¹).toPEquiv.trans f) (fun f => π.toPEquiv.trans f)
  · intro f hf
    simp only [levelSet, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    rw [size_toPEquiv_trans]; exact hf
  · intro f hf
    simp only [levelSet, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    rw [size_toPEquiv_trans]; exact hf
  · intro f _
    ext x y
    rw [toPEquiv_trans_apply, toPEquiv_trans_apply]; simp
  · intro f _
    ext x y
    rw [toPEquiv_trans_apply, toPEquiv_trans_apply]; simp
  · intro f _
    rw [completion_apply, completion_apply, completion_apply, completion_apply,
      size_toPEquiv_trans]
    have e1 : (∀ x y, f x = some y → π x = y) ↔
        (∀ x y, ((π⁻¹).toPEquiv.trans f) x = some y → (1 : Equiv.Perm (Fin N)) x = y) := by
      constructor
      · intro h x y hxy
        rw [toPEquiv_trans_apply] at hxy
        have := h _ _ hxy
        rw [← this]; simp
      · intro h x y hxy
        have := h (π x) y (by rw [toPEquiv_trans_apply]; simpa using hxy)
        simpa using this
    have e2 : (∀ x y, f x = some y → ρ x = y) ↔
        (∀ x y, ((π⁻¹).toPEquiv.trans f) x = some y → (ρ * π⁻¹) x = y) := by
      constructor
      · intro h x y hxy
        rw [toPEquiv_trans_apply] at hxy
        rw [Equiv.Perm.mul_apply]; exact h _ _ hxy
      · intro h x y hxy
        have := h (π x) y (by rw [toPEquiv_trans_apply]; simpa using hxy)
        simpa using this
    rw [ite_iff_eq e1, ite_iff_eq e2]

end W31P

namespace W31P

variable {N : ℕ}

lemma clm_ext_ket {X Y : Type} [Fintype X] [DecidableEq X] (L L' : Hil X →L[ℂ] Hil Y)
    (h : ∀ x, L (ket x) = L' (ket x)) : L = L' := by
  ext1 v
  rw [clm_apply_eq_sum L v, clm_apply_eq_sum L' v]
  simp only [h]

lemma adjoint_ProjLevel (r : ℕ) : ContinuousLinearMap.adjoint (ProjLevel N r) = ProjLevel N r := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  unfold ProjLevel
  exact Submodule.inner_starProjection_left_eq_right _ x y

lemma Fr_eq_conv (r : ℕ) : Fr N r = ∑ σ : Equiv.Perm (Fin N), (Fr N r (ket 1) σ) • Lt σ := by
  apply clm_ext_ket
  intro π
  ext ρ
  rw [Fr_ket_translate, ContinuousLinearMap.sum_apply, sum_apply']
  simp only [ContinuousLinearMap.smul_apply, PiLp.smul_apply, Lt_apply, ket_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (ρ * π⁻¹)]
  · rw [if_pos (by group)]
  · intro b _ hb
    rw [if_neg]
    intro h; apply hb; rw [← h]; group
  · simp

lemma Fr_Hle (r k : ℕ) {ψ : Hil (Equiv.Perm (Fin N))} (hψ : ψ ∈ Hle N k) : Fr N r ψ ∈ Hle N k := by
  rw [Fr_eq_conv, ContinuousLinearMap.sum_apply]
  exact Submodule.sum_mem _ (fun σ _ => Submodule.smul_mem _ _ (Lt_Hle σ k hψ))

lemma adjoint_ketBra {X Y : Type} [Fintype X] [Fintype Y] (u : Hil Y) (v : Hil X) :
    ContinuousLinearMap.adjoint (ketBra u v) = ketBra v u := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [ketBra_apply, ketBra_apply, inner_smul_left, inner_smul_right, inner_conj_symm]
  ring

lemma adjoint_Fr (r : ℕ) : ContinuousLinearMap.adjoint (Fr N r) = Fr N r := by
  unfold Fr
  rw [map_sum]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  rw [adjoint_ketBra]

lemma inner_Fr (r : ℕ) (u v : Hil (Equiv.Perm (Fin N))) :
    inner ℂ (Fr N r u) v = inner ℂ u (Fr N r v) := by
  rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_Fr]

lemma selfadj_proj_comm (T : Hil (Equiv.Perm (Fin N)) →L[ℂ] Hil (Equiv.Perm (Fin N)))
    (hT : ∀ u v, inner ℂ (T u) v = inner ℂ u (T v))
    (K : Submodule ℂ (Hil (Equiv.Perm (Fin N)))) [K.HasOrthogonalProjection]
    (hK : ∀ v ∈ K, T v ∈ K) (v : Hil (Equiv.Perm (Fin N))) :
    K.starProjection (T v) = T (K.starProjection v) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (hK _ (Submodule.starProjection_apply_mem _ _))
  intro w hw
  rw [← map_sub, hT]
  exact (Submodule.mem_orthogonal' _ _).mp (Submodule.sub_starProjection_mem_orthogonal v) _
    (hK w hw)

lemma Fr_Hlevel (r s : ℕ) {ψ : Hil (Equiv.Perm (Fin N))} (hψ : ψ ∈ Hlevel N s) :
    Fr N r ψ ∈ Hlevel N s := by
  cases s with
  | zero => exact Fr_Hle r 0 hψ
  | succ s =>
    refine ⟨Fr_Hle r (s + 1) hψ.1, ?_⟩
    show Fr N r ψ ∈ (Hle N s)ᗮ
    rw [Submodule.mem_orthogonal]
    intro k hk
    rw [← inner_Fr]
    exact (Submodule.mem_orthogonal _ _).mp hψ.2 _ (Fr_Hle r s hk)

lemma ProjLevel_Fr (r s : ℕ) (v : Hil (Equiv.Perm (Fin N))) :
    ProjLevel N s (Fr N r v) = Fr N r (ProjLevel N s v) :=
  selfadj_proj_comm _ (inner_Fr r) _ (fun _ h => Fr_Hlevel r s h) v

lemma adjSynth_apply (r : ℕ) (v : Hil (Equiv.Perm (Fin N))) :
    ContinuousLinearMap.adjoint (synth N r) v =
      ∑ g ∈ levelSet N r, inner ℂ (completion g) v • ket g := by
  ext g
  rw [← inner_ket_left, ContinuousLinearMap.adjoint_inner_right, synth_ket, sum_apply']
  simp only [PiLp.smul_apply, ket_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hg : size g = r
  · rw [if_pos hg, Finset.sum_eq_single g]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; simp [levelSet, hg] at h
  · rw [if_neg hg, inner_zero_left, Finset.sum_eq_zero]
    intro b hb
    have hb' : size b = r := by simpa [levelSet] using hb
    have : g ≠ b := by intro e; subst e; exact hg hb'
    simp [this]

lemma synth_adjSynth (r : ℕ) (v : Hil (Equiv.Perm (Fin N))) :
    synth N r (ContinuousLinearMap.adjoint (synth N r) v) = Fr N r v := by
  rw [adjSynth_apply, map_sum]
  unfold Fr
  rw [ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl (fun g hg => ?_)
  have hg' : size g = r := by simpa [levelSet] using hg
  rw [map_smul, synth_ket, if_pos hg', ketBra_apply]

lemma adjGam_eq (r : ℕ) (v : Hil (Equiv.Perm (Fin N))) :
    ContinuousLinearMap.adjoint (Gam N r) v =
      ContinuousLinearMap.adjoint (synth N r) (ProjLevel N r v) := by
  unfold Gam
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply]
  rw [adjoint_ProjLevel]

lemma Gram_apply (r : ℕ) (v : Hil (Equiv.Perm (Fin N))) :
    Gram N r v = Fr N r (ProjLevel N r v) := by
  unfold Gram
  rw [ContinuousLinearMap.comp_apply, adjGam_eq]
  unfold Gam
  rw [ContinuousLinearMap.comp_apply, synth_adjSynth, ProjLevel_Fr, ProjLevel_idem]

end W31P

namespace W31P

variable {N : ℕ}

lemma spec_finite (T : Hil (Equiv.Perm (Fin N)) →L[ℂ] Hil (Equiv.Perm (Fin N))) :
    (spectrum ℝ T).Finite := by
  rw [← spectrum.preimage_algebraMap ℂ]
  refine Set.Finite.preimage (Complex.ofReal_injective.injOn) ?_
  rw [ContinuousLinearMap.spectrum_eq]
  exact Module.End.finite_spectrum _

lemma Gram_isPositive (r : ℕ) : (Gram N r).IsPositive := by
  unfold Gram
  exact ContinuousLinearMap.isPositive_self_comp_adjoint _

lemma Gram_sa (r : ℕ) : IsSelfAdjoint (Gram N r) := (Gram_isPositive r).isSelfAdjoint

lemma Gram_spec_nonneg (r : ℕ) : ∀ x ∈ spectrum ℝ (Gram N r), 0 ≤ x := by
  have h : 0 ≤ Gram N r := (ContinuousLinearMap.nonneg_iff_isPositive _).mpr (Gram_isPositive r)
  exact spectrum_nonneg_of_nonneg h

lemma cfcG_mul (r : ℕ) (f g : ℝ → ℝ) :
    cfc (fun x => f x * g x) (Gram N r) = cfc f (Gram N r) * cfc g (Gram N r) :=
  cfc_mul f g (Gram N r) ((spec_finite _).continuousOn _) ((spec_finite _).continuousOn _)

lemma cfcG_sa (r : ℕ) (f : ℝ → ℝ) (v w : Hil (Equiv.Perm (Fin N))) :
    inner ℂ (cfc f (Gram N r) v) w = inner ℂ v (cfc f (Gram N r) w) := by
  have h : IsSelfAdjoint (cfc f (Gram N r)) := IsSelfAdjoint.cfc
  rw [← ContinuousLinearMap.adjoint_inner_right]
  rw [← ContinuousLinearMap.star_eq_adjoint, h.star_eq]

lemma Gram_zero_of {r : ℕ} {v : Hil (Equiv.Perm (Fin N))} (hv : ProjLevel N r v = 0) :
    Gram N r v = 0 := by
  rw [Gram_apply, hv, map_zero]

lemma Gram_mem (r : ℕ) (v : Hil (Equiv.Perm (Fin N))) : Gram N r v ∈ Hlevel N r := by
  rw [Gram_apply]; exact Fr_Hlevel r r (ProjLevel_mem r v)

lemma Gram_inj {r : ℕ} {v : Hil (Equiv.Perm (Fin N))} (hv : v ∈ Hlevel N r)
    (h0 : Gram N r v = 0) : v = 0 := by
  have h1 : ContinuousLinearMap.adjoint (Gam N r) v = 0 := by
    have : inner ℂ v (Gram N r v) =
        inner ℂ (ContinuousLinearMap.adjoint (Gam N r) v) (ContinuousLinearMap.adjoint (Gam N r) v) := by
      unfold Gram
      rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left]
    rw [h0, inner_zero_right] at this
    exact inner_self_eq_zero.mp this.symm
  rw [adjGam_eq, ProjLevel_of_mem hv, adjSynth_apply] at h1
  have hT : ∀ f ∈ levelSet N r, inner ℂ (completion f) v = 0 := by
    intro f hf
    have := congrArg (fun w : Hil (PartialPerm N) => w f) h1
    simp only [sum_apply', PiLp.smul_apply, ket_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero] at this
    rw [Finset.sum_eq_single f] at this
    · simpa using this
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd hf h
  have hperp : v ∈ (Hle N r)ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro u hu
    unfold Hle at hu
    rw [inner_eq_zero_symm]
    induction hu using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨f, hf, rfl⟩ := hw
      rcases Nat.lt_or_ge (size f) r with hlt | hge
      · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        have hmem : completion f ∈ Hle N r' := Submodule.subset_span ⟨f, by omega, rfl⟩
        have := (Submodule.mem_orthogonal' _ _).mp hv.2 _ hmem
        rw [inner_eq_zero_symm]; exact this
      · exact hT f (by simp [levelSet]; omega)
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]
  have hle : v ∈ Hle N r := Hlevel_le_Hle r hv
  exact Submodule.inner_right_of_mem_orthogonal hle hperp |> fun h => inner_self_eq_zero.mp h

lemma sp_eq_zero_iff (K : Submodule ℂ (Hil (Equiv.Perm (Fin N)))) [K.HasOrthogonalProjection]
    (v : Hil (Equiv.Perm (Fin N))) : K.starProjection v = 0 ↔ v ∈ Kᗮ := by
  constructor
  · intro h
    have := Submodule.sub_starProjection_mem_orthogonal (K := K) v
    rwa [h, sub_zero] at this
  · intro h
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.zero_mem _)
    intro w hw
    rw [sub_zero]
    exact (Submodule.mem_orthogonal' _ _).mp h w hw

lemma Gram_range {r : ℕ} {v : Hil (Equiv.Perm (Fin N))} (hv : v ∈ Hlevel N r) :
    ∃ u, Gram N r u = v := by
  have hker : (Gram N r).ker = (Hlevel N r)ᗮ := by
    ext w
    show Gram N r w = 0 ↔ _
    constructor
    · intro hw
      have h2 : Gram N r (ProjLevel N r w) = 0 := by
        rw [Gram_apply, ProjLevel_idem, ← Gram_apply]; exact hw
      have h3 := Gram_inj (ProjLevel_mem r w) h2
      unfold ProjLevel at h3
      exact (sp_eq_zero_iff (Hlevel N r) w).mp h3
    · intro hw
      apply Gram_zero_of
      unfold ProjLevel
      exact (sp_eq_zero_iff (Hlevel N r) w).mpr hw
  have hran : (Gram N r).range = Hlevel N r := by
    have h1 := ContinuousLinearMap.orthogonal_range (Gram N r)
    rw [← ContinuousLinearMap.star_eq_adjoint, (Gram_sa r).star_eq] at h1
    have h2 : ((Gram N r).range)ᗮ = (Hlevel N r)ᗮ := by
      rw [← hker]; exact h1
    have h3 := congrArg Submodule.orthogonal h2
    rwa [Submodule.orthogonal_orthogonal, Submodule.orthogonal_orthogonal] at h3
  have : v ∈ (Gram N r).range := by rw [hran]; exact hv
  obtain ⟨u, hu⟩ := this
  exact ⟨u, hu⟩

end W31P

namespace W31P

variable {N : ℕ}

lemma cfcG_comp (r : ℕ) (f g : ℝ → ℝ) (v : Hil (Equiv.Perm (Fin N))) :
    cfc f (Gram N r) (cfc g (Gram N r) v) = cfc (fun x => f x * g x) (Gram N r) v := by
  rw [cfcG_mul]; rfl

lemma cfcG_id (r : ℕ) : cfc (fun x : ℝ => x) (Gram N r) = Gram N r := cfc_id' ℝ (Gram N r) (Gram_sa r)

lemma Gram_eq_cfc (r : ℕ) (v : Hil (Equiv.Perm (Fin N))) :
    Gram N r v = cfc (fun x : ℝ => x) (Gram N r) v := by rw [cfcG_id]

lemma cfcG_congr (r : ℕ) {f g : ℝ → ℝ} (h : ∀ x : ℝ, 0 ≤ x → f x = g x) :
    cfc f (Gram N r) = cfc g (Gram N r) :=
  cfc_congr (fun x hx => h x (Gram_spec_nonneg r x hx))

/-- `P = G G⁻¹` is the projector `Π_r`. -/
lemma cfcP_eq (r : ℕ) (v : Hil (Equiv.Perm (Fin N))) :
    cfc (fun x : ℝ => x * x⁻¹) (Gram N r) v = ProjLevel N r v := by
  have hzero : ∀ w, ProjLevel N r w = 0 → cfc (fun x : ℝ => x * x⁻¹) (Gram N r) w = 0 := by
    intro w hw
    have e : cfc (fun x : ℝ => x * x⁻¹) (Gram N r) = cfc (fun x : ℝ => x⁻¹ * x) (Gram N r) := by
      congr 1; funext x; ring
    rw [e, ← cfcG_comp, ← Gram_eq_cfc, Gram_zero_of hw, map_zero]
  have hmem : ∀ w ∈ Hlevel N r, cfc (fun x : ℝ => x * x⁻¹) (Gram N r) w = w := by
    intro w hw
    obtain ⟨u, rfl⟩ := Gram_range hw
    rw [Gram_eq_cfc r u, cfcG_comp, ← Gram_eq_cfc]
    congr 1
    have : (fun x : ℝ => x * x⁻¹ * x) = fun x => x := by
      funext x
      by_cases hx : x = 0
      · simp [hx]
      · field_simp
    rw [this, cfcG_id]
  have hsplit : v = ProjLevel N r v + (v - ProjLevel N r v) := by abel
  have h2 : ProjLevel N r (v - ProjLevel N r v) = 0 := by
    rw [map_sub, ProjLevel_idem, sub_self]
  conv_lhs => rw [hsplit]
  rw [map_add, hmem _ (ProjLevel_mem r v), hzero _ h2, add_zero]

lemma G_Gi (r : ℕ) (v : Hil (Equiv.Perm (Fin N))) : Gram N r (GramInv N r v) = ProjLevel N r v := by
  unfold GramInv
  rw [Gram_eq_cfc, cfcG_comp, cfcP_eq]

lemma Gi_G (r : ℕ) (v : Hil (Equiv.Perm (Fin N))) : GramInv N r (Gram N r v) = ProjLevel N r v := by
  unfold GramInv
  rw [Gram_eq_cfc r v, cfcG_comp, ← cfcP_eq r v]
  congr 2; funext x; ring

lemma Gis_G_Gis (r : ℕ) (v : Hil (Equiv.Perm (Fin N))) :
    GramInvSqrt N r (Gram N r (GramInvSqrt N r v)) = ProjLevel N r v := by
  unfold GramInvSqrt
  rw [Gram_eq_cfc r, cfcG_comp, cfcG_comp, ← cfcP_eq r v]
  congr 1
  apply cfcG_congr
  intro x hx
  rcases eq_or_lt_of_le hx with h0 | hpos
  · subst h0; simp
  · have hs : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx
    have hs0 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp
    nlinarith [hs]

lemma Gis_Gis (r : ℕ) (v : Hil (Equiv.Perm (Fin N))) :
    GramInvSqrt N r (GramInvSqrt N r v) = GramInv N r v := by
  unfold GramInvSqrt GramInv
  rw [cfcG_comp]
  congr 1
  apply cfcG_congr
  intro x hx
  rw [← mul_inv, Real.mul_self_sqrt hx]

lemma G_Gis (r : ℕ) (v : Hil (Equiv.Perm (Fin N))) :
    Gram N r (GramInvSqrt N r v) = GramSqrt N r v := by
  unfold GramInvSqrt GramSqrt
  rw [Gram_eq_cfc r, cfcG_comp]
  congr 1
  apply cfcG_congr
  intro x hx
  rcases eq_or_lt_of_le hx with h0 | hpos
  · subst h0; simp
  · have hs : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx
    have hs0 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp
    linarith [hs]

lemma Gi_G_Gi (r : ℕ) (v : Hil (Equiv.Perm (Fin N))) :
    GramInv N r (Gram N r (GramInv N r v)) = GramInv N r v := by
  unfold GramInv
  rw [Gram_eq_cfc r, cfcG_comp, cfcG_comp]
  congr 1
  congr 1
  funext x
  by_cases hx : x = 0
  · simp [hx]
  · field_simp

end W31P

namespace W31P

variable {N : ℕ}

lemma addPair_apply {f : PartialPerm N} {x y : Fin N} (hx : NotInDom f x) (hy : NotInIm f y)
    (u : Fin N) : addPair f x y u = if u = x then some y else f u := by
  unfold addPair
  rw [dif_pos ⟨hx, hy⟩]
  rfl

lemma size_addPair {h : PartialPerm N} {x y : Fin N} (hx : NotInDom h x) (hy : NotInIm h y) :
    size (addPair h x y) = size h + 1 := by
  unfold size
  have : (Finset.univ.filter fun u => ¬ NotInDom (addPair h x y) u) =
      insert x (Finset.univ.filter fun u => ¬ NotInDom h u) := by
    ext u
    rw [Finset.mem_insert, mem_domF, mem_domF, addPair_apply hx hy]
    by_cases hu : u = x
    · simp [hu]
    · simp [hu]
  rw [this, Finset.card_insert_of_notMem]
  rw [mem_domF]; unfold NotInDom at hx; simp [hx]

lemma ProjLevel_Hle_succ {r : ℕ} {u : Hil (Equiv.Perm (Fin N))} (hu : u ∈ Hle N r) :
    ProjLevel N (r + 1) u = 0 := by
  unfold ProjLevel
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.zero_mem _)
  intro w hw
  rw [sub_zero]
  have := (Submodule.mem_orthogonal' _ _).mp hw.2 u hu
  rw [inner_eq_zero_symm]; exact this

lemma ext_addPair_iff {h : PartialPerm N} {u b : Fin N} (hu : NotInDom h u) (hb : NotInIm h b)
    (φ : Equiv.Perm (Fin N)) :
    (∀ x y, addPair h u b x = some y → φ x = y) ↔ ((∀ x y, h x = some y → φ x = y) ∧ φ u = b) := by
  constructor
  · intro H
    refine ⟨fun x y hxy => H x y ?_, H u b ?_⟩
    · rw [addPair_apply hu hb]
      have : x ≠ u := by
        intro e; subst e; unfold NotInDom at hu; rw [hu] at hxy; simp at hxy
      rw [if_neg this]; exact hxy
    · rw [addPair_apply hu hb, if_pos rfl]
  · rintro ⟨H1, H2⟩ x y hxy
    rw [addPair_apply hu hb] at hxy
    split_ifs at hxy with hx
    · subst hx
      have : b = y := Option.some_injective _ hxy
      rw [← this]; exact H2
    · exact H1 x y hxy

lemma coef_ne (k : ℕ) : Real.sqrt (k.factorial : ℝ) ≠ 0 :=
  (Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos _)).ne'

lemma sum_completion_addPair_im {h : PartialPerm N} {u : Fin N} (hu : NotInDom h u) :
    ∑ b ∈ freeIm h, completion (addPair h u b) =
      (((Real.sqrt ((N - (size h + 1)).factorial : ℝ))⁻¹ *
        Real.sqrt ((N - size h).factorial : ℝ) : ℝ) : ℂ) • completion h := by
  ext φ
  rw [sum_apply', PiLp.smul_apply, completion_apply h, smul_eq_mul]
  have hterm : ∀ b ∈ freeIm h, completion (addPair h u b) φ =
      ((Real.sqrt ((N - (size h + 1)).factorial : ℝ))⁻¹ : ℂ) *
        (if (∀ x y, h x = some y → φ x = y) ∧ φ u = b then 1 else 0) := by
    intro b hb
    have hb' : NotInIm h b := by simpa [freeIm] using hb
    rw [completion_apply, size_addPair hu hb']
    congr 1
    exact ite_iff_eq (ext_addPair_iff hu hb' φ) 1 0
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  by_cases hφ : ∀ x y, h x = some y → φ x = y
  · have hmem : φ u ∈ freeIm h := by
      simp only [freeIm, Finset.mem_filter, Finset.mem_univ, true_and]
      unfold NotInIm
      by_contra hne
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hne
      have hx' := (PEquiv.eq_some_iff h).mp hx
      have hxu : x = u := φ.injective (hφ x (φ u) hx')
      subst hxu
      unfold NotInDom at hu; rw [hu] at hx'; simp at hx'
    rw [Finset.sum_eq_single (φ u)]
    · rw [if_pos ⟨hφ, rfl⟩, if_pos hφ]
      have h1 := coef_ne (N - size h)
      have h1' : ((Real.sqrt ((N - size h).factorial : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1
      have h2' : ((Real.sqrt ((N - (size h + 1)).factorial : ℝ) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast coef_ne (N - (size h + 1))
      push_cast
      field_simp
    · intro b _ hb; rw [if_neg]; rintro ⟨_, e⟩; exact hb e.symm
    · intro h'; exact absurd hmem h'
  · rw [Finset.sum_eq_zero, if_neg hφ]
    · simp
    · intro b _; rw [if_neg]; rintro ⟨e, _⟩; exact hφ e

lemma sum_completion_addPair_dom {h : PartialPerm N} {b : Fin N} (hb : NotInIm h b) :
    ∑ u ∈ freeDom h, completion (addPair h u b) =
      (((Real.sqrt ((N - (size h + 1)).factorial : ℝ))⁻¹ *
        Real.sqrt ((N - size h).factorial : ℝ) : ℝ) : ℂ) • completion h := by
  ext φ
  rw [sum_apply', PiLp.smul_apply, completion_apply h, smul_eq_mul]
  have hterm : ∀ u ∈ freeDom h, completion (addPair h u b) φ =
      ((Real.sqrt ((N - (size h + 1)).factorial : ℝ))⁻¹ : ℂ) *
        (if (∀ x y, h x = some y → φ x = y) ∧ φ u = b then 1 else 0) := by
    intro u hu
    have hu' : NotInDom h u := by simpa [freeDom] using hu
    rw [completion_apply, size_addPair hu' hb]
    congr 1
    exact ite_iff_eq (ext_addPair_iff hu' hb φ) 1 0
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  by_cases hφ : ∀ x y, h x = some y → φ x = y
  · have hmem : φ.symm b ∈ freeDom h := by
      simp only [freeDom, Finset.mem_filter, Finset.mem_univ, true_and]
      unfold NotInDom
      by_contra hne
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hne
      have := hφ _ y hy
      simp only [Equiv.apply_symm_apply] at this
      subst this
      unfold NotInIm at hb
      have := (PEquiv.eq_some_iff h).mpr hy
      rw [hb] at this; simp at this
    rw [Finset.sum_eq_single (φ.symm b)]
    · rw [if_pos ⟨hφ, by simp⟩, if_pos hφ]
      have h1 := coef_ne (N - size h)
      have h1' : ((Real.sqrt ((N - size h).factorial : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1
      have h2' : ((Real.sqrt ((N - (size h + 1)).factorial : ℝ) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast coef_ne (N - (size h + 1))
      push_cast
      field_simp
    · intro u _ hu; rw [if_neg]; rintro ⟨_, e⟩; apply hu; rw [← e]; simp
    · intro h'; exact absurd hmem h'
  · rw [Finset.sum_eq_zero, if_neg hφ]
    · simp
    · intro u _; rw [if_neg]; rintro ⟨e, _⟩; exact hφ e

lemma Kr_coord {r : ℕ} {w : Hil (Equiv.Perm (Fin N))} (f : PartialPerm N) (hf : size f = r) :
    ContinuousLinearMap.adjoint (Gam N r) w f = inner ℂ (ProjLevel N r (completion f)) w := by
  rw [← inner_ket_left, ContinuousLinearMap.adjoint_inner_right]
  unfold Gam
  rw [ContinuousLinearMap.comp_apply, synth_ket, if_pos hf]

end W31P

namespace W31P

variable {N : ℕ}

lemma adjoint_cfcG (r : ℕ) (f : ℝ → ℝ) :
    ContinuousLinearMap.adjoint (cfc f (Gram N r)) = cfc f (Gram N r) := by
  have h : IsSelfAdjoint (cfc f (Gram N r)) := IsSelfAdjoint.cfc
  rw [← ContinuousLinearMap.star_eq_adjoint, h.star_eq]

lemma synth_adjGam (r : ℕ) (v : Hil (Equiv.Perm (Fin N))) :
    synth N r (ContinuousLinearMap.adjoint (Gam N r) v) = Gram N r v := by
  rw [adjGam_eq, synth_adjSynth, Gram_apply]

lemma Gam_adjGam (r : ℕ) (v : Hil (Equiv.Perm (Fin N))) :
    Gam N r (ContinuousLinearMap.adjoint (Gam N r) v) = Gram N r v := rfl

lemma Gam_mem (r : ℕ) (v : Hil (PartialPerm N)) : Gam N r v ∈ Hlevel N r := by
  unfold Gam; exact ProjLevel_mem r _

lemma ProjK_eq (r : ℕ) (v : Hil (PartialPerm N)) :
    ProjK N r v = ContinuousLinearMap.adjoint (Gam N r) (GramInv N r (Gam N r v)) := by
  unfold ProjK
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact LinearMap.mem_range.mpr ⟨GramInv N r (Gam N r v), rfl⟩
  intro w hw
  obtain ⟨u, rfl⟩ := hw
  show inner ℂ _ (ContinuousLinearMap.adjoint (Gam N r) u) = 0
  rw [ContinuousLinearMap.adjoint_inner_right, map_sub, Gam_adjGam, G_Gi,
    ProjLevel_of_mem (Gam_mem r v), sub_self, inner_zero_left]

lemma part1 (r : ℕ) : ∀ ψ ∈ Hlevel N r, Gam N r (Vr N r ψ) = ψ := by
  intro ψ hψ
  unfold Vr
  rw [ContinuousLinearMap.comp_apply, Gam_adjGam, G_Gi, ProjLevel_of_mem hψ]

lemma part2 (r : ℕ) :
    (ContinuousLinearMap.adjoint (Vr N r)).comp (Vr N r) = GramInv N r := by
  ext1 v
  unfold Vr
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  unfold GramInv
  rw [adjoint_cfcG]
  simp only [ContinuousLinearMap.comp_apply]
  rw [Gam_adjGam]
  exact Gi_G_Gi r v

lemma part4 (r : ℕ) :
    (ContinuousLinearMap.adjoint (Vtr N r)).comp (Vtr N r) = ProjLevel N r := by
  ext1 v
  unfold Vtr
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  unfold GramInvSqrt
  rw [adjoint_cfcG]
  simp only [ContinuousLinearMap.comp_apply]
  rw [Gam_adjGam]
  exact Gis_G_Gis r v

lemma part5 (r : ℕ) :
    (Vtr N r).comp (ContinuousLinearMap.adjoint (Vtr N r)) = ProjK N r := by
  ext1 v
  unfold Vtr
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  unfold GramInvSqrt
  rw [adjoint_cfcG]
  simp only [ContinuousLinearMap.comp_apply]
  rw [ProjK_eq]
  congr 1
  exact Gis_Gis r _

lemma part6 (r : ℕ) : (synth N r).comp (Vtr N r) = GramSqrt N r := by
  ext1 v
  unfold Vtr
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, synth_adjGam]
  exact G_Gis r v

lemma part7 (r : ℕ) : ∀ a ∈ Kr N r,
    (∀ h : PartialPerm N, size h + 1 = r → ∀ u, NotInDom h u →
      ∑ b ∈ freeIm h, a (addPair h u b) = 0) ∧
    (∀ h : PartialPerm N, size h + 1 = r → ∀ b, NotInIm h b →
      ∑ u ∈ freeDom h, a (addPair h u b) = 0) ∧
    synth N r a = Gam N r a ∧ Gam N r a ∈ Hlevel N r := by
  intro a ha
  obtain ⟨w, rfl⟩ := ha
  refine ⟨?_, ?_, ?_, Gam_mem r _⟩
  · intro h hs u hu
    show ∑ b ∈ freeIm h, ContinuousLinearMap.adjoint (Gam N r) w (addPair h u b) = 0
    have e : ∀ b ∈ freeIm h, ContinuousLinearMap.adjoint (Gam N r) w (addPair h u b) =
        inner ℂ (ProjLevel N r (completion (addPair h u b))) w := by
      intro b hb
      have hb' : NotInIm h b := by simpa [freeIm] using hb
      exact Kr_coord _ (by rw [size_addPair hu hb']; exact hs)
    rw [Finset.sum_congr rfl e, ← sum_inner, ← map_sum, sum_completion_addPair_im hu, map_smul,
      ← hs, ProjLevel_Hle_succ (Submodule.subset_span ⟨h, le_rfl, rfl⟩), smul_zero,
      inner_zero_left]
  · intro h hs b hb
    show ∑ u ∈ freeDom h, ContinuousLinearMap.adjoint (Gam N r) w (addPair h u b) = 0
    have e : ∀ u ∈ freeDom h, ContinuousLinearMap.adjoint (Gam N r) w (addPair h u b) =
        inner ℂ (ProjLevel N r (completion (addPair h u b))) w := by
      intro u hu
      have hu' : NotInDom h u := by simpa [freeDom] using hu
      exact Kr_coord _ (by rw [size_addPair hu' hb]; exact hs)
    rw [Finset.sum_congr rfl e, ← sum_inner, ← map_sum, sum_completion_addPair_dom hb, map_smul,
      ← hs, ProjLevel_Hle_succ (Submodule.subset_span ⟨h, le_rfl, rfl⟩), smul_zero,
      inner_zero_left]
  · show synth N r (ContinuousLinearMap.adjoint (Gam N r) w) =
      Gam N r (ContinuousLinearMap.adjoint (Gam N r) w)
    rw [synth_adjGam, Gam_adjGam]

lemma part8 (r : ℕ) : ∀ ψ ∈ Hlevel N r, synth N r (Vr N r ψ) = ψ := by
  intro ψ hψ
  unfold Vr
  rw [ContinuousLinearMap.comp_apply, synth_adjGam, G_Gi, ProjLevel_of_mem hψ]

lemma part9 (r : ℕ) : ProjK N r = (Vr N r).comp (Gam N r) := by
  ext1 v
  rw [ProjK_eq]
  rfl

lemma ketBra_self_isPositive (u : Hil (Equiv.Perm (Fin N))) : (ketBra u u).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff']
  refine ⟨?_, fun x => ?_⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_iff', adjoint_ketBra]
  · rw [ketBra_apply, inner_smul_left, ← Complex.normSq_eq_conj_mul_self]
    exact_mod_cast Complex.normSq_nonneg _

lemma part10 (r : ℕ) : ∀ f ∈ levelSet N r,
    ((GramInvSqrt N r).comp ((ProjLevel N r).comp
      ((ketBra (completion f) (completion f)).comp
        ((ProjLevel N r).comp (GramInvSqrt N r))))).IsPositive := by
  intro f _
  have h := (ketBra_self_isPositive (completion f)).conj_adjoint ((GramInvSqrt N r).comp (ProjLevel N r))
  rw [ContinuousLinearMap.adjoint_comp, adjoint_ProjLevel] at h
  unfold GramInvSqrt at h ⊢
  rw [adjoint_cfcG] at h
  exact h

lemma part11 (r : ℕ) :
    (∑ f ∈ levelSet N r,
      (GramInvSqrt N r).comp ((ProjLevel N r).comp
        ((ketBra (completion f) (completion f)).comp
          ((ProjLevel N r).comp (GramInvSqrt N r))))) = ProjLevel N r := by
  ext1 v
  rw [ContinuousLinearMap.sum_apply]
  simp only [ContinuousLinearMap.comp_apply]
  rw [← map_sum, ← map_sum]
  have e : ∑ f ∈ levelSet N r, ketBra (completion f) (completion f) (ProjLevel N r (GramInvSqrt N r v)) =
      Fr N r (ProjLevel N r (GramInvSqrt N r v)) := by
    unfold Fr; rw [ContinuousLinearMap.sum_apply]
  rw [e, ← Gram_apply, ProjLevel_of_mem (Gram_mem r _), Gis_G_Gis]

lemma part12 (r : ℕ) : ∀ f ∈ levelSet N r, ∀ ψ ∈ Hlevel N r,
    Vtr N r ψ f = inner ℂ (GramInvSqrt N r (ProjLevel N r (completion f))) ψ := by
  intro f hf ψ _
  have hf' : size f = r := by simpa [levelSet] using hf
  unfold Vtr
  rw [ContinuousLinearMap.comp_apply, Kr_coord f hf']
  unfold GramInvSqrt
  rw [cfcG_sa]

end W31P

namespace W31P

lemma pp0_eq_bot (f : PartialPerm 0) : f = ⊥ := by
  ext x; exact Fin.elim0 x

lemma perm0_eq (φ ψ : Equiv.Perm (Fin 0)) : φ = ψ := by
  ext x; exact Fin.elim0 x

lemma completion_bot0 (φ : Equiv.Perm (Fin 0)) : completion (⊥ : PartialPerm 0) = ket φ := by
  ext ψ
  rw [completion_apply, ket_apply, if_pos (perm0_eq ψ φ)]
  rw [if_pos (fun x => Fin.elim0 x)]
  simp

lemma vec0_eq (v : Hil (Equiv.Perm (Fin 0))) (φ : Equiv.Perm (Fin 0)) : v = v φ • ket φ := by
  ext ψ
  rw [PiLp.smul_apply, ket_apply, if_pos (perm0_eq ψ φ), smul_eq_mul, mul_one, perm0_eq ψ φ]

lemma ProjLevel00 (v : Hil (Equiv.Perm (Fin 0))) : ProjLevel 0 0 v = v := by
  apply ProjLevel_of_mem
  rw [vec0_eq v 1]
  refine Submodule.smul_mem _ _ ?_
  rw [← completion_bot0 1]
  exact Submodule.subset_span ⟨⊥, by rw [(size_eq_zero_iff _).mpr rfl], rfl⟩

lemma Gram00 (v : Hil (Equiv.Perm (Fin 0))) : Gram 0 0 v = v := by
  rw [Gram_apply, ProjLevel00]
  unfold Fr
  rw [ContinuousLinearMap.sum_apply, Finset.sum_eq_single ⊥]
  · rw [ketBra_apply, completion_bot0 1, inner_ket_left]
    exact (vec0_eq v 1).symm
  · intro b _ hb; exact absurd (pp0_eq_bot b) hb
  · intro h; exact absurd (by simp [levelSet, (size_eq_zero_iff _).mpr rfl]) h

variable {N : ℕ}

lemma part3 (r : ℕ) : ‖Vr N r‖ ≤ 1 := by
  rcases Nat.lt_or_ge r N with hr | hr
  · have h9 := lemma_4_9 (N := N) (r := r) hr
    have hGi : ‖GramInv N r‖ ≤ 1 := by
      rw [h9.2.2.2.2.2.2.1]; exact h9.2.2.2.2.2.2.2.1
    have h := ContinuousLinearMap.norm_adjoint_comp_self (Vr N r)
    rw [part2] at h
    nlinarith [norm_nonneg (Vr N r)]
  · rcases Nat.eq_zero_or_pos N with hN0 | hNpos
    · subst hN0
      rcases Nat.eq_zero_or_pos r with hr0 | hrpos
      · subst hr0
        have hGi : ∀ v, GramInv 0 0 v = v := by
          intro v
          have := G_Gi 0 v
          rwa [Gram00, ProjLevel00] at this
        apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => ?_)
        have h := congrArg (fun L => inner ℂ v (L v)) (part2 (N := 0) 0)
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
          hGi] at h
        rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
        have h' : ‖Vr 0 0 v‖ ^ 2 = ‖v‖ ^ 2 := by exact_mod_cast h
        have := sqrt_eq_of_sq (norm_nonneg _) (norm_nonneg _) h'
        rw [this, one_mul]
      · have hz : ∀ v, Vr 0 r v = 0 := by
          intro v
          unfold Vr
          rw [ContinuousLinearMap.comp_apply, adjGam_eq, adjSynth_apply]
          apply Finset.sum_eq_zero
          intro g hg
          have : size g = r := by simpa [levelSet] using hg
          rw [(size_eq_zero_iff g).mpr (pp0_eq_bot g)] at this
          omega
        apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => ?_)
        rw [hz, norm_zero]; positivity
    · have hb := Hlevel_bot (N := N) hr hNpos
      have hz : ∀ v, Vr N r v = 0 := by
        intro v
        unfold Vr
        rw [ContinuousLinearMap.comp_apply, adjGam_eq]
        have hmem : ProjLevel N r (GramInv N r v) ∈ Hlevel N r := ProjLevel_mem r _
        rw [hb] at hmem
        rw [(Submodule.mem_bot ℂ).mp hmem, map_zero]
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => ?_)
      rw [hz, norm_zero]; positivity

end W31P

theorem solution {N r : ℕ} :
    (∀ ψ ∈ Hlevel N r, Gam N r (Vr N r ψ) = ψ) ∧
    (ContinuousLinearMap.adjoint (Vr N r)).comp (Vr N r) = GramInv N r ∧
    ‖Vr N r‖ ≤ 1 ∧
    (ContinuousLinearMap.adjoint (Vtr N r)).comp (Vtr N r) = ProjLevel N r ∧
    (Vtr N r).comp (ContinuousLinearMap.adjoint (Vtr N r)) = ProjK N r ∧
    (synth N r).comp (Vtr N r) = GramSqrt N r ∧
    (∀ a ∈ Kr N r,
      (∀ h : PartialPerm N, size h + 1 = r → ∀ u, NotInDom h u →
        ∑ b ∈ freeIm h, a (addPair h u b) = 0) ∧
      (∀ h : PartialPerm N, size h + 1 = r → ∀ b, NotInIm h b →
        ∑ u ∈ freeDom h, a (addPair h u b) = 0) ∧
      synth N r a = Gam N r a ∧ Gam N r a ∈ Hlevel N r) ∧
    (∀ ψ ∈ Hlevel N r, synth N r (Vr N r ψ) = ψ) ∧
    ProjK N r = (Vr N r).comp (Gam N r) ∧
    (∀ f ∈ levelSet N r,
      ((GramInvSqrt N r).comp ((ProjLevel N r).comp
        ((ketBra (completion f) (completion f)).comp
          ((ProjLevel N r).comp (GramInvSqrt N r))))).IsPositive) ∧
    (∑ f ∈ levelSet N r,
      (GramInvSqrt N r).comp ((ProjLevel N r).comp
        ((ketBra (completion f) (completion f)).comp
          ((ProjLevel N r).comp (GramInvSqrt N r))))) = ProjLevel N r ∧
    (∀ f ∈ levelSet N r, ∀ ψ ∈ Hlevel N r,
      Vtr N r ψ f = inner ℂ (GramInvSqrt N r (ProjLevel N r (completion f))) ψ) :=
  ⟨W31P.part1 r, W31P.part2 r, W31P.part3 r, W31P.part4 r, W31P.part5 r, W31P.part6 r,
    W31P.part7 r, W31P.part8 r, W31P.part9 r, W31P.part10 r, W31P.part11 r, W31P.part12 r⟩
