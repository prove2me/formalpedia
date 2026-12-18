-- Prove2me | solution 1 for ChoiAlmostIID.proposition_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:53:38.904415+00:00
-- url     : https://prove2.me/submissions/35dc5450-af99-4ac4-88f4-e2359d1448f7

import Mathlib
import Definitions.hex_a5.hex_2e.Def_ChoiAlmostIID_Wasserstein
import Definitions.hex_49.hex_c3.Def_ChoiAlmostIID_AlmostIID
import Theorems.hex_9d.hex_f6.Thm_ChoiAlmostIID_proposition_1
import Theorems.hex_11.hex_8a.Thm_ScalablePassiveQRAM_Device_trace_norm_toolkit

open Matrix Filter Topology
open scoped ComplexOrder ENNReal

open ChoiAlmostIID

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option autoImplicit false

namespace P3

variable {c : Type} [Fintype c] [DecidableEq c] {n : ℕ}

/-- `z` and `z'` agree on the sites of `S`. -/
def agree (S : Finset (Fin n)) (z z' : Fin n → c) : Prop := ∀ i ∈ S, z i = z' i

instance (S : Finset (Fin n)) (z z' : Fin n → c) : Decidable (agree S z z') := by
  unfold agree; infer_instance

@[simp] lemma star_ite_zero' {P : Prop} [Decidable P] (x : ℂ) :
    star (if P then x else 0) = if P then star x else 0 := by
  split_ifs <;> simp

/-- `f` depends only on the coordinates in `S`. -/
def DepOn (S : Finset (Fin n)) (f : (Fin n → c) → ℂ) : Prop :=
  ∀ z z', agree S z z' → f z = f z'

/-- `u` on `S`, `z` off `S`. -/
def mix (S : Finset (Fin n)) (u z : Fin n → c) : Fin n → c := fun i => if i ∈ S then u i else z i

lemma agree_comm {S : Finset (Fin n)} {z z' : Fin n → c} (h : agree S z z') : agree S z' z :=
  fun i hi => (h i hi).symm

lemma sum_split_aux (S : Finset (Fin n)) (F : (Fin n → c) → ℂ) :
    ∑ u, F u = ∑ v : ({i // i ∈ S} → c), ∑ w : ({i // i ∉ S} → c),
      F ((Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun _ => c)).symm (v, w)) := by
  rw [← Fintype.sum_prod_type']
  exact (Equiv.sum_comp (Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun _ => c)).symm F).symm

lemma pe_symm_mem (S : Finset (Fin n)) (v : {i // i ∈ S} → c) (w : {i // i ∉ S} → c) (i : Fin n)
    (hi : i ∈ S) :
    (Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun _ => c)).symm (v, w) i = v ⟨i, hi⟩ := by
  simp [Equiv.piEquivPiSubtypeProd, hi]

lemma pe_symm_nmem (S : Finset (Fin n)) (v : {i // i ∈ S} → c) (w : {i // i ∉ S} → c) (i : Fin n)
    (hi : i ∉ S) :
    (Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun _ => c)).symm (v, w) i = w ⟨i, hi⟩ := by
  simp [Equiv.piEquivPiSubtypeProd, hi]

lemma card_split (S : Finset (Fin n)) :
    (Fintype.card ({i // i ∈ S} → c) : ℂ) * (Fintype.card ({i // i ∉ S} → c) : ℂ) =
      (Fintype.card c : ℂ) ^ n := by
  have := Fintype.card_congr (Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun _ => c))
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at this
  exact_mod_cast this.symm

/-- Fubini for functions of complementary sets of coordinates. -/
lemma sum_split (S : Finset (Fin n)) (f g : (Fin n → c) → ℂ) (hf : DepOn S f)
    (hg : DepOn Sᶜ g) :
    (Fintype.card c : ℂ) ^ n * ∑ u, f u * g u = (∑ u, f u) * (∑ u, g u) := by
  classical
  set e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun _ => c) with he
  have hf' : ∀ v w w', f (e.symm (v, w)) = f (e.symm (v, w')) := fun v w w' =>
    hf _ _ (fun i hi => by rw [pe_symm_mem S v w i hi, pe_symm_mem S v w' i hi])
  have hg' : ∀ v v' w, g (e.symm (v, w)) = g (e.symm (v', w)) := fun v v' w =>
    hg _ _ (fun i hi => by
      rw [Finset.mem_compl] at hi
      rw [pe_symm_nmem S v w i hi, pe_symm_nmem S v' w i hi])
  rw [sum_split_aux S (fun u => f u * g u), sum_split_aux S f, sum_split_aux S g, ← card_split S]
  rw [Finset.sum_mul_sum]
  have key : ∀ v v' : {i // i ∈ S} → c,
      (∑ w : {i // i ∉ S} → c, f (e.symm (v, w))) * (∑ w : {i // i ∉ S} → c, g (e.symm (v', w))) =
      (Fintype.card ({i // i ∉ S} → c) : ℂ) * ∑ w, f (e.symm (v, w)) * g (e.symm (v, w)) := by
    intro v v'
    rw [Finset.sum_mul_sum]
    have : ∀ w w' : {i // i ∉ S} → c, f (e.symm (v, w)) * g (e.symm (v', w')) =
        f (e.symm (v, w')) * g (e.symm (v, w')) := by
      intro w w'; rw [hf' v w w', hg' v' v w']
    simp only [this]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun v' _ => key v v']
  rw [Finset.sum_congr rfl fun v _ => (Finset.sum_const _).trans (by rw [Finset.card_univ, nsmul_eq_mul])]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  ring

lemma depOn_mono {S T : Finset (Fin n)} {f : (Fin n → c) → ℂ} (hf : DepOn S f) (hST : S ⊆ T) :
    DepOn T f := fun z z' h => hf z z' (fun i hi => h i (hST hi))

lemma depOn_prod {T : Finset (Fin n)} {ι : Type} (B : Finset ι) (f : ι → (Fin n → c) → ℂ)
    (hf : ∀ k ∈ B, DepOn T (f k)) : DepOn T (fun u => ∏ k ∈ B, f k u) := by
  intro z z' h
  exact Finset.prod_congr rfl fun k hk => hf k hk z z' h

lemma depOn_mul {T : Finset (Fin n)} {f g : (Fin n → c) → ℂ} (hf : DepOn T f) (hg : DepOn T g) :
    DepOn T (fun u => f u * g u) := fun z z' h => by
  show f z * g z = f z' * g z'
  rw [hf z z' h, hg z z' h]

/-- Multi-block Fubini over pairwise disjoint blocks. -/
lemma sum_prod_blocks {M : ℕ} (blk : Fin M → Finset (Fin n))
    (hdisj : ∀ k k', k ≠ k' → Disjoint (blk k) (blk k'))
    (f : Fin M → (Fin n → c) → ℂ) (hf : ∀ k, DepOn (blk k) (f k)) (B : Finset (Fin M)) :
    (Fintype.card c : ℂ) ^ (n * B.card) * ∑ u, ∏ k ∈ B, f k u =
      (Fintype.card c : ℂ) ^ n * ∏ k ∈ B, ∑ u, f k u := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    simp [Finset.card_univ, Fintype.card_fun]
  | insert k B hk ih =>
    rw [Finset.card_insert_of_notMem hk, Finset.prod_insert hk]
    simp only [Finset.prod_insert hk]
    have hB : DepOn (blk k)ᶜ (fun u => ∏ k' ∈ B, f k' u) := by
      refine depOn_prod B f fun k' hk' => depOn_mono (hf k') ?_
      intro i hi
      rw [Finset.mem_compl]
      intro hik
      have hne : k' ≠ k := fun h => hk (h ▸ hk')
      exact Finset.disjoint_left.mp (hdisj k' k hne) hi hik
    have hs := sum_split (blk k) (f k) (fun u => ∏ k' ∈ B, f k' u) (hf k) hB
    calc (Fintype.card c : ℂ) ^ (n * (B.card + 1)) * ∑ u, f k u * ∏ k' ∈ B, f k' u
        = (Fintype.card c : ℂ) ^ (n * B.card) *
            ((Fintype.card c : ℂ) ^ n * ∑ u, f k u * ∏ k' ∈ B, f k' u) := by ring
      _ = (Fintype.card c : ℂ) ^ (n * B.card) * ((∑ u, f k u) * ∑ u, ∏ k' ∈ B, f k' u) := by
          rw [hs]
      _ = (∑ u, f k u) * ((Fintype.card c : ℂ) ^ (n * B.card) * ∑ u, ∏ k' ∈ B, f k' u) := by ring
      _ = (∑ u, f k u) * ((Fintype.card c : ℂ) ^ n * ∏ k' ∈ B, ∑ u, f k' u) := by rw [ih]
      _ = (Fintype.card c : ℂ) ^ n * ((∑ u, f k u) * ∏ k' ∈ B, ∑ u, f k' u) := by ring

/-- Counting configurations that agree with `z` on `S`. -/
lemma sum_agree (S : Finset (Fin n)) (z : Fin n → c) :
    (Fintype.card c : ℂ) ^ S.card * ∑ u, (if agree S z u then (1:ℂ) else 0) =
      (Fintype.card c : ℂ) ^ n := by
  classical
  rw [sum_split_aux S]
  have h1 : ∀ v : {i // i ∈ S} → c, ∀ w : {i // i ∉ S} → c,
      (if agree S z ((Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun _ => c)).symm (v, w))
        then (1:ℂ) else 0) = if v = (fun i => z i.1) then 1 else 0 := by
    intro v w
    by_cases hv : v = (fun i => z i.1)
    · rw [if_pos hv, if_pos]
      intro i hi
      rw [pe_symm_mem S v w i hi, hv]
    · rw [if_neg hv, if_neg]
      intro h
      apply hv
      funext i
      rw [h i.1 i.2, pe_symm_mem S v w i.1 i.2]
  simp only [h1]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  have hcS : (Fintype.card ({i // i ∈ S} → c) : ℂ) = (Fintype.card c : ℂ) ^ S.card := by
    rw [Fintype.card_fun]; push_cast; congr 1; simp
  rw [← card_split S, hcS]

/-! ## Replacement channels -/

/-- Number of configurations of the sites outside `S`. -/
noncomputable def cSc (c : Type) [Fintype c] (S : Finset (Fin n)) : ℂ :=
  (Fintype.card ({i // i ∉ S} → c) : ℂ)

/-- Number of configurations of the sites in `S`. -/
noncomputable def cS (c : Type) [Fintype c] (S : Finset (Fin n)) : ℂ :=
  (Fintype.card ({i // i ∈ S} → c) : ℂ)

lemma cS_mul_cSc (S : Finset (Fin n)) : cS c S * cSc c S = (Fintype.card c : ℂ) ^ n :=
  card_split S

lemma cSc_ne_zero [Nonempty c] (S : Finset (Fin n)) : cSc c S ≠ 0 := by
  unfold cSc; exact_mod_cast Fintype.card_ne_zero

lemma cS_ne_zero [Nonempty c] (S : Finset (Fin n)) : cS c S ≠ 0 := by
  unfold cS; exact_mod_cast Fintype.card_ne_zero

lemma cSc_eq (S : Finset (Fin n)) : cSc c S = (Fintype.card c : ℂ) ^ (n - S.card) := by
  unfold cSc
  rw [Fintype.card_fun]; push_cast; congr 1
  rw [Fintype.card_subtype_compl, Fintype.card_fin]
  simp

/-- `#{u | agree S w u}` is the number of configurations off `S`. -/
lemma count_agree (S : Finset (Fin n)) (w : Fin n → c) :
    ∑ u, (if agree S w u then (1:ℂ) else 0) = cSc c S := by
  classical
  rw [sum_split_aux S]
  have h1 : ∀ v : {i // i ∈ S} → c, ∀ w' : {i // i ∉ S} → c,
      (if agree S w ((Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun _ => c)).symm (v, w'))
        then (1:ℂ) else 0) = if v = (fun i => w i.1) then 1 else 0 := by
    intro v w'
    by_cases hv : v = (fun i => w i.1)
    · rw [if_pos hv, if_pos]
      intro i hi
      rw [pe_symm_mem S v w' i hi, hv]
    · rw [if_neg hv, if_neg]
      intro h
      apply hv
      funext i
      rw [h i.1 i.2, pe_symm_mem S v w' i.1 i.2]
  simp only [h1]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  rfl

/-- `#{z | agree Sᶜ w z}` is the number of configurations on `S`. -/
lemma count_agree_compl (S : Finset (Fin n)) (w : Fin n → c) :
    ∑ u, (if agree Sᶜ w u then (1:ℂ) else 0) = cS c S := by
  classical
  rw [count_agree Sᶜ w]
  unfold cSc cS
  congr 1
  refine Fintype.card_congr ?_
  exact Equiv.arrowCongr (Equiv.subtypeEquivRight (fun i => by simp)) (Equiv.refl c)

lemma mix_eq_iff (S : Finset (Fin n)) (u z w : Fin n → c) :
    (w = mix S u z) ↔ (agree S w u ∧ agree Sᶜ w z) := by
  constructor
  · rintro rfl
    exact ⟨fun i hi => by simp [mix, hi], fun i hi => by
      rw [Finset.mem_compl] at hi; simp [mix, hi]⟩
  · rintro ⟨h1, h2⟩
    funext i
    by_cases hi : i ∈ S
    · simp [mix, hi, h1 i hi]
    · simp [mix, hi, h2 i (Finset.mem_compl.mpr hi)]

/-- Replace the sites of `S` by the state `σ = Σ_l |s_l⟩⟨s_l|` (each `s_l` living on `S`). -/
noncomputable def Rep (S : Finset (Fin n)) {ι : Type} [Fintype ι] (s : ι → (Fin n → c) → ℂ)
    (X : Matrix (Fin n → c) (Fin n → c) ℂ) : Matrix (Fin n → c) (Fin n → c) ℂ :=
  Matrix.of fun z z' => (∑ l, s l z * star (s l z')) * (cSc c S)⁻¹ *
    ∑ u, X (mix S u z) (mix S u z')

/-- Unit trace of `σ` on `S`. -/
def UnitOn (S : Finset (Fin n)) {ι : Type} [Fintype ι] (s : ι → (Fin n → c) → ℂ) : Prop :=
  ∑ u, ∑ l, s l u * star (s l u) = cSc c S

lemma unit_local [Nonempty c] (S : Finset (Fin n)) {ι : Type} [Fintype ι]
    (s : ι → (Fin n → c) → ℂ) (hs : ∀ l, DepOn S (s l)) (hu : UnitOn S s) (w : Fin n → c) :
    ∑ z, (if agree Sᶜ w z then (1:ℂ) else 0) * ∑ l, s l z * star (s l z) = 1 := by
  have hdep : DepOn S (fun z => ∑ l, s l z * star (s l z)) := by
    intro z z' h
    exact Finset.sum_congr rfl fun l _ => by rw [hs l z z' h]
  have hf : DepOn Sᶜ (fun z => if agree Sᶜ w z then (1:ℂ) else 0) := by
    intro z z' h
    show (if agree Sᶜ w z then (1:ℂ) else 0) = if agree Sᶜ w z' then 1 else 0
    by_cases hz : agree Sᶜ w z
    · rw [if_pos hz, if_pos (show agree Sᶜ w z' from fun i hi => (hz i hi).trans (h i hi))]
    · rw [if_neg hz, if_neg (show ¬ agree Sᶜ w z' from
        fun h' => hz (fun i hi => (h' i hi).trans (h i hi).symm))]
  have := sum_split Sᶜ _ _ hf (by rw [compl_compl]; exact hdep)
  rw [count_agree_compl, hu, cS_mul_cSc] at this
  have hd : (Fintype.card c : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast Fintype.card_ne_zero)
  exact mul_left_cancel₀ hd (this.trans (mul_one _).symm)

/-- Replacement maps are channels. -/
lemma isCPTP_Rep [Nonempty c] (S : Finset (Fin n)) {ι : Type} [Fintype ι]
    (s : ι → (Fin n → c) → ℂ) (hs : ∀ l, DepOn S (s l)) (hu : UnitOn S s) :
    ∃ N : WildeQIT.QChannel (Fin n → c) (Fin n → c), ∀ X, Rep S s X = N.apply X := by
  classical
  set α : ℂ := ((Real.sqrt (Fintype.card ({i // i ∉ S} → c)) : ℝ) : ℂ)⁻¹ with hα
  have hαα : α * star α = (cSc c S)⁻¹ := by
    rw [hα, star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
    unfold cSc; push_cast; rfl
  let K : (Fin n → c) × ι → Matrix (Fin n → c) (Fin n → c) ℂ := fun p =>
    Matrix.of fun z w => α * s p.2 z * (if w = mix S p.1 z then 1 else 0)
  have hK : ∀ X, Rep S s X = ∑ p, K p * X * (K p)ᴴ := by
    intro X
    ext z z'
    rw [Matrix.sum_apply]
    have hc : ∀ p : (Fin n → c) × ι, (K p * X * (K p)ᴴ) z z' =
        α * s p.2 z * X (mix S p.1 z) (mix S p.1 z') * star (α * s p.2 z') := by
      intro p
      simp only [K, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, mul_ite,
        mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq,
        Finset.mem_univ, if_true, star_ite_zero', star_one, star_zero]
    simp only [hc, Rep, Matrix.of_apply, Fintype.sum_prod_type, star_mul']
    conv_lhs => rw [Finset.sum_mul, Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun l _ => ?_
    rw [← hαα]
    ring
  have hcomp : ∑ p, (K p)ᴴ * K p = 1 := by
    ext w w'
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, K, Matrix.of_apply,
      Fintype.sum_prod_type, star_mul', star_ite_zero', star_one, star_zero]
    have e1 : ∀ (u : Fin n → c) (l : ι) (z : Fin n → c),
        star α * star (s l z) * (if w = mix S u z then 1 else 0) *
          (α * s l z * (if w' = mix S u z then 1 else 0)) =
        (cSc c S)⁻¹ * (if w = w' then 1 else 0) * ((if agree S w u then 1 else 0) *
          ((if agree Sᶜ w z then 1 else 0) * (s l z * star (s l z)))) := by
      intro u l z
      rw [← hαα]
      by_cases h1 : w = mix S u z
      · have h1' := (mix_eq_iff S u z w).1 h1
        rw [if_pos h1, if_pos h1'.1, if_pos h1'.2]
        by_cases h2 : w' = mix S u z
        · rw [if_pos h2, if_pos (h1.trans h2.symm)]; ring
        · rw [if_neg h2, if_neg (fun h => h2 (h.symm.trans h1))]; ring
      · rw [if_neg h1]
        by_cases h3 : agree S w u ∧ agree Sᶜ w z
        · exact absurd ((mix_eq_iff S u z w).2 h3) h1
        · rw [not_and_or] at h3
          rcases h3 with h3 | h3
          · rw [if_neg h3]; ring
          · rw [if_neg h3]; ring
    simp only [e1]
    have hS : ∑ u, ∑ l, ∑ z, (cSc c S)⁻¹ * (if w = w' then (1:ℂ) else 0) *
        ((if agree S w u then 1 else 0) * ((if agree Sᶜ w z then 1 else 0) * (s l z * star (s l z))))
        = (cSc c S)⁻¹ * (if w = w' then (1:ℂ) else 0) * ((∑ u, (if agree S w u then (1:ℂ) else 0)) *
          (∑ z, (if agree Sᶜ w z then (1:ℂ) else 0) * ∑ l, s l z * star (s l z))) := by
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      conv_rhs => simp only [Finset.mul_sum]
      try (refine Finset.sum_congr rfl fun l _ => ?_; ring)
    rw [hS, count_agree, unit_local S s hs hu w, Matrix.one_apply]
    have hc := cSc_ne_zero (c := c) S
    split_ifs <;> field_simp
  exact ⟨{ ι := (Fin n → c) × ι, K := K, complete := hcomp }, fun X => hK X⟩

/-! ## Closed-form identities for replacement maps -/

lemma Rep_apply (S : Finset (Fin n)) {ι : Type} [Fintype ι] (s : ι → (Fin n → c) → ℂ)
    (X : Matrix (Fin n → c) (Fin n → c) ℂ) (z z' : Fin n → c) :
    Rep S s X z z' = (∑ l, s l z * star (s l z')) * (cSc c S)⁻¹ * ∑ u, X (mix S u z) (mix S u z') :=
  rfl

lemma Rep_congr (S : Finset (Fin n)) {ι κ : Type} [Fintype ι] [Fintype κ]
    (s : ι → (Fin n → c) → ℂ) (t : κ → (Fin n → c) → ℂ)
    (h : ∀ z z', ∑ l, s l z * star (s l z') = ∑ m, t m z * star (t m z'))
    (X : Matrix (Fin n → c) (Fin n → c) ℂ) : Rep S s X = Rep S t X := by
  ext z z'; rw [Rep_apply, Rep_apply, h]

lemma mix_mix_same (S : Finset (Fin n)) (u u' z : Fin n → c) :
    mix S u' (mix S u z) = mix S u' z := by
  funext i; by_cases hi : i ∈ S <;> simp [mix, hi]

lemma mix_mix_disj (S T : Finset (Fin n)) (h : Disjoint S T) (u u' z : Fin n → c) :
    mix S u' (mix T u z) = mix (S ∪ T) (mix S u' u) z := by
  funext i
  by_cases hi : i ∈ S
  · simp [mix, hi]
  · by_cases hj : i ∈ T <;> simp [mix, hi, hj]

lemma agree_mix (S T : Finset (Fin n)) (h : Disjoint S T) (u z : Fin n → c) :
    agree S (mix T u z) z := by
  intro i hi
  have : i ∉ T := Finset.disjoint_left.mp h hi
  simp [mix, this]

lemma agree_mix_self (S : Finset (Fin n)) (u z : Fin n → c) : agree S (mix S u z) u := by
  intro i hi; simp [mix, hi]

/-- Sum over pairs of configurations of a function of `mix S u' u`. -/
lemma sum_sum_mix (S : Finset (Fin n)) (F : (Fin n → c) → ℂ) :
    ∑ u, ∑ u', F (mix S u' u) = (Fintype.card c : ℂ) ^ n * ∑ y, F y := by
  let e : (Fin n → c) × (Fin n → c) ≃ (Fin n → c) × (Fin n → c) :=
    { toFun := fun p => (mix S p.2 p.1, mix S p.1 p.2)
      invFun := fun p => (mix S p.2 p.1, mix S p.1 p.2)
      left_inv := fun p => by
        ext i <;> by_cases hi : i ∈ S <;> simp [mix, hi]
      right_inv := fun p => by
        ext i <;> by_cases hi : i ∈ S <;> simp [mix, hi] }
  rw [← Fintype.sum_prod_type']
  have h1 := Fintype.sum_equiv e (fun p => F (mix S p.2 p.1)) (fun p => F p.1) (fun p => rfl)
  rw [h1, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin]
  rw [← Finset.mul_sum]
  push_cast; ring

lemma depOn_sigma {S : Finset (Fin n)} {ι : Type} [Fintype ι] {s : ι → (Fin n → c) → ℂ}
    (hs : ∀ l, DepOn S (s l)) {z1 z2 z1' z2' : Fin n → c} (h1 : agree S z1 z1')
    (h2 : agree S z2 z2') :
    ∑ l, s l z1 * star (s l z2) = ∑ l, s l z1' * star (s l z2') :=
  Finset.sum_congr rfl fun l _ => by rw [hs l _ _ h1, hs l _ _ h2]

lemma cSc_union (S T : Finset (Fin n)) (h : Disjoint S T) :
    (Fintype.card c : ℂ) ^ n * cSc c (S ∪ T) = cSc c S * cSc c T := by
  rw [cSc_eq, cSc_eq, cSc_eq, ← pow_add, ← pow_add, Finset.card_union_of_disjoint h]
  congr 1
  have h1 : S.card + T.card ≤ n := by
    rw [← Finset.card_union_of_disjoint h]
    exact (Finset.card_le_univ _).trans (by simp)
  omega

/-- Composition of replacements on disjoint sets. -/
lemma Rep_comp [Nonempty c] (S T : Finset (Fin n)) (h : Disjoint S T) {ι κ : Type} [Fintype ι]
    [Fintype κ] (s : ι → (Fin n → c) → ℂ) (t : κ → (Fin n → c) → ℂ) (hs : ∀ l, DepOn S (s l))
    (X : Matrix (Fin n → c) (Fin n → c) ℂ) :
    Rep T t (Rep S s X) = Rep (S ∪ T) (fun p : ι × κ => fun z => s p.1 z * t p.2 z) X := by
  ext z z'
  simp only [Rep_apply]
  have hσ : ∀ u, ∑ l, s l (mix T u z) * star (s l (mix T u z')) = ∑ l, s l z * star (s l z') :=
    fun u => depOn_sigma hs (agree_mix S T h u z) (agree_mix S T h u z')
  simp only [hσ, mix_mix_disj S T h]
  have hF := sum_sum_mix S (fun y => X (mix (S ∪ T) y z) (mix (S ∪ T) y z'))
  have hprod : ∑ p : ι × κ, s p.1 z * t p.2 z * star (s p.1 z' * t p.2 z') =
      (∑ l, s l z * star (s l z')) * ∑ m, t m z * star (t m z') := by
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
    rw [star_mul']; ring
  rw [hprod]
  have e2 : ∀ u, (∑ l, s l z * star (s l z')) * (cSc c S)⁻¹ *
      ∑ u', X (mix (S ∪ T) (mix S u' u) z) (mix (S ∪ T) (mix S u' u) z') =
      (∑ l, s l z * star (s l z')) * (cSc c S)⁻¹ *
      ∑ u', X (mix (S ∪ T) (mix S u' u) z) (mix (S ∪ T) (mix S u' u) z') := fun u => rfl
  rw [← Finset.mul_sum, hF]
  have hc := cSc_union (c := c) S T h
  have h1 := cSc_ne_zero (c := c) S
  have h2 := cSc_ne_zero (c := c) T
  have h3 := cSc_ne_zero (c := c) (S ∪ T)
  have h4 : (cSc c T)⁻¹ * ((cSc c S)⁻¹ * (Fintype.card c : ℂ) ^ n) = (cSc c (S ∪ T))⁻¹ := by
    field_simp
    linear_combination hc
  calc (∑ m, t m z * star (t m z')) * (cSc c T)⁻¹ *
        ((∑ l, s l z * star (s l z')) * (cSc c S)⁻¹ *
          ((Fintype.card c : ℂ) ^ n * ∑ y, X (mix (S ∪ T) y z) (mix (S ∪ T) y z')))
      = (∑ l, s l z * star (s l z')) * (∑ m, t m z * star (t m z')) *
          ((cSc c T)⁻¹ * ((cSc c S)⁻¹ * (Fintype.card c : ℂ) ^ n)) *
          ∑ y, X (mix (S ∪ T) y z) (mix (S ∪ T) y z') := by ring
    _ = _ := by rw [h4]

lemma sum_sigma_diag [Nonempty c] (S : Finset (Fin n)) {ι : Type} [Fintype ι]
    (s : ι → (Fin n → c) → ℂ) (hs : ∀ l, DepOn S (s l)) (hu : UnitOn S s) (z z' : Fin n → c) :
    ∑ u, ∑ l, s l (mix S u z) * star (s l (mix S u z')) = cSc c S := by
  have : ∀ u, ∑ l, s l (mix S u z) * star (s l (mix S u z')) = ∑ l, s l u * star (s l u) :=
    fun u => depOn_sigma hs (agree_mix_self S u z) (agree_mix_self S u z')
  simp only [this]
  exact hu

/-- Replacing twice on the same set. -/
lemma Rep_Rep_same [Nonempty c] (S : Finset (Fin n)) {ι κ : Type} [Fintype ι] [Fintype κ]
    (s : ι → (Fin n → c) → ℂ) (t : κ → (Fin n → c) → ℂ) (hs : ∀ l, DepOn S (s l))
    (hu : UnitOn S s) (X : Matrix (Fin n → c) (Fin n → c) ℂ) :
    Rep S t (Rep S s X) = Rep S t X := by
  ext z z'
  simp only [Rep_apply, mix_mix_same]
  rw [← Finset.sum_mul]
  have h1 : ∑ i, (∑ l, s l (mix S i z) * star (s l (mix S i z'))) * (cSc c S)⁻¹ = 1 := by
    rw [← Finset.sum_mul, sum_sigma_diag S s hs hu z z', mul_inv_cancel₀ (cSc_ne_zero S)]
  rw [h1, one_mul]

lemma Rep_hermitian (S : Finset (Fin n)) {ι : Type} [Fintype ι] (s : ι → (Fin n → c) → ℂ)
    (X : Matrix (Fin n → c) (Fin n → c) ℂ) (hX : X.IsHermitian) : (Rep S s X).IsHermitian := by
  ext z z'
  rw [Matrix.conjTranspose_apply, Rep_apply, Rep_apply, star_mul', star_mul', star_sum, star_sum]
  have hc : star ((cSc c S)⁻¹) = (cSc c S)⁻¹ := by
    unfold cSc; rw [star_inv₀]; simp
  rw [hc]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [star_mul', star_star, mul_comm]
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Matrix.conjTranspose_apply, hX]

/-- The maximally mixed state on `S`, as a family of vectors. -/
noncomputable def mm (c : Type) [Fintype c] [DecidableEq c] (S : Finset (Fin n)) :
    (Fin n → c) → (Fin n → c) → ℂ :=
  fun v z => ((Real.sqrt ((Fintype.card c : ℝ) ^ n) : ℝ) : ℂ)⁻¹ * (if agree S v z then 1 else 0)

lemma mm_dep (S : Finset (Fin n)) (v : Fin n → c) : DepOn S (mm c S v) := by
  intro z z' h
  unfold mm
  congr 1
  by_cases hz : agree S v z
  · rw [if_pos hz, if_pos (show agree S v z' from fun i hi => (hz i hi).trans (h i hi))]
  · rw [if_neg hz, if_neg (show ¬ agree S v z' from
      fun h' => hz (fun i hi => (h' i hi).trans (h i hi).symm))]

lemma mm_sigma (S : Finset (Fin n)) (z z' : Fin n → c) :
    ∑ v, mm c S v z * star (mm c S v z') =
      (if agree S z z' then (1:ℂ) else 0) * ((Fintype.card c : ℂ) ^ n)⁻¹ * cSc c S := by
  have hss : ((Real.sqrt ((Fintype.card c : ℝ) ^ n) : ℝ) : ℂ)⁻¹ *
      star (((Real.sqrt ((Fintype.card c : ℝ) ^ n) : ℝ) : ℂ)⁻¹) = ((Fintype.card c : ℂ) ^ n)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by positivity)]
    push_cast; rfl
  unfold mm
  have : ∀ v, ((Real.sqrt ((Fintype.card c : ℝ) ^ n) : ℝ) : ℂ)⁻¹ * (if agree S v z then (1:ℂ) else 0) *
      star (((Real.sqrt ((Fintype.card c : ℝ) ^ n) : ℝ) : ℂ)⁻¹ * (if agree S v z' then (1:ℂ) else 0)) =
      ((Fintype.card c : ℂ) ^ n)⁻¹ * ((if agree S z z' then (1:ℂ) else 0) *
        (if agree S z v then (1:ℂ) else 0)) := by
    intro v
    rw [star_mul', star_ite_zero', star_one]
    have key : (if agree S v z then (1:ℂ) else 0) * (if agree S v z' then 1 else 0) =
        (if agree S z z' then (1:ℂ) else 0) * (if agree S z v then 1 else 0) := by
      by_cases h1 : agree S v z
      · have h1' : agree S z v := agree_comm h1
        by_cases h2 : agree S v z'
        · have h3 : agree S z z' := fun i hi => (h1 i hi).symm.trans (h2 i hi)
          simp only [h1, h2, h3, h1', if_true]
        · have h3 : ¬ agree S z z' := fun h => h2 (fun i hi => (h1 i hi).trans (h i hi))
          simp only [h1, h2, h3, h1', if_true, if_false, mul_zero, zero_mul]
      · have h1' : ¬ agree S z v := fun h => h1 (agree_comm h)
        simp only [h1, h1', if_false, zero_mul, mul_zero]
    calc _ = ((Real.sqrt ((Fintype.card c : ℝ) ^ n) : ℝ) : ℂ)⁻¹ *
          star (((Real.sqrt ((Fintype.card c : ℝ) ^ n) : ℝ) : ℂ)⁻¹) *
          ((if agree S v z then (1:ℂ) else 0) * (if agree S v z' then 1 else 0)) := by ring
      _ = _ := by rw [key, hss]
  simp only [this]
  rw [← Finset.mul_sum, ← Finset.mul_sum, count_agree]
  ring

lemma mm_unit [Nonempty c] (S : Finset (Fin n)) : UnitOn S (mm c S) := by
  unfold UnitOn
  have h1 : ∀ u : Fin n → c, (if agree S u u then (1:ℂ) else 0) = 1 :=
    fun u => if_pos (by intro i _; rfl)
  simp only [mm_sigma, h1, one_mul]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin]
  have : (Fintype.card c : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast Fintype.card_ne_zero)
  push_cast
  field_simp

/-! ## Trace-norm toolkit and W1 lemmas -/

section TN
variable {α : Type} [Fintype α] [DecidableEq α]

lemma tn_add (A B : Matrix α α ℂ) :
    WildeQIT.traceNorm (A + B) ≤ WildeQIT.traceNorm A + WildeQIT.traceNorm B :=
  ScalablePassiveQRAM.Device.trace_norm_toolkit.1 A B

lemma tn_smul (k : ℂ) (A : Matrix α α ℂ) :
    WildeQIT.traceNorm (k • A) = ‖k‖ * WildeQIT.traceNorm A :=
  ScalablePassiveQRAM.Device.trace_norm_toolkit.2.1 k A

lemma tn_nonneg (A : Matrix α α ℂ) : 0 ≤ WildeQIT.traceNorm A :=
  ScalablePassiveQRAM.Device.trace_norm_toolkit.2.2.1 A

lemma tn_channel (N : WildeQIT.QChannel α α) (A : Matrix α α ℂ) :
    WildeQIT.traceNorm (N.apply A) ≤ WildeQIT.traceNorm A :=
  ScalablePassiveQRAM.Device.trace_norm_toolkit.2.2.2.2.1 N A

lemma tn_channel' {β : Type} [Fintype β] [DecidableEq β] (N : WildeQIT.QChannel α β)
    (A : Matrix α α ℂ) : WildeQIT.traceNorm (N.apply A) ≤ WildeQIT.traceNorm A :=
  ScalablePassiveQRAM.Device.trace_norm_toolkit.2.2.2.2.1 N A

lemma tn_gentle (ρ P : Matrix α α ℂ) (hρ : WildeQIT.IsDensityOperator ρ) (hP : Pᴴ = P)
    (hPP : P * P = P) :
    WildeQIT.traceNorm (ρ - P * ρ * P) ≤ 2 * Real.sqrt (1 - (P * ρ).trace.re) :=
  ScalablePassiveQRAM.Device.trace_norm_toolkit.2.2.2.2.2.2.2.2 ρ P hρ hP hPP

lemma tn_sub (A B : Matrix α α ℂ) :
    WildeQIT.traceNorm (A - B) ≤ WildeQIT.traceNorm A + WildeQIT.traceNorm B := by
  have h := tn_add A ((-1 : ℂ) • B)
  rw [tn_smul] at h
  simp only [norm_neg, norm_one, one_mul, neg_one_smul] at h
  rwa [sub_eq_add_neg]

end TN

lemma tn_Rep [Nonempty c] (S : Finset (Fin n)) {ι : Type} [Fintype ι] (s : ι → (Fin n → c) → ℂ)
    (hs : ∀ l, DepOn S (s l)) (hu : UnitOn S s) (X : Matrix (Fin n → c) (Fin n → c) ℂ) :
    WildeQIT.traceNorm (Rep S s X) ≤ WildeQIT.traceNorm X := by
  obtain ⟨N, hN⟩ := isCPTP_Rep S s hs hu
  rw [hN]; exact tn_channel N X

lemma W1_le_of_decomp {X : Matrix (Fin n → c) (Fin n → c) ℂ}
    (D : Fin n → Matrix (Fin n → c) (Fin n → c) ℂ)
    (hD : ∀ i, (D i).IsHermitian ∧ PtrSiteZero i (D i)) (hsum : ∑ i, D i = X) :
    W1 X ≤ ENNReal.ofReal ((1 / 2 : ℝ) * ∑ i, WildeQIT.traceNorm (D i)) :=
  iInf₂_le D ⟨hD, hsum⟩

lemma ptr_add {i : Fin n} {A B : Matrix (Fin n → c) (Fin n → c) ℂ} (hA : PtrSiteZero i A)
    (hB : PtrSiteZero i B) : PtrSiteZero i (A + B) := by
  intro x y
  simp only [Matrix.add_apply, Finset.sum_add_distrib, hA x y, hB x y, add_zero]

lemma ptr_sub {i : Fin n} {A B : Matrix (Fin n → c) (Fin n → c) ℂ} (hA : PtrSiteZero i A)
    (hB : PtrSiteZero i B) : PtrSiteZero i (A - B) := by
  intro x y
  simp only [Matrix.sub_apply, Finset.sum_sub_distrib, hA x y, hB x y, sub_zero]

lemma W1_add (X Y : Matrix (Fin n → c) (Fin n → c) ℂ) : W1 (X + Y) ≤ W1 X + W1 Y := by
  have key : ∀ D : Fin n → Matrix (Fin n → c) (Fin n → c) ℂ,
      ((∀ i, (D i).IsHermitian ∧ PtrSiteZero i (D i)) ∧ ∑ i, D i = X) →
      ∀ D' : Fin n → Matrix (Fin n → c) (Fin n → c) ℂ,
      ((∀ i, (D' i).IsHermitian ∧ PtrSiteZero i (D' i)) ∧ ∑ i, D' i = Y) →
      W1 (X + Y) ≤ ENNReal.ofReal ((1/2:ℝ) * ∑ i, WildeQIT.traceNorm (D i)) +
        ENNReal.ofReal ((1/2:ℝ) * ∑ i, WildeQIT.traceNorm (D' i)) := by
    intro D hD D' hD'
    refine (W1_le_of_decomp (fun i => D i + D' i) (fun i => ⟨(hD.1 i).1.add (hD'.1 i).1,
      ptr_add (hD.1 i).2 (hD'.1 i).2⟩) (by rw [Finset.sum_add_distrib, hD.2, hD'.2])).trans ?_
    have h1 : 0 ≤ (1/2:ℝ) * ∑ i, WildeQIT.traceNorm (D i) :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => tn_nonneg (D i))
    have h2 : 0 ≤ (1/2:ℝ) * ∑ i, WildeQIT.traceNorm (D' i) :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => tn_nonneg (D' i))
    rw [← ENNReal.ofReal_add h1 h2]
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_add, ← Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => tn_add _ _) (by norm_num)
  unfold W1
  simp only [ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf fun D => le_iInf fun hD => le_iInf fun D' => le_iInf fun hD' => ?_
  first
    | exact key D hD D' hD'
    | exact key D' hD' D hD

lemma W1_zero : W1 (0 : Matrix (Fin n → c) (Fin n → c) ℂ) = 0 := by
  refine le_antisymm ?_ bot_le
  refine (W1_le_of_decomp (fun _ => 0) (fun i => ⟨Matrix.isHermitian_zero, fun x y => by simp⟩)
    (by simp)).trans ?_
  have : WildeQIT.traceNorm (0 : Matrix (Fin n → c) (Fin n → c) ℂ) = 0 := by
    have h := tn_smul (0:ℂ) (0 : Matrix (Fin n → c) (Fin n → c) ℂ)
    simpa using h
  simp [this]

lemma W1_sum {ι : Type} (s : Finset ι) (X : ι → Matrix (Fin n → c) (Fin n → c) ℂ) :
    W1 (∑ j ∈ s, X j) ≤ ∑ j ∈ s, W1 (X j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [W1_zero]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (W1_add _ _).trans (add_le_add le_rfl ih)

lemma Rep_mm_empty [Nonempty c] (X : Matrix (Fin n → c) (Fin n → c) ℂ) :
    Rep (∅ : Finset (Fin n)) (mm c ∅) X = X := by
  ext z z'
  rw [Rep_apply, mm_sigma, if_pos (by intro i hi; simp at hi)]
  have hm : ∀ u : Fin n → c, mix (∅ : Finset (Fin n)) u z = z := fun u => by
    funext i; simp [mix]
  have hm' : ∀ u : Fin n → c, mix (∅ : Finset (Fin n)) u z' = z' := fun u => by
    funext i; simp [mix]
  simp only [hm, hm', Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
    Fintype.card_fin]
  have h1 := cSc_ne_zero (c := c) (∅ : Finset (Fin n))
  have h2 : (Fintype.card c : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast Fintype.card_ne_zero)
  push_cast
  field_simp

lemma agree_union (S T : Finset (Fin n)) (z z' : Fin n → c) :
    (if agree (S ∪ T) z z' then (1:ℂ) else 0) =
      (if agree S z z' then (1:ℂ) else 0) * (if agree T z z' then (1:ℂ) else 0) := by
  by_cases h1 : agree S z z'
  · by_cases h2 : agree T z z'
    · have h3 : agree (S ∪ T) z z' := fun i hi => by
        rcases Finset.mem_union.mp hi with h | h
        · exact h1 i h
        · exact h2 i h
      simp only [h1, h2, h3, if_true, mul_one]
    · have h3 : ¬ agree (S ∪ T) z z' := fun h => h2 (fun i hi => h i (Finset.mem_union_right _ hi))
      simp only [h1, h2, h3, if_true, if_false, mul_zero]
  · have h3 : ¬ agree (S ∪ T) z z' := fun h => h1 (fun i hi => h i (Finset.mem_union_left _ hi))
    simp only [h1, h3, if_false, zero_mul]

lemma Rep_mm_comp [Nonempty c] (T S : Finset (Fin n)) (h : Disjoint T S)
    (X : Matrix (Fin n → c) (Fin n → c) ℂ) :
    Rep S (mm c S) (Rep T (mm c T) X) = Rep (T ∪ S) (mm c (T ∪ S)) X := by
  rw [Rep_comp T S h (mm c T) (mm c S) (fun v => mm_dep T v)]
  refine Rep_congr _ _ _ (fun z z' => ?_) X
  have e : ∑ p : (Fin n → c) × (Fin n → c), mm c T p.1 z * mm c S p.2 z *
      star (mm c T p.1 z' * mm c S p.2 z') =
      (∑ v, mm c T v z * star (mm c T v z')) * ∑ w, mm c S w z * star (mm c S w z') := by
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
    rw [star_mul']; ring
  rw [e, mm_sigma, mm_sigma, mm_sigma, agree_union]
  have hc := cSc_union (c := c) T S h
  have h2 : (Fintype.card c : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast Fintype.card_ne_zero)
  field_simp
  linear_combination (-1:ℂ) * (if agree T z z' then (1:ℂ) else 0) *
    (if agree S z z' then (1:ℂ) else 0) * hc

lemma sum_eval (i : Fin n) (H : c → ℂ) : ∑ u : Fin n → c, H (u i) = cSc c {i} * ∑ a, H a := by
  have : ∀ u : Fin n → c, H (u i) = ∑ a, (if agree {i} (fun _ => a) u then (1:ℂ) else 0) * H a := by
    intro u
    rw [Finset.sum_eq_single (u i)]
    · rw [if_pos (by intro j hj; rw [Finset.mem_singleton] at hj; subst hj; rfl), one_mul]
    · intro a _ ha
      rw [if_neg (fun h' => ha (h' i (Finset.mem_singleton_self i))), zero_mul]
    · simp
  simp only [this]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, count_agree]
  rw [Finset.mul_sum]

lemma mix_single_update (i : Fin n) (u x : Fin n → c) (a : c) :
    mix {i} u (Function.update x i a) = Function.update x i (u i) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [mix]
  · simp [mix, hj]

lemma ptr_Rep_single [Nonempty c] (i : Fin n) (Y : Matrix (Fin n → c) (Fin n → c) ℂ) :
    PtrSiteZero i (Y - Rep {i} (mm c {i}) Y) := by
  intro x y
  simp only [Matrix.sub_apply, Finset.sum_sub_distrib]
  rw [sub_eq_zero]
  have hag : ∀ a : c, agree {i} (Function.update x i a) (Function.update y i a) := by
    intro a j hj; rw [Finset.mem_singleton] at hj; subst hj; simp
  simp only [Rep_apply, mm_sigma, hag, if_true, one_mul, mix_single_update]
  rw [sum_eval i (fun a => Y (Function.update x i a) (Function.update y i a))]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h1 := cSc_ne_zero (c := c) ({i} : Finset (Fin n))
  have h2 : (Fintype.card c : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast Fintype.card_ne_zero)
  have h3 : cSc c ({i} : Finset (Fin n)) * (Fintype.card c : ℂ) = (Fintype.card c : ℂ) ^ n := by
    rw [cSc_eq, Finset.card_singleton, ← pow_succ]
    congr 1
    have := i.isLt
    omega
  field_simp
  linear_combination (-1:ℂ) * (∑ a, Y (Function.update x i a) (Function.update y i a)) * h3

lemma telescope_filter {M : Type} [AddCommGroup M] (F : Finset (Fin n) → M)
    (S : Finset (Fin n)) :
    ∑ i ∈ S, (F (S.filter (· < i)) - F (S.filter (· ≤ i))) = F ∅ - F S := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert m S hm ih =>
    have hmS : m ∉ S := fun h => lt_irrefl m (hm m h)
    rw [Finset.sum_insert hmS]
    have h1 : ∀ i ∈ S, (insert m S).filter (· < i) = S.filter (· < i) := by
      intro i hi
      ext j
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | h, hj⟩
        · exact absurd (lt_trans hj (hm i hi)) (lt_irrefl _)
        · exact ⟨h, hj⟩
      · rintro ⟨h, hj⟩; exact ⟨Or.inr h, hj⟩
    have h2 : ∀ i ∈ S, (insert m S).filter (· ≤ i) = S.filter (· ≤ i) := by
      intro i hi
      ext j
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | h, hj⟩
        · exact absurd (lt_of_le_of_lt hj (hm i hi)) (lt_irrefl _)
        · exact ⟨h, hj⟩
      · rintro ⟨h, hj⟩; exact ⟨Or.inr h, hj⟩
    rw [Finset.sum_congr rfl fun i hi => by rw [h1 i hi, h2 i hi], ih]
    have h3 : (insert m S).filter (· < m) = S := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | h, hj⟩
        · exact absurd hj (lt_irrefl _)
        · exact h
      · intro h; exact ⟨Or.inr h, hm j h⟩
    have h4 : (insert m S).filter (· ≤ m) = insert m S := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨h, _⟩; exact h
      · rintro (rfl | h)
        · exact ⟨Or.inl rfl, le_rfl⟩
        · exact ⟨Or.inr h, (hm j h).le⟩
    rw [h3, h4]
    abel

lemma tn_zero : WildeQIT.traceNorm (0 : Matrix (Fin n → c) (Fin n → c) ℂ) = 0 := by
  have h := tn_smul (0:ℂ) (0 : Matrix (Fin n → c) (Fin n → c) ℂ)
  simpa using h

/-- `[29, Prop. 5]`: if replacing the sites of `S` by the maximally mixed state kills the
Hermitian operator `X`, then `‖X‖_{W₁} ≤ |S| ‖X‖₁`. -/
lemma W1_le_block [Nonempty c] (S : Finset (Fin n)) (X : Matrix (Fin n → c) (Fin n → c) ℂ)
    (hX : X.IsHermitian) (h0 : Rep S (mm c S) X = 0) :
    W1 X ≤ ENNReal.ofReal (S.card * WildeQIT.traceNorm X) := by
  set F : Finset (Fin n) → Matrix (Fin n → c) (Fin n → c) ℂ := fun T => Rep T (mm c T) X with hF
  set D : Fin n → Matrix (Fin n → c) (Fin n → c) ℂ := fun i =>
    if i ∈ S then F (S.filter (· < i)) - F (S.filter (· ≤ i)) else 0 with hDdef
  have hD : ∀ i, (D i).IsHermitian ∧ PtrSiteZero i (D i) := by
    intro i
    by_cases hi : i ∈ S
    · simp only [hDdef, if_pos hi]
      refine ⟨(Rep_hermitian _ _ X hX).sub (Rep_hermitian _ _ X hX), ?_⟩
      have hT : S.filter (· ≤ i) = S.filter (· < i) ∪ {i} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro ⟨hj, hji⟩
          rcases lt_or_eq_of_le hji with h | h
          · exact Or.inl ⟨hj, h⟩
          · exact Or.inr h
        · rintro (⟨hj, h⟩ | rfl)
          · exact ⟨hj, h.le⟩
          · exact ⟨hi, le_rfl⟩
      have hdisj : Disjoint (S.filter (· < i)) {i} := by
        rw [Finset.disjoint_singleton_right, Finset.mem_filter]
        exact fun h => lt_irrefl i h.2
      have hFi : F (S.filter (· ≤ i)) = Rep {i} (mm c {i}) (F (S.filter (· < i))) := by
        rw [hT]
        exact (Rep_mm_comp _ _ hdisj X).symm
      rw [hFi]
      exact ptr_Rep_single i _
    · simp only [hDdef, if_neg hi]
      exact ⟨Matrix.isHermitian_zero, fun x y => by simp⟩
  have hsum : ∑ i, D i = X := by
    simp only [hDdef]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have : Finset.univ.filter (fun i => i ∈ S) = S := by ext j; simp
    rw [this, telescope_filter F S]
    simp only [hF, h0, Rep_mm_empty, sub_zero]
  refine (W1_le_of_decomp D hD hsum).trans (ENNReal.ofReal_le_ofReal ?_)
  have htn : ∀ T : Finset (Fin n), WildeQIT.traceNorm (F T) ≤ WildeQIT.traceNorm X := fun T =>
    tn_Rep T (mm c T) (fun v => mm_dep T v) (mm_unit T) X
  have hb : ∀ i, WildeQIT.traceNorm (D i) ≤ if i ∈ S then 2 * WildeQIT.traceNorm X else 0 := by
    intro i
    by_cases hi : i ∈ S
    · simp only [hDdef, if_pos hi]
      refine (tn_sub _ _).trans ?_
      linarith [htn (S.filter (· < i)), htn (S.filter (· ≤ i))]
    · simp only [hDdef, if_neg hi, tn_zero, le_refl]
  calc (1 / 2 : ℝ) * ∑ i, WildeQIT.traceNorm (D i)
      ≤ (1 / 2 : ℝ) * ∑ i, (if i ∈ S then 2 * WildeQIT.traceNorm X else 0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hb i) (by norm_num)
    _ = S.card * WildeQIT.traceNorm X := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        have : Finset.univ.filter (fun i => i ∈ S) = S := by ext j; simp
        rw [this]
        ring

/-! ## Blocks and the telescoping chain -/

lemma Rep_sub (S : Finset (Fin n)) {ι : Type} [Fintype ι] (s : ι → (Fin n → c) → ℂ)
    (A B : Matrix (Fin n → c) (Fin n → c) ℂ) : Rep S s (A - B) = Rep S s A - Rep S s B := by
  ext z z'
  simp only [Rep_apply, Matrix.sub_apply, Finset.sum_sub_distrib, mul_sub]

lemma Rep_comm [Nonempty c] (S T : Finset (Fin n)) (h : Disjoint S T) {ι κ : Type} [Fintype ι]
    [Fintype κ] (s : ι → (Fin n → c) → ℂ) (t : κ → (Fin n → c) → ℂ) (hs : ∀ l, DepOn S (s l))
    (ht : ∀ m, DepOn T (t m)) (X : Matrix (Fin n → c) (Fin n → c) ℂ) :
    Rep T t (Rep S s X) = Rep S s (Rep T t X) := by
  rw [Rep_comp S T h s t hs, Rep_comp T S h.symm t s ht, Finset.union_comm]
  refine Rep_congr _ _ _ (fun z z' => ?_) X
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => ?_
  ring

lemma unit_single_mul [Nonempty c] (S T : Finset (Fin n)) (h : Disjoint S T)
    (f g : (Fin n → c) → ℂ) (hf : DepOn S f) (hg : DepOn T g)
    (huf : UnitOn S (fun _ : Unit => f)) (hug : UnitOn T (fun _ : Unit => g)) :
    UnitOn (S ∪ T) (fun _ : Unit => fun z => f z * g z) := by
  unfold UnitOn at huf hug ⊢
  simp only [Fintype.univ_unit, Finset.sum_singleton] at huf hug ⊢
  have hf2 : DepOn S (fun z => f z * star (f z)) := fun z z' hz => by
    show f z * star (f z) = f z' * star (f z'); rw [hf z z' hz]
  have hg2 : DepOn Sᶜ (fun z => g z * star (g z)) := by
    refine depOn_mono (fun z z' hz => ?_) (fun i hi => Finset.mem_compl.mpr
      (fun hiS => Finset.disjoint_left.mp h hiS hi))
    show g z * star (g z) = g z' * star (g z'); rw [hg z z' hz]
  have hs := sum_split S _ _ hf2 hg2
  rw [huf, hug] at hs
  have hc := cSc_union (c := c) S T h
  have hd : (Fintype.card c : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast Fintype.card_ne_zero)
  have e : ∀ z, f z * g z * star (f z * g z) = (f z * star (f z)) * (g z * star (g z)) := by
    intro z; rw [star_mul']; ring
  simp only [e]
  apply mul_left_cancel₀ hd
  rw [hs, hc]

section Blocks

variable {M : ℕ} (β : Fin n → Fin M)

/-- The sites of block `k`. -/
def blk (k : Fin M) : Finset (Fin n) := Finset.univ.filter (fun i => β i = k)

/-- The sites of the blocks `< j`. -/
def Lset (j : ℕ) : Finset (Fin n) := Finset.univ.filter (fun i => (β i).val < j)

lemma blk_disj (k k' : Fin M) (hk : k ≠ k') : Disjoint (blk β k) (blk β k') := by
  rw [Finset.disjoint_left]
  intro i hi hi'
  simp only [blk, Finset.mem_filter] at hi hi'
  exact hk (hi.2.symm.trans hi'.2)

lemma Lset_compl_succ (j : ℕ) (hj : j < M) :
    (Lset β j)ᶜ = blk β ⟨j, hj⟩ ∪ (Lset β (j + 1))ᶜ := by
  ext i
  simp only [Lset, blk, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union, not_lt, Fin.ext_iff]
  omega

lemma blk_disj_Lset (j : ℕ) (hj : j < M) : Disjoint (blk β ⟨j, hj⟩) (Lset β (j + 1))ᶜ := by
  rw [Finset.disjoint_left]
  intro i hi hi'
  simp only [Lset, blk, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
    not_lt, Fin.ext_iff] at hi hi'
  omega

lemma Lset_ge (j : ℕ) (hj : M ≤ j) : (Lset β j)ᶜ = ∅ := by
  ext i
  simp only [Lset, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
    Finset.notMem_empty, iff_false, not_le]
  exact lt_of_lt_of_le (β i).isLt hj

lemma Lset_zero : (Lset β 0)ᶜ = Finset.univ := by
  ext i; simp [Lset]

variable (θ : Fin M → (Fin n → c) → ℂ)

/-- The product of the block vectors of the blocks `≥ j`. -/
def Theta (j : ℕ) : (Fin n → c) → ℂ := fun z =>
  ∏ k ∈ Finset.univ.filter (fun k : Fin M => j ≤ k.val), θ k z

lemma Theta_succ (j : ℕ) (hj : j < M) (z : Fin n → c) :
    Theta θ j z = θ ⟨j, hj⟩ z * Theta θ (j + 1) z := by
  unfold Theta
  have : Finset.univ.filter (fun k : Fin M => j ≤ k.val) =
      insert ⟨j, hj⟩ (Finset.univ.filter (fun k : Fin M => j + 1 ≤ k.val)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [this, Finset.prod_insert]
  simp

lemma Theta_ge (j : ℕ) (hj : M ≤ j) (z : Fin n → c) : Theta θ j z = 1 := by
  unfold Theta
  have : Finset.univ.filter (fun k : Fin M => j ≤ k.val) = ∅ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_le]
    exact lt_of_lt_of_le k.isLt hj
  rw [this, Finset.prod_empty]

end Blocks

section Blocks2

variable {M : ℕ} (β : Fin n → Fin M) (θ : Fin M → (Fin n → c) → ℂ)

lemma Theta_dep (hθ : ∀ k, DepOn (blk β k) (θ k)) (j : ℕ) : DepOn (Lset β j)ᶜ (Theta θ j) := by
  unfold Theta
  refine depOn_prod _ θ fun k hk => depOn_mono (hθ k) ?_
  intro i hi
  simp only [blk, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
  simp only [Lset, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, hi]
  exact hk

lemma unit_one_empty [Nonempty c] :
    UnitOn (∅ : Finset (Fin n)) (fun _ : Unit => fun _ : Fin n → c => (1:ℂ)) := by
  unfold UnitOn
  simp only [Fintype.univ_unit, Finset.sum_singleton, star_one, mul_one, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin]
  rw [cSc_eq]; simp

lemma Theta_unit [Nonempty c] (hθ : ∀ k, DepOn (blk β k) (θ k))
    (hθu : ∀ k, UnitOn (blk β k) (fun _ : Unit => θ k)) (j : ℕ) :
    UnitOn (Lset β j)ᶜ (fun _ : Unit => Theta θ j) := by
  suffices h : ∀ d j, M - j = d → UnitOn (Lset β j)ᶜ (fun _ : Unit => Theta θ j) from h _ j rfl
  intro d
  induction d with
  | zero =>
    intro j hj
    have hMj : M ≤ j := by omega
    rw [Lset_ge β j hMj]
    have : Theta θ j = fun _ => 1 := funext fun z => Theta_ge θ j hMj z
    rw [this]
    exact unit_one_empty
  | succ d ih =>
    intro j hj
    have hjM : j < M := by omega
    have h1 := ih (j + 1) (by omega)
    rw [Lset_compl_succ β j hjM]
    have : Theta θ j = fun z => θ ⟨j, hjM⟩ z * Theta θ (j + 1) z :=
      funext fun z => Theta_succ θ j hjM z
    rw [this]
    exact unit_single_mul _ _ (blk_disj_Lset β j hjM) _ _ (hθ _) (Theta_dep β θ hθ (j + 1))
      (hθu _) h1

/-- The chain map: keep the blocks `< j`, replace the blocks `≥ j` by their vectors. -/
noncomputable def Tmap (j : ℕ) (X : Matrix (Fin n → c) (Fin n → c) ℂ) :
    Matrix (Fin n → c) (Fin n → c) ℂ :=
  Rep (Lset β j)ᶜ (fun _ : Unit => Theta θ j) X

lemma Tmap_succ [Nonempty c] (hθ : ∀ k, DepOn (blk β k) (θ k)) (j : ℕ) (hj : j < M)
    (X : Matrix (Fin n → c) (Fin n → c) ℂ) :
    Tmap β θ j X = Rep (blk β ⟨j, hj⟩) (fun _ : Unit => θ ⟨j, hj⟩) (Tmap β θ (j + 1) X) := by
  unfold Tmap
  rw [Rep_comp _ _ (blk_disj_Lset β j hj).symm _ _ (fun _ => Theta_dep β θ hθ (j + 1))]
  rw [Lset_compl_succ β j hj, Finset.union_comm]
  refine Rep_congr _ _ _ (fun z z' => ?_) X
  simp only [Fintype.univ_unit, Finset.sum_singleton, Fintype.sum_prod_type, Theta_succ θ j hj,
    star_mul']
  ring

lemma Tmap_top [Nonempty c] (X : Matrix (Fin n → c) (Fin n → c) ℂ) : Tmap β θ M X = X := by
  unfold Tmap
  rw [Lset_ge β M le_rfl]
  ext z z'
  rw [Rep_apply]
  have hm : ∀ u : Fin n → c, mix (∅ : Finset (Fin n)) u z = z := fun u => by funext i; simp [mix]
  have hm' : ∀ u : Fin n → c, mix (∅ : Finset (Fin n)) u z' = z' := fun u => by
    funext i; simp [mix]
  simp only [hm, hm', Theta_ge θ M le_rfl, Fintype.univ_unit, Finset.sum_singleton, star_one,
    mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin]
  rw [cSc_eq]
  have h2 : (Fintype.card c : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast Fintype.card_ne_zero)
  simp only [Finset.card_empty, Nat.sub_zero, Finset.card_singleton]
  push_cast
  field_simp

lemma Tmap_zero (X : Matrix (Fin n → c) (Fin n → c) ℂ) (z z' : Fin n → c) :
    Tmap β θ 0 X z z' = Theta θ 0 z * star (Theta θ 0 z') * X.trace := by
  unfold Tmap
  rw [Lset_zero β, Rep_apply]
  have hm : ∀ u w : Fin n → c, mix (Finset.univ : Finset (Fin n)) u w = u := fun u w => by
    funext i; simp [mix]
  have hc : cSc c (Finset.univ : Finset (Fin n)) = 1 := by
    rw [cSc_eq]; simp
  simp only [hm, hc, inv_one, mul_one, Fintype.univ_unit, Finset.sum_singleton]
  rfl

/-- The projector onto the block vector `θ_k` on block `k`. -/
noncomputable def Pblk (k : Fin M) : Matrix (Fin n → c) (Fin n → c) ℂ :=
  Matrix.of fun z z' => θ k z * star (θ k z') * (if agree (blk β k)ᶜ z z' then 1 else 0)

lemma Pblk_herm (k : Fin M) : (Pblk β θ k)ᴴ = Pblk β θ k := by
  ext z z'
  simp only [Pblk, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul', star_star,
    star_ite_zero', star_one]
  have : (agree (blk β k)ᶜ z' z) ↔ agree (blk β k)ᶜ z z' := ⟨agree_comm, agree_comm⟩
  by_cases h : agree (blk β k)ᶜ z z'
  · rw [if_pos (this.mpr h), if_pos h]; ring
  · rw [if_neg (fun h' => h (this.mp h')), if_neg h]; ring

lemma agree_trans {S : Finset (Fin n)} {x y z : Fin n → c} (h1 : agree S x y) (h2 : agree S y z) :
    agree S x z := fun i hi => (h1 i hi).trans (h2 i hi)

lemma Pblk_idem [Nonempty c] (hθ : ∀ k, DepOn (blk β k) (θ k))
    (hθu : ∀ k, UnitOn (blk β k) (fun _ : Unit => θ k)) (k : Fin M) :
    Pblk β θ k * Pblk β θ k = Pblk β θ k := by
  ext z z'
  simp only [Pblk, Matrix.mul_apply, Matrix.of_apply]
  have hu := unit_local (blk β k) (fun _ : Unit => θ k) (fun _ => hθ k) (hθu k) z
  simp only [Fintype.univ_unit, Finset.sum_singleton] at hu
  have e : ∀ w, θ k z * star (θ k w) * (if agree (blk β k)ᶜ z w then (1:ℂ) else 0) *
      (θ k w * star (θ k z') * (if agree (blk β k)ᶜ w z' then 1 else 0)) =
      θ k z * star (θ k z') * (if agree (blk β k)ᶜ z z' then (1:ℂ) else 0) *
        ((if agree (blk β k)ᶜ z w then (1:ℂ) else 0) * (θ k w * star (θ k w))) := by
    intro w
    by_cases h1 : agree (blk β k)ᶜ z w
    · by_cases h2 : agree (blk β k)ᶜ w z'
      · rw [if_pos h1, if_pos h2, if_pos (agree_trans h1 h2)]; ring
      · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 (agree_trans (agree_comm h1) h))]; ring
    · rw [if_neg h1]; ring
  simp only [e]
  rw [← Finset.mul_sum, hu, mul_one]

end Blocks2

section Blocks3

variable {M : ℕ} (β : Fin n → Fin M) (θ : Fin M → (Fin n → c) → ℂ)

lemma agree_mix_compl (I : Finset (Fin n)) (u z w : Fin n → c) :
    agree Iᶜ (mix I u z) w ↔ agree Iᶜ z w := by
  constructor
  · intro h i hi
    have : i ∉ I := Finset.mem_compl.mp hi
    rw [← h i hi]; simp [mix, this]
  · intro h i hi
    have : i ∉ I := Finset.mem_compl.mp hi
    rw [← h i hi]; simp [mix, this]

lemma agree_compl_mix (I : Finset (Fin n)) (u z w : Fin n → c) :
    agree Iᶜ w (mix I u z) ↔ agree Iᶜ w z := by
  constructor
  · intro h; exact agree_comm ((agree_mix_compl I u z w).mp (agree_comm h))
  · intro h; exact agree_comm ((agree_mix_compl I u z w).mpr (agree_comm h))

lemma Rep_Pblk [Nonempty c] (hθ : ∀ k, DepOn (blk β k) (θ k))
    (hθu : ∀ k, UnitOn (blk β k) (fun _ : Unit => θ k)) (k : Fin M)
    (Z : Matrix (Fin n → c) (Fin n → c) ℂ) :
    Rep (blk β k) (fun _ : Unit => θ k) (Pblk β θ k * Z * Pblk β θ k) =
      Pblk β θ k * Z * Pblk β θ k := by
  set G : (Fin n → c) → (Fin n → c) → ℂ := fun a a' => ∑ w', ∑ w,
    star (θ k w) * (if agree (blk β k)ᶜ a w then (1:ℂ) else 0) * Z w w' *
      (θ k w' * (if agree (blk β k)ᶜ w' a' then (1:ℂ) else 0)) with hGdef
  have hPZP : ∀ a a', (Pblk β θ k * Z * Pblk β θ k) a a' = θ k a * star (θ k a') * G a a' := by
    intro a a'
    simp only [Pblk, Matrix.mul_apply, Matrix.of_apply, hGdef, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w' _ => Finset.sum_congr rfl fun w _ => ?_
    ring
  have hG : ∀ u z z', G (mix (blk β k) u z) (mix (blk β k) u z') = G z z' := by
    intro u z z'
    simp only [hGdef, agree_mix_compl, agree_compl_mix]
  have hθm : ∀ u w, θ k (mix (blk β k) u w) = θ k u := fun u w =>
    hθ k _ _ (agree_mix_self (blk β k) u w)
  have hu := hθu k
  unfold UnitOn at hu
  simp only [Fintype.univ_unit, Finset.sum_singleton] at hu
  ext z z'
  rw [Rep_apply, hPZP]
  simp only [hPZP, hG, hθm, Fintype.univ_unit, Finset.sum_singleton]
  rw [← Finset.sum_mul, hu]
  have := cSc_ne_zero (c := c) (blk β k)
  field_simp

lemma Tmap_herm (j : ℕ) (X : Matrix (Fin n → c) (Fin n → c) ℂ) (hX : X.IsHermitian) :
    (Tmap β θ j X).IsHermitian := Rep_hermitian _ _ X hX

/-- One step of the chain. -/
lemma step_bound [Nonempty c] (hθ : ∀ k, DepOn (blk β k) (θ k))
    (hθu : ∀ k, UnitOn (blk β k) (fun _ : Unit => θ k)) (j : ℕ) (hj : j < M)
    (ω : Matrix (Fin n → c) (Fin n → c) ℂ) (hω : WildeQIT.IsDensityOperator ω) :
    W1 (Tmap β θ (j + 1) ω - Tmap β θ j ω) ≤
      ENNReal.ofReal ((blk β ⟨j, hj⟩).card *
        (4 * Real.sqrt (1 - (Pblk β θ ⟨j, hj⟩ * ω).trace.re))) := by
  have hstep : Tmap β θ j ω =
      Rep (blk β ⟨j, hj⟩) (fun _ : Unit => θ ⟨j, hj⟩) (Tmap β θ (j + 1) ω) :=
    Tmap_succ β θ hθ j hj ω
  have hcomm : Rep (blk β ⟨j, hj⟩) (fun _ : Unit => θ ⟨j, hj⟩) (Tmap β θ (j + 1) ω) =
      Tmap β θ (j + 1) (Rep (blk β ⟨j, hj⟩) (fun _ : Unit => θ ⟨j, hj⟩) ω) :=
    by
      unfold Tmap
      exact Rep_comm (Lset β (j + 1))ᶜ (blk β ⟨j, hj⟩) (blk_disj_Lset β j hj).symm
        (fun _ : Unit => Theta θ (j + 1)) (fun _ : Unit => θ ⟨j, hj⟩)
        (fun _ => Theta_dep β θ hθ (j + 1)) (fun _ => hθ _) ω
  have hXeq : Tmap β θ (j + 1) ω - Tmap β θ j ω =
      Tmap β θ (j + 1) (ω - Rep (blk β ⟨j, hj⟩) (fun _ : Unit => θ ⟨j, hj⟩) ω) := by
    rw [hstep, hcomm]
    unfold Tmap
    rw [Rep_sub]
  have hherm : (Tmap β θ (j + 1) ω - Tmap β θ j ω).IsHermitian :=
    (Tmap_herm β θ _ ω hω.1.1).sub (Tmap_herm β θ _ ω hω.1.1)
  have hkill : Rep (blk β ⟨j, hj⟩) (mm c (blk β ⟨j, hj⟩))
      (Tmap β θ (j + 1) ω - Tmap β θ j ω) = 0 := by
    rw [hstep, Rep_sub, Rep_Rep_same _ _ _ (fun _ => hθ _) (hθu _), sub_self]
  refine (W1_le_block _ _ hherm hkill).trans (ENNReal.ofReal_le_ofReal ?_)
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have h1 : WildeQIT.traceNorm (Tmap β θ (j + 1) ω - Tmap β θ j ω) ≤
      WildeQIT.traceNorm (ω - Rep (blk β ⟨j, hj⟩) (fun _ : Unit => θ ⟨j, hj⟩) ω) := by
    rw [hXeq]
    exact tn_Rep _ _ (fun _ => Theta_dep β θ hθ (j + 1)) (Theta_unit β θ hθ hθu (j + 1)) _
  have h2 : ω - Rep (blk β ⟨j, hj⟩) (fun _ : Unit => θ ⟨j, hj⟩) ω =
      (ω - Pblk β θ ⟨j, hj⟩ * ω * Pblk β θ ⟨j, hj⟩) -
        Rep (blk β ⟨j, hj⟩) (fun _ : Unit => θ ⟨j, hj⟩)
          (ω - Pblk β θ ⟨j, hj⟩ * ω * Pblk β θ ⟨j, hj⟩) := by
    rw [Rep_sub, Rep_Pblk β θ hθ hθu _ ω]
    abel
  have h3 := tn_Rep (blk β ⟨j, hj⟩) (fun _ : Unit => θ ⟨j, hj⟩) (fun _ => hθ _) (hθu _)
    (ω - Pblk β θ ⟨j, hj⟩ * ω * Pblk β θ ⟨j, hj⟩)
  have h4 := tn_gentle ω (Pblk β θ ⟨j, hj⟩) hω (Pblk_herm β θ _) (Pblk_idem β θ hθ hθu _)
  have h5 := tn_sub (ω - Pblk β θ ⟨j, hj⟩ * ω * Pblk β θ ⟨j, hj⟩)
    (Rep (blk β ⟨j, hj⟩) (fun _ : Unit => θ ⟨j, hj⟩)
      (ω - Pblk β θ ⟨j, hj⟩ * ω * Pblk β θ ⟨j, hj⟩))
  rw [← h2] at h5
  linarith

end Blocks3

section Blocks4

variable {M : ℕ} (β : Fin n → Fin M) (θ : Fin M → (Fin n → c) → ℂ)

/-- The telescoping estimate (B16)-(B18). -/
theorem telescope_core [Nonempty c] (hθ : ∀ k, DepOn (blk β k) (θ k))
    (hθu : ∀ k, UnitOn (blk β k) (fun _ : Unit => θ k))
    (ω : Matrix (Fin n → c) (Fin n → c) ℂ) (hω : WildeQIT.IsDensityOperator ω) :
    W1 (ω - Matrix.of fun z z' => Theta θ 0 z * star (Theta θ 0 z')) ≤
      ENNReal.ofReal (∑ k : Fin M, (blk β k).card *
        (4 * Real.sqrt (1 - (Pblk β θ k * ω).trace.re))) := by
  have h0 : (Matrix.of fun z z' => Theta θ 0 z * star (Theta θ 0 z')) = Tmap β θ 0 ω := by
    ext z z'
    rw [Tmap_zero, hω.2, mul_one]
    rfl
  have htel : ω - Tmap β θ 0 ω =
      ∑ j ∈ Finset.range M, (Tmap β θ (j + 1) ω - Tmap β θ j ω) := by
    rw [Finset.sum_range_sub (fun j => Tmap β θ j ω), Tmap_top]
  rw [h0, htel]
  refine (W1_sum _ _).trans ?_
  rw [Finset.sum_range (fun j => W1 (Tmap β θ (j + 1) ω - Tmap β θ j ω))]
  refine (Finset.sum_le_sum fun k _ => step_bound β θ hθ hθu k.val k.isLt ω hω).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg]
  intro k _
  exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))

end Blocks4

/-! ## Monotonicity of W1 under the partial trace over the environments -/

section TrEn

/-- Kraus operators of the partial trace over the environments. -/
def trEnK {b E : Type} [Fintype b] [DecidableEq b] [Fintype E] [DecidableEq E] (e : Fin n → E) : Matrix (Fin n → b) (Fin n → b × E) ℂ :=
  Matrix.of fun x z => if z = (fun i => (x i, e i)) then 1 else 0

lemma trEn_isCPTP {b E : Type} [Fintype b] [DecidableEq b] [Fintype E] [DecidableEq E] :
    ∃ N : WildeQIT.QChannel (Fin n → b × E) (Fin n → b), ∀ X, trEn X = N.apply X := by
  refine ⟨{ ι := Fin n → E, K := trEnK (b := b), complete := ?_ }, fun X => ?_⟩
  · ext z z'
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, trEnK, Matrix.of_apply,
      star_ite_zero', star_one, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
    rw [Matrix.one_apply]
    have e1 : ∀ (e : Fin n → E) (x : Fin n → b),
        (if z' = (fun i => (x i, e i)) then (if z = (fun i => (x i, e i)) then (1:ℂ) else 0) else 0)
        = if (fun i => (z i).1) = x ∧ (fun i => (z i).2) = e then (if z = z' then 1 else 0) else 0 := by
      intro e x
      by_cases h1 : z = (fun i => (x i, e i))
      · subst h1
        simp only [if_true, true_and]
        by_cases h2 : z' = (fun i => (x i, e i))
        · subst h2; simp
        · rw [if_neg h2, if_neg (Ne.symm h2)]
      · have : ¬ ((fun i => (z i).1) = x ∧ (fun i => (z i).2) = e) := by
          rintro ⟨rfl, rfl⟩; exact h1 rfl
        rw [if_neg this]
        split_ifs with h2
        · rfl
        · rfl
    simp only [e1]
    rw [Finset.sum_eq_single (fun i => (z i).2) (fun e _ he => Finset.sum_eq_zero fun x _ => by
      rw [if_neg (fun h => he h.2.symm)]) (by simp)]
    rw [Finset.sum_eq_single (fun i => (z i).1) (fun x _ hx => by
      rw [if_neg (fun h => hx h.1.symm)]) (by simp)]
    rw [if_pos ⟨rfl, rfl⟩]
  · unfold WildeQIT.QChannel.apply
    ext x x'
    simp only [trEn, Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      trEnK, star_ite_zero', star_one, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma tn_trEn {b E : Type} [Fintype b] [DecidableEq b] [Fintype E] [DecidableEq E] (X : Matrix (Fin n → b × E) (Fin n → b × E) ℂ) :
    WildeQIT.traceNorm (trEn X) ≤ WildeQIT.traceNorm X := by
  obtain ⟨N, hN⟩ := trEn_isCPTP (n := n) (b := b) (E := E)
  rw [hN]; exact tn_channel' N X

lemma trEn_herm {b E : Type} [Fintype b] [DecidableEq b] [Fintype E] [DecidableEq E] (X : Matrix (Fin n → b × E) (Fin n → b × E) ℂ) (hX : X.IsHermitian) :
    (trEn X).IsHermitian := by
  ext x x'
  simp only [trEn, Matrix.conjTranspose_apply, Matrix.of_apply, star_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Matrix.conjTranspose_apply, hX]

lemma trEn_sum {b E : Type} [Fintype b] [DecidableEq b] [Fintype E] [DecidableEq E] {ι : Type} (s : Finset ι) (X : ι → Matrix (Fin n → b × E) (Fin n → b × E) ℂ) :
    ∑ j ∈ s, trEn (X j) = trEn (∑ j ∈ s, X j) := by
  ext x x'
  simp only [trEn, Matrix.of_apply, Matrix.sum_apply]
  exact Finset.sum_comm

lemma ptr_trEn {b E : Type} [Fintype b] [DecidableEq b] [Fintype E] [DecidableEq E] [Nonempty E] (i : Fin n) (X : Matrix (Fin n → b × E) (Fin n → b × E) ℂ)
    (hX : PtrSiteZero i X) : PtrSiteZero i (trEn X) := by
  intro x x'
  obtain ⟨ε0⟩ := (inferInstance : Nonempty E)
  simp only [trEn, Matrix.of_apply]
  rw [Finset.sum_comm]
  -- split e into its i-th entry and the rest
  have key : ∀ e : Fin n → E, ∀ y : b,
      X (fun j => (Function.update x i y j, e j)) (fun j => (Function.update x' i y j, e j)) =
      X (Function.update (fun j => (x j, Function.update e i ε0 j)) i (y, e i))
        (Function.update (fun j => (x' j, Function.update e i ε0 j)) i (y, e i)) := by
    intro e y
    congr 1 <;> funext j <;> by_cases hj : j = i <;> simp [hj, Function.update]
  simp only [key]
  have hsplit := Fintype.sum_equiv (Equiv.funSplitAt i E)
    (fun e => ∑ y : b, X (Function.update (fun j => (x j, Function.update e i ε0 j)) i (y, e i))
        (Function.update (fun j => (x' j, Function.update e i ε0 j)) i (y, e i)))
    (fun p => ∑ y : b, X (Function.update (fun j => (x j,
        Function.update ((Equiv.funSplitAt i E).symm p) i ε0 j)) i (y, p.1))
        (Function.update (fun j => (x' j,
        Function.update ((Equiv.funSplitAt i E).symm p) i ε0 j)) i (y, p.1)))
    (fun e => by simp only [Equiv.symm_apply_apply]; rfl)
  rw [hsplit, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_eq_zero fun e' _ => ?_
  have hindep : ∀ ε : E, Function.update ((Equiv.funSplitAt i E).symm (ε, e')) i ε0 =
      Function.update ((Equiv.funSplitAt i E).symm (ε0, e')) i ε0 := by
    intro ε
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update, hj, Equiv.funSplitAt, Equiv.piSplitAt]
  simp only [hindep]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  exact hX _ _

lemma W1_trEn {b E : Type} [Fintype b] [DecidableEq b] [Fintype E] [DecidableEq E] [Nonempty E] (X : Matrix (Fin n → b × E) (Fin n → b × E) ℂ) :
    W1 (trEn X) ≤ W1 X := by
  conv_rhs => unfold W1
  refine le_iInf₂ fun D hD => ?_
  refine (W1_le_of_decomp (fun i => trEn (D i)) (fun i => ⟨trEn_herm _ (hD.1 i).1,
    ptr_trEn i _ (hD.1 i).2⟩) (by rw [trEn_sum, hD.2])).trans ?_
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => tn_trEn _) (by norm_num)

end TrEn

/-! ## The number-operator bound for commuting projectors -/

section Number

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Real part of the inner product `⟨v, w⟩`. -/
noncomputable def ipr (v w : V → ℂ) : ℝ := (star v ⬝ᵥ w).re

lemma ipr_self_nonneg (v : V → ℂ) : 0 ≤ ipr v v := by
  unfold ipr
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Complex.mul_re]
  simp only [Complex.star_def, Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg (v i).re, sq_nonneg (v i).im]

lemma ipr_herm (A B : Matrix V V ℂ) (hB : Bᴴ = B) (v : V → ℂ) :
    ipr v ((B * A * B) *ᵥ v) = ipr (B *ᵥ v) (A *ᵥ (B *ᵥ v)) := by
  unfold ipr
  congr 1
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  congr 1
  rw [Matrix.star_mulVec, hB]

lemma ipr_add_right (v w w' : V → ℂ) : ipr v (w + w') = ipr v w + ipr v w' := by
  unfold ipr; rw [dotProduct_add, Complex.add_re]

/-- Number-operator bound: for pairwise commuting orthogonal projectors `Q k`, every vector in
the span of vectors moved by at most `r` of the `Q k` (`k ∈ B`) satisfies
`Σ_{k∈B} ⟨w, Q_k w⟩ ≤ r ⟨w, w⟩`. -/
lemma number_bound {M : ℕ} (Q : Fin M → Matrix V V ℂ) (hQh : ∀ k, (Q k)ᴴ = Q k)
    (hQi : ∀ k, Q k * Q k = Q k) (hQc : ∀ k k', Q k * Q k' = Q k' * Q k)
    (B : Finset (Fin M)) :
    ∀ (r : ℕ) (w : V → ℂ), w ∈ Submodule.span ℂ
        {v | (B.filter (fun k => Q k *ᵥ v ≠ 0)).card ≤ r} →
      ∑ k ∈ B, ipr w (Q k *ᵥ w) ≤ r * ipr w w := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    intro r w _
    simp only [Finset.sum_empty]
    exact mul_nonneg (Nat.cast_nonneg _) (ipr_self_nonneg w)
  | insert k0 B hk0 ih =>
    intro r w hw
    set P := Q k0 with hPdef
    set Pi' := 1 - Q k0 with hPidef
    have hPP : P * P = P := hQi k0
    have hPh : Pᴴ = P := hQh k0
    have hPih : Pi'ᴴ = Pi' := by rw [hPidef, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQh]
    have hPiP : Pi' * P = 0 := by rw [hPidef, Matrix.sub_mul, Matrix.one_mul, hQi, sub_self]
    have hPPi : P * Pi' = 0 := by rw [hPidef, Matrix.mul_sub, Matrix.mul_one, hQi, sub_self]
    have hcomm : ∀ k, Q k * Pi' = Pi' * Q k := by
      intro k; rw [hPidef, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hQc]
    have hdec : ∀ A : Matrix V V ℂ, A * P = P * A → A = Pi' * A * Pi' + P * A * P := by
      intro A hA
      have h1 : Pi' * A * P = 0 := by
        rw [Matrix.mul_assoc, hA, ← Matrix.mul_assoc, hPiP, Matrix.zero_mul]
      have h2 : P * A * Pi' = 0 := by
        rw [← hA, Matrix.mul_assoc, hPPi, Matrix.mul_zero]
      have h3 : A = (Pi' + P) * A * (Pi' + P) := by
        rw [hPidef, sub_add_cancel, Matrix.one_mul, Matrix.mul_one]
      calc A = (Pi' + P) * A * (Pi' + P) := h3
        _ = Pi' * A * Pi' + P * A * P + (Pi' * A * P + P * A * Pi') := by
            simp only [Matrix.add_mul, Matrix.mul_add]; abel
        _ = Pi' * A * Pi' + P * A * P := by rw [h1, h2, add_zero, add_zero]
    have hsplit : ∀ A : Matrix V V ℂ, A * P = P * A →
        ipr w (A *ᵥ w) = ipr (Pi' *ᵥ w) (A *ᵥ (Pi' *ᵥ w)) + ipr (P *ᵥ w) (A *ᵥ (P *ᵥ w)) := by
      intro A hA
      conv_lhs => rw [hdec A hA]
      rw [Matrix.add_mulVec, ipr_add_right, ipr_herm _ _ hPih, ipr_herm _ _ hPh]
    -- the projected vectors lie in the smaller spans
    have hmapPi : Pi' *ᵥ w ∈ Submodule.span ℂ {v | (B.filter (fun k => Q k *ᵥ v ≠ 0)).card ≤ r} := by
      have := Submodule.apply_mem_span_image_of_mem_span (Matrix.mulVecLin Pi') hw
      refine (Submodule.span_le.mpr ?_) this
      rintro _ ⟨v, hv, rfl⟩
      apply Submodule.subset_span
      simp only [Set.mem_setOf_eq, Matrix.mulVecLin_apply] at hv ⊢
      refine le_trans (Finset.card_le_card ?_) (le_trans (Finset.card_le_card
        (Finset.filter_subset_filter _ (Finset.subset_insert k0 B))) hv)
      intro k hk
      simp only [Finset.mem_filter] at hk ⊢
      refine ⟨hk.1, fun h0 => hk.2 ?_⟩
      rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
    have hmapP : P *ᵥ w ∈ Submodule.span ℂ
        {v | (B.filter (fun k => Q k *ᵥ v ≠ 0)).card ≤ r - 1} := by
      have := Submodule.apply_mem_span_image_of_mem_span (Matrix.mulVecLin P) hw
      refine (Submodule.span_le.mpr ?_) this
      rintro _ ⟨v, hv, rfl⟩
      simp only [Set.mem_setOf_eq, Matrix.mulVecLin_apply] at hv
      by_cases hPv : P *ᵥ v = 0
      · simp only [Matrix.mulVecLin_apply, hPv]; exact Submodule.zero_mem _
      · apply Submodule.subset_span
        simp only [Set.mem_setOf_eq, Matrix.mulVecLin_apply]
        have h1 : (insert k0 B).filter (fun k => Q k *ᵥ v ≠ 0) =
            insert k0 (B.filter (fun k => Q k *ᵥ v ≠ 0)) := by
          rw [Finset.filter_insert, if_pos hPv]
        rw [h1, Finset.card_insert_of_notMem (fun h => hk0 (Finset.mem_filter.mp h).1)] at hv
        have hcard : (B.filter (fun k => Q k *ᵥ v ≠ 0)).card ≤ r - 1 := by omega
        refine le_trans (Finset.card_le_card ?_) hcard
        intro k hk
        simp only [Finset.mem_filter] at hk ⊢
        refine ⟨hk.1, fun h0 => hk.2 ?_⟩
        rw [Matrix.mulVec_mulVec, hQc, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
    have hPzero : r = 0 → P *ᵥ w = 0 := by
      intro hr0
      have := Submodule.apply_mem_span_image_of_mem_span (Matrix.mulVecLin P) hw
      have hle : Submodule.span ℂ (Matrix.mulVecLin P '' {v | ((insert k0 B).filter
          (fun k => Q k *ᵥ v ≠ 0)).card ≤ r}) ≤ ⊥ := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨v, hv, rfl⟩
        simp only [Set.mem_setOf_eq, hr0, Nat.le_zero, Finset.card_eq_zero] at hv
        simp only [SetLike.mem_coe, Submodule.mem_bot, Matrix.mulVecLin_apply]
        by_contra hne
        have : k0 ∈ (insert k0 B).filter (fun k => Q k *ᵥ v ≠ 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hne⟩
        rw [hv] at this
        exact Finset.notMem_empty _ this
      simpa using hle this
    have hIH1 := ih r (Pi' *ᵥ w) hmapPi
    have hIH2 := ih (r - 1) (P *ᵥ w) hmapP
    rw [Finset.sum_insert hk0]
    have hterm : ∀ k ∈ B, ipr w (Q k *ᵥ w) =
        ipr (Pi' *ᵥ w) (Q k *ᵥ (Pi' *ᵥ w)) + ipr (P *ᵥ w) (Q k *ᵥ (P *ᵥ w)) :=
      fun k _ => hsplit (Q k) (hQc k k0)
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hww := hsplit 1 (by rw [Matrix.one_mul, Matrix.mul_one])
    simp only [Matrix.one_mulVec] at hww
    have hwP : ipr w (P *ᵥ w) = ipr (P *ᵥ w) (P *ᵥ w) := by
      have := hsplit P rfl
      simp only [Matrix.mulVec_mulVec, hPPi, hPP, Matrix.zero_mulVec] at this
      unfold ipr at this ⊢
      simp only [dotProduct_zero, Complex.zero_re, zero_add] at this
      exact this
    have hP0 := ipr_self_nonneg (P *ᵥ w)
    rcases Nat.eq_zero_or_pos r with hr | hr
    · have h0 := hPzero hr
      have e1 : ipr w (P *ᵥ w) = 0 := by rw [h0]; simp [ipr]
      have e2 : ∑ k ∈ B, ipr (P *ᵥ w) (Q k *ᵥ (P *ᵥ w)) = 0 := by rw [h0]; simp [ipr]
      rw [e1, e2, hr]
      simp only [hr, Nat.cast_zero, zero_mul] at hIH1 ⊢
      linarith
    · have hr1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
        rw [Nat.cast_sub hr]; simp
      rw [hr1] at hIH2
      rw [hwP, hww]
      nlinarith

end Number

section Blocks5

variable {M : ℕ} (β : Fin n → Fin M) (θ : Fin M → (Fin n → c) → ℂ)

lemma Pblk_mul_apply (hθ : ∀ k, DepOn (blk β k) (θ k)) (k k' : Fin M) (hkk : k ≠ k')
    (z z' : Fin n → c) :
    (Pblk β θ k * Pblk β θ k') z z' = θ k z * star (θ k z') * θ k' z * star (θ k' z') *
      (if agree (blk β k ∪ blk β k')ᶜ z z' then 1 else 0) := by
  have hd := blk_disj β k k' hkk
  simp only [Pblk, Matrix.mul_apply, Matrix.of_apply]
  set ws := mix (blk β k) z' z with hws
  have hws1 : agree (blk β k)ᶜ z ws := fun i hi => by
    rw [Finset.mem_compl] at hi; simp [hws, mix, hi]
  have hwsk : agree (blk β k) ws z' := agree_mix_self _ _ _
  have hwsk' : agree (blk β k') ws z := fun i hi => by
    have : i ∉ blk β k := fun h => Finset.disjoint_left.mp hd h hi
    simp [hws, mix, this]
  rw [Finset.sum_eq_single ws]
  · rw [if_pos hws1, hθ k ws z' hwsk, hθ k' ws z hwsk']
    have hiff : agree (blk β k')ᶜ ws z' ↔ agree (blk β k ∪ blk β k')ᶜ z z' := by
      constructor
      · intro h i hi
        rw [Finset.compl_union, Finset.mem_inter] at hi
        rw [← h i hi.2]
        have : i ∉ blk β k := Finset.mem_compl.mp hi.1
        simp [hws, mix, this]
      · intro h i hi
        by_cases hik : i ∈ blk β k
        · exact hwsk i hik
        · have : i ∈ (blk β k ∪ blk β k')ᶜ := by
            rw [Finset.compl_union, Finset.mem_inter]; exact ⟨Finset.mem_compl.mpr hik, hi⟩
          rw [← h i this]; simp [hws, mix, hik]
    by_cases h : agree (blk β k ∪ blk β k')ᶜ z z'
    · rw [if_pos (hiff.mpr h), if_pos h]; ring
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]; ring
  · intro w _ hw
    by_cases h1 : agree (blk β k)ᶜ z w
    · by_cases h2 : agree (blk β k')ᶜ w z'
      · exfalso; apply hw
        funext i
        by_cases hik : i ∈ blk β k
        · have : i ∉ blk β k' := fun h => Finset.disjoint_left.mp hd hik h
          rw [h2 i (Finset.mem_compl.mpr this)]; simp [hws, mix, hik]
        · rw [← h1 i (Finset.mem_compl.mpr hik)]; simp [hws, mix, hik]
      · rw [if_neg h2]; ring
    · rw [if_neg h1]; ring
  · simp

lemma Pblk_comm (hθ : ∀ k, DepOn (blk β k) (θ k)) (k k' : Fin M) :
    Pblk β θ k * Pblk β θ k' = Pblk β θ k' * Pblk β θ k := by
  by_cases hkk : k = k'
  · rw [hkk]
  ext z z'
  rw [Pblk_mul_apply β θ hθ k k' hkk, Pblk_mul_apply β θ hθ k' k (Ne.symm hkk), Finset.union_comm]
  ring

lemma Pblk_fix [Nonempty c] (hθ : ∀ k, DepOn (blk β k) (θ k))
    (hθu : ∀ k, UnitOn (blk β k) (fun _ : Unit => θ k)) (k : Fin M)
    (R : (Fin n → c) → ℂ) (hR : DepOn (blk β k)ᶜ R) :
    Pblk β θ k *ᵥ (fun z => θ k z * R z) = fun z => θ k z * R z := by
  funext z
  simp only [Matrix.mulVec, dotProduct, Pblk, Matrix.of_apply]
  have hu := unit_local (blk β k) (fun _ : Unit => θ k) (fun _ => hθ k) (hθu k) z
  simp only [Fintype.univ_unit, Finset.sum_singleton] at hu
  have e : ∀ w, θ k z * star (θ k w) * (if agree (blk β k)ᶜ z w then (1:ℂ) else 0) *
      (θ k w * R w) = θ k z * R z * ((if agree (blk β k)ᶜ z w then (1:ℂ) else 0) *
        (θ k w * star (θ k w))) := by
    intro w
    by_cases h : agree (blk β k)ᶜ z w
    · rw [if_pos h, hR z w h]; ring
    · rw [if_neg h]; ring
  simp only [e]
  rw [← Finset.mul_sum, hu, mul_one]

end Blocks5

/-- PSD matrices factor as `R Rᴴ`. -/
lemma psd_factor {m : Type} [Fintype m] [DecidableEq m] (J : Matrix m m ℂ) (hJ : J.PosSemidef) :
    ∃ R : Matrix m m ℂ, J = R * Rᴴ := by
  set U : Matrix m m ℂ := (hJ.1.eigenvectorUnitary : Matrix m m ℂ) with hU
  have h := hJ.1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at h
  have hd : (RCLike.ofReal ∘ hJ.1.eigenvalues : m → ℂ) = fun i =>
      ((Real.sqrt (hJ.1.eigenvalues i) : ℝ) : ℂ) * star ((Real.sqrt (hJ.1.eigenvalues i) : ℝ) : ℂ) := by
    funext i
    simp only [Function.comp_apply, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hJ.eigenvalues_nonneg i)]
    rfl
  refine ⟨U * Matrix.diagonal (fun i => ((Real.sqrt (hJ.1.eigenvalues i) : ℝ) : ℂ)), ?_⟩
  rw [Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose, ← Matrix.mul_assoc,
    Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal]
  refine h.trans ?_
  rw [hd]
  rfl


section Blocks6

variable {M : ℕ} (β : Fin n → Fin M) (θ : Fin M → (Fin n → c) → ℂ)

lemma Q_herm (k : Fin M) : (1 - Pblk β θ k)ᴴ = 1 - Pblk β θ k := by
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Pblk_herm]

lemma Q_idem [Nonempty c] (hθ : ∀ k, DepOn (blk β k) (θ k))
    (hθu : ∀ k, UnitOn (blk β k) (fun _ : Unit => θ k)) (k : Fin M) :
    (1 - Pblk β θ k) * (1 - Pblk β θ k) = 1 - Pblk β θ k := by
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, Pblk_idem β θ hθ hθu k]
  abel

lemma Q_comm (hθ : ∀ k, DepOn (blk β k) (θ k)) (k k' : Fin M) :
    (1 - Pblk β θ k) * (1 - Pblk β θ k') = (1 - Pblk β θ k') * (1 - Pblk β θ k) := by
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Pblk_comm β θ hθ k k']
  abel

/-- Equation (B11): `Σ_k w_k ≤ r` for a state built from vectors moved by at most `r` blocks. -/
lemma trace_number_bound [Nonempty c] (hθ : ∀ k, DepOn (blk β k) (θ k))
    (hθu : ∀ k, UnitOn (blk β k) (fun _ : Unit => θ k)) (r : ℕ) {T : Type} [Fintype T]
    [DecidableEq T] (bm : Matrix T T ℂ) (hbm : bm.PosSemidef) (v : T → (Fin n → c) → ℂ)
    (hv : ∀ t, (Finset.univ.filter (fun k => (1 - Pblk β θ k) *ᵥ v t ≠ 0)).card ≤ r)
    (ω : Matrix (Fin n → c) (Fin n → c) ℂ)
    (hω : ∀ z z', ω z z' = ∑ t, ∑ t', bm t t' * v t z * star (v t' z'))
    (htr : ω.trace = 1) :
    ∑ k : Fin M, (1 - (Pblk β θ k * ω).trace.re) ≤ r := by
  obtain ⟨R, hR⟩ := psd_factor bm hbm
  set w : T → (Fin n → c) → ℂ := fun μ => ∑ t, R t μ • v t with hw
  have hωw : ∀ z z', ω z z' = ∑ μ, w μ z * star (w μ z') := by
    intro z z'
    have hRHS : ∑ μ, w μ z * star (w μ z') =
        ∑ μ, ∑ t, ∑ t', R t μ * v t z * (star (R t' μ) * star (v t' z')) := by
      refine Finset.sum_congr rfl fun μ _ => ?_
      simp only [hw, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, star_sum, star_mul']
      rw [Finset.sum_mul_sum]
    rw [hRHS, hω]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t' _ => ?_
    rw [hR, Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Matrix.conjTranspose_apply]
    ring
  have htrA : ∀ A : Matrix (Fin n → c) (Fin n → c) ℂ,
      (A * ω).trace = ∑ μ, star (w μ) ⬝ᵥ (A *ᵥ w μ) := by
    intro A
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hωw, dotProduct, Matrix.mulVec,
      Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
    conv_lhs => rw [Finset.sum_comm]
    conv_lhs => enter [2, x]; rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    conv_lhs => enter [2, μ]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun y _ => ?_
    ring
  have hterm : ∀ k : Fin M, 1 - (Pblk β θ k * ω).trace.re =
      ∑ μ, ipr (w μ) ((1 - Pblk β θ k) *ᵥ w μ) := by
    intro k
    have h1 : (1:ℝ) = (ω.trace).re := by rw [htr]; simp
    have h2 := htrA 1
    rw [Matrix.one_mul] at h2
    rw [h1, h2, htrA]
    simp only [ipr, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re,
      Complex.re_sum, Finset.sum_sub_distrib]
  simp only [hterm]
  rw [Finset.sum_comm]
  have hmem : ∀ μ, w μ ∈ Submodule.span ℂ
      {u | (Finset.univ.filter (fun k => (1 - Pblk β θ k) *ᵥ u ≠ 0)).card ≤ r} := by
    intro μ
    refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact hv t
  have hnb := fun μ => number_bound (fun k => 1 - Pblk β θ k) (Q_herm β θ)
    (Q_idem β θ hθ hθu) (Q_comm β θ hθ) Finset.univ r (w μ) (hmem μ)
  calc ∑ μ, ∑ k, ipr (w μ) ((1 - Pblk β θ k) *ᵥ w μ) ≤ ∑ μ, (r : ℝ) * ipr (w μ) (w μ) :=
        Finset.sum_le_sum fun μ _ => hnb μ
    _ = r * (ω.trace).re := by
        rw [← Finset.mul_sum]
        congr 1
        have h2 := htrA 1
        rw [Matrix.one_mul] at h2
        rw [h2, Complex.re_sum]
        simp only [ipr, Matrix.one_mulVec]
    _ = r := by rw [htr]; simp

end Blocks6

/-! ## Structure of operator-defect generators on product inputs -/

section Defect

variable {a : Type} [Fintype a] [DecidableEq a]

lemma idx_ne' {p k : ℕ} {m : ℕ} (h : m = p + k) (i : Fin p) (l : Fin k) :
    (finCongr h).symm (Fin.castAdd k i) ≠ (finCongr h).symm (Fin.natAdd p l) := by
  intro heq
  have := congrArg Fin.val heq
  simp at this
  omega

lemma idx_cover' {p k : ℕ} {m : ℕ} (h : m = p + k) (q : Fin m) :
    (∃ i : Fin p, (finCongr h).symm (Fin.castAdd k i) = q) ∨
      (∃ l : Fin k, (finCongr h).symm (Fin.natAdd p l) = q) := by
  by_cases hq : q.val < p
  · left; exact ⟨⟨q.val, hq⟩, by ext; simp⟩
  · right; exact ⟨⟨q.val - p, by have := q.isLt; omega⟩, by ext; simp; omega⟩

lemma defect_apply {cc : Type} [Fintype cc] [DecidableEq cc] (V : Matrix cc a ℂ) {r k : ℕ}
    (h : n = (n - r) + k) (π : Equiv.Perm (Fin n)) (L : Matrix (Fin k → cc) (Fin k → a) ℂ)
    (z : Fin n → cc) (x : Fin n → a) :
    ((permMat (c := cc) π) * (Matrix.of (fun y w =>
        (∏ i, V ((splitAt h cc y).1 i) ((splitAt h a w).1 i)) *
          L (splitAt h cc y).2 (splitAt h a w).2) : Matrix (Fin n → cc) (Fin n → a) ℂ) *
      (permMat (c := a) π)ᴴ) z x =
    (∏ i : Fin (n - r), V (z (π ((finCongr h).symm (Fin.castAdd k i))))
        (x (π ((finCongr h).symm (Fin.castAdd k i))))) *
      L (fun l => z (π ((finCongr h).symm (Fin.natAdd (n - r) l))))
        (fun l => x (π ((finCongr h).symm (Fin.natAdd (n - r) l)))) := by
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply, Matrix.conjTranspose_apply, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, star_ite_zero', star_one,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  rfl

end Defect

section Defect2

variable {a : Type} [Fintype a] [DecidableEq a]

/-- The block vector `V^{⊗S} φ`, written on full configurations. -/
noncomputable def blockVec {cc : Type} (V : Matrix cc a ℂ) (S : Finset (Fin n))
    (φ : (Fin n → a) → ℂ) : (Fin n → cc) → ℂ :=
  fun z => (cSc a S)⁻¹ * ∑ x : Fin n → a, (∏ p ∈ S, V (z p) (x p)) * φ x

lemma blockVec_dep {cc : Type} (V : Matrix cc a ℂ) (S : Finset (Fin n)) (φ : (Fin n → a) → ℂ) :
    DepOn S (blockVec V S φ) := by
  intro z z' hz
  unfold blockVec
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  exact Finset.prod_congr rfl fun p hp => by rw [hz p hp]

lemma defect_factor [Nonempty a] {cc : Type} [Fintype cc] [DecidableEq cc] (V : Matrix cc a ℂ)
    {r k : ℕ} (h : n = (n - r) + k) (π : Equiv.Perm (Fin n))
    (L : Matrix (Fin k → cc) (Fin k → a) ℂ) (S : Finset (Fin n))
    (hS : ∀ l : Fin k, π ((finCongr h).symm (Fin.natAdd (n - r) l)) ∉ S)
    (φ ψ' : (Fin n → a) → ℂ) (hφ : DepOn S φ) (hψ' : DepOn Sᶜ ψ') :
    ∃ R : (Fin n → cc) → ℂ, DepOn Sᶜ R ∧ ∀ z,
      (((permMat (c := cc) π) * (Matrix.of (fun y w =>
        (∏ i, V ((splitAt h cc y).1 i) ((splitAt h a w).1 i)) *
          L (splitAt h cc y).2 (splitAt h a w).2) : Matrix (Fin n → cc) (Fin n → a) ℂ) *
      (permMat (c := a) π)ᴴ) *ᵥ (fun x => φ x * ψ' x)) z = blockVec V S φ z * R z := by
  classical
  set i1 : Fin (n - r) → Fin n := fun i => π ((finCongr h).symm (Fin.castAdd k i)) with hi1
  set i2 : Fin k → Fin n := fun l => π ((finCongr h).symm (Fin.natAdd (n - r) l)) with hi2
  have hinj : Function.Injective i1 := by
    intro i i' hii
    have := π.injective hii
    have := congrArg Fin.val this
    simp at this
    exact Fin.ext this
  have himg : (Finset.univ.filter (fun i => i1 i ∈ S)).image i1 = S := by
    ext p
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hp
      rcases idx_cover' h (π.symm p) with ⟨i, hi⟩ | ⟨l, hl⟩
      · refine ⟨i, ?_, ?_⟩ <;> simp only [hi1, hi, Equiv.apply_symm_apply] <;> exact hp
      · exfalso; apply hS l; simp only [hl, Equiv.apply_symm_apply]; exact hp
  set B : (Fin n → cc) → (Fin n → a) → ℂ := fun z x =>
    (∏ i ∈ Finset.univ.filter (fun i => ¬ i1 i ∈ S), V (z (i1 i)) (x (i1 i))) *
      L (fun l => z (i2 l)) (fun l => x (i2 l)) with hB
  have hK : ∀ z x, ((permMat (c := cc) π) * (Matrix.of (fun y w =>
        (∏ i, V ((splitAt h cc y).1 i) ((splitAt h a w).1 i)) *
          L (splitAt h cc y).2 (splitAt h a w).2) : Matrix (Fin n → cc) (Fin n → a) ℂ) *
      (permMat (c := a) π)ᴴ) z x = (∏ p ∈ S, V (z p) (x p)) * B z x := by
    intro z x
    have hprodS : ∏ p ∈ S, V (z p) (x p) =
        ∏ i ∈ Finset.univ.filter (fun i => i1 i ∈ S), V (z (i1 i)) (x (i1 i)) := by
      conv_lhs => rw [← himg]
      rw [Finset.prod_image (fun i _ i' _ hii => hinj hii)]
    rw [defect_apply V h π L z x, hprodS]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i1 i ∈ S)]
    simp only [hB]
    ring
  have hBz : ∀ z z', agree Sᶜ z z' → ∀ x, B z x = B z' x := by
    intro z z' hz x
    simp only [hB]
    congr 1
    · refine Finset.prod_congr rfl fun i hi => ?_
      rw [Finset.mem_filter] at hi
      rw [hz (i1 i) (Finset.mem_compl.mpr hi.2)]
    · congr 1; funext l; exact hz (i2 l) (Finset.mem_compl.mpr (hS l))
  have hBx : ∀ z : Fin n → cc, DepOn Sᶜ (fun x => B z x * ψ' x) := by
    intro z x x' hx
    show B z x * ψ' x = B z x' * ψ' x'
    rw [hψ' x x' hx]
    congr 1
    simp only [hB]
    congr 1
    · refine Finset.prod_congr rfl fun i hi => ?_
      rw [Finset.mem_filter] at hi
      rw [hx (i1 i) (Finset.mem_compl.mpr hi.2)]
    · congr 1; funext l; exact hx (i2 l) (Finset.mem_compl.mpr (hS l))
  have hAx : ∀ z : Fin n → cc, DepOn S (fun x => (∏ p ∈ S, V (z p) (x p)) * φ x) := by
    intro z x x' hx
    show (∏ p ∈ S, V (z p) (x p)) * φ x = (∏ p ∈ S, V (z p) (x' p)) * φ x'
    rw [hφ x x' hx]
    congr 1
    exact Finset.prod_congr rfl fun p hp => by rw [hx p hp]
  refine ⟨fun z => ((Fintype.card a : ℂ) ^ n)⁻¹ * cSc a S * ∑ x, B z x * ψ' x, ?_, ?_⟩
  · intro z z' hz
    show ((Fintype.card a : ℂ) ^ n)⁻¹ * cSc a S * ∑ x, B z x * ψ' x =
      ((Fintype.card a : ℂ) ^ n)⁻¹ * cSc a S * ∑ x, B z' x * ψ' x
    congr 1
    exact Finset.sum_congr rfl fun x _ => by rw [hBz z z' hz x]
  · intro z
    have hs := sum_split S _ _ (hAx z) (hBx z)
    have hd : (Fintype.card a : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast Fintype.card_ne_zero)
    have hc := cSc_ne_zero (c := a) S
    simp only [Matrix.mulVec, dotProduct, hK]
    have e : ∀ x, (∏ p ∈ S, V (z p) (x p)) * B z x * (φ x * ψ' x) =
        ((∏ p ∈ S, V (z p) (x p)) * φ x) * (B z x * ψ' x) := fun x => by ring
    simp only [e]
    unfold blockVec
    have : ∑ x, (∏ p ∈ S, V (z p) (x p)) * φ x * (B z x * ψ' x) =
        ((Fintype.card a : ℂ) ^ n)⁻¹ * ((∑ x, (∏ p ∈ S, V (z p) (x p)) * φ x) *
          (∑ x, B z x * ψ' x)) := by
      rw [← hs]; field_simp
    rw [this]
    field_simp

end Defect2

section Defect3

variable {a : Type} [Fintype a] [DecidableEq a]

lemma sum_prod_sites {cc : Type} [Fintype cc] [DecidableEq cc] (S : Finset (Fin n))
    (F : Fin n → cc → ℂ) :
    ∑ z : Fin n → cc, ∏ p ∈ S, F p (z p) = cSc cc S * ∏ p ∈ S, ∑ e, F p e := by
  classical
  have h1 : ∀ z : Fin n → cc, ∏ p ∈ S, F p (z p) =
      ∏ p, (if p ∈ S then F p (z p) else 1) := fun z => by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]; congr 1; ext; simp
  simp only [h1]
  rw [← Fintype.prod_sum (fun p e => if p ∈ S then F p e else 1)]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun p => p ∈ S)]
  have h2 : ∏ p ∈ Finset.univ.filter (fun p => p ∈ S), ∑ e, (if p ∈ S then F p e else (1:ℂ)) =
      ∏ p ∈ S, ∑ e, F p e := by
    have : Finset.univ.filter (fun p => p ∈ S) = S := by ext; simp
    rw [this]
    exact Finset.prod_congr rfl fun p hp => Finset.sum_congr rfl fun e _ => if_pos hp
  have h3 : ∏ p ∈ Finset.univ.filter (fun p => ¬ p ∈ S), ∑ e : cc, (if p ∈ S then F p e else (1:ℂ)) =
      cSc cc S := by
    rw [Finset.prod_congr rfl fun p hp => Finset.sum_congr rfl fun e _ =>
      if_neg (Finset.mem_filter.mp hp).2]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Finset.prod_const]
    rw [cSc_eq]
    congr 1
    have : (Finset.univ.filter (fun p => ¬ p ∈ S)) = Sᶜ := by ext; simp
    rw [this, Finset.card_compl, Fintype.card_fin]
  rw [h2, h3, mul_comm]

lemma blockVec_unit [Nonempty a] {cc : Type} [Fintype cc] [DecidableEq cc] [Nonempty cc]
    (V : Matrix cc a ℂ) (hV : Vᴴ * V = 1) (S : Finset (Fin n)) (φ : (Fin n → a) → ℂ)
    (hφ : DepOn S φ) (hφu : ∑ x, φ x * star (φ x) = cSc a S) :
    UnitOn S (fun _ : Unit => blockVec V S φ) := by
  unfold UnitOn
  simp only [Fintype.univ_unit, Finset.sum_singleton]
  have hκ : star ((cSc a S)⁻¹) = (cSc a S)⁻¹ := by unfold cSc; rw [star_inv₀]; simp
  have hexp : ∀ z : Fin n → cc, blockVec V S φ z * star (blockVec V S φ z) =
      (cSc a S)⁻¹ * (cSc a S)⁻¹ * ∑ x, ∑ x', (∏ p ∈ S, (V (z p) (x p) * star (V (z p) (x' p)))) *
        (φ x * star (φ x')) := by
    intro z
    simp only [blockVec, star_mul', star_sum, hκ, Finset.sum_mul, Finset.mul_sum, star_prod,
      Finset.prod_mul_distrib]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
    ring
  simp only [hexp]
  rw [← Finset.mul_sum, Finset.sum_comm]
  conv_lhs => enter [2, 2, x]; rw [Finset.sum_comm]
  have hsite : ∀ x x' : Fin n → a, ∑ z : Fin n → cc,
      ∏ p ∈ S, (V (z p) (x p) * star (V (z p) (x' p))) =
        cSc cc S * (if agree S x x' then 1 else 0) := by
    intro x x'
    rw [sum_prod_sites S (fun p e => V e (x p) * star (V e (x' p)))]
    congr 1
    have hVV : ∀ u u' : a, ∑ e, V e u * star (V e u') = if u' = u then 1 else 0 := by
      intro u u'
      have := congrFun (congrFun hV u') u
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at this
      rw [← this]
      exact Finset.sum_congr rfl fun e _ => mul_comm _ _
    simp only [hVV]
    by_cases hag : agree S x x'
    · rw [if_pos hag]
      exact Finset.prod_eq_one fun p hp => if_pos (hag p hp).symm
    · rw [if_neg hag]
      obtain ⟨p, hp, hne⟩ : ∃ p ∈ S, x p ≠ x' p := by
        by_contra hc; push Not at hc; exact hag hc
      exact Finset.prod_eq_zero hp (if_neg (Ne.symm hne))
  simp only [← Finset.sum_mul, hsite]
  have hφx : ∀ x : Fin n → a, ∑ x', (cSc cc S * (if agree S x x' then (1:ℂ) else 0)) *
      (φ x * star (φ x')) = cSc cc S * (φ x * star (φ x)) * cSc a S := by
    intro x
    have : ∀ x', (cSc cc S * (if agree S x x' then (1:ℂ) else 0)) * (φ x * star (φ x')) =
        cSc cc S * (φ x * star (φ x)) * (if agree S x x' then (1:ℂ) else 0) := by
      intro x'
      by_cases h : agree S x x'
      · rw [if_pos h, hφ x x' h]; ring
      · rw [if_neg h]; ring
    simp only [this]
    rw [← Finset.mul_sum, count_agree]
  simp only [hφx]
  rw [← Finset.sum_mul, ← Finset.mul_sum, hφu]
  have := cSc_ne_zero (c := a) S
  field_simp

end Defect3

section Defect4

variable {a : Type} [Fintype a] [DecidableEq a]

lemma card_blk_sum {M : ℕ} (β : Fin n → Fin M) : ∑ k, (blk β k).card = n := by
  have := Finset.card_eq_sum_card_fiberwise (f := β) (s := Finset.univ) (t := Finset.univ)
    (fun i _ => Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at this
  exact this.symm

lemma cS_eq (S : Finset (Fin n)) : cS a S = (Fintype.card a : ℂ) ^ S.card := by
  unfold cS; rw [Fintype.card_fun]; push_cast; congr 1; simp

lemma blockVec_prod [Nonempty a] {cc : Type} {M : ℕ} (β : Fin n → Fin M) (V : Matrix cc a ℂ)
    (φ' : Fin M → (Fin n → a) → ℂ) (hφ' : ∀ k, DepOn (blk β k) (φ' k)) (z : Fin n → cc) :
    ∏ k, blockVec V (blk β k) (φ' k) z = ∑ x, (∏ p, V (z p) (x p)) * ∏ k, φ' k x := by
  set f : Fin M → (Fin n → a) → ℂ := fun k x => (∏ p ∈ blk β k, V (z p) (x p)) * φ' k x with hf
  have hfd : ∀ k, DepOn (blk β k) (f k) := by
    intro k x x' hx
    show (∏ p ∈ blk β k, V (z p) (x p)) * φ' k x = (∏ p ∈ blk β k, V (z p) (x' p)) * φ' k x'
    rw [hφ' k x x' hx]
    congr 1
    exact Finset.prod_congr rfl fun p hp => by rw [hx p hp]
  have hspb := sum_prod_blocks (c := a) (blk β) (blk_disj β) f hfd Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at hspb
  have hprodf : ∀ x, ∏ k, f k x = (∏ p, V (z p) (x p)) * ∏ k, φ' k x := by
    intro x
    simp only [hf, Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_fiberwise Finset.univ β (fun p => V (z p) (x p))
  simp only [hprodf] at hspb
  have hcards : (∏ k, cSc a (blk β k)) * (Fintype.card a : ℂ) ^ n =
      (Fintype.card a : ℂ) ^ (n * M) := by
    have h1 : ∏ k, cS a (blk β k) = (Fintype.card a : ℂ) ^ n := by
      simp only [cS_eq]
      rw [Finset.prod_pow_eq_pow_sum, card_blk_sum]
    rw [← h1, ← Finset.prod_mul_distrib]
    have h2 : ∀ k, cSc a (blk β k) * cS a (blk β k) = (Fintype.card a : ℂ) ^ n := fun k => by
      rw [mul_comm]; exact cS_mul_cSc _
    simp only [h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  have hd : (Fintype.card a : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast Fintype.card_ne_zero)
  have hc : ∏ k, cSc a (blk β k) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => cSc_ne_zero _
  unfold blockVec
  rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  have : ∏ k, ∑ x, (∏ p ∈ blk β k, V (z p) (x p)) * φ' k x = ∏ k, ∑ x, f k x := rfl
  rw [this]
  have key : ∏ k, ∑ x, f k x = (∏ k, cSc a (blk β k)) *
      ∑ x, (∏ p, V (z p) (x p)) * ∏ k, φ' k x := by
    apply mul_left_cancel₀ hd
    rw [← hspb, ← hcards]; ring
  rw [key, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

lemma mul_single_mul_apply3 {α β' : Type} [Fintype α] [DecidableEq α] [Fintype β']
    (K : Matrix β' α ℂ) (u v : α) (y y' : β') :
    (K * Matrix.single u v (1 : ℂ) * Kᴴ) y y' = K y u * star (K y' v) := by
  simp [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply, ite_and,
    Finset.sum_ite_eq, ite_mul]

/-- `Tr_{E^n} (V^{⊗n} ψ)(V^{⊗n} ψ)† = Φ^{⊗n}(ψψ†)`. -/
lemma trEn_tensor {b E : Type} [Fintype b] [DecidableEq b] [Fintype E] [DecidableEq E]
    (Φ : SupOp a b) (V : Matrix (b × E) a ℂ)
    (hV : ∀ X, Φ X = WildeQIT.partialTraceRight (V * X * Vᴴ)) (ψ : (Fin n → a) → ℂ) :
    trEn (Matrix.vecMulVec (fun z => ∑ x, (∏ p, V (z p) (x p)) * ψ x)
      (star (fun z => ∑ x, (∏ p, V (z p) (x p)) * ψ x))) =
      tensorPowMap Φ n (Matrix.vecMulVec ψ (star ψ)) := by
  ext y y'
  have hΦs : ∀ (u u' : a) (q q' : b), Φ (Matrix.single u u' 1) q q' =
      ∑ e : E, V (q, e) u * star (V (q', e) u') := by
    intro u u' q q'
    rw [hV]
    simp only [WildeQIT.partialTraceRight, Matrix.of_apply, mul_single_mul_apply3]
  have hR : tensorPowMap Φ n (Matrix.vecMulVec ψ (star ψ)) y y' =
      ∑ x, ∑ x', ∑ e : Fin n → E, ψ x * star (ψ x') *
        ∏ i, (V (y i, e i) (x i) * star (V (y' i, e i) (x' i))) := by
    unfold tensorPowMap
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, piTensor, Matrix.of_apply, hΦs,
      Matrix.vecMulVec_apply, Pi.star_apply]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
    rw [Fintype.prod_sum (fun i e => V (y i, e) (x i) * star (V (y' i, e) (x' i))),
      Finset.mul_sum]
  have hL : trEn (Matrix.vecMulVec (fun z => ∑ x, (∏ p, V (z p) (x p)) * ψ x)
      (star (fun z => ∑ x, (∏ p, V (z p) (x p)) * ψ x))) y y' =
      ∑ e : Fin n → E, ∑ x, ∑ x', ψ x * star (ψ x') *
        ∏ i, (V (y i, e i) (x i) * star (V (y' i, e i) (x' i))) := by
    simp only [trEn, Matrix.of_apply, Matrix.vecMulVec_apply, Pi.star_apply, star_sum, star_mul']
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
    rw [star_prod, Finset.prod_mul_distrib]
    ring
  rw [hL, hR, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]

end Defect4

section Helpers

lemma qchannel_density {α β' : Type} [Fintype α] [DecidableEq α] [Fintype β']
    (N : WildeQIT.QChannel α β') (ρ : Matrix α α ℂ) (hρ : WildeQIT.IsDensityOperator ρ) :
    WildeQIT.IsDensityOperator (N.apply ρ) := by
  refine ⟨?_, ?_⟩
  · unfold WildeQIT.QChannel.apply
    exact Matrix.posSemidef_sum _ fun i _ => hρ.1.mul_mul_conjTranspose_same (N.K i)
  · unfold WildeQIT.QChannel.apply
    rw [Matrix.trace_sum]
    simp only [Matrix.trace_mul_comm (N.K _ * ρ), ← Matrix.mul_assoc]
    rw [← Matrix.trace_sum, ← Matrix.sum_mul, N.complete, Matrix.one_mul, hρ.2]

lemma ketBra_density {α : Type} [Fintype α] [DecidableEq α] (ψ : α → ℂ) (hψ : IsUnitVec ψ) :
    WildeQIT.IsDensityOperator (ketBra ψ ψ) := by
  refine ⟨?_, ?_⟩
  · have : ketBra ψ ψ = (Matrix.of fun i (_ : Unit) => ψ i) * (Matrix.of fun i (_ : Unit) => ψ i)ᴴ := by
      ext i j; simp [ketBra, Matrix.vecMulVec_apply, Matrix.mul_apply]
    rw [this]; exact Matrix.posSemidef_self_mul_conjTranspose _
  · have h := hψ
    unfold IsUnitVec at h
    simp only [Matrix.trace, Matrix.diag, ketBra, Matrix.vecMulVec_apply, Pi.star_apply]
    rw [← h]
    simp only [dotProduct, Pi.star_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma sum_restrict (S : Finset (Fin n)) (F : ({i // i ∈ S} → c) → ℂ) :
    ∑ z : Fin n → c, F (fun i => z i.1) = cSc c S * ∑ v, F v := by
  rw [sum_split_aux S]
  have : ∀ (v : {i // i ∈ S} → c) (w : {i // i ∉ S} → c),
      F (fun i => (Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun _ => c)).symm (v, w) i.1) =
        F v := by
    intro v w
    congr 1
    funext i
    exact pe_symm_mem S v w i.1 i.2
  simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  rfl

lemma trEn_sub {b E : Type} [Fintype b] [DecidableEq b] [Fintype E] [DecidableEq E]
    (X Y : Matrix (Fin n → b × E) (Fin n → b × E) ℂ) : trEn (X - Y) = trEn X - trEn Y := by
  ext x x'
  simp only [trEn, Matrix.of_apply, Matrix.sub_apply, Finset.sum_sub_distrib]

lemma w_nonneg {M : ℕ} (β : Fin n → Fin M) (θ : Fin M → (Fin n → c) → ℂ) [Nonempty c]
    (hθ : ∀ k, DepOn (blk β k) (θ k)) (hθu : ∀ k, UnitOn (blk β k) (fun _ : Unit => θ k))
    (k : Fin M) (ω : Matrix (Fin n → c) (Fin n → c) ℂ) (hω : WildeQIT.IsDensityOperator ω) :
    0 ≤ 1 - (Pblk β θ k * ω).trace.re := by
  set Q := 1 - Pblk β θ k with hQ
  have h1 : 1 - (Pblk β θ k * ω).trace.re = (Q * ω * Qᴴ).trace.re := by
    rw [Matrix.trace_mul_cycle, Q_herm, Q_idem β θ hθ hθu, Matrix.sub_mul, Matrix.one_mul,
      Matrix.trace_sub, Complex.sub_re, hω.2, Complex.one_re]
  rw [h1]
  have := (hω.1.mul_mul_conjTranspose_same Q).trace_nonneg
  exact (Complex.nonneg_iff.mp this).1

end Helpers

section PartSetup

lemma part_setup (P : Finpartition (Finset.univ : Finset (Fin n))) :
    ∃ (M : ℕ) (βf : Fin n → Fin M), (∀ k, blk βf k ∈ P.parts) ∧
      ∀ g : Finset (Fin n) → ℂ, ∏ I ∈ P.parts, g I = ∏ k, g (blk βf k) := by
  classical
  set e := P.parts.equivFin with he
  refine ⟨P.parts.card, fun i => e ⟨P.part i, P.part_mem.mpr (Finset.mem_univ i)⟩, ?_⟩
  have hset : ∀ k, blk (fun i => e ⟨P.part i, P.part_mem.mpr (Finset.mem_univ i)⟩) k =
      (e.symm k).1 := by
    intro k
    ext i
    simp only [blk, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      have h1 : (⟨P.part i, P.part_mem.mpr (Finset.mem_univ i)⟩ : P.parts) = e.symm k := by
        rw [← h, Equiv.symm_apply_apply]
      have h2 : P.part i = (e.symm k).1 := congrArg Subtype.val h1
      rw [← h2]
      exact P.mem_part (Finset.mem_univ i)
    · intro h
      have h2 : P.part i = (e.symm k).1 := P.part_eq_of_mem (e.symm k).2 h
      have h1 : (⟨P.part i, P.part_mem.mpr (Finset.mem_univ i)⟩ : P.parts) = e.symm k :=
        Subtype.ext h2
      rw [h1, Equiv.apply_symm_apply]
  refine ⟨fun k => by rw [hset k]; exact (e.symm k).2, fun g => ?_⟩
  simp only [hset]
  rw [← Finset.prod_coe_sort P.parts g]
  exact (Equiv.prod_comp e.symm (fun I : P.parts => g I.1)).symm

end PartSetup

section Pure

lemma conj_ketBra_apply {α β' : Type} [Fintype α] [DecidableEq α] (A B : Matrix β' α ℂ)
    (u : α → ℂ) (z z' : β') :
    (A * ketBra u u * Bᴴ) z z' = (A *ᵥ u) z * star ((B *ᵥ u) z') := by
  unfold ketBra
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
  rfl

/-- The defect count: at most `r` blocks are moved. -/
lemma moved_blocks {a b E : Type} [Fintype a] [DecidableEq a] [Nonempty a] [Fintype b]
    [DecidableEq b] [Fintype E] [DecidableEq E] [Nonempty b] [Nonempty E] {M r : ℕ}
    (hr : r ≤ n) (βf : Fin n → Fin M) (VΦ : Matrix (b × E) a ℂ)
    (φ' : Fin M → (Fin n → a) → ℂ) (hφ'd : ∀ k, DepOn (blk βf k) (φ' k))
    (hθu : ∀ k, UnitOn (blk βf k) (fun _ : Unit => blockVec VΦ (blk βf k) (φ' k)))
    (ψ : (Fin n → a) → ℂ) (hψprod : ∀ x, ψ x = ∏ k, φ' k x)
    (Kt : Matrix (Fin n → b × E) (Fin n → a) ℂ) (hKt : Kt ∈ opDefectSet n (n - r) VΦ) :
    (Finset.univ.filter (fun k => (1 - Pblk βf (fun k => blockVec VΦ (blk βf k) (φ' k)) k) *ᵥ
      (Kt *ᵥ ψ) ≠ 0)).card ≤ r := by
  classical
  obtain ⟨kk, h, π, L, hKeq⟩ := hKt
  set G := Finset.univ.image (fun l : Fin kk => π ((finCongr h).symm (Fin.natAdd (n - r) l)))
    with hG
  have hsub : Finset.univ.filter (fun k => (1 - Pblk βf (fun k => blockVec VΦ (blk βf k) (φ' k)) k)
      *ᵥ (Kt *ᵥ ψ) ≠ 0) ⊆ G.image βf := by
    intro k hk
    rw [Finset.mem_filter] at hk
    by_contra hkG
    apply hk.2
    have hS : ∀ l : Fin kk, π ((finCongr h).symm (Fin.natAdd (n - r) l)) ∉ blk βf k := by
      intro l hl
      apply hkG
      rw [Finset.mem_image]
      refine ⟨_, Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩, ?_⟩
      simp only [blk, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      exact hl
    set ψ' : (Fin n → a) → ℂ := fun x => ∏ k' ∈ Finset.univ.erase k, φ' k' x with hψ'
    have hψ'd : DepOn (blk βf k)ᶜ ψ' := by
      refine depOn_prod _ φ' fun k' hk' => depOn_mono (hφ'd k') ?_
      intro i hi
      rw [Finset.mem_compl]
      intro hik
      have hne : k' ≠ k := Finset.ne_of_mem_erase hk'
      exact Finset.disjoint_left.mp (blk_disj βf k' k hne) hi hik
    have hψsplit : ψ = fun x => φ' k x * ψ' x := by
      funext x
      rw [hψprod x]
      exact (Finset.mul_prod_erase Finset.univ (fun k' => φ' k' x) (Finset.mem_univ k)).symm
    obtain ⟨R, hRd, hR⟩ := defect_factor VΦ h π L (blk βf k) hS (φ' k) ψ' (hφ'd k) hψ'd
    have hKψ : Kt *ᵥ ψ = fun z => blockVec VΦ (blk βf k) (φ' k) z * R z := by
      rw [hKeq, hψsplit]; funext z; exact hR z
    rw [hKψ]
    have hfix := Pblk_fix βf (fun k => blockVec VΦ (blk βf k) (φ' k))
      (fun k => blockVec_dep VΦ _ _) hθu k R hRd
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hfix, sub_self]
  refine (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans ?_)
  refine (Finset.card_image_le).trans ?_
  rw [Finset.card_univ, Fintype.card_fin]
  omega

end Pure

section Pure2

theorem pure_bound {a b : Type} [Fintype a] [DecidableEq a] [Nonempty a] [Fintype b]
    [DecidableEq b] [Nonempty b] (Φ : SupOp a b) (hΦ : IsCPTP Φ) (n r ℓ : ℕ) (hn : 1 ≤ n)
    (hr : r ≤ n) (N : SupOp (Fin n → a) (Fin n → b)) (hN : IsChoiAlmostIID n r Φ N)
    (ψ : (Fin n → a) → ℂ) (hψ : IsBlockProductPure ℓ ψ) :
    W1 (N (ketBra ψ ψ) - tensorPowMap Φ n (ketBra ψ ψ)) ≤
      ENNReal.ofReal (4 * Real.sqrt ((ℓ : ℝ) * n * r)) := by
  classical
  obtain ⟨hψu, P, hPℓ, φ, hφu, hψeq⟩ := hψ
  obtain ⟨E, _, _, VΦ, Next, hStine, hNcp, hExt, -, T, _, _, βm, K, hβ, hβtr, -, -, hNx,
    hKmem⟩ := (proposition_1 Φ hΦ n r hn hr N hN.1).1 hN
  haveI : Nonempty E := by
    by_contra hE
    rw [not_nonempty_iff] at hE
    obtain ⟨a0⟩ := (inferInstance : Nonempty a)
    have := congrFun (congrFun hStine.1 a0) a0
    simp [Matrix.mul_apply] at this
  obtain ⟨M, βf, hblk, hprod⟩ := part_setup P
  set φ' : Fin M → (Fin n → a) → ℂ := fun k x => φ (blk βf k) (fun i => x i) with hφ'
  have hφ'd : ∀ k, DepOn (blk βf k) (φ' k) := by
    intro k x x' hx
    show φ (blk βf k) (fun i => x i) = φ (blk βf k) (fun i => x' i)
    congr 1; funext i; exact hx i.1 i.2
  have hφ'u : ∀ k, ∑ x, φ' k x * star (φ' k x) = cSc a (blk βf k) := by
    intro k
    have h1 := hφu (blk βf k) (hblk k)
    unfold IsUnitVec at h1
    have h2 := sum_restrict (c := a) (blk βf k) (fun v => φ (blk βf k) v * star (φ (blk βf k) v))
    simp only [hφ']
    rw [h2]
    have h3 : ∑ v, φ (blk βf k) v * star (φ (blk βf k) v) = 1 := by
      rw [← h1]; simp only [dotProduct, Pi.star_apply]
      exact Finset.sum_congr rfl fun v _ => mul_comm _ _
    rw [h3, mul_one]
  have hψprod : ∀ x, ψ x = ∏ k, φ' k x := by
    intro x
    rw [hψeq]
    exact hprod (fun I => φ I (fun i => x i))
  set θ : Fin M → (Fin n → b × E) → ℂ := fun k => blockVec VΦ (blk βf k) (φ' k) with hθdef
  have hθd : ∀ k, DepOn (blk βf k) (θ k) := fun k => blockVec_dep VΦ _ _
  have hθu : ∀ k, UnitOn (blk βf k) (fun _ : Unit => θ k) := fun k =>
    blockVec_unit VΦ hStine.1 _ _ (hφ'd k) (hφ'u k)
  set ω := Next (ketBra ψ ψ) with hωdef
  have hω : WildeQIT.IsDensityOperator ω := by
    obtain ⟨Nq, hNq⟩ := hNcp
    rw [hωdef, hNq]
    exact qchannel_density Nq _ (ketBra_density ψ hψu)
  have hTheta : ∀ z, Theta θ 0 z = ∑ x, (∏ p, VΦ (z p) (x p)) * ψ x := by
    intro z
    have h1 : Theta θ 0 z = ∏ k, θ k z := by
      unfold Theta
      congr 1
      ext k; simp
    rw [h1, hθdef]
    rw [blockVec_prod βf VΦ φ' hφ'd z]
    exact Finset.sum_congr rfl fun x _ => by rw [hψprod x]
  have htel := telescope_core βf θ hθd hθu ω hω
  have hEq : N (ketBra ψ ψ) - tensorPowMap Φ n (ketBra ψ ψ) =
      trEn (ω - Matrix.of fun z z' => Theta θ 0 z * star (Theta θ 0 z')) := by
    rw [trEn_sub, hωdef, hExt]
    congr 1
    have : (Matrix.of fun z z' => Theta θ 0 z * star (Theta θ 0 z')) =
        Matrix.vecMulVec (fun z => ∑ x, (∏ p, VΦ (z p) (x p)) * ψ x)
          (star (fun z => ∑ x, (∏ p, VΦ (z p) (x p)) * ψ x)) := by
      ext z z'
      simp only [Matrix.of_apply, Matrix.vecMulVec_apply, Pi.star_apply, hTheta]
    rw [this, trEn_tensor Φ VΦ hStine.2 ψ]
    rfl
  rw [hEq]
  refine (W1_trEn _).trans (htel.trans (ENNReal.ofReal_le_ofReal ?_))
  -- the numerical estimate
  set w : Fin M → ℝ := fun k => 1 - (Pblk βf θ k * ω).trace.re with hw
  have hw0 : ∀ k, 0 ≤ w k := fun k => w_nonneg βf θ hθd hθu k ω hω
  have hωv : ∀ z z', ω z z' = ∑ t, ∑ t', βm t t' * (K t *ᵥ ψ) z * star ((K t' *ᵥ ψ) z') := by
    intro z z'
    rw [hωdef, hNx]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, conj_ketBra_apply]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
    ring
  have hv : ∀ t, (Finset.univ.filter (fun k => (1 - Pblk βf θ k) *ᵥ (K t *ᵥ ψ) ≠ 0)).card ≤ r :=
    fun t => moved_blocks hr βf VΦ φ' hφ'd hθu ψ hψprod (K t) (hKmem t)
  have hsum : ∑ k, w k ≤ r :=
    trace_number_bound βf θ hθd hθu r βm hβ (fun t => K t *ᵥ ψ) hv ω hωv hω.2
  have hcard : ∀ k, ((blk βf k).card : ℝ) ≤ ℓ := fun k => by exact_mod_cast hPℓ _ (hblk k)
  have hsq : ∑ k, ((blk βf k).card : ℝ) ^ 2 ≤ ℓ * n := by
    calc ∑ k, ((blk βf k).card : ℝ) ^ 2 ≤ ∑ k, (ℓ : ℝ) * (blk βf k).card := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [sq]
          exact mul_le_mul_of_nonneg_right (hcard k) (Nat.cast_nonneg _)
      _ = ℓ * n := by
          rw [← Finset.mul_sum]
          congr 1
          exact_mod_cast card_blk_sum βf
  have hCS := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun k => ((blk βf k).card : ℝ))
    (fun k => Real.sqrt (w k))
  have hsw : ∑ k, Real.sqrt (w k) ^ 2 = ∑ k, w k :=
    Finset.sum_congr rfl fun k _ => Real.sq_sqrt (hw0 k)
  rw [hsw] at hCS
  calc ∑ k, ((blk βf k).card : ℝ) * (4 * Real.sqrt (w k))
      = 4 * ∑ k, ((blk βf k).card : ℝ) * Real.sqrt (w k) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ 4 * (Real.sqrt (∑ k, ((blk βf k).card : ℝ) ^ 2) * Real.sqrt (∑ k, w k)) :=
        mul_le_mul_of_nonneg_left hCS (by norm_num)
    _ ≤ 4 * (Real.sqrt (ℓ * n) * Real.sqrt r) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (Real.sqrt_le_sqrt hsq)
          (Real.sqrt_le_sqrt hsum) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by norm_num)
    _ = 4 * Real.sqrt ((ℓ : ℝ) * n * r) := by
        rw [← Real.sqrt_mul (by positivity)]

end Pure2

section Final

lemma W1_smul (t : ℝ) (ht : 0 ≤ t) (X : Matrix (Fin n → c) (Fin n → c) ℂ) :
    W1 ((t : ℂ) • X) ≤ ENNReal.ofReal t * W1 X := by
  rcases ht.lt_or_eq with htp | ht0
  · have h0 : ENNReal.ofReal t ≠ 0 := by simpa using htp
    have htop : ENNReal.ofReal t ≠ ⊤ := ENNReal.ofReal_ne_top
    calc W1 ((t : ℂ) • X) ≤ ⨅ (D : Fin n → Matrix (Fin n → c) (Fin n → c) ℂ)
          (_ : (∀ i, (D i).IsHermitian ∧ PtrSiteZero i (D i)) ∧ ∑ i, D i = X),
          ENNReal.ofReal t * ENNReal.ofReal ((1 / 2 : ℝ) * ∑ i, WildeQIT.traceNorm (D i)) := by
          refine le_iInf₂ fun D hD => ?_
          refine (W1_le_of_decomp (fun i => (t : ℂ) • D i) (fun i => ⟨?_, ?_⟩) ?_).trans ?_
          · show ((t:ℂ) • D i)ᴴ = (t:ℂ) • D i
            rw [Matrix.conjTranspose_smul, (hD.1 i).1, Complex.star_def, Complex.conj_ofReal]
          · intro x y
            simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, (hD.1 i).2 x y, mul_zero]
          · rw [← Finset.smul_sum, hD.2]
          · rw [← ENNReal.ofReal_mul ht]
            apply ENNReal.ofReal_le_ofReal
            simp only [tn_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
            rw [← Finset.mul_sum]
            nlinarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => tn_nonneg (D i)]
      _ = ENNReal.ofReal t * W1 X := by
          unfold W1
          rw [ENNReal.mul_iInf_of_ne h0 htop]
          congr 1; funext D
          rw [ENNReal.mul_iInf_of_ne h0 htop]
  · subst ht0
    simp [W1_zero]

lemma qapply_add {α β' : Type} [Fintype α] [DecidableEq α] [Fintype β']
    (Nq : WildeQIT.QChannel α β') (A B : Matrix α α ℂ) :
    Nq.apply (A + B) = Nq.apply A + Nq.apply B := by
  unfold WildeQIT.QChannel.apply
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_add, Matrix.add_mul]

lemma qapply_smul {α β' : Type} [Fintype α] [DecidableEq α] [Fintype β']
    (Nq : WildeQIT.QChannel α β') (k : ℂ) (A : Matrix α α ℂ) :
    Nq.apply (k • A) = k • Nq.apply A := by
  unfold WildeQIT.QChannel.apply
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_smul, Matrix.smul_mul]

lemma tpm_add {a b : Type} [Fintype a] [DecidableEq a] (Φ : SupOp a b) (m : ℕ)
    (A B : Matrix (Fin m → a) (Fin m → a) ℂ) :
    tensorPowMap Φ m (A + B) = tensorPowMap Φ m A + tensorPowMap Φ m B := by
  unfold tensorPowMap
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Matrix.add_apply, add_smul]

lemma tpm_smul {a b : Type} [Fintype a] [DecidableEq a] (Φ : SupOp a b) (m : ℕ) (k : ℂ)
    (A : Matrix (Fin m → a) (Fin m → a) ℂ) :
    tensorPowMap Φ m (k • A) = k • tensorPowMap Φ m A := by
  unfold tensorPowMap
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, mul_smul]

end Final

end P3

open P3 in
/-- Proposition 3, Eqs. (67)-(68), p. 15 (output Wasserstein distance for bounded entanglement
depth): for integers `n ≥ 1`, `0 ≤ r ≤ n`, `1 ≤ ℓ ≤ n` and an `(n r)`-Choi-almost-iid channel `𝒩`
along `Φ`, `(1/n) sup_{ρ ∈ SEP_ℓ(A_1 : ⋯ : A_n)} ‖𝒩(ρ) − Φ^{⊗n}(ρ)‖_{W₁} ≤ 4 √(ℓ r / n)`, with
`‖·‖_{W₁}` the norm of [29] with respect to the output systems `B_1, …, B_n`. -/
theorem solution {a b : Type} [Fintype a] [DecidableEq a] [Nonempty a] [Fintype b] [DecidableEq b]
    [Nonempty b] (Φ : SupOp a b) (hΦ : IsCPTP Φ)
    (n r ℓ : ℕ) (hn : 1 ≤ n) (hr : r ≤ n) (hℓ : 1 ≤ ℓ) (hℓn : ℓ ≤ n)
    (N : SupOp (Fin n → a) (Fin n → b)) (hN : IsChoiAlmostIID n r Φ N) :
    (1 / (n : ℝ≥0∞)) * ⨆ ρ ∈ SEP (a := a) n ℓ, W1 (N ρ - tensorPowMap Φ n ρ) ≤
      ENNReal.ofReal (4 * Real.sqrt ((ℓ : ℝ) * r / n)) := by
  set C := ENNReal.ofReal (4 * Real.sqrt ((ℓ : ℝ) * n * r)) with hC
  obtain ⟨Nq, hNq⟩ := hN.1
  have hconv : Convex ℝ {ρ : Matrix (Fin n → a) (Fin n → a) ℂ |
      W1 (N ρ - tensorPowMap Φ n ρ) ≤ C} := by
    intro x hx y hy s t hs ht hst
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    have hlin : N (s • x + t • y) - tensorPowMap Φ n (s • x + t • y) =
        (s : ℂ) • (N x - tensorPowMap Φ n x) + (t : ℂ) • (N y - tensorPowMap Φ n y) := by
      have e1 : s • x = (s : ℂ) • x := by ext; simp
      have e2 : t • y = (t : ℂ) • y := by ext; simp
      rw [e1, e2, hNq, hNq, hNq, qapply_add, qapply_smul, qapply_smul, tpm_add, tpm_smul, tpm_smul]
      simp only [smul_sub]
      abel
    rw [hlin]
    calc W1 ((s : ℂ) • (N x - tensorPowMap Φ n x) + (t : ℂ) • (N y - tensorPowMap Φ n y))
        ≤ W1 ((s : ℂ) • (N x - tensorPowMap Φ n x)) + W1 ((t : ℂ) • (N y - tensorPowMap Φ n y)) :=
          W1_add _ _
      _ ≤ ENNReal.ofReal s * C + ENNReal.ofReal t * C :=
          add_le_add ((W1_smul s hs _).trans (mul_le_mul' le_rfl hx))
            ((W1_smul t ht _).trans (mul_le_mul' le_rfl hy))
      _ = C := by
          rw [← add_mul, ← ENNReal.ofReal_add hs ht, hst, ENNReal.ofReal_one, one_mul]
  have hsub : {ρ | ∃ ψ : (Fin n → a) → ℂ, IsBlockProductPure ℓ ψ ∧ ρ = ketBra ψ ψ} ⊆
      {ρ : Matrix (Fin n → a) (Fin n → a) ℂ | W1 (N ρ - tensorPowMap Φ n ρ) ≤ C} := by
    rintro ρ ⟨ψ, hψ, rfl⟩
    exact pure_bound Φ hΦ n r ℓ hn hr N hN ψ hψ
  have hall : ∀ ρ ∈ SEP (a := a) n ℓ, W1 (N ρ - tensorPowMap Φ n ρ) ≤ C :=
    fun ρ hρ => convexHull_min hsub hconv hρ
  have hsup : ⨆ ρ ∈ SEP (a := a) n ℓ, W1 (N ρ - tensorPowMap Φ n ρ) ≤ C := iSup₂_le hall
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  calc (1 / (n : ℝ≥0∞)) * ⨆ ρ ∈ SEP (a := a) n ℓ, W1 (N ρ - tensorPowMap Φ n ρ)
      ≤ (1 / (n : ℝ≥0∞)) * C := mul_le_mul' le_rfl hsup
    _ = ENNReal.ofReal (4 * Real.sqrt ((ℓ : ℝ) * r / n)) := by
        rw [hC]
        have h1 : (1 / (n : ℝ≥0∞)) = ENNReal.ofReal (1 / n) := by
          rw [one_div, one_div, ENNReal.ofReal_inv_of_pos hnpos, ENNReal.ofReal_natCast]
        rw [h1, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have h2 : Real.sqrt ((ℓ : ℝ) * n * r) = n * Real.sqrt ((ℓ : ℝ) * r / n) := by
          have h3 : (ℓ : ℝ) * n * r = (n : ℝ) ^ 2 * (ℓ * r / n) := by field_simp
          rw [h3, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnpos.le]
        rw [h2]
        field_simp
