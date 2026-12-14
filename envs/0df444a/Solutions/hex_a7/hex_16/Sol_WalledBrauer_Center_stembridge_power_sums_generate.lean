-- Prove2me | solution 1 for WalledBrauer.Center.stembridge_power_sums_generate
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:14:36.131264+00:00
-- url     : https://prove2.me/submissions/7b4bd39b-9f1a-453a-9da6-387ca73ab6ee

import Mathlib
import Definitions.hex_d5.hex_77.Def_WalledBrauer_Center_Setting

open WalledBrauer.Center
open WalledBrauer.Blocks MvPolynomial

namespace P2M_a71671ba

open MvPolynomial Equiv Finset

section Defs
variable (α β : Type) [Fintype α] [Fintype β]

noncomputable def PS (k : ℕ) : MvPolynomial (α ⊕ β) ℂ :=
  ∑ i : α, X (Sum.inl i) ^ k + (-1) ^ (k + 1) * ∑ j : β, X (Sum.inr j) ^ k

noncomputable def PP : Subalgebra ℂ (MvPolynomial (α ⊕ β) ℂ) :=
  Algebra.adjoin ℂ (Set.range (PS α β))

noncomputable def Del : MvPolynomial (α ⊕ β) ℂ :=
  ∏ a : α, ∏ b : β, (X (Sum.inl a) + X (Sum.inr b))

noncomputable def DD : MvPolynomial (α ⊕ β) ℂ :=
  (∏ b : β, X (Sum.inr b)) * Del α β

end Defs

open Classical in
noncomputable def cS {α β : Type} (a : α) (b : β) (c : ℂ) (v : α ⊕ β) :
    MvPolynomial (Option (α ⊕ β)) ℂ :=
  if v = Sum.inl a then C c * X none else if v = Sum.inr b then -(C c * X none) else X (some v)

def Sym {α β : Type} (f : MvPolynomial (α ⊕ β) ℂ) : Prop :=
  ∀ (σ : Perm α) (τ : Perm β), rename (Sum.map σ τ) f = f

def Canc {α β : Type} (a : α) (b : β) (f : MvPolynomial (α ⊕ β) ℂ) : Prop :=
  bind₁ (cS a b 1) f = bind₁ (cS a b 0) f

def SSs (α β : Type) : Subalgebra ℂ (MvPolynomial (α ⊕ β) ℂ) where
  carrier := {f | Sym f ∧ ∀ a b, Canc a b f}
  mul_mem' := by
    rintro f g ⟨hf1, hf2⟩ ⟨hg1, hg2⟩
    refine ⟨fun σ τ => by rw [map_mul, hf1, hg1], fun a b => ?_⟩
    unfold Canc at *
    rw [map_mul, map_mul, hf2 a b, hg2 a b]
  add_mem' := by
    rintro f g ⟨hf1, hf2⟩ ⟨hg1, hg2⟩
    refine ⟨fun σ τ => by rw [map_add, hf1, hg1], fun a b => ?_⟩
    unfold Canc at *
    rw [map_add, map_add, hf2 a b, hg2 a b]
  algebraMap_mem' := by
    intro c
    refine ⟨fun σ τ => by simp, fun a b => by simp [Canc]⟩

section Easy
variable {α β : Type} [Fintype α] [Fintype β]

lemma PS_sym (k : ℕ) : Sym (PS α β k) := by
  intro σ τ
  simp only [PS, map_add, map_mul, map_sum, map_pow, rename_X, Sum.map_inl, Sum.map_inr, map_neg,
    map_one]
  congr 1
  · exact Equiv.sum_comp σ (fun i => (X (Sum.inl i) : MvPolynomial (α ⊕ β) ℂ) ^ k)
  · congr 1
    exact Equiv.sum_comp τ (fun j => (X (Sum.inr j) : MvPolynomial (α ⊕ β) ℂ) ^ k)

lemma pow_cancel {R : Type} [CommRing R] (x : R) (k : ℕ) : x ^ k + (-1) ^ (k + 1) * (-x) ^ k = 0 := by
  have : (-1 : R) ^ (k + 1) * (-x) ^ k = -(x ^ k) := by
    rw [neg_pow x, ← mul_assoc, ← pow_add, Odd.neg_one_pow ⟨k, by ring⟩, neg_one_mul]
  rw [this, add_neg_cancel]

lemma PS_canc (k : ℕ) (a : α) (b : β) : Canc a b (PS α β k) := by
  classical
  unfold Canc
  have key : ∀ c : ℂ, bind₁ (cS a b c) (PS α β k) =
      (∑ i ∈ univ.erase a, X (some (Sum.inl i)) ^ k
        + (-1) ^ (k + 1) * ∑ j ∈ univ.erase b, X (some (Sum.inr j)) ^ k) +
      ((C c * X none) ^ k + (-1) ^ (k + 1) * (-(C c * X none)) ^ k) := by
    intro c
    simp only [PS, map_add, map_mul, map_sum, map_pow, bind₁_X_right, map_neg, map_one]
    rw [← Finset.add_sum_erase _ _ (mem_univ a), ← Finset.add_sum_erase _ _ (mem_univ b)]
    have h1 : cS a b c (Sum.inl a) = C c * X none := by simp [cS]
    have h2 : cS a b c (Sum.inr b) = -(C c * X none) := by simp [cS]
    have h3 : ∀ i ∈ univ.erase a, cS a b c (Sum.inl i) ^ k = X (some (Sum.inl i)) ^ k := by
      intro i hi; simp [cS, (Finset.mem_erase.mp hi).1]
    have h4 : ∀ j ∈ univ.erase b, cS a b c (Sum.inr j) ^ k = X (some (Sum.inr j)) ^ k := by
      intro j hj; simp [cS, (Finset.mem_erase.mp hj).1]
    rw [h1, h2, Finset.sum_congr rfl h3, Finset.sum_congr rfl h4]
    ring
  rw [key, key, pow_cancel, pow_cancel]

lemma PP_le_SS : PP α β ≤ SSs α β :=
  Algebra.adjoin_le (by rintro _ ⟨k, rfl⟩; exact ⟨PS_sym k, fun a b => PS_canc k a b⟩)

end Easy

/-! ## Evaluation and homogeneous components -/

lemma ev_bind {σ τ : Type} (w : τ → ℂ) (g : σ → MvPolynomial τ ℂ) (p : MvPolynomial σ ℂ) :
    eval w (bind₁ g p) = eval (fun v => eval w (g v)) p :=
  eval₂Hom_bind₁ _ _ _ _

lemma hom_bind {σ τ : Type} (g : σ → MvPolynomial τ ℂ) (hg : ∀ v, (g v).IsHomogeneous 1)
    {p : MvPolynomial σ ℂ} {n : ℕ} (hp : p.IsHomogeneous n) : (bind₁ g p).IsHomogeneous n := by
  have := hp.aeval g hg
  rwa [one_mul, aeval_eq_bind₁] at this

lemma hc_bind {σ τ : Type} (g : σ → MvPolynomial τ ℂ) (hg : ∀ v, (g v).IsHomogeneous 1)
    (n : ℕ) (p : MvPolynomial σ ℂ) :
    bind₁ g (homogeneousComponent n p) = homogeneousComponent n (bind₁ g p) := by
  conv_rhs => rw [← sum_homogeneousComponent p]
  rw [map_sum, map_sum]
  have h : ∀ e, homogeneousComponent n (bind₁ g (homogeneousComponent e p)) =
      if n = e then bind₁ g (homogeneousComponent e p) else 0 := fun e =>
    homogeneousComponent_of_mem (hom_bind g hg (homogeneousComponent_isHomogeneous e p))
  simp_rw [h]
  rw [Finset.sum_ite_eq]
  split_ifs with hn
  · rfl
  · rw [Finset.mem_range, not_lt] at hn
    rw [homogeneousComponent_eq_zero n p (by omega), map_zero]

lemma cS_hom {α β : Type} (a : α) (b : β) (c : ℂ) (v : α ⊕ β) : (cS a b c v).IsHomogeneous 1 := by
  unfold cS
  split_ifs
  · exact (isHomogeneous_X ℂ none).C_mul c
  · exact ((isHomogeneous_X ℂ none).C_mul c).neg
  · exact isHomogeneous_X ℂ _

lemma hc_SS {α β : Type} {f : MvPolynomial (α ⊕ β) ℂ} (hf : f ∈ SSs α β) (n : ℕ) :
    homogeneousComponent n f ∈ SSs α β := by
  refine ⟨fun σ τ => ?_, fun a b => ?_⟩
  · rw [rename_homogeneousComponent, hf.1 σ τ]
  · unfold Canc
    rw [hc_bind _ (cS_hom a b 1), hc_bind _ (cS_hom a b 0), hf.2 a b]

section HcPP
variable {α β : Type} [Fintype α] [Fintype β]

lemma PS_hom (k : ℕ) : (PS α β k).IsHomogeneous k := by
  unfold PS
  refine IsHomogeneous.add (IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_X_pow _ _)) ?_
  have : ((-1 : MvPolynomial (α ⊕ β) ℂ) ^ (k + 1)) = C ((-1) ^ (k + 1)) := by simp
  rw [this]
  exact (IsHomogeneous.sum _ _ _ (fun j _ => isHomogeneous_X_pow _ _)).C_mul _

lemma hc_PP {f : MvPolynomial (α ⊕ β) ℂ} (hf : f ∈ PP α β) (n : ℕ) :
    homogeneousComponent n f ∈ PP α β := by
  let A : Subalgebra ℂ (MvPolynomial (α ⊕ β) ℂ) :=
    { carrier := {f | ∀ n, homogeneousComponent n f ∈ PP α β}
      mul_mem' := by
        intro f g hf hg n
        rw [← sum_homogeneousComponent f, ← sum_homogeneousComponent g, Finset.sum_mul_sum,
          map_sum]
        refine Subalgebra.sum_mem _ (fun i _ => ?_)
        rw [map_sum]
        refine Subalgebra.sum_mem _ (fun j _ => ?_)
        rw [homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous i f).mul
          (homogeneousComponent_isHomogeneous j g))]
        split_ifs
        · exact Subalgebra.mul_mem _ (hf i) (hg j)
        · exact Subalgebra.zero_mem _
      add_mem' := by
        intro f g hf hg n
        rw [map_add]; exact Subalgebra.add_mem _ (hf n) (hg n)
      algebraMap_mem' := by
        intro c n
        rw [MvPolynomial.algebraMap_eq, homogeneousComponent_of_mem (isHomogeneous_C _ c)]
        split_ifs
        · exact Subalgebra.algebraMap_mem _ c
        · exact Subalgebra.zero_mem _ }
  have hle : PP α β ≤ A := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨k, rfl⟩ n
    rw [homogeneousComponent_of_mem (PS_hom k)]
    split_ifs
    · exact Algebra.subset_adjoin ⟨k, rfl⟩
    · exact Subalgebra.zero_mem _
  exact hle hf n

end HcPP

/-! ## Newton identities and the fundamental theorem -/

lemma esymm_mem {σ R : Type} [Fintype σ] [CommRing R] [Algebra ℂ R] (k : ℕ) :
    esymm σ R k ∈ Algebra.adjoin R (Set.range fun j : ℕ => psum σ R (j + 1)) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [esymm_zero]; exact Subalgebra.one_mem _
    · have h := mul_esymm_eq_sum σ R k
      have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
      have e1 : esymm σ R k = algebraMap ℂ (MvPolynomial σ R) (k : ℂ)⁻¹ *
          ((k : MvPolynomial σ R) * esymm σ R k) := by
        rw [← mul_assoc, show (k : MvPolynomial σ R) = algebraMap ℂ _ (k : ℂ) by simp, ← map_mul,
          inv_mul_cancel₀ hk', map_one, one_mul]
      rw [e1, h]
      refine Subalgebra.mul_mem _ ?_ (Subalgebra.mul_mem _ ?_ (Subalgebra.sum_mem _ fun a ha => ?_))
      · rw [IsScalarTower.algebraMap_apply ℂ R (MvPolynomial σ R)]
        exact Subalgebra.algebraMap_mem _ _
      · exact Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _
      · obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp ha
        have ha1' := Finset.HasAntidiagonal.mem_antidiagonal.mp ha1
        have ha : a.1 + a.2 = k ∧ a.1 < k := ⟨ha1', ha2⟩
        refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ ?_ (ih _ ha.2)) ?_
        · exact Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _
        · have : a.2 = (a.2 - 1) + 1 := by omega
          rw [this]; exact Algebra.subset_adjoin ⟨_, rfl⟩

lemma sym_mem_adjoin {σ R : Type} [Fintype σ] [CommRing R] [Algebra ℂ R] (g : MvPolynomial σ R)
    (hg : g.IsSymmetric) : g ∈ Algebra.adjoin R (Set.range fun j : ℕ => psum σ R (j + 1)) := by
  obtain ⟨G, hG⟩ := esymmAlgHom_surjective (σ := σ) R (n := Fintype.card σ) le_rfl ⟨g, hg⟩
  have e : g = aeval (fun i : Fin (Fintype.card σ) => esymm σ R (i + 1)) G := by
    rw [← esymmAlgHom_apply, hG]
  rw [e]
  have h1 : aeval (fun i : Fin (Fintype.card σ) => esymm σ R (i + 1)) G ∈
      Algebra.adjoin R (Set.range fun i : Fin (Fintype.card σ) => esymm σ R (i + 1)) := by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨G, rfl⟩
  exact Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact esymm_mem _) h1

/-! ## Restriction maps -/

noncomputable def gy (α β : Type) : α ⊕ Option β → MvPolynomial (α ⊕ β) ℂ :=
  Sum.elim (fun a => X (Sum.inl a)) (fun o => Option.elim o 0 (fun b => X (Sum.inr b)))

noncomputable def ry (α β : Type) : MvPolynomial (α ⊕ Option β) ℂ →ₐ[ℂ] MvPolynomial (α ⊕ β) ℂ :=
  bind₁ (gy α β)

noncomputable def gx (α β : Type) : Option α ⊕ β → MvPolynomial (α ⊕ β) ℂ :=
  Sum.elim (fun o => Option.elim o 0 (fun a => X (Sum.inl a))) (fun b => X (Sum.inr b))

noncomputable def rx (α β : Type) : MvPolynomial (Option α ⊕ β) ℂ →ₐ[ℂ] MvPolynomial (α ⊕ β) ℂ :=
  bind₁ (gx α β)

noncomputable def gyo (α β : Type) : Option (α ⊕ Option β) → MvPolynomial (Option (α ⊕ β)) ℂ :=
  fun o => Option.elim o (X none) (fun u => rename some (gy α β u))

section MapsLemmas
variable {α β : Type}

lemma gy_hom (v : α ⊕ Option β) : (gy α β v).IsHomogeneous 1 := by
  rcases v with a | (_ | b)
  · exact isHomogeneous_X ℂ _
  · exact isHomogeneous_zero _ _ _
  · exact isHomogeneous_X ℂ _

lemma gx_hom (v : Option α ⊕ β) : (gx α β v).IsHomogeneous 1 := by
  rcases v with (_ | a) | b
  · exact isHomogeneous_zero _ _ _
  · exact isHomogeneous_X ℂ _
  · exact isHomogeneous_X ℂ _

lemma ry_sym {f : MvPolynomial (α ⊕ Option β) ℂ} (hf : Sym f) : Sym (ry α β f) := by
  intro σ τ
  have hfun : (fun i => rename (Sum.map σ τ) (gy α β i)) =
      gy α β ∘ Sum.map σ (Equiv.optionCongr τ) := by
    funext v; rcases v with a | (_ | b) <;> simp [gy]
  have : rename (Sum.map σ τ) (ry α β f) =
      ry α β (rename (Sum.map σ (Equiv.optionCongr τ)) f) := by
    simp only [ry, rename_bind₁, bind₁_rename, hfun]
  rw [this, hf]

lemma ry_canc {f : MvPolynomial (α ⊕ Option β) ℂ} (a : α) (b : β) (hf : Canc a (some b) f) :
    Canc a b (ry α β f) := by
  have key : ∀ c, bind₁ (cS a b c) (ry α β f) =
      bind₁ (gyo α β) (bind₁ (cS a (some b) c) f) := by
    intro c
    have hfun : (fun i => bind₁ (cS a b c) (gy α β i)) =
        (fun i => bind₁ (gyo α β) (cS a (some b) c i)) := by
      funext v
      rcases v with a' | (_ | b')
      · by_cases h : a' = a
        · subst h; simp [gy, gyo, cS]
        · simp [gy, gyo, cS, h]
      · simp [gy, gyo, cS]
      · by_cases h : b' = b
        · subst h; simp [gy, gyo, cS]
        · simp [gy, gyo, cS, h]
    simp only [ry, bind₁_bind₁, hfun]
  unfold Canc at *
  rw [key, key, hf]

lemma ry_SS {f : MvPolynomial (α ⊕ Option β) ℂ} (hf : f ∈ SSs α (Option β)) :
    ry α β f ∈ SSs α β :=
  ⟨ry_sym hf.1, fun a b => ry_canc a b (hf.2 a (some b))⟩

lemma rx_rename (τ : Perm β) (p : MvPolynomial (Option α ⊕ β) ℂ) :
    rx α β (rename (Sum.map id τ) p) = rename (Sum.map id τ) (rx α β p) := by
  have hfun : (gx α β ∘ Sum.map id τ) = (fun i => rename (Sum.map id τ) (gx α β i)) := by
    funext v
    rcases v with (_ | a) | b <;> simp [gx]
  simp only [rx, rename_bind₁, bind₁_rename, hfun]

variable [Fintype α] [Fintype β]

lemma ry_PS (k : ℕ) : ry α β (PS α (Option β) k) = PS α β k + (-1) ^ (k + 1) * 0 ^ k := by
  simp only [ry, PS, map_add, map_mul, map_sum, map_pow, bind₁_X_right, map_neg, map_one,
    Fintype.sum_option, gy, Sum.elim_inl, Sum.elim_inr, Option.elim]
  ring

lemma rx_PS (k : ℕ) : rx α β (PS (Option α) β k) = PS α β k + 0 ^ k := by
  simp only [rx, PS, map_add, map_mul, map_sum, map_pow, bind₁_X_right, map_neg, map_one,
    Fintype.sum_option, gx, Sum.elim_inl, Sum.elim_inr, Option.elim]
  ring

omit [Fintype α] [Fintype β] in
lemma const_mem (S : Subalgebra ℂ (MvPolynomial (α ⊕ β) ℂ)) (k : ℕ) :
    ((-1 : MvPolynomial (α ⊕ β) ℂ) ^ (k + 1) * 0 ^ k) ∈ S :=
  Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _)
    (Subalgebra.pow_mem _ (Subalgebra.zero_mem _) _)

lemma PP_lift {g : MvPolynomial (α ⊕ β) ℂ} (hg : g ∈ PP α β) :
    ∃ F ∈ PP α (Option β), ry α β F = g := by
  have hle : PP α β ≤ (PP α (Option β)).map (ry α β) := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨k, rfl⟩
    have e : PS α β k = ry α β (PS α (Option β) k - (-1) ^ (k + 1) * 0 ^ k) := by
      rw [map_sub, ry_PS]; simp
    rw [e]
    exact Subalgebra.mem_map.mpr ⟨_, Subalgebra.sub_mem _ (Algebra.subset_adjoin ⟨k, rfl⟩)
      (const_mem _ k), rfl⟩
  obtain ⟨F, hF, e⟩ := Subalgebra.mem_map.mp (hle hg)
  exact ⟨F, hF, e⟩

lemma rx_PP {g : MvPolynomial (Option α ⊕ β) ℂ} (hg : g ∈ PP (Option α) β) :
    rx α β g ∈ PP α β := by
  have hle : (PP (Option α) β).map (rx α β) ≤ PP α β := by
    rw [PP, AlgHom.map_adjoin]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    rw [rx_PS]
    exact Subalgebra.add_mem _ (Algebra.subset_adjoin ⟨k, rfl⟩)
      (Subalgebra.pow_mem _ (Subalgebra.zero_mem _) _)
  exact hle ⟨g, hg, rfl⟩

lemma rx_Del : rx α β (Del (Option α) β) = DD α β := by
  rw [Del, Fintype.prod_option, map_mul, map_prod, map_prod, DD, Del]
  congr 1
  · refine Finset.prod_congr rfl (fun b _ => ?_)
    simp [rx, gx]
  · refine Finset.prod_congr rfl (fun a _ => ?_)
    rw [map_prod]
    refine Finset.prod_congr rfl (fun b _ => ?_)
    simp [rx, gx]

end MapsLemmas

/-! ## Renaming the variables -/

section Rename
variable {α β α' β' : Type}

lemma cS_comp (e₁ : α ≃ α') (e₂ : β ≃ β') (a : α') (b : β') (c : ℂ) (v : α ⊕ β) :
    cS a b c (Sum.map e₁ e₂ v) =
      rename (Option.map (Sum.map e₁ e₂)) (cS (e₁.symm a) (e₂.symm b) c v) := by
  rcases v with a' | b'
  · by_cases h : a' = e₁.symm a
    · subst h; simp [cS]
    · have h' : e₁ a' ≠ a := fun h2 => h (by rw [← h2, Equiv.symm_apply_apply])
      simp [cS, h, h']
  · by_cases h : b' = e₂.symm b
    · subst h; simp [cS]
    · have h' : e₂ b' ≠ b := fun h2 => h (by rw [← h2, Equiv.symm_apply_apply])
      simp [cS, h, h']

lemma Canc_rename (e₁ : α ≃ α') (e₂ : β ≃ β') (a : α') (b : β') {p : MvPolynomial (α ⊕ β) ℂ}
    (h : Canc (e₁.symm a) (e₂.symm b) p) : Canc a b (rename (Sum.map e₁ e₂) p) := by
  have key : ∀ c, bind₁ (cS a b c) (rename (Sum.map e₁ e₂) p) =
      rename (Option.map (Sum.map e₁ e₂)) (bind₁ (cS (e₁.symm a) (e₂.symm b) c) p) := by
    intro c
    have hfun : (cS a b c ∘ Sum.map e₁ e₂) =
        (fun v => rename (Option.map (Sum.map e₁ e₂)) (cS (e₁.symm a) (e₂.symm b) c v)) := by
      funext v; exact cS_comp e₁ e₂ a b c v
    rw [bind₁_rename, rename_bind₁, hfun]
  unfold Canc at *
  rw [key, key, h]

lemma Canc_of_sym [DecidableEq α] [DecidableEq β] {p : MvPolynomial (α ⊕ β) ℂ} (hs : Sym p)
    (a₀ : α) (b₀ : β) (h : Canc a₀ b₀ p) (a : α) (b : β) : Canc a b p := by
  have := Canc_rename (Equiv.swap a₀ a) (Equiv.swap b₀ b) a b (p := p)
    (by simpa [Equiv.swap_apply_right] using h)
  rwa [hs] at this

lemma SS_rename (e : β ≃ β') {f : MvPolynomial (α ⊕ β) ℂ} (hf : f ∈ SSs α β) :
    rename (Sum.map id e) f ∈ SSs α β' := by
  refine ⟨fun σ τ => ?_, fun a b => ?_⟩
  · rw [rename_rename]
    have : (Sum.map σ τ ∘ Sum.map id e : α ⊕ β → α ⊕ β') =
        Sum.map id e ∘ Sum.map σ (e.trans (τ.trans e.symm)) := by
      funext x; rcases x with a | b <;> simp
    rw [this, ← rename_rename, hf.1]
  · have := Canc_rename (Equiv.refl α) e a b (hf.2 a (e.symm b))
    simpa using this

lemma PS_rename [Fintype α] [Fintype β] [Fintype β'] (e : β ≃ β') (k : ℕ) :
    rename (Sum.map id e) (PS α β k) = PS α β' k := by
  simp only [PS, map_add, map_mul, map_sum, map_pow, rename_X, Sum.map_inl, Sum.map_inr, map_neg,
    map_one, id_eq]
  congr 2
  exact Equiv.sum_comp e (fun j => (X (Sum.inr j) : MvPolynomial (α ⊕ β') ℂ) ^ k)

lemma PP_rename [Fintype α] [Fintype β] [Fintype β'] (e : β ≃ β') {f : MvPolynomial (α ⊕ β) ℂ}
    (hf : f ∈ PP α β) : rename (Sum.map id e) f ∈ PP α β' := by
  have hle : (PP α β).map (rename (Sum.map id e)) ≤ PP α β' := by
    rw [PP, AlgHom.map_adjoin]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    rw [PS_rename]; exact Algebra.subset_adjoin ⟨k, rfl⟩
  exact hle ⟨f, hf, rfl⟩

lemma transport [Fintype β] [Fintype β'] (e : β ≃ β')
    (ih : ∀ (α : Type) [Fintype α] (d : ℕ) (f : MvPolynomial (α ⊕ β) ℂ), f ∈ SSs α β →
      f.IsHomogeneous d → f ∈ PP α β) :
    ∀ (α : Type) [Fintype α] (d : ℕ) (f : MvPolynomial (α ⊕ β') ℂ), f ∈ SSs α β' →
      f.IsHomogeneous d → f ∈ PP α β' := by
  intro α _ d f hf hd
  have h2 := ih α d _ (SS_rename e.symm hf) (hd.rename_isHomogeneous)
  have h3 := PP_rename e h2
  have e3 : rename (Sum.map id e) (rename (Sum.map id e.symm) f) = f := by
    rw [rename_rename]
    have : (Sum.map id e ∘ Sum.map id e.symm : α ⊕ β' → α ⊕ β') = id := by
      funext x; rcases x with a | b <;> simp
    rw [this]; simp
  rwa [e3] at h3

end Rename

/-! ## The case of no `y`-variables -/

lemma base_case (α : Type) [Fintype α] (f : MvPolynomial (α ⊕ PEmpty.{1}) ℂ) (hf : Sym f) :
    f ∈ PP α PEmpty.{1} := by
  let e : α ⊕ PEmpty.{1} ≃ α := Equiv.sumEmpty α PEmpty
  have hg : (rename e f).IsSymmetric := by
    intro σ
    rw [rename_rename]
    have : (⇑σ ∘ ⇑e) = ⇑e ∘ Sum.map σ id := by
      funext x; rcases x with a | b
      · rfl
      · exact b.elim
    rw [this, ← rename_rename]
    have h1 := hf σ 1
    simp only [Equiv.Perm.coe_one] at h1
    rw [h1]
  have hmem := sym_mem_adjoin (R := ℂ) _ hg
  have hf' : f = rename e.symm (rename e f) := by
    rw [rename_rename]; simp
  rw [hf']
  have hle : (Algebra.adjoin ℂ (Set.range fun j : ℕ => psum α ℂ (j + 1))).map (rename e.symm) ≤
      PP α PEmpty := by
    rw [AlgHom.map_adjoin]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    have : rename e.symm (psum α ℂ (j + 1)) = PS α PEmpty (j + 1) := by
      simp [psum, PS, e]
    rw [this]; exact Algebra.subset_adjoin ⟨_, rfl⟩
  exact hle ⟨_, hmem, rfl⟩

/-! ## The kernel of the `y`-restriction -/

lemma factor {σ : Type} [DecidableEq σ] (v : σ) (g : MvPolynomial σ ℂ) (q : MvPolynomial σ ℂ) :
    (X v - g) ∣ q - bind₁ (Function.update X v g) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have : p + q - bind₁ (Function.update X v g) (p + q) =
        (p - bind₁ (Function.update X v g) p) + (q - bind₁ (Function.update X v g) q) := by
      rw [map_add]; ring
    rw [this]; exact dvd_add hp hq
  | mul_X p w hp =>
    have : p * X w - bind₁ (Function.update X v g) (p * X w) =
        (p - bind₁ (Function.update X v g) p) * X w +
          bind₁ (Function.update X v g) p * (X w - Function.update X v g w) := by
      rw [map_mul, bind₁_X_right]; ring
    rw [this]
    refine dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right ?_ _)
    by_cases h : w = v
    · subst h; simp
    · simp [Function.update_of_ne h]

lemma ev_upd {σ : Type} [DecidableEq σ] (v : σ) (g : MvPolynomial σ ℂ) (q : MvPolynomial σ ℂ)
    (w : σ → ℂ) :
    eval w (bind₁ (Function.update X v g) q) = eval (Function.update w v (eval w g)) q := by
  have hfun : (fun u => eval w (Function.update X v g u)) = Function.update w v (eval w g) := by
    funext u
    by_cases h : u = v
    · subst h; simp
    · simp [Function.update_of_ne h]
  rw [ev_bind, hfun]

lemma prod_dvd {σ ι : Type} [DecidableEq σ] [Fintype ι] [DecidableEq ι] (v : ι → σ)
    (g : ι → MvPolynomial σ ℂ) (q : MvPolynomial σ ℂ)
    (hq : ∀ i w, eval (Function.update w (v i) (eval w (g i))) q = 0)
    (hne : ∀ i j, i ≠ j → ∃ w, eval (Function.update w (v j) (eval w (g j))) (X (v i) - g i) ≠ 0) :
    (∏ i, (X (v i) - g i)) ∣ q := by
  suffices H : ∀ s : Finset ι, (∏ i ∈ s, (X (v i) - g i)) ∣ q from H univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    obtain ⟨m, hm⟩ := ih
    rw [Finset.prod_insert hj, hm, mul_comm (X (v j) - g j)]
    refine mul_dvd_mul_left _ ?_
    have hφq : bind₁ (Function.update X (v j) (g j)) q = 0 := by
      apply MvPolynomial.funext; intro w; rw [ev_upd, hq, map_zero]
    have hφP : bind₁ (Function.update X (v j) (g j)) (∏ i ∈ s, (X (v i) - g i)) ≠ 0 := by
      rw [map_prod, Finset.prod_ne_zero_iff]
      intro i hi hzero
      obtain ⟨w, hw⟩ := hne i j (by rintro rfl; exact hj hi)
      apply hw
      rw [← ev_upd, hzero, map_zero]
    have hφm : bind₁ (Function.update X (v j) (g j)) m = 0 := by
      rw [hm, map_mul] at hφq
      exact (mul_eq_zero.mp hφq).resolve_left hφP
    have := factor (v j) (g j) m
    rwa [hφm, sub_zero] at this

section Kernel
variable {α β : Type} [Fintype α] [Fintype β]

omit [Fintype α] [Fintype β] in
lemma ev_ry (w : α ⊕ β → ℂ) (p : MvPolynomial (α ⊕ Option β) ℂ) :
    eval w (ry α β p) = eval (fun v => eval w (gy α β v)) p := ev_bind _ _ _

omit [Fintype α] [Fintype β] in
lemma kernel_vanish_y [DecidableEq α] [DecidableEq β] {k : MvPolynomial (α ⊕ Option β) ℂ}
    (hk : k ∈ SSs α (Option β)) (hry : ry α β k = 0) (b : Option β) (w : α ⊕ Option β → ℂ) :
    eval (Function.update w (Sum.inr b) 0) k = 0 := by
  have key : ∀ u : α ⊕ Option β → ℂ, u (Sum.inr none) = 0 → eval u k = 0 := by
    intro u hu0
    have : u = fun v => eval (u ∘ Sum.map id some) (gy α β v) := by
      funext v; rcases v with a | (_ | b') <;> simp [gy, hu0]
    rw [this, ← ev_ry, hry, map_zero]
  have hsym := hk.1 1 (Equiv.swap none b)
  have e1 : eval (Function.update w (Sum.inr b) 0) k =
      eval ((Function.update w (Sum.inr b) 0) ∘ Sum.map id (Equiv.swap none b)) k := by
    conv_lhs => rw [← hsym]
    rw [eval_rename]; rfl
  rw [e1]
  exact key _ (by simp)

omit [Fintype α] [Fintype β] in
lemma kernel_vanish_xy [DecidableEq α] [DecidableEq β] {k : MvPolynomial (α ⊕ Option β) ℂ}
    (hk : k ∈ SSs α (Option β)) (hry : ry α β k = 0) (a : α) (b : Option β)
    (w : α ⊕ Option β → ℂ) :
    eval (Function.update w (Sum.inl a) (-(w (Sum.inr b)))) k = 0 := by
  have hc := hk.2 a b
  unfold Canc at hc
  have key : ∀ (c t : ℂ), eval (fun o => Option.elim o t w) (bind₁ (cS a b c) k) =
      eval (Function.update (Function.update w (Sum.inl a) (c * t)) (Sum.inr b) (-(c * t))) k := by
    intro c t
    have hfun : (fun u => eval (fun o => Option.elim o t w) (cS a b c u)) =
        Function.update (Function.update w (Sum.inl a) (c * t)) (Sum.inr b) (-(c * t)) := by
      funext u
      unfold cS
      split_ifs with h1 h2
      · subst h1; simp
      · subst h2; simp
      · simp [Function.update_of_ne h1, Function.update_of_ne h2]
    rw [ev_bind, hfun]
  have h := congrArg (eval (fun o => Option.elim o (-(w (Sum.inr b))) w)) hc
  rw [key, key, one_mul, zero_mul, neg_zero, neg_neg] at h
  have e2 : Function.update (Function.update w (Sum.inl a) (-(w (Sum.inr b)))) (Sum.inr b)
      (w (Sum.inr b)) = Function.update w (Sum.inl a) (-(w (Sum.inr b))) := by
    funext u
    by_cases hu : u = Sum.inr b
    · subst hu; simp
    · simp [Function.update_of_ne hu]
  rw [e2] at h
  rw [h]
  exact kernel_vanish_y hk hry b _

lemma Del_sym : Sym (Del α β) := by
  intro σ τ
  simp only [Del, map_prod, map_add, rename_X, Sum.map_inl, Sum.map_inr]
  rw [Equiv.prod_comp σ (fun a => ∏ b, (X (Sum.inl a) + X (Sum.inr (τ b)) :
    MvPolynomial (α ⊕ β) ℂ))]
  congr 1; funext a
  exact Equiv.prod_comp τ (fun b => (X (Sum.inl a) + X (Sum.inr b) : MvPolynomial (α ⊕ β) ℂ))

lemma DD_sym : Sym (DD α β) := by
  intro σ τ
  rw [DD, map_mul, Del_sym σ τ]
  congr 1
  simp only [map_prod, rename_X, Sum.map_inr]
  exact Equiv.prod_comp τ (fun b => (X (Sum.inr b) : MvPolynomial (α ⊕ β) ℂ))

lemma Del_canc (a : α) (b : β) (c : ℂ) : bind₁ (cS a b c) (Del α β) = 0 := by
  rw [Del, map_prod]
  refine Finset.prod_eq_zero (mem_univ a) ?_
  rw [map_prod]
  refine Finset.prod_eq_zero (mem_univ b) ?_
  simp [cS]

lemma DD_ne : DD α β ≠ 0 := by
  intro h
  have := congrArg (eval (fun _ => (1 : ℂ))) h
  simp [DD, Del] at this

lemma DD_hom : (DD α β).IsHomogeneous (Fintype.card β + Fintype.card α * Fintype.card β) := by
  unfold DD Del
  refine IsHomogeneous.mul ?_ ?_
  · have := IsHomogeneous.prod univ (fun b : β => (X (Sum.inr b) : MvPolynomial (α ⊕ β) ℂ))
      (fun _ => 1) (fun b _ => isHomogeneous_X ℂ _)
    simpa using this
  · have := IsHomogeneous.prod univ
      (fun a : α => ∏ b : β, (X (Sum.inl a) + X (Sum.inr b) : MvPolynomial (α ⊕ β) ℂ))
      (fun _ => Fintype.card β) (fun a _ => by
        have := IsHomogeneous.prod univ (fun b : β => (X (Sum.inl a) + X (Sum.inr b) :
          MvPolynomial (α ⊕ β) ℂ)) (fun _ => 1)
          (fun b _ => (isHomogeneous_X ℂ _).add (isHomogeneous_X ℂ _))
        simpa using this)
    simpa using this

lemma quot_sym {k h : MvPolynomial (α ⊕ β) ℂ} (hk : Sym k) (e : k = DD α β * h) : Sym h := by
  intro σ τ
  have := hk σ τ
  rw [e, map_mul, DD_sym σ τ] at this
  exact mul_left_cancel₀ DD_ne this

omit [Fintype α] [Fintype β] in
lemma zero_of_deg {σ : Type} {N d : ℕ} {D k h : MvPolynomial σ ℂ} (hD : D.IsHomogeneous N)
    (hD0 : D ≠ 0) (hk : k.IsHomogeneous d) (e : k = D * h) (hd : d < N) : k = 0 := by
  by_contra hk0
  have hh0 : h ≠ 0 := by rintro rfl; rw [mul_zero] at e; exact hk0 e
  have h1 := hk.totalDegree hk0
  rw [e, totalDegree_mul_of_isDomain hD0 hh0, hD.totalDegree hD0] at h1
  omega

lemma kernel [DecidableEq α] [DecidableEq β] {k : MvPolynomial (α ⊕ Option β) ℂ}
    (hk : k ∈ SSs α (Option β)) (hry : ry α β k = 0) : ∃ h, k = DD α (Option β) * h := by
  let v : Option α × Option β → α ⊕ Option β := fun i => Option.elim i.1 (Sum.inr i.2) Sum.inl
  let g : Option α × Option β → MvPolynomial (α ⊕ Option β) ℂ :=
    fun i => Option.elim i.1 0 (fun _ => -X (Sum.inr i.2))
  have hprod : ∏ i, (X (v i) - g i) = DD α (Option β) := by
    rw [Fintype.prod_prod_type, Fintype.prod_option]
    simp [v, g, DD, Del]
  have hdvd : (∏ i, (X (v i) - g i)) ∣ k := by
    refine prod_dvd v g k ?_ ?_
    · rintro ⟨_ | a, b⟩ w
      · simpa [v, g] using kernel_vanish_y hk hry b w
      · simpa [v, g] using kernel_vanish_xy hk hry a b w
    · rintro ⟨_ | ai, bi⟩ ⟨_ | aj, bj⟩ hij
      · have hb : bi ≠ bj := fun h => hij (by rw [h])
        exact ⟨fun _ => 1, by simp [v, g, Function.update_apply, hb]⟩
      · exact ⟨fun _ => 1, by simp [v, g, Function.update_apply]⟩
      · refine ⟨fun _ => 1, ?_⟩
        simp only [v, g, Option.elim_none, Option.elim_some, eval_zero, map_sub, map_neg, eval_X,
          Function.update_apply]
        split_ifs <;> simp_all
      · by_cases ha : ai = aj
        · subst ha
          have hb : bi ≠ bj := fun h => hij (by rw [h])
          refine ⟨Function.update (fun _ => 0) (Sum.inr bi) 1, ?_⟩
          simp [v, g, Function.update_apply, hb, Ne.symm hb]
        · refine ⟨fun _ => 1, ?_⟩
          simp [v, g, Function.update_apply, ha]
          try norm_num
  rw [hprod] at hdvd
  exact hdvd

end Kernel

/-! ## Symmetric extension in the `x`-variables -/

noncomputable def rhat (α : Type) (R : Type) [CommRing R] :
    MvPolynomial (Option α) R →ₐ[R] MvPolynomial α R :=
  aeval (fun o => Option.elim o 0 X)

section SymExt
variable {α β : Type} [Fintype α] [Fintype β]

omit [Fintype α] [Fintype β] in
lemma sae_rename (σ : Perm α) (p : MvPolynomial (α ⊕ β) ℂ) :
    sumAlgEquiv ℂ α β (rename (Sum.map σ id) p) = rename σ (sumAlgEquiv ℂ α β p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp =>
    rcases v with a | b
    · simp [hp]
    · simp [hp]

omit [Fintype α] [Fintype β] in
lemma sae_rx (p : MvPolynomial (Option α ⊕ β) ℂ) :
    sumAlgEquiv ℂ α β (rx α β p) = rhat α (MvPolynomial β ℂ) (sumAlgEquiv ℂ (Option α) β p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [rx, rhat]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp =>
    simp only [map_mul]
    rw [hp]
    congr 1
    rcases v with (_ | a) | b
    · simp [rx, rhat, gx]
    · simp [rx, rhat, gx]
    · simp [rx, rhat, gx]

omit [Fintype β] in
lemma rhat_psum (R : Type) [CommRing R] (k : ℕ) :
    rhat α R (psum (Option α) R (k + 1)) = psum α R (k + 1) := by
  simp [rhat, psum, Fintype.sum_option]

omit [Fintype β] in
lemma symExtX (h : MvPolynomial (α ⊕ β) ℂ) (hs : ∀ σ : Perm α, rename (Sum.map σ id) h = h) :
    ∃ H : MvPolynomial (Option α ⊕ β) ℂ, (∀ σ : Perm (Option α), rename (Sum.map σ id) H = H) ∧
      rx α β H = h := by
  have hsym : (sumAlgEquiv ℂ α β h).IsSymmetric := by
    intro σ; rw [← sae_rename, hs]
  have hmem := sym_mem_adjoin (R := MvPolynomial β ℂ) _ hsym
  rw [Algebra.adjoin_range_eq_range_aeval] at hmem
  obtain ⟨G, hG⟩ := hmem
  refine ⟨(sumAlgEquiv ℂ (Option α) β).symm
    (aeval (fun j : ℕ => psum (Option α) (MvPolynomial β ℂ) (j + 1)) G), ?_, ?_⟩
  · intro σ
    have hf : (fun j : ℕ => rename σ (psum (Option α) (MvPolynomial β ℂ) (j + 1))) =
        fun j => psum (Option α) (MvPolynomial β ℂ) (j + 1) := by
      funext j; exact psum_isSymmetric _ _ _ σ
    have h1 : sumAlgEquiv ℂ (Option α) β (rename (Sum.map σ id) ((sumAlgEquiv ℂ (Option α) β).symm
        (aeval (fun j : ℕ => psum (Option α) (MvPolynomial β ℂ) (j + 1)) G))) =
        sumAlgEquiv ℂ (Option α) β ((sumAlgEquiv ℂ (Option α) β).symm
        (aeval (fun j : ℕ => psum (Option α) (MvPolynomial β ℂ) (j + 1)) G)) := by
      rw [sae_rename, AlgEquiv.apply_symm_apply, comp_aeval_apply, hf]
    exact (sumAlgEquiv ℂ (Option α) β).injective h1
  · have hf : (fun j : ℕ => rhat α (MvPolynomial β ℂ) (psum (Option α) (MvPolynomial β ℂ) (j + 1))) =
        fun j => psum α (MvPolynomial β ℂ) (j + 1) := by
      funext j; exact rhat_psum _ j
    have h1 : sumAlgEquiv ℂ α β (rx α β ((sumAlgEquiv ℂ (Option α) β).symm
        (aeval (fun j : ℕ => psum (Option α) (MvPolynomial β ℂ) (j + 1)) G))) =
        sumAlgEquiv ℂ α β h := by
      rw [sae_rx, AlgEquiv.apply_symm_apply, comp_aeval_apply, hf]
      exact hG
    exact (sumAlgEquiv ℂ α β).injective h1

lemma symExt (h : MvPolynomial (α ⊕ β) ℂ) (hs : Sym h) :
    ∃ H : MvPolynomial (Option α ⊕ β) ℂ, Sym H ∧ rx α β H = h := by
  classical
  obtain ⟨H₀, hH₀, hrx⟩ := symExtX h (fun σ => by simpa using hs σ 1)
  have hN : (Fintype.card (Perm β) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨(Fintype.card (Perm β) : ℂ)⁻¹ • ∑ τ : Perm β, rename (Sum.map id τ) H₀, ?_, ?_⟩
  · intro σ τ'
    rw [map_smul, map_sum]
    congr 1
    have : ∀ τ : Perm β, rename (Sum.map σ τ') (rename (Sum.map id τ) H₀) =
        rename (Sum.map id (τ' * τ)) H₀ := by
      intro τ
      rw [rename_rename]
      have e : (Sum.map σ τ' ∘ Sum.map id τ : Option α ⊕ β → Option α ⊕ β) =
          Sum.map id (τ' * τ : Perm β) ∘ Sum.map σ id := by
        funext x; rcases x with a | b <;> rfl
      rw [e, ← rename_rename, hH₀ σ]
    simp_rw [this]
    exact Equiv.sum_comp (Equiv.mulLeft τ') (fun τ => rename (Sum.map id τ) H₀)
  · rw [map_smul, map_sum]
    simp_rw [rx_rename, hrx]
    have : ∀ τ : Perm β, rename (Sum.map id τ) h = h := fun τ => by simpa using hs 1 τ
    simp_rw [this]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ hN, one_smul]

lemma lift_kernel {d : ℕ} {k h : MvPolynomial (α ⊕ β) ℂ} (hk : k.IsHomogeneous d)
    (e : k = DD α β * h) (hh : Sym h) :
    ∃ K ∈ SSs (Option α) β, K.IsHomogeneous d ∧ rx α β K = k := by
  obtain ⟨H, hH, hrx⟩ := symExt h hh
  have hmem : Del (Option α) β * H ∈ SSs (Option α) β := by
    refine ⟨fun σ τ => ?_, fun a b => ?_⟩
    · rw [map_mul, Del_sym σ τ, hH σ τ]
    · unfold Canc; rw [map_mul, map_mul, Del_canc, Del_canc, zero_mul, zero_mul]
  refine ⟨homogeneousComponent d (Del (Option α) β * H), hc_SS hmem d,
    homogeneousComponent_isHomogeneous _ _, ?_⟩
  have : rx α β (homogeneousComponent d (Del (Option α) β * H)) =
      homogeneousComponent d (rx α β (Del (Option α) β * H)) := hc_bind _ gx_hom d _
  rw [this, map_mul, rx_Del, hrx, ← e, homogeneousComponent_eq_self hk]

end SymExt

/-! ## The main induction -/

lemma step_core {β : Type} [Fintype β]
    (ih : ∀ (α : Type) [Fintype α] (d : ℕ) (f : MvPolynomial (α ⊕ β) ℂ), f ∈ SSs α β →
      f.IsHomogeneous d → f ∈ PP α β)
    {α : Type} [Fintype α] {d : ℕ}
    (hup : d ≤ Fintype.card α ∨ ∀ K : MvPolynomial (Option α ⊕ Option β) ℂ,
      K ∈ SSs (Option α) (Option β) → K.IsHomogeneous d → K ∈ PP (Option α) (Option β))
    (f : MvPolynomial (α ⊕ Option β) ℂ) (hf : f ∈ SSs α (Option β)) (hd : f.IsHomogeneous d) :
    f ∈ PP α (Option β) := by
  classical
  have h1 : ry α β f ∈ PP α β := ih α d _ (ry_SS hf) (hom_bind _ gy_hom hd)
  obtain ⟨F₀, hF₀, hF₀e⟩ := PP_lift h1
  have hF : homogeneousComponent d F₀ ∈ PP α (Option β) := hc_PP hF₀ d
  have hFe : ry α β (homogeneousComponent d F₀) = ry α β f := by
    have : ry α β (homogeneousComponent d F₀) = homogeneousComponent d (ry α β F₀) :=
      hc_bind _ gy_hom d _
    rw [this, hF₀e]
    exact homogeneousComponent_eq_self (hom_bind _ gy_hom hd)
  have hk : f - homogeneousComponent d F₀ ∈ SSs α (Option β) :=
    Subalgebra.sub_mem _ hf (PP_le_SS hF)
  have hkd : (f - homogeneousComponent d F₀).IsHomogeneous d :=
    hd.sub (homogeneousComponent_isHomogeneous d F₀)
  have hkry : ry α β (f - homogeneousComponent d F₀) = 0 := by rw [map_sub, hFe, sub_self]
  obtain ⟨h, hh⟩ := kernel hk hkry
  have hfk : f = homogeneousComponent d F₀ + (f - homogeneousComponent d F₀) := by ring
  rw [hfk]
  refine Subalgebra.add_mem _ hF ?_
  rcases hup with hα | hK
  · have : f - homogeneousComponent d F₀ = 0 := by
      refine zero_of_deg DD_hom DD_ne hkd hh ?_
      rw [Fintype.card_option]; nlinarith
    rw [this]; exact Subalgebra.zero_mem _
  · obtain ⟨K, hK1, hK2, hK3⟩ := lift_kernel hkd hh (quot_sym hk.1 hh)
    rw [← hK3]
    exact rx_PP (hK K hK1 hK2)

lemma step_option {β : Type} [Fintype β]
    (ih : ∀ (α : Type) [Fintype α] (d : ℕ) (f : MvPolynomial (α ⊕ β) ℂ), f ∈ SSs α β →
      f.IsHomogeneous d → f ∈ PP α β) :
    ∀ (α : Type) [Fintype α] (d : ℕ) (f : MvPolynomial (α ⊕ Option β) ℂ),
      f ∈ SSs α (Option β) → f.IsHomogeneous d → f ∈ PP α (Option β) := by
  intro α _ d f hf hd
  suffices H : ∀ n (α : Type) [Fintype α], d ≤ Fintype.card α + n →
      ∀ f : MvPolynomial (α ⊕ Option β) ℂ, f ∈ SSs α (Option β) → f.IsHomogeneous d →
        f ∈ PP α (Option β) from H d α (by omega) f hf hd
  intro n
  induction n with
  | zero => intro α _ hα f hf hd; exact step_core ih (Or.inl (by omega)) f hf hd
  | succ n ihn =>
    intro α _ hα f hf hd
    refine step_core ih (Or.inr ?_) f hf hd
    intro K hK hKd
    exact ihn (Option α) (by rw [Fintype.card_option]; omega) K hK hKd

theorem main_hom : ∀ (β : Type) [Fintype β] (α : Type) [Fintype α] (d : ℕ)
    (f : MvPolynomial (α ⊕ β) ℂ), f ∈ SSs α β → f.IsHomogeneous d → f ∈ PP α β := by
  intro β _
  refine Fintype.induction_empty_option (P := fun β [Fintype β] => ∀ (α : Type) [Fintype α]
    (d : ℕ) (f : MvPolynomial (α ⊕ β) ℂ), f ∈ SSs α β → f.IsHomogeneous d → f ∈ PP α β)
    ?_ ?_ ?_ β
  · intro β β' _ e ih
    exact @transport β β' (Fintype.ofEquiv β' e.symm) _ e ih
  · intro α _ d f hf _
    exact base_case α f hf.1
  · intro β _ ih
    exact step_option ih

theorem main (α β : Type) [Fintype α] [Fintype β] (f : MvPolynomial (α ⊕ β) ℂ)
    (hf : f ∈ SSs α β) : f ∈ PP α β := by
  rw [← sum_homogeneousComponent f]
  exact Subalgebra.sum_mem _ (fun n _ =>
    main_hom β α n _ (hc_SS hf n) (homogeneousComponent_isHomogeneous n f))

/-! ## Translation to the platform definition -/

lemma cancelSubst_eq {r s : ℕ} (hr : 0 < r) (hs : 0 < s) :
    cancelSubst hr hs = cS (⟨r - 1, by omega⟩ : Fin r) (⟨0, hs⟩ : Fin s) 1 := by
  funext v
  unfold cancelSubst cS
  split_ifs <;> simp_all

lemma Canc_of_vars {α β : Type} [DecidableEq α] [DecidableEq β] (a : α) (b : β)
    (p : MvPolynomial (α ⊕ β) ℂ) (h : none ∉ (bind₁ (cS a b 1) p).vars) : Canc a b p := by
  obtain ⟨q, hq⟩ := exists_rename_eq_of_vars_subset_range (bind₁ (cS a b 1) p) some
    (Option.some_injective _) (by
      intro x hx
      cases x with
      | none => exact absurd hx h
      | some y => exact ⟨y, rfl⟩)
  unfold Canc
  apply MvPolynomial.funext
  intro w
  have hfun : (fun u => eval w (cS a b 0 u)) =
      (fun u => eval (fun o => Option.elim o 0 (fun u => w (some u))) (cS a b 1 u)) := by
    funext u; unfold cS; split_ifs <;> simp
  have e0 : eval w (bind₁ (cS a b 0) p) =
      eval (fun o => Option.elim o 0 (fun u => w (some u))) (bind₁ (cS a b 1) p) := by
    rw [ev_bind, ev_bind, hfun]
  rw [e0, ← hq, eval_rename, eval_rename]
  rfl

lemma vars_of_Canc {α β : Type} [DecidableEq α] [DecidableEq β] (a : α) (b : β)
    (p : MvPolynomial (α ⊕ β) ℂ) (h : Canc a b p) : none ∉ (bind₁ (cS a b 1) p).vars := by
  unfold Canc at h
  rw [h]
  intro hn
  have := vars_bind₁ (cS a b 0) p hn
  rw [Finset.mem_biUnion] at this
  obtain ⟨u, -, hu⟩ := this
  unfold cS at hu
  split_ifs at hu <;> simp at hu

lemma SS_of_IsSS {r s : ℕ} {p : MvPolynomial (Fin r ⊕ Fin s) ℂ} (hp : IsSupersymmetric p) :
    p ∈ SSs (Fin r) (Fin s) := by
  refine ⟨hp.1, fun a b => ?_⟩
  have hr : 0 < r := a.pos
  have hs : 0 < s := b.pos
  have h0 := hp.2 hr hs
  rw [cancelSubst_eq hr hs] at h0
  exact Canc_of_sym hp.1 _ _ (Canc_of_vars _ _ p h0) a b

lemma IsSS_of_SS {r s : ℕ} {p : MvPolynomial (Fin r ⊕ Fin s) ℂ} (hp : p ∈ SSs (Fin r) (Fin s)) :
    IsSupersymmetric p := by
  refine ⟨hp.1, fun hr hs => ?_⟩
  rw [cancelSubst_eq hr hs]
  exact vars_of_Canc _ _ p (hp.2 _ _)

end P2M_a71671ba

theorem solution (r s : ℕ) (p : MvPolynomial (Fin r ⊕ Fin s) ℂ) :
    IsSupersymmetric p ↔ p ∈ Algebra.adjoin ℂ (Set.range (powerSum (r := r) (s := s))) := by
  show IsSupersymmetric p ↔ p ∈ P2M_a71671ba.PP (Fin r) (Fin s)
  exact ⟨fun hp => P2M_a71671ba.main _ _ p (P2M_a71671ba.SS_of_IsSS hp),
    fun hp => P2M_a71671ba.IsSS_of_SS (P2M_a71671ba.PP_le_SS hp)⟩

