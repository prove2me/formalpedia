-- Prove2me | solution 1 for CorrBoundsPoly.ExactDegree.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:29:38.578626+00:00
-- url     : https://prove2.me/submissions/8b9eda3f-9cce-4fb1-8d12-a460523b91c2

import Mathlib
import Definitions.hex_df.hex_7c.Def_CorrBoundsPoly_ExactDegree_TruncAlg

open CorrBoundsPoly.ExactDegree

namespace P2M_a9c03c8c

open TensorProduct Module

section LinAlg

lemma add_self_End {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (x : Module.End (ZMod 2) M) : x + x = 0 := by
  rw [← two_smul (ZMod 2) x]
  have : (2 : ZMod 2) = 0 := rfl
  rw [this, zero_smul]

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

lemma exists_gen_inv (d : Module.End (ZMod 2) V) :
    ∃ t : Module.End (ZMod 2) V, d * t * d = d := by
  obtain ⟨u, hu⟩ := LinearMap.exists_rightInverse_of_surjective (LinearMap.rangeRestrict d)
    (LinearMap.range_rangeRestrict d)
  obtain ⟨w, hw⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.range d).subtype
    (Submodule.ker_subtype _)
  refine ⟨u ∘ₗ w, ?_⟩
  apply LinearMap.ext
  intro x
  simp only [Module.End.mul_apply, LinearMap.comp_apply]
  have e1 : d x = (LinearMap.range d).subtype (d.rangeRestrict x) := rfl
  have h1 : w (d x) = d.rangeRestrict x := by
    rw [e1]
    exact LinearMap.congr_fun hw _
  rw [h1]
  have h2 : d.rangeRestrict (u (d.rangeRestrict x)) = d.rangeRestrict x :=
    LinearMap.congr_fun hu _
  have e2 : d (u (d.rangeRestrict x)) =
      (LinearMap.range d).subtype (d.rangeRestrict (u (d.rangeRestrict x))) := rfl
  rw [e2, h2]
  rfl

lemma exists_s (d : Module.End (ZMod 2) V) (hd : d * d = 0) :
    ∃ s : Module.End (ZMod 2) V, s * s = 0 ∧ d * s * d = d ∧ s * d * s = s := by
  obtain ⟨t, ht⟩ := exists_gen_inv d
  set s1 := t * d * t with hs1
  have h1 : d * s1 * d = d := by
    have e : d * s1 * d = (d * t * d) * t * d := by simp only [hs1, mul_assoc]
    rw [e, ht, ht]
  have h2 : s1 * d * s1 = s1 := by
    have e : s1 * d * s1 = t * ((d * t * d) * t * d) * t := by simp only [hs1, mul_assoc]
    rw [e, ht, ht]
  refine ⟨s1 - s1 * s1 * d, ?_, ?_, ?_⟩
  · have e1 : s1 * s1 * d * s1 = s1 * s1 := by
      calc s1 * s1 * d * s1 = s1 * (s1 * d * s1) := by simp only [mul_assoc]
        _ = s1 * s1 := by rw [h2]
    have e2 : s1 * s1 * d * s1 * s1 * d = s1 * s1 * s1 * d := by rw [e1]
    calc (s1 - s1 * s1 * d) * (s1 - s1 * s1 * d)
        = s1 * s1 - s1 * s1 * s1 * d - s1 * s1 * d * s1 + s1 * s1 * d * s1 * s1 * d := by
          noncomm_ring
      _ = 0 := by rw [e2, e1]; abel
  · have e1 : d * s1 * s1 * d * d = 0 := by rw [mul_assoc, hd, mul_zero]
    calc d * (s1 - s1 * s1 * d) * d = d * s1 * d - d * s1 * s1 * d * d := by noncomm_ring
      _ = d := by rw [e1, h1, sub_zero]
  · have e1 : s1 * d * s1 * s1 * d = s1 * s1 * d := by rw [h2]
    have e2 : s1 * s1 * d * d = 0 := by rw [mul_assoc, hd, mul_zero]
    have e3 : s1 * s1 * d * d * s1 * s1 * d = 0 := by rw [e2, zero_mul, zero_mul, zero_mul]
    have e4 : s1 * s1 * d * d * s1 = 0 := by rw [e2, zero_mul]
    calc (s1 - s1 * s1 * d) * d * (s1 - s1 * s1 * d)
        = s1 * d * s1 - s1 * d * s1 * s1 * d - s1 * s1 * d * d * s1 +
            s1 * s1 * d * d * s1 * s1 * d := by noncomm_ring
      _ = s1 - s1 * s1 * d := by rw [e1, e3, e4, h2]; abel

variable [FiniteDimensional (ZMod 2) V]

lemma rank_idem (e : Module.End (ZMod 2) V) (he : e * e = e) :
    finrank (ZMod 2) (LinearMap.range e) + finrank (ZMod 2) (LinearMap.range (1 - e)) =
      finrank (ZMod 2) V := by
  have hker : LinearMap.ker e = LinearMap.range (1 - e) := by
    ext x
    constructor
    · intro hx
      rw [LinearMap.mem_ker] at hx
      refine ⟨x, ?_⟩
      simp [hx]
    · rintro ⟨y, rfl⟩
      rw [LinearMap.mem_ker]
      have : (e * (1 - e)) y = 0 := by rw [mul_sub, mul_one, he, sub_self]; rfl
      simpa using this
  rw [← hker]
  exact LinearMap.finrank_range_add_finrank_ker e

lemma rank_orth (p q : Module.End (ZMod 2) V) (hp : p * p = p) (hq : q * q = q)
    (hpq : p * q = 0) (hqp : q * p = 0) :
    finrank (ZMod 2) (LinearMap.range (p + q)) =
      finrank (ZMod 2) (LinearMap.range p) + finrank (ZMod 2) (LinearMap.range q) := by
  have h1 : LinearMap.range (p + q) = LinearMap.range p ⊔ LinearMap.range q := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
    · apply sup_le
      · rintro _ ⟨x, rfl⟩
        refine ⟨p x, ?_⟩
        have : ((p + q) * p) x = p x := by rw [add_mul, hp, hqp, add_zero]
        simpa using this
      · rintro _ ⟨x, rfl⟩
        refine ⟨q x, ?_⟩
        have : ((p + q) * q) x = q x := by rw [add_mul, hq, hpq, zero_add]
        simpa using this
  have h2 : LinearMap.range p ⊓ LinearMap.range q = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨⟨y, rfl⟩, ⟨z, hz⟩⟩
    rw [Submodule.mem_bot]
    have e1 : (p * p) y = p y := by rw [hp]
    have e2 : (p * q) z = 0 := by rw [hpq]; rfl
    simp only [Module.End.mul_apply] at e1 e2
    rw [← e1, ← hz, e2]
  have := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range p) (LinearMap.range q)
  rw [h2, finrank_bot, add_zero, ← h1] at this
  exact this

lemma key_rank (D S : Module.End (ZMod 2) V) (hD : D * D = 0) (hS : S * S = 0)
    (hDSD : D * S * D = D) :
    (finrank (ZMod 2) V : ℤ) - 2 * finrank (ZMod 2) (LinearMap.range D) =
      finrank (ZMod 2) (LinearMap.range (1 - D * S - S * D)) := by
  have he1 : (D * S) * (D * S) = D * S := by
    calc (D * S) * (D * S) = (D * S * D) * S := by simp only [mul_assoc]
      _ = D * S := by rw [hDSD]
  have he2 : (S * D) * (S * D) = S * D := by
    calc (S * D) * (S * D) = S * (D * S * D) := by simp only [mul_assoc]
      _ = S * D := by rw [hDSD]
  have h12 : (D * S) * (S * D) = 0 := by
    calc (D * S) * (S * D) = D * (S * S) * D := by simp only [mul_assoc]
      _ = 0 := by rw [hS, mul_zero, zero_mul]
  have h21 : (S * D) * (D * S) = 0 := by
    calc (S * D) * (D * S) = S * (D * D) * S := by simp only [mul_assoc]
      _ = 0 := by rw [hD, mul_zero, zero_mul]
  have hr1eq : LinearMap.range (D * S) = LinearMap.range D := by
    apply le_antisymm
    · exact LinearMap.range_comp_le_range S D
    · calc LinearMap.range D = LinearMap.range ((D * S) * D) := by rw [hDSD]
        _ ≤ LinearMap.range (D * S) := LinearMap.range_comp_le_range D (D * S)
  have hr1 : finrank (ZMod 2) (LinearMap.range (D * S)) = finrank (ZMod 2) (LinearMap.range D) := by
    rw [hr1eq]
  have hr2 : finrank (ZMod 2) (LinearMap.range (S * D)) = finrank (ZMod 2) (LinearMap.range D) := by
    apply le_antisymm
    · rw [Module.End.mul_eq_comp, LinearMap.range_comp]
      exact Submodule.finrank_map_le _ _
    · calc finrank (ZMod 2) (LinearMap.range D) = finrank (ZMod 2) (LinearMap.range (D * (S * D))) := by
            rw [← mul_assoc, hDSD]
        _ ≤ finrank (ZMod 2) (LinearMap.range (S * D)) := by
            rw [Module.End.mul_eq_comp D, LinearMap.range_comp]
            exact Submodule.finrank_map_le _ _
  have hsum := rank_orth (D * S) (S * D) he1 he2 h12 h21
  have hidem : (D * S + S * D) * (D * S + S * D) = D * S + S * D := by
    rw [add_mul, mul_add, mul_add, he1, he2, h12, h21, add_zero, zero_add]
  have hi := rank_idem (D * S + S * D) hidem
  have hsub : (1 : Module.End (ZMod 2) V) - (D * S + S * D) = 1 - D * S - S * D := by abel
  rw [hsub, hsum, hr1, hr2] at hi
  omega

end LinAlg

section Tensor

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
variable {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] [FiniteDimensional (ZMod 2) W]

lemma finrank_range_map (f : Module.End (ZMod 2) V) (g : Module.End (ZMod 2) W) :
    finrank (ZMod 2) (LinearMap.range (TensorProduct.map f g)) =
      finrank (ZMod 2) (LinearMap.range f) * finrank (ZMod 2) (LinearMap.range g) := by
  have h1 : TensorProduct.map f g =
      TensorProduct.map (LinearMap.range f).subtype (LinearMap.range g).subtype ∘ₗ
        TensorProduct.map f.rangeRestrict g.rangeRestrict := by
    rw [← TensorProduct.map_comp]
    rfl
  have hsurj : Function.Surjective (TensorProduct.map f.rangeRestrict g.rangeRestrict) :=
    TensorProduct.map_surjective (LinearMap.surjective_rangeRestrict f)
      (LinearMap.surjective_rangeRestrict g)
  have hinj : Function.Injective
      (TensorProduct.map (LinearMap.range f).subtype (LinearMap.range g).subtype) :=
    TensorProduct.map_injective_of_flat_flat _ _ (Submodule.injective_subtype _)
      (Submodule.injective_subtype _)
  rw [h1, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hsurj)]
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_tensorProduct]

local notation "T" => TensorProduct.map

omit [FiniteDimensional (ZMod 2) V] [FiniteDimensional (ZMod 2) W] in
lemma T_mul (a a' : Module.End (ZMod 2) V) (b b' : Module.End (ZMod 2) W) :
    T a b * T a' b' = T (a * a') (b * b') := (TensorProduct.map_mul a a' b b').symm

theorem tensor_main (d : Module.End (ZMod 2) V) (e : Module.End (ZMod 2) W)
    (hd : d * d = 0) (he : e * e = 0) :
    (finrank (ZMod 2) (V ⊗[ZMod 2] W) : ℤ) -
        2 * finrank (ZMod 2) (LinearMap.range (T d 1 + T 1 e)) =
      ((finrank (ZMod 2) V : ℤ) - 2 * finrank (ZMod 2) (LinearMap.range d)) *
        ((finrank (ZMod 2) W : ℤ) - 2 * finrank (ZMod 2) (LinearMap.range e)) := by
  obtain ⟨s, hs2, hdsd, hsds⟩ := exists_s d hd
  obtain ⟨t, ht2, hete, htet⟩ := exists_s e he
  set π := 1 - d * s - s * d with hπ
  set ρ := 1 - e * t - t * e with hρ
  have hV := key_rank d s hd hs2 hdsd
  have hW := key_rank e t he ht2 hete
  have hdπ : d * π = 0 := by
    calc d * π = d - d * d * s - d * s * d := by rw [hπ]; noncomm_ring
      _ = 0 := by rw [hd, hdsd]; noncomm_ring
  have hπd : π * d = 0 := by
    calc π * d = d - d * s * d - s * (d * d) := by rw [hπ]; noncomm_ring
      _ = 0 := by rw [hd, hdsd]; noncomm_ring
  have hsπ : s * π = 0 := by
    calc s * π = s - s * d * s - s * s * d := by rw [hπ]; noncomm_ring
      _ = 0 := by rw [hs2, hsds]; noncomm_ring
  have hπs : π * s = 0 := by
    calc π * s = s - d * (s * s) - s * d * s := by rw [hπ]; noncomm_ring
      _ = 0 := by rw [hs2, hsds]; noncomm_ring
  have hπ1 : d * s + s * d + π = 1 := by rw [hπ]; abel
  have hete' : e * t * e = e := hete
  set D := T d 1 + T 1 e with hD
  set S := T s 1 + T π t with hS
  have hD2 : D * D = 0 := by
    rw [hD]
    simp only [mul_add, add_mul, T_mul, mul_one, one_mul, hd, he, TensorProduct.map_zero_left,
      TensorProduct.map_zero_right, zero_add, add_zero]
    exact add_self_End _
  have hS2 : S * S = 0 := by
    rw [hS]
    simp only [mul_add, add_mul, T_mul, mul_one, one_mul, hs2, hsπ, hπs, ht2,
      TensorProduct.map_zero_left, TensorProduct.map_zero_right, zero_add, add_zero]
  have hDS : D * S = T (d * s) 1 + T s e + T π (e * t) := by
    rw [hD, hS]
    simp only [mul_add, add_mul, T_mul, mul_one, one_mul, hdπ, TensorProduct.map_zero_left,
      zero_add, add_zero]
  have hSD : S * D = T (s * d) 1 + T s e + T π (t * e) := by
    rw [hD, hS]
    simp only [mul_add, add_mul, T_mul, mul_one, one_mul, hπd, TensorProduct.map_zero_left,
      zero_add, add_zero]
    abel
  have hDSD : D * S * D = D := by
    rw [hDS, hD]
    simp only [mul_add, add_mul, T_mul, mul_one, one_mul, he, hπd, hdsd, hete',
      TensorProduct.map_zero_left, TensorProduct.map_zero_right, zero_add, add_zero]
    have h1e : T 1 e = T (d * s) e + T (s * d) e + T π e := by
      rw [← TensorProduct.map_add_left, ← TensorProduct.map_add_left, hπ1]
    rw [h1e]
    abel
  have hP : 1 - D * S - S * D = T π ρ := by
    rw [hDS, hSD]
    have e1 : T π ρ = T π 1 - T π (e * t) - T π (t * e) := by
      have : T π 1 = T π ρ + T π (e * t) + T π (t * e) := by
        rw [← TensorProduct.map_add_right, ← TensorProduct.map_add_right, hρ]
        congr 1
        abel
      rw [this]
      abel
    have e2 : (1 : Module.End (ZMod 2) (V ⊗[ZMod 2] W)) = T (d * s) 1 + T (s * d) 1 + T π 1 := by
      rw [← TensorProduct.map_add_left, ← TensorProduct.map_add_left, hπ1, TensorProduct.map_one]
    rw [e1, e2]
    have e3 : T s e + T s e = 0 := add_self_End _
    calc T (d * s) 1 + T (s * d) 1 + T π 1 - (T (d * s) 1 + T s e + T π (e * t)) -
          (T (s * d) 1 + T s e + T π (t * e))
        = T π 1 - T π (e * t) - T π (t * e) - (T s e + T s e) := by abel
      _ = T π 1 - T π (e * t) - T π (t * e) := by rw [e3, sub_zero]
  have hmain := key_rank D S hD2 hS2 hDSD
  rw [hP, finrank_range_map] at hmain
  rw [hmain, hV, hW]
  push_cast
  ring

end Tensor


section Trunc

/-- The defining ideal of the truncated algebra. -/
noncomputable abbrev Iid (ι : Type*) : Ideal (MvPolynomial ι (ZMod 2)) :=
  Ideal.span (Set.range fun i : ι => (MvPolynomial.X i : MvPolynomial ι (ZMod 2)) ^ 2)

lemma mem_Iid_iff {ι : Type*} (x : MvPolynomial ι (ZMod 2)) :
    x ∈ Iid ι ↔ ∀ m ∈ x.support, ∃ i, 2 ≤ m i := by
  have h : Iid ι = Ideal.span ((fun s => MvPolynomial.monomial s (1 : ZMod 2)) ''
      Set.range (fun i : ι => Finsupp.single i 2)) := by
    unfold Iid
    congr 1
    rw [← Set.range_comp]
    congr 1
    funext i
    simp [MvPolynomial.X_pow_eq_monomial]
  rw [h, MvPolynomial.mem_ideal_span_monomial_image]
  simp [Finsupp.single_le_iff]

variable {ι : Type*} [Fintype ι]

/-- exponent vectors of multilinear monomials -/
noncomputable def ex (f : ι → Fin 2) : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => (f i : ℕ))

lemma ex_apply (f : ι → Fin 2) (i : ι) : ex f i = (f i : ℕ) := rfl

lemma ex_injective : Function.Injective (ex (ι := ι)) := by
  intro f g h
  funext i
  have := congrArg (fun m => m i) h
  simp only [ex_apply] at this
  exact Fin.ext this

/-- the multilinear monomial basis vectors -/
noncomputable def bv (f : ι → Fin 2) : TruncAlg ι := toTrunc (MvPolynomial.monomial (ex f) 1)

lemma mk_smul (c : ZMod 2) (x : MvPolynomial ι (ZMod 2)) :
    (Ideal.Quotient.mk (Iid ι) (c • x) : TruncAlg ι) = c • Ideal.Quotient.mk (Iid ι) x := by
  exact map_smul (Ideal.Quotient.mkₐ (ZMod 2) (Iid ι)) c x

lemma bv_li : LinearIndependent (ZMod 2) (bv (ι := ι)) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  by_contra hne
  have h1 : (∑ j ∈ s, MvPolynomial.monomial (ex j) (g j)) ∈ Iid ι := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← hg, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [bv, toTrunc, ← mk_smul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [mem_Iid_iff] at h1
  have hmem : ex i ∈ (∑ j ∈ s, MvPolynomial.monomial (ex j) (g j)).support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum, Finset.sum_eq_single i]
    · rw [MvPolynomial.coeff_monomial, if_pos rfl]
      exact hne
    · intro j _ hji
      rw [MvPolynomial.coeff_monomial, if_neg]
      exact fun h => hji (ex_injective h)
    · intro h
      exact absurd hi h
  obtain ⟨k, hk⟩ := h1 _ hmem
  rw [ex_apply] at hk
  have := (i k).isLt
  omega

lemma bv_span : ⊤ ≤ Submodule.span (ZMod 2) (Set.range (bv (ι := ι))) := by
  classical
  intro x _
  obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [F.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m _ => ?_
  by_cases hm : ∀ i, m i ≤ 1
  · have hex : m = ex (fun i => ⟨m i, by have := hm i; omega⟩) := by
      ext i
      simp [ex_apply]
    have : (Ideal.Quotient.mk (Iid ι) (MvPolynomial.monomial m (F.coeff m)) : TruncAlg ι) =
        F.coeff m • bv (fun i => ⟨m i, by have := hm i; omega⟩) := by
      rw [bv, toTrunc, ← mk_smul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one, ← hex]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · push_neg at hm
    obtain ⟨i, hi⟩ := hm
    have : MvPolynomial.monomial m (F.coeff m) ∈ Iid ι := by
      rw [mem_Iid_iff]
      intro m' hm'
      have := MvPolynomial.support_monomial_subset hm'
      rw [Finset.mem_singleton] at this
      subst this
      exact ⟨i, by omega⟩
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr this]
    exact Submodule.zero_mem _

/-- the multilinear monomial basis -/
noncomputable def truncBasis (ι : Type*) [Fintype ι] : Basis (ι → Fin 2) (ZMod 2) (TruncAlg ι) :=
  Basis.mk bv_li bv_span

instance instFD : FiniteDimensional (ZMod 2) (TruncAlg ι) :=
  Module.Finite.of_basis (truncBasis ι)

lemma finrank_trunc : finrank (ZMod 2) (TruncAlg ι) = 2 ^ Fintype.card ι := by
  classical
  rw [Module.finrank_eq_card_basis (truncBasis ι), Fintype.card_fun, Fintype.card_fin]

/-- squares of elements without constant term vanish in characteristic two -/
lemma sq_mem (f : MvPolynomial ι (ZMod 2)) (p : ℕ) (hp : 1 ≤ p) (hf : f.IsHomogeneous p) :
    f * f ∈ Iid ι := by
  have hchar : ∀ a b : MvPolynomial ι (ZMod 2), (a + b) * (a + b) = a * a + b * b := by
    intro a b
    have h2 : (2 : MvPolynomial ι (ZMod 2)) = 0 := by
      rw [← map_ofNat (MvPolynomial.C (σ := ι) (R := ZMod 2)) 2,
        show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl, map_zero]
    have : (a + b) * (a + b) = a * a + b * b + 2 * (a * b) := by ring
    rw [this, h2, zero_mul, add_zero]
  have hsum : ∀ s : Finset (ι →₀ ℕ), (∀ m ∈ s, m ∈ f.support) →
      (∑ m ∈ s, MvPolynomial.monomial m (f.coeff m)) *
        (∑ m ∈ s, MvPolynomial.monomial m (f.coeff m)) ∈ Iid ι := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert m s hm ih =>
      intro hs
      rw [Finset.sum_insert hm, hchar]
      refine Ideal.add_mem _ ?_ (ih fun m' hm' => hs m' (Finset.mem_insert_of_mem hm'))
      have hmf : m ∈ f.support := hs m (Finset.mem_insert_self m s)
      have hw : Finsupp.weight 1 m = p := hf (MvPolynomial.mem_support_iff.mp hmf)
      have hm0 : ∃ i, 1 ≤ m i := by
        by_contra hcon
        push_neg at hcon
        have : m = 0 := by
          ext i
          have := hcon i
          simp only [Finsupp.coe_zero, Pi.zero_apply]
          omega
        rw [this, map_zero] at hw
        omega
      obtain ⟨i, hi⟩ := hm0
      rw [mem_Iid_iff]
      intro m' hm'
      rw [MvPolynomial.monomial_mul] at hm'
      have := MvPolynomial.support_monomial_subset hm'
      rw [Finset.mem_singleton] at this
      subst this
      exact ⟨i, by rw [Finsupp.add_apply]; omega⟩
  have := hsum f.support (fun m hm => hm)
  rwa [← MvPolynomial.as_sum f] at this

end Trunc

section Maps

lemma toTrunc_add {α : Type*} (F G : MvPolynomial α (ZMod 2)) :
    toTrunc (F + G) = toTrunc F + toTrunc G := map_add (Ideal.Quotient.mk _) F G

lemma toTrunc_mul {α : Type*} (F G : MvPolynomial α (ZMod 2)) :
    toTrunc (F * G) = toTrunc F * toTrunc G := map_mul (Ideal.Quotient.mk _) F G

lemma Iid_map_le {α β : Type*} (e : α → β) :
    Iid α ≤ (Iid β).comap (MvPolynomial.rename (R := ZMod 2) e) := by
  unfold Iid
  rw [Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  simp only [SetLike.mem_coe, Ideal.mem_comap, map_pow, MvPolynomial.rename_X]
  exact Ideal.subset_span ⟨e i, rfl⟩

/-- the algebra map induced by a renaming of variables -/
noncomputable def truncMap {α β : Type*} (e : α → β) : TruncAlg α →ₐ[ZMod 2] TruncAlg β :=
  Ideal.quotientMapₐ (Iid β) (MvPolynomial.rename e) (Iid_map_le e)

lemma truncMap_toTrunc {α β : Type*} (e : α → β) (F : MvPolynomial α (ZMod 2)) :
    truncMap e (toTrunc F) = toTrunc (MvPolynomial.rename e F) := rfl

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- the identification `A_ι ⊗ A_κ ≅ A_{ι ⊕ κ}` -/
noncomputable def Θ (ι κ : Type*) :
    TruncAlg ι ⊗[ZMod 2] TruncAlg κ →ₐ[ZMod 2] TruncAlg (ι ⊕ κ) :=
  Algebra.TensorProduct.productMap (truncMap Sum.inl) (truncMap Sum.inr)

omit [Fintype ι] [Fintype κ] in
lemma Θ_tmul (a : TruncAlg ι) (b : TruncAlg κ) :
    Θ ι κ (a ⊗ₜ b) = truncMap Sum.inl a * truncMap Sum.inr b := rfl

omit [Fintype ι] [Fintype κ] in
lemma Θ_surj : Function.Surjective (Θ ι κ) := by
  intro x
  obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction F using MvPolynomial.induction_on with
  | C a =>
    refine ⟨toTrunc (MvPolynomial.C a) ⊗ₜ (1 : TruncAlg κ), ?_⟩
    rw [Θ_tmul, map_one, mul_one, truncMap_toTrunc, MvPolynomial.rename_C]
    rfl
  | add p q hp hq =>
    obtain ⟨u, hu⟩ := hp
    obtain ⟨v, hv⟩ := hq
    exact ⟨u + v, by rw [map_add, hu, hv, map_add]⟩
  | mul_X p v hp =>
    obtain ⟨u, hu⟩ := hp
    cases v with
    | inl i =>
      refine ⟨u * (toTrunc (MvPolynomial.X i) ⊗ₜ 1), ?_⟩
      rw [map_mul, hu, Θ_tmul, map_one, mul_one, truncMap_toTrunc, MvPolynomial.rename_X, map_mul]
      rfl
    | inr j =>
      refine ⟨u * (1 ⊗ₜ toTrunc (MvPolynomial.X j)), ?_⟩
      rw [map_mul, hu, Θ_tmul, map_one, one_mul, truncMap_toTrunc, MvPolynomial.rename_X, map_mul]
      rfl

lemma Θ_inj : Function.Injective (Θ ι κ) := by
  have hdim : finrank (ZMod 2) (TruncAlg ι ⊗[ZMod 2] TruncAlg κ) =
      finrank (ZMod 2) (TruncAlg (ι ⊕ κ)) := by
    rw [Module.finrank_tensorProduct, finrank_trunc, finrank_trunc, finrank_trunc,
      Fintype.card_sum, pow_add]
  have h := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
    (f := (Θ ι κ).toLinearMap)).mpr (fun x => Θ_surj x)
  exact fun x y hxy => h hxy

omit [Fintype ι] [Fintype κ] in
lemma Θ_D (f : MvPolynomial ι (ZMod 2)) (g : MvPolynomial κ (ZMod 2)) :
    (Θ ι κ).toLinearMap ∘ₗ (TensorProduct.map (LinearMap.mulLeft (ZMod 2) (toTrunc f)) 1 +
      TensorProduct.map 1 (LinearMap.mulLeft (ZMod 2) (toTrunc g))) =
    LinearMap.mulLeft (ZMod 2)
        (toTrunc (MvPolynomial.rename Sum.inl f + MvPolynomial.rename Sum.inr g)) ∘ₗ
      (Θ ι κ).toLinearMap := by
  apply TensorProduct.ext'
  intro a b
  simp only [LinearMap.comp_apply, LinearMap.add_apply, TensorProduct.map_tmul,
    LinearMap.mulLeft_apply, Module.End.one_apply, AlgHom.toLinearMap_apply, map_add, Θ_tmul,
    map_mul, toTrunc_add]
  rw [← truncMap_toTrunc, ← truncMap_toTrunc]
  ring

lemma mulLeft_sq (f : MvPolynomial ι (ZMod 2)) (p : ℕ) (hp : 1 ≤ p) (hf : f.IsHomogeneous p) :
    LinearMap.mulLeft (ZMod 2) (toTrunc f) * LinearMap.mulLeft (ZMod 2) (toTrunc f) = 0 := by
  rw [Module.End.mul_eq_comp, ← LinearMap.mulLeft_mul, ← toTrunc_mul]
  have : toTrunc (f * f) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (sq_mem f p hp hf)
  rw [this, LinearMap.mulLeft_zero_eq_zero]

theorem main_h (f : MvPolynomial ι (ZMod 2)) (g : MvPolynomial κ (ZMod 2)) (p : ℕ)
    (hp : 1 ≤ p) (hf : f.IsHomogeneous p) (hg : g.IsHomogeneous p) :
    hA (MvPolynomial.rename Sum.inl f + MvPolynomial.rename Sum.inr g) = hA f * hA g := by
  have hmain := tensor_main (LinearMap.mulLeft (ZMod 2) (toTrunc f))
    (LinearMap.mulLeft (ZMod 2) (toTrunc g)) (mulLeft_sq f p hp hf) (mulLeft_sq g p hp hg)
  have hrank : mulRank (MvPolynomial.rename Sum.inl f + MvPolynomial.rename Sum.inr g) =
      finrank (ZMod 2) (LinearMap.range
        (TensorProduct.map (LinearMap.mulLeft (ZMod 2) (toTrunc f)) 1 +
          TensorProduct.map 1 (LinearMap.mulLeft (ZMod 2) (toTrunc g)))) := by
    unfold mulRank
    have hsurjL : LinearMap.range (Θ ι κ).toLinearMap = ⊤ :=
      LinearMap.range_eq_top.mpr (fun x => Θ_surj x)
    rw [← LinearMap.range_comp_of_range_eq_top (LinearMap.mulLeft (ZMod 2)
      (toTrunc (MvPolynomial.rename Sum.inl f + MvPolynomial.rename Sum.inr g))) hsurjL,
      ← Θ_D, LinearMap.range_comp]
    exact (Submodule.equivMapOfInjective _ (fun x y hxy => Θ_inj hxy) _).finrank_eq.symm
  rw [Module.finrank_tensorProduct, finrank_trunc, finrank_trunc] at hmain
  unfold hA
  rw [hrank, Fintype.card_sum, pow_add]
  unfold mulRank
  push_cast at hmain ⊢
  linarith [hmain]

omit [Fintype ι] in
lemma nu_eq {τ : Type*} [Fintype τ] (F : MvPolynomial τ (ZMod 2)) :
    nu F = (hA F : ℝ) / 2 ^ Fintype.card τ := by
  unfold nu hA
  push_cast
  field_simp

end Maps

end P2M_a9c03c8c

open P2M_a9c03c8c

theorem solution {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : MvPolynomial ι (ZMod 2)) (g : MvPolynomial κ (ZMod 2)) (p : ℕ) (hp : 1 ≤ p)
    (hfm : IsMultilinear f) (hgm : IsMultilinear g)
    (hf : f.IsHomogeneous p) (hg : g.IsHomogeneous p) :
    hA (MvPolynomial.rename Sum.inl f + MvPolynomial.rename Sum.inr g) = hA f * hA g ∧
      nu (MvPolynomial.rename Sum.inl f + MvPolynomial.rename Sum.inr g) = nu f * nu g := by
  have h := main_h f g p hp hf hg
  refine ⟨h, ?_⟩
  rw [nu_eq, nu_eq, nu_eq, h, Fintype.card_sum, pow_add]
  push_cast
  ring
