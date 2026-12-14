-- Prove2me | solution 1 for CorrBoundsPoly.ExactDegree.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T13:43:23.902718+00:00
-- url     : https://prove2.me/submissions/d9a60dd7-a386-4a82-bc43-03778079b815

import Mathlib
import Definitions.hex_5e.hex_65.Def_CorrBoundsPoly_ExactDegree_Rho
import Definitions.hex_df.hex_7c.Def_CorrBoundsPoly_ExactDegree_TruncAlg

open CorrBoundsPoly.ExactDegree

namespace P2M_967dab7a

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

theorem nu_add (f : MvPolynomial ι (ZMod 2)) (g : MvPolynomial κ (ZMod 2)) (p : ℕ)
    (hp : 1 ≤ p) (hf : f.IsHomogeneous p) (hg : g.IsHomogeneous p) :
    nu (MvPolynomial.rename Sum.inl f + MvPolynomial.rename Sum.inr g) = nu f * nu g := by
  have h := main_h f g p hp hf hg
  rw [nu_eq, nu_eq, nu_eq, h, Fintype.card_sum, pow_add]
  push_cast
  ring

omit [Fintype ι] [Fintype κ] in
lemma Θ_M (f : MvPolynomial ι (ZMod 2)) (g : MvPolynomial κ (ZMod 2)) :
    (Θ ι κ).toLinearMap ∘ₗ (TensorProduct.map (LinearMap.mulLeft (ZMod 2) (toTrunc f))
      (LinearMap.mulLeft (ZMod 2) (toTrunc g))) =
    LinearMap.mulLeft (ZMod 2)
        (toTrunc (MvPolynomial.rename Sum.inl f * MvPolynomial.rename Sum.inr g)) ∘ₗ
      (Θ ι κ).toLinearMap := by
  apply TensorProduct.ext'
  intro a b
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul,
    LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, Θ_tmul, map_mul, toTrunc_mul]
  rw [← truncMap_toTrunc, ← truncMap_toTrunc]
  ring

lemma mulRank_mul (f : MvPolynomial ι (ZMod 2)) (g : MvPolynomial κ (ZMod 2)) :
    mulRank (MvPolynomial.rename Sum.inl f * MvPolynomial.rename Sum.inr g) =
      mulRank f * mulRank g := by
  have hrank : mulRank (MvPolynomial.rename Sum.inl f * MvPolynomial.rename Sum.inr g) =
      finrank (ZMod 2) (LinearMap.range
        (TensorProduct.map (LinearMap.mulLeft (ZMod 2) (toTrunc f))
          (LinearMap.mulLeft (ZMod 2) (toTrunc g)))) := by
    unfold mulRank
    have hsurjL : LinearMap.range (Θ ι κ).toLinearMap = ⊤ :=
      LinearMap.range_eq_top.mpr (fun x => Θ_surj x)
    rw [← LinearMap.range_comp_of_range_eq_top (LinearMap.mulLeft (ZMod 2)
      (toTrunc (MvPolynomial.rename Sum.inl f * MvPolynomial.rename Sum.inr g))) hsurjL,
      ← Θ_M, LinearMap.range_comp]
    exact (Submodule.equivMapOfInjective _ (fun x y hxy => Θ_inj hxy) _).finrank_eq.symm
  rw [hrank, finrank_range_map]
  rfl

theorem nu_mul (f : MvPolynomial ι (ZMod 2)) (g : MvPolynomial κ (ZMod 2)) :
    nu (MvPolynomial.rename Sum.inl f * MvPolynomial.rename Sum.inr g) =
      1 - (1 - nu f) * (1 - nu g) / 2 := by
  unfold nu
  rw [mulRank_mul, Fintype.card_sum, pow_add]
  push_cast
  field_simp
  ring

omit [Fintype ι] in
lemma nu_le_one {τ : Type*} [Fintype τ] (F : MvPolynomial τ (ZMod 2)) : nu F ≤ 1 := by
  unfold nu
  have : (0 : ℝ) ≤ 2 * (mulRank F : ℝ) / 2 ^ Fintype.card τ := by positivity
  linarith

end Maps

section Bias

open RevisitXor

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

lemma sgn_zero' : sgn (0 : ZMod 2) = 1 := by simp [sgn]

lemma sgn_one' : sgn (1 : ZMod 2) = -1 := by
  simp only [sgn, show (1 : ZMod 2).val = 1 from rfl, pow_one]

lemma sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · rw [add_zero, sgn_zero', mul_one]
  · rw [zero_add, sgn_zero', one_mul]
  · rw [add_zero, sgn_zero', mul_one]
  · rw [show (1 + 1 : ZMod 2) = 0 from rfl, sgn_zero', sgn_one']; norm_num

lemma sgn_mul (a b : ZMod 2) : sgn (a * b) = (1 + sgn a + sgn b - sgn a * sgn b) / 2 := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · rw [mul_zero, sgn_zero']; norm_num
  · rw [zero_mul, sgn_zero', sgn_one']; norm_num
  · rw [mul_zero, sgn_zero', sgn_one']; norm_num
  · rw [mul_one, sgn_one']; norm_num

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma sum_split (φ : (ι ⊕ κ → ZMod 2) → ℝ) :
    ∑ z, φ z = ∑ x : ι → ZMod 2, ∑ y : κ → ZMod 2, φ (Sum.elim x y) := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow ι κ (ZMod 2)) _ _ (fun z => ?_)
  simp [Equiv.sumArrowEquivProdArrow]

lemma corr_split (F : (ι → ZMod 2) → (κ → ZMod 2) → ZMod 2) :
    corr (fun z : ι ⊕ κ → ZMod 2 => F (z ∘ Sum.inl) (z ∘ Sum.inr)) 0 =
      ((Fintype.card (ι → ZMod 2) : ℝ) * Fintype.card (κ → ZMod 2))⁻¹ *
        ∑ x : ι → ZMod 2, ∑ y : κ → ZMod 2, sgn (F x y) := by
  unfold corr
  rw [sum_split, Fintype.card_congr (Equiv.sumArrowEquivProdArrow ι κ (ZMod 2)),
    Fintype.card_prod]
  simp

lemma corr_sum (A : (ι → ZMod 2) → ZMod 2) (B : (κ → ZMod 2) → ZMod 2) :
    corr (fun z : ι ⊕ κ → ZMod 2 => A (z ∘ Sum.inl) + B (z ∘ Sum.inr)) 0 =
      corr A 0 * corr B 0 := by
  refine (corr_split (fun x y => A x + B y)).trans ?_
  unfold corr
  simp only [sgn_add, Pi.zero_apply, add_zero]
  rw [← Fintype.sum_mul_sum, mul_inv]
  ring

lemma corr_mul (A : (ι → ZMod 2) → ZMod 2) (B : (κ → ZMod 2) → ZMod 2) :
    corr (fun z : ι ⊕ κ → ZMod 2 => A (z ∘ Sum.inl) * B (z ∘ Sum.inr)) 0 =
      (1 + corr A 0 + corr B 0 - corr A 0 * corr B 0) / 2 := by
  refine (corr_split (fun x y => A x * B y)).trans ?_
  unfold corr
  simp only [sgn_mul, Pi.zero_apply, add_zero]
  have hN : (0 : ℝ) < Fintype.card (ι → ZMod 2) := by exact_mod_cast Fintype.card_pos
  have hM : (0 : ℝ) < Fintype.card (κ → ZMod 2) := by exact_mod_cast Fintype.card_pos
  have key : ∑ x : ι → ZMod 2, ∑ y : κ → ZMod 2,
      (1 + sgn (A x) + sgn (B y) - sgn (A x) * sgn (B y)) / 2 =
      ((Fintype.card (ι → ZMod 2) : ℝ) * Fintype.card (κ → ZMod 2) +
        Fintype.card (κ → ZMod 2) * ∑ x, sgn (A x) +
        Fintype.card (ι → ZMod 2) * ∑ y, sgn (B y) -
        (∑ x, sgn (A x)) * ∑ y, sgn (B y)) / 2 := by
    rw [Fintype.sum_mul_sum, Finset.mul_sum, Finset.mul_sum]
    simp only [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← Finset.mul_sum,
      ← Finset.sum_mul]
  rw [key]
  field_simp

lemma corr_add_one (G : (ι → ZMod 2) → ZMod 2) :
    corr (G + 1) 0 = - corr G 0 := by
  unfold corr
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Pi.add_apply, Pi.one_apply, Pi.zero_apply, add_zero, sgn_add, sgn_one']
  ring

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
lemma hasDegLE_add_one {d : ℕ} (u : BoolFn ι) (hu : HasDegLE u d) : HasDegLE (u + 1) d := by
  obtain ⟨P, hP, hPe⟩ := hu
  refine ⟨P + MvPolynomial.C 1, ?_, ?_⟩
  · refine (MvPolynomial.totalDegree_add _ _).trans (max_le hP ?_)
    rw [MvPolynomial.totalDegree_C]
    exact Nat.zero_le _
  · intro x
    simp [hPe]

lemma flip_pos (F u : BoolFn ι) (d : ℕ) (c : ℝ) (hu : HasDegLE u d) (hb : bias (F + u) = c) :
    ∃ u' : BoolFn ι, HasDegLE u' d ∧ corr (F + u') 0 = c := by
  by_cases h : 0 ≤ corr (F + u) 0
  · exact ⟨u, hu, by rw [← hb]; unfold bias; rw [abs_of_nonneg h]⟩
  · refine ⟨u + 1, hasDegLE_add_one u hu, ?_⟩
    rw [← hb]
    unfold bias
    rw [abs_of_neg (not_le.mp h), ← add_assoc, corr_add_one]

end Bias

end P2M_967dab7a

open P2M_967dab7a

theorem solution {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (f : MvPolynomial ι (ZMod 2)) (g : MvPolynomial κ (ZMod 2)) (p q : ℕ)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hfm : IsMultilinear f) (hgm : IsMultilinear g)
    (hf : f.IsHomogeneous p) (hg : g.IsHomogeneous q) :
    (p = q →
      nu (MvPolynomial.rename Sum.inl f + MvPolynomial.rename Sum.inr g) = nu f * nu g) ∧
    nu (MvPolynomial.rename Sum.inl f * MvPolynomial.rename Sum.inr g) =
      1 - (1 - nu f) * (1 - nu g) / 2 ∧
    ((∃ u : BoolFn ι, HasDegLE u (p - 1) ∧ bias (evalFn f + u) = nu f) →
      (∃ v : BoolFn κ, HasDegLE v (q - 1) ∧ bias (evalFn g + v) = nu g) →
      (p = q → ∃ w : BoolFn (ι ⊕ κ), HasDegLE w (p - 1) ∧
        bias (evalFn (MvPolynomial.rename Sum.inl f + MvPolynomial.rename Sum.inr g) + w) =
          nu (MvPolynomial.rename Sum.inl f + MvPolynomial.rename Sum.inr g)) ∧
      (∃ w : BoolFn (ι ⊕ κ), HasDegLE w (p + q - 1) ∧
        bias (evalFn (MvPolynomial.rename Sum.inl f * MvPolynomial.rename Sum.inr g) + w) =
          nu (MvPolynomial.rename Sum.inl f * MvPolynomial.rename Sum.inr g))) := by
  have h1 : p = q →
      nu (MvPolynomial.rename Sum.inl f + MvPolynomial.rename Sum.inr g) = nu f * nu g := by
    rintro rfl
    exact nu_add f g p hp hf hg
  refine ⟨h1, nu_mul f g, ?_⟩
  rintro ⟨u, hu, hub⟩ ⟨v, hv, hvb⟩
  refine ⟨fun hpq => ?_, ?_⟩
  · refine ⟨fun z => u (z ∘ Sum.inl) + v (z ∘ Sum.inr), ?_, ?_⟩
    · obtain ⟨P, hP, hPe⟩ := hu
      obtain ⟨Q, hQ, hQe⟩ := hv
      refine ⟨MvPolynomial.rename Sum.inl P + MvPolynomial.rename Sum.inr Q, ?_, ?_⟩
      · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · exact (MvPolynomial.totalDegree_rename_le _ _).trans hP
        · exact (MvPolynomial.totalDegree_rename_le _ _).trans (hpq ▸ hQ)
      · intro z
        simp only [map_add, MvPolynomial.eval_rename, hPe, hQe]
    · rw [h1 hpq, ← hub, ← hvb]
      unfold bias
      rw [← abs_mul, ← corr_sum]
      congr 2
      funext z
      simp only [Pi.add_apply, evalFn, map_add, MvPolynomial.eval_rename]
      ring
  · obtain ⟨u', hu', hu'c⟩ := flip_pos (evalFn f) u (p - 1) (nu f) hu hub
    obtain ⟨v', hv', hv'c⟩ := flip_pos (evalFn g) v (q - 1) (nu g) hv hvb
    have hf0 : 0 ≤ nu f := by rw [← hub]; exact abs_nonneg _
    have hg0 : 0 ≤ nu g := by rw [← hvb]; exact abs_nonneg _
    have hf1 := nu_le_one f
    refine ⟨fun z => evalFn f (z ∘ Sum.inl) * evalFn g (z ∘ Sum.inr) +
      (evalFn f + u') (z ∘ Sum.inl) * (evalFn g + v') (z ∘ Sum.inr), ?_, ?_⟩
    · obtain ⟨P, hP, hPe⟩ := hu'
      obtain ⟨Q, hQ, hQe⟩ := hv'
      refine ⟨MvPolynomial.rename Sum.inl f * MvPolynomial.rename Sum.inr Q +
        MvPolynomial.rename Sum.inl P * MvPolynomial.rename Sum.inr g +
        MvPolynomial.rename Sum.inl P * MvPolynomial.rename Sum.inr Q, ?_, ?_⟩
      · have hfd := hf.totalDegree_le
        have hgd := hg.totalDegree_le
        have e1 := MvPolynomial.totalDegree_rename_le (R := ZMod 2) (Sum.inl (β := κ)) f
        have e2 := MvPolynomial.totalDegree_rename_le (R := ZMod 2) (Sum.inr (α := ι)) Q
        have e3 := MvPolynomial.totalDegree_rename_le (R := ZMod 2) (Sum.inl (β := κ)) P
        have e4 := MvPolynomial.totalDegree_rename_le (R := ZMod 2) (Sum.inr (α := ι)) g
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
          · exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
          · exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
        · exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
      · intro z
        simp only [map_add, map_mul, MvPolynomial.eval_rename, Pi.add_apply, evalFn, hPe, hQe]
        have key : ∀ a b c d : ZMod 2, a * d + c * b + c * d = a * b + (a + c) * (b + d) := by
          decide
        exact key _ _ _ _
    · rw [nu_mul, ← hu'c, ← hv'c]
      unfold bias
      have hfun : evalFn (MvPolynomial.rename Sum.inl f * MvPolynomial.rename Sum.inr g) +
          (fun z => evalFn f (z ∘ Sum.inl) * evalFn g (z ∘ Sum.inr) +
            (evalFn f + u') (z ∘ Sum.inl) * (evalFn g + v') (z ∘ Sum.inr)) =
          fun z => (evalFn f + u') (z ∘ Sum.inl) * (evalFn g + v') (z ∘ Sum.inr) := by
        funext z
        simp only [Pi.add_apply]
        have hz : evalFn (MvPolynomial.rename Sum.inl f * MvPolynomial.rename Sum.inr g) z =
            evalFn f (z ∘ Sum.inl) * evalFn g (z ∘ Sum.inr) := by
          simp only [evalFn, map_mul, MvPolynomial.eval_rename]
        rw [hz]
        have key : ∀ a e : ZMod 2, a + (a + e) = e := by decide
        exact key _ _
      rw [hfun, corr_mul, hu'c, hv'c]
      rw [abs_of_nonneg]
      · ring
      · nlinarith
