-- Prove2me | solution 1 for IsGalois.exists_restrictNormalHom_eq_of_mem_inertia_of_pow_prime_pow_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-09T05:07:14.450003+00:00
-- url     : https://prove2.me/submissions/8c306741-eb5c-4477-a49e-ebfb4088b1d7

import Mathlib

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
Absolute wild inertia maps onto finite-level wild inertia (S4-AbsWild, `exists_pw0_rst`), self-contained (Mathlib only).

Setting: `A` Dedekind with fraction field `K`, `Ω / K` Galois (possibly infinite), `k = k̄ → A`, `Q` a prime of
`integralClosure A Ω` over a nonzero prime `𝔭 = Q ∩ A` with residue field `k`. For a finite Galois `L ⊆ Ω` put
`S_L = integralClosure A L`, `Q_L = Q ∩ S_L` and let `W L` be the `p`-power-order elements of the inertia group of `Q_L`.
1. Inertia lifts along `L1 ≤ L2` (transitivity of `Gal(L2/L1)` on primes over `Q_L1`; decomposition = inertia since
   the residue extension is trivial).
2. `W L2 → W L1` is onto: lift to inertia, then take a power `σ0 ^ e` with `e ≡ 1 (mod p^a)`, `e ≡ 0 (mod m)`,
   where `|Gal(L2/K)| = p^a m`, `p ∤ m`.
3. Compactness of `Gal(Ω/K)`: the closed sets `{σ | σ|_{L'} ∈ W L', σ|_L = τ}` are nonempty and directed.
-/

noncomputable section

open IsDedekindDomain
open scoped Pointwise

namespace UploadAbsWild

section Fin

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]

instance isFractionRing_SL (L : FiniteGaloisIntermediateField K Ω) :
    IsFractionRing (integralClosure A L) L :=
  integralClosure.isFractionRing_of_finite_extension (A := A) K L

instance isDedekindDomain_SL (L : FiniteGaloisIntermediateField K Ω) :
    IsDedekindDomain (integralClosure A L) :=
  integralClosure.isDedekindDomain (A := A) (K := K) (L := L)

instance finite_SL (L : FiniteGaloisIntermediateField K Ω) : Module.Finite A (integralClosure A L) :=
  IsIntegralClosure.finite A K L (integralClosure A L)

/-- The inclusion `S_L → integralClosure A Ω`. -/
def iota (L : FiniteGaloisIntermediateField K Ω) : integralClosure A L →ₐ[A] integralClosure A Ω :=
  (L.val.restrictScalars A).mapIntegralClosure

variable (Q : Ideal (integralClosure A Ω))

/-- `Q_L := Q ∩ S_L`. -/
def QL (L : FiniteGaloisIntermediateField K Ω) : Ideal (integralClosure A L) := Q.comap (iota L)

theorem mem_QL (L : FiniteGaloisIntermediateField K Ω) (s : integralClosure A L) :
    s ∈ QL Q L ↔ iota L s ∈ Q := Iff.rfl

instance QL_isPrime [Q.IsPrime] (L : FiniteGaloisIntermediateField K Ω) : (QL Q L).IsPrime :=
  Ideal.comap_isPrime _ _

variable {Q}

theorem under_isMaximal [Q.IsPrime] (h0 : Q.comap (algebraMap A (integralClosure A Ω)) ≠ ⊥) :
    (Q.comap (algebraMap A (integralClosure A Ω))).IsMaximal :=
  Ideal.IsPrime.isMaximal inferInstance h0

end Fin

section Res

/-- Inertia elements preserve membership in the ideal. -/
theorem smul_mem_iff_of_mem_inertia {G R : Type*} [Group G] [Ring R] [MulSemiringAction G R] (I : Ideal R)
    {σ : G} (hσ : σ ∈ I.inertia G) (s : R) : σ • s ∈ I ↔ s ∈ I :=
  ⟨fun h => by simpa using I.sub_mem h (hσ s), fun h => by simpa using I.add_mem (hσ s) h⟩

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]

/-- `Gal(L/K)` fixes `A ⊆ S_L`. -/
theorem smul_algebraMap_SL (L : FiniteGaloisIntermediateField K Ω) (σ : L ≃ₐ[K] L) (a : A) :
    σ • algebraMap A (integralClosure A L) a = algebraMap A (integralClosure A L) a := by
  apply Subtype.ext
  show σ (algebraMap A L a) = algebraMap A L a
  rw [IsScalarTower.algebraMap_apply A K L, AlgEquiv.commutes]

variable (k : Type) [Field k] [IsAlgClosed k] [Algebra k A]
  {Q : Ideal (integralClosure A Ω)} [Q.IsPrime] (h0 : Q.comap (algebraMap A (integralClosure A Ω)) ≠ ⊥)
  (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ Q.comap (algebraMap A (integralClosure A Ω)))

include h0 hk

/-- Trivial residue extension: every `y` is congruent mod `Q` to an element of `A`. -/
theorem res_Q (y : integralClosure A Ω) : ∃ a : A, y - algebraMap A (integralClosure A Ω) a ∈ Q := by
  have := under_isMaximal h0
  let _ : Field (A ⧸ Q.comap (algebraMap A (integralClosure A Ω))) := Ideal.Quotient.field _
  have hbij : Function.Bijective (algebraMap k (A ⧸ Q.comap (algebraMap A (integralClosure A Ω)))) := by
    refine ⟨RingHom.injective _, fun z => ?_⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨c, hc⟩ := hk a
    refine ⟨c, ?_⟩
    rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq]
    exact sub_mem_comm_iff.1 hc
  have : IsAlgClosed (A ⧸ Q.comap (algebraMap A (integralClosure A Ω))) :=
    IsAlgClosed.of_ringEquiv k _ (RingEquiv.ofBijective _ hbij)
  obtain ⟨a, ha⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral
    (k := A ⧸ Q.comap (algebraMap A (integralClosure A Ω)))
    (K := integralClosure A Ω ⧸ Q)).2 (Ideal.Quotient.mk Q y)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  refine ⟨a, ?_⟩
  rw [← Ideal.Quotient.eq]
  have hm : algebraMap (A ⧸ Q.comap (algebraMap A (integralClosure A Ω))) (integralClosure A Ω ⧸ Q)
      (Ideal.Quotient.mk (Q.comap (algebraMap A (integralClosure A Ω))) a) =
      Ideal.Quotient.mk Q (algebraMap A (integralClosure A Ω) a) := rfl
  exact ha.symm.trans hm

/-- Trivial residue extension at level `L`. -/
theorem res_QL (L : FiniteGaloisIntermediateField K Ω) (s : integralClosure A L) :
    ∃ a : A, s - algebraMap A (integralClosure A L) a ∈ QL Q L := by
  obtain ⟨a, ha⟩ := res_Q k h0 hk (iota L s)
  refine ⟨a, ?_⟩
  rw [mem_QL, map_sub, AlgHom.commutes]
  exact ha

end Res

section Rst

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]

/-- Restriction `Gal(Ω/K) → Gal(L/K)`. -/
abbrev rst (L : FiniteGaloisIntermediateField K Ω) : (Ω ≃ₐ[K] Ω) →* (L ≃ₐ[K] L) :=
  AlgEquiv.restrictNormalHom L

theorem rst_coe (L : FiniteGaloisIntermediateField K Ω) (σ : Ω ≃ₐ[K] Ω) (x : L) :
    ((rst L σ x : L) : Ω) = σ (x : Ω) :=
  AlgEquiv.restrictNormal_commutes σ L x

theorem rst_surjective [Normal K Ω] (L : FiniteGaloisIntermediateField K Ω) :
    Function.Surjective (rst L) :=
  AlgEquiv.restrictNormalHom_surjective Ω

theorem iota_rst_smul (L : FiniteGaloisIntermediateField K Ω) (σ : Ω ≃ₐ[K] Ω) (s : integralClosure A L) :
    iota L (rst L σ • s) = σ • iota L s :=
  Subtype.ext (rst_coe L σ s)

/-- The inclusion `S_L1 → S_L2` for `L1 ≤ L2`. -/
def inclS {L1 L2 : FiniteGaloisIntermediateField K Ω} (h : L1 ≤ L2) :
    integralClosure A L1 →ₐ[A] integralClosure A L2 :=
  ((IntermediateField.inclusion h).restrictScalars A).mapIntegralClosure

theorem iota_inclS {L1 L2 : FiniteGaloisIntermediateField K Ω} (h : L1 ≤ L2) (s : integralClosure A L1) :
    iota L2 (inclS h s) = iota L1 s := rfl

theorem rst_eq_of_le {L1 L2 : FiniteGaloisIntermediateField K Ω} (h : L1 ≤ L2) {σ σ' : Ω ≃ₐ[K] Ω}
    (he : rst L2 σ = rst L2 σ') : rst L1 σ = rst L1 σ' := by
  refine AlgEquiv.ext fun y => Subtype.ext ?_
  rw [rst_coe, rst_coe]
  have := congrArg (fun g : L2 ≃ₐ[K] L2 => ((g ⟨(y : Ω), h y.2⟩ : L2) : Ω)) he
  simp only [rst_coe] at this
  exact this

variable (Q : Ideal (integralClosure A Ω))

theorem rst_mem_inertia_iff (L : FiniteGaloisIntermediateField K Ω) (σ : Ω ≃ₐ[K] Ω) :
    rst L σ ∈ (QL Q L).inertia (L ≃ₐ[K] L) ↔ ∀ s : integralClosure A L, σ • iota L s - iota L s ∈ Q := by
  have e : ∀ s : integralClosure A L, (rst L σ • s - s ∈ QL Q L) ↔ σ • iota L s - iota L s ∈ Q :=
    fun s => by rw [mem_QL, map_sub, iota_rst_smul]
  exact ⟨fun hσ s => (e s).1 (hσ s), fun hσ s => (e s).2 (hσ s)⟩

theorem rst_mem_inertia_of_le {L1 L2 : FiniteGaloisIntermediateField K Ω} (h : L1 ≤ L2) {σ : Ω ≃ₐ[K] Ω}
    (hσ : rst L2 σ ∈ (QL Q L2).inertia (L2 ≃ₐ[K] L2)) : rst L1 σ ∈ (QL Q L1).inertia (L1 ≃ₐ[K] L1) := by
  rw [rst_mem_inertia_iff] at hσ ⊢
  intro s
  have := hσ (inclS h s)
  rwa [iota_inclS] at this

/-- The `p`-power-order elements of the inertia group of `Q_L` (the wild inertia `W L`). -/
def IsW (p : ℕ) (L : FiniteGaloisIntermediateField K Ω) (τ : L ≃ₐ[K] L) : Prop :=
  τ ∈ (QL Q L).inertia (L ≃ₐ[K] L) ∧ ∃ b : ℕ, τ ^ (p ^ b) = 1

/-- Restriction maps `W L2` into `W L1`. -/
theorem rst_isW_of_le (p : ℕ) {L1 L2 : FiniteGaloisIntermediateField K Ω} (h : L1 ≤ L2) {σ : Ω ≃ₐ[K] Ω}
    (hσ : IsW Q p L2 (rst L2 σ)) : IsW Q p L1 (rst L1 σ) := by
  obtain ⟨hI, b, hb⟩ := hσ
  refine ⟨rst_mem_inertia_of_le Q h hI, b, ?_⟩
  rw [← map_pow] at hb ⊢
  rw [← map_one (rst L2)] at hb
  rw [rst_eq_of_le h hb, map_one]

variable (k : Type) [Field k] [IsAlgClosed k] [Algebra k A]
  {Q} [Q.IsPrime] (h0 : Q.comap (algebraMap A (integralClosure A Ω)) ≠ ⊥)
  (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ Q.comap (algebraMap A (integralClosure A Ω)))

include h0 hk in
/-- Decomposition = inertia at `Q_L` (elementwise form). -/
theorem mem_inertia_of_forall (L : FiniteGaloisIntermediateField K Ω) (σ : L ≃ₐ[K] L)
    (hσ : ∀ x : integralClosure A L, σ • x ∈ QL Q L ↔ x ∈ QL Q L) :
    σ ∈ (QL Q L).inertia (L ≃ₐ[K] L) := by
  intro s
  obtain ⟨a, ha⟩ := res_QL k h0 hk L s
  have h1 : σ • (s - algebraMap A (integralClosure A L) a) ∈ QL Q L := (hσ _).2 ha
  have e : σ • s - s = σ • (s - algebraMap A (integralClosure A L) a) -
      (s - algebraMap A (integralClosure A L) a) := by
    rw [smul_sub, smul_algebraMap_SL L σ a]; abel
  show σ • s - s ∈ QL Q L
  rw [e]
  exact sub_mem h1 ha

end Rst

/-- Transitivity on primes, phrased with fixed elements (finite `G`). -/
theorem exists_smul_of_fixed {G B : Type*} [Group G] [Finite G] [CommRing B] [MulSemiringAction G B]
    (P P' : Ideal B) [P.IsPrime] [P'.IsPrime]
    (h : ∀ b : B, (∀ g : G, g • b = b) → (b ∈ P ↔ b ∈ P')) : ∃ g : G, P' = g • P := by
  have : Algebra.IsInvariant (FixedPoints.subring B G) B G := ⟨fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩
  exact Algebra.IsInvariant.exists_smul_of_under_eq (FixedPoints.subring B G) B G P P' (by
    ext r
    exact h r r.2)

section Tow

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω] [IsGalois K Ω]
  {L1 L2 : FiniteGaloisIntermediateField K Ω} (h12 : L1 ≤ L2)

/-- `Gal(L2/L1)` inside `Gal(L2/K)`. -/
def fixH : Subgroup (L2 ≃ₐ[K] L2) where
  carrier := {g | ∀ y : L2, (y : Ω) ∈ L1.toIntermediateField → g y = y}
  mul_mem' {a b} ha hb y hy := by
    show a (b y) = y
    rw [hb y hy, ha y hy]
  one_mem' _ _ := rfl
  inv_mem' {a} ha y hy := by
    calc a⁻¹ y = a⁻¹ (a y) := by rw [ha y hy]
      _ = y := a.symm_apply_apply y

include h12 in
theorem mem_L1_of_fixH {x : L2} (hx : ∀ g ∈ fixH (L1 := L1) (L2 := L2), g x = x) :
    (x : Ω) ∈ L1.toIntermediateField := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup L1.toIntermediateField, IntermediateField.mem_fixedField_iff]
  intro f hf
  have hfH : rst L2 f ∈ fixH (L1 := L1) (L2 := L2) := fun y hy =>
    Subtype.ext (by rw [rst_coe]; exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hf _ hy)
  calc f (x : Ω) = ((rst L2 f x : L2) : Ω) := (rst_coe L2 f x).symm
    _ = x := by rw [hx _ hfH]

include h12 in
theorem rst_eq_one_of_fixH {σ : Ω ≃ₐ[K] Ω} (hσ : rst L2 σ ∈ fixH (L1 := L1) (L2 := L2)) :
    rst L1 σ = 1 := by
  refine AlgEquiv.ext fun y => Subtype.ext ?_
  rw [rst_coe]
  have := congrArg Subtype.val (hσ ⟨(y : Ω), h12 y.2⟩ y.2)
  rw [rst_coe] at this
  exact this

variable {Q : Ideal (integralClosure A Ω)} [Q.IsPrime]

include h12 in
theorem exists_fixH_stab {g1 : L2 ≃ₐ[K] L2}
    (hg1 : ∀ x : integralClosure A L2, (∀ g ∈ fixH (L1 := L1) (L2 := L2), g • x = x) →
      (g1⁻¹ • x ∈ QL Q L2 ↔ x ∈ QL Q L2)) :
    ∃ h ∈ fixH (L1 := L1) (L2 := L2), ∀ x : integralClosure A L2, (h * g1) • x ∈ QL Q L2 ↔ x ∈ QL Q L2 := by
  obtain ⟨g, hg⟩ := exists_smul_of_fixed (G := fixH (L1 := L1) (L2 := L2)) (QL Q L2) (g1 • QL Q L2)
    fun b hb => by
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
      exact (hg1 b fun g hg => hb ⟨g, hg⟩).symm
  refine ⟨(g : L2 ≃ₐ[K] L2)⁻¹, (fixH (L1 := L1) (L2 := L2)).inv_mem g.2, fun x => ?_⟩
  have hy : g1 • x ∈ g1 • QL Q L2 ↔ g1 • x ∈ g • QL Q L2 := Iff.of_eq (congrArg (fun I => g1 • x ∈ I) hg)
  have h1 : g1 • x ∈ g1 • QL Q L2 ↔ x ∈ QL Q L2 := by
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_smul_smul]
  have h2 : g1 • x ∈ g • QL Q L2 ↔ g⁻¹ • (g1 • x) ∈ QL Q L2 := Ideal.mem_pointwise_smul_iff_inv_smul_mem
  rw [mul_smul]
  exact (h1.symm.trans (hy.trans h2)).symm

variable (k : Type) [Field k] [IsAlgClosed k] [Algebra k A]
  (h0 : Q.comap (algebraMap A (integralClosure A Ω)) ≠ ⊥)
  (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ Q.comap (algebraMap A (integralClosure A Ω)))

include h12 h0 hk in
/-- Inertia groups lift along `L1 ≤ L2`, read through `Gal(Ω/K)`. -/
theorem exists_rst_inertia {τ : L1 ≃ₐ[K] L1} (hτ : τ ∈ (QL Q L1).inertia (L1 ≃ₐ[K] L1)) :
    ∃ σ : Ω ≃ₐ[K] Ω, rst L2 σ ∈ (QL Q L2).inertia (L2 ≃ₐ[K] L2) ∧ rst L1 σ = τ := by
  obtain ⟨σ1, hσ1⟩ := rst_surjective L1 τ
  obtain ⟨h, hh, hst⟩ := exists_fixH_stab h12 (Q := Q) (g1 := rst L2 σ1) (fun x hx => by
    have hxL1 := mem_L1_of_fixH h12 (x := (x : L2)) (fun g hg => congrArg Subtype.val (hx g hg))
    have hint : IsIntegral A (⟨((x : L2) : Ω), hxL1⟩ : L1) :=
      (isIntegral_algHom_iff ((IntermediateField.inclusion h12).restrictScalars A)
        (IntermediateField.inclusion h12).toRingHom.injective).1 x.2
    obtain ⟨s, rfl⟩ : ∃ s : integralClosure A L1, inclS h12 s = x := ⟨⟨_, hint⟩, rfl⟩
    have e : iota L2 ((rst L2 σ1)⁻¹ • inclS h12 s) = iota L1 (τ⁻¹ • s) := by
      rw [← map_inv, iota_rst_smul, iota_inclS, ← hσ1, ← map_inv, iota_rst_smul]
    show iota L2 ((rst L2 σ1)⁻¹ • inclS h12 s) ∈ Q ↔ iota L2 (inclS h12 s) ∈ Q
    rw [e, iota_inclS]
    exact smul_mem_iff_of_mem_inertia (QL Q L1) (inv_mem hτ) s)
  obtain ⟨σh, hσh⟩ := rst_surjective L2 h
  refine ⟨σh * σ1, ?_, ?_⟩
  · rw [map_mul, hσh]
    exact mem_inertia_of_forall k h0 hk L2 _ hst
  · rw [map_mul, hσ1, rst_eq_one_of_fixH h12 (by rw [hσh]; exact hh), one_mul]

include h12 h0 hk in
/-- `W L2` maps onto `W L1`, read through `Gal(Ω/K)`. -/
theorem exists_rst_isW (p : ℕ) [Fact p.Prime] {τ : L1 ≃ₐ[K] L1} (hτ : IsW Q p L1 τ) :
    ∃ σ : Ω ≃ₐ[K] Ω, IsW Q p L2 (rst L2 σ) ∧ rst L1 σ = τ := by
  have hp : p.Prime := Fact.out
  obtain ⟨σ0, hI, hσ0⟩ := exists_rst_inertia h12 k h0 hk hτ.1
  obtain ⟨c, hc⟩ := hτ.2
  have hgN : rst L2 σ0 ^ Nat.card (L2 ≃ₐ[K] L2) = 1 := pow_card_eq_one'
  have hτN : τ ^ Nat.card (L2 ≃ₐ[K] L2) = 1 := by
    rw [← hσ0, ← map_pow, ← map_one (rst L1)]
    exact rst_eq_of_le h12 (by rw [map_pow, map_one]; exact hgN)
  obtain ⟨a, m, hpm, hNam⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Nat.card_pos (α := L2 ≃ₐ[K] L2)).ne' p hp.ne_one
  have hcop : Nat.Coprime (p ^ a) m := Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hp).2 hpm)
  have hoτ : orderOf τ ∣ p ^ a := by
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).1 (orderOf_dvd_of_pow_eq_one hc)
    have h1 : orderOf τ ∣ p ^ a * m := by rw [← hNam]; exact orderOf_dvd_of_pow_eq_one hτN
    rw [hj] at h1 ⊢
    exact (Nat.Coprime.pow_left j ((Nat.Prime.coprime_iff_not_dvd hp).2 hpm)).dvd_of_dvd_mul_right h1
  obtain ⟨e, he1, he0⟩ := Nat.chineseRemainder hcop 1 0
  refine ⟨σ0 ^ e, ⟨?_, a, ?_⟩, ?_⟩
  · rw [map_pow]
    exact pow_mem hI e
  · rw [map_pow]
    obtain ⟨t, ht⟩ := Nat.modEq_zero_iff_dvd.1 he0
    rw [← pow_mul, ht, show m * t * p ^ a = p ^ a * m * t by ring, ← hNam, pow_mul, hgN, one_pow]
  · rw [map_pow, hσ0]
    have := (pow_eq_pow_iff_modEq (x := τ) (n := e) (m := 1)).2 (Nat.ModEq.of_dvd hoτ he1)
    rwa [pow_one] at this

end Tow

section Onto

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω] [IsGalois K Ω]

/-- Preimages under `rst L` are closed. -/
theorem isClosed_rst_preimage (L : FiniteGaloisIntermediateField K Ω) (S : Set (L ≃ₐ[K] L)) :
    IsClosed ((rst L) ⁻¹' S) :=
  (isClosed_discrete S).preimage (InfiniteGalois.restrictNormalHom_continuous (L : IntermediateField K Ω))

variable (k : Type) [Field k] [IsAlgClosed k] [Algebra k A]
  {Q : Ideal (integralClosure A Ω)} [Q.IsPrime] (h0 : Q.comap (algebraMap A (integralClosure A Ω)) ≠ ⊥)
  (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ Q.comap (algebraMap A (integralClosure A Ω)))

include h0 hk in
/-- **The absolute wild inertia maps onto every finite-level wild inertia group.** -/
theorem exists_isW_rst (p : ℕ) [Fact p.Prime] (L : FiniteGaloisIntermediateField K Ω) {τ : L ≃ₐ[K] L}
    (hτ : IsW Q p L τ) : ∃ σ : Ω ≃ₐ[K] Ω, rst L σ = τ ∧ ∀ L', IsW Q p L' (rst L' σ) := by
  let C : FiniteGaloisIntermediateField K Ω → Set (Ω ≃ₐ[K] Ω) :=
    fun L' => {σ | IsW Q p L' (rst L' σ) ∧ rst L σ = τ}
  have hC : ∀ L', C L' = (rst L') ⁻¹' {g | IsW Q p L' g} ∩ (rst L) ⁻¹' {τ} := fun L' => rfl
  have hne : ∀ L', (C L').Nonempty := fun L' => by
    obtain ⟨σ, h1, h2⟩ := exists_rst_isW (le_sup_left : L ≤ L ⊔ L') k h0 hk p hτ
    exact ⟨σ, rst_isW_of_le Q p (le_sup_right : L' ≤ L ⊔ L') h1, h2⟩
  have hcl : ∀ L', IsClosed (C L') := fun L' => by
    rw [hC]
    exact (isClosed_rst_preimage L' _).inter (isClosed_rst_preimage L _)
  have hdir : Directed (· ⊇ ·) C := fun L1 L2 => ⟨L1 ⊔ L2,
    fun σ hσ => ⟨rst_isW_of_le Q p le_sup_left hσ.1, hσ.2⟩,
    fun σ hσ => ⟨rst_isW_of_le Q p le_sup_right hσ.1, hσ.2⟩⟩
  have : Nonempty (FiniteGaloisIntermediateField K Ω) := ⟨L⟩
  obtain ⟨σ, hσ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C hdir hne
    (fun L' => (hcl L').isCompact) hcl
  rw [Set.mem_iInter] at hσ
  exact ⟨σ, (hσ L).2, fun L' => (hσ L').1⟩

end Onto

end UploadAbsWild

theorem solution
    {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
    [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω] [IsGalois K Ω]
    (k : Type) [Field k] [IsAlgClosed k] [Algebra k A] (p : ℕ) [Fact p.Prime] [CharP k p]
    (Q : Ideal (integralClosure A Ω)) [Q.IsPrime]
    (h0 : Q.comap (algebraMap A (integralClosure A Ω)) ≠ ⊥)
    (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ Q.comap (algebraMap A (integralClosure A Ω)))
    (L : FiniteGaloisIntermediateField K Ω) (τ : L ≃ₐ[K] L)
    (hτ : τ ∈ (Q.comap (L.val.restrictScalars A).mapIntegralClosure).inertia (L ≃ₐ[K] L))
    (hτp : ∃ b : ℕ, τ ^ (p ^ b) = 1) :
    ∃ σ : Ω ≃ₐ[K] Ω, AlgEquiv.restrictNormalHom L σ = τ ∧
      ∀ L' : FiniteGaloisIntermediateField K Ω,
        AlgEquiv.restrictNormalHom L' σ ∈
            (Q.comap (L'.val.restrictScalars A).mapIntegralClosure).inertia (L' ≃ₐ[K] L') ∧
          ∃ b : ℕ, AlgEquiv.restrictNormalHom L' σ ^ (p ^ b) = 1 := by
  exact UploadAbsWild.exists_isW_rst k h0 hk p L ⟨hτ, hτp⟩
