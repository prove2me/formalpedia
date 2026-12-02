-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_glue
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:22:02.229166+00:00
-- url     : https://prove2.me/submissions/dcf9a34a-9e6b-43f5-895f-4cf96d7d2a7b

import Definitions.hex_65.hex_31.Def_HodgeComputerFPT_GlobalOneForm_GlueTwoAffine

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open scoped Polynomial LaurentPolynomial TensorProduct

namespace FptGlobalOneForm

section GlueTwoAffineProof

lemma isLocalization_away_of_dvr_irreducible {D L : Type*} [CommRing D] [IsDomain D]
    [IsDiscreteValuationRing D] [Field L] [Algebra D L] [IsFractionRing D L]
    {ϖ : D} (hϖ : Irreducible ϖ) :
    IsLocalization.Away ϖ L where
  map_units := by
    rintro ⟨_, k, rfl⟩
    exact isUnit_iff_ne_zero.mpr (by
      rw [map_pow]
      exact pow_ne_zero k (fun h0 => hϖ.ne_zero (IsFractionRing.injective D L (h0.trans (map_zero _).symm))))
  surj := by
    intro z
    obtain ⟨⟨a, ⟨b, hb⟩⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors D) z
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible hb0 hϖ
    refine ⟨⟨a * (u : D), ⟨ϖ ^ n, n, rfl⟩⟩, ?_⟩
    have hmul : z * algebraMap D L b = algebraMap D L a := hab
    change z * algebraMap D L (ϖ ^ n) = algebraMap D L (a * (u : D))
    rw [← hu, map_mul, ← mul_assoc, hmul, map_mul]
  exists_of_eq := fun h => ⟨1, by simp [IsFractionRing.injective D L h]⟩

/-- **Universal Integral-Closure Away-Localization Lemma:**
If `A → B → M` is a tower of commutative rings, `s ∈ A` becomes a unit in `B`, and every `b ∈ B`
is cleared into `A` by a power `s^N`, then `integralClosure B M` is `IsLocalization.Away s`
of `integralClosure A M`! -/
lemma isLocalization_away_integralClosure_of_clear {A B M : Type*}
    [CommRing A] [CommRing B] [CommRing M]
    [Algebra A B] [Algebra A M] [Algebra B M] [IsScalarTower A B M]
    (s : A) (hs_unit : IsUnit (algebraMap A B s))
    (hclear : ∀ b : B, ∃ N : ℕ, ∃ a : A, algebraMap A B s ^ N * b = algebraMap A B a) :
    let IA := integralClosure A M
    let IB := integralClosure B M
    let inc : IA →+* IB :=
      { toFun := fun x => ⟨x.1, x.2.tower_top (R := A)⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    let _ : Algebra IA IB := inc.toAlgebra
    IsLocalization.Away (⟨algebraMap A M s, isIntegral_algebraMap⟩ : IA) IB := by
  classical
  intro IA IB inc _
  let sIA : IA := ⟨algebraMap A M s, isIntegral_algebraMap⟩
  refine
    { map_units := ?_
      surj := ?_
      exists_of_eq := fun {x y} h =>
        ⟨1, by rw [OneMemClass.coe_one, one_mul, one_mul]; exact Subtype.ext (congrArg (Subtype.val : IB → M) h)⟩ }
  · rintro ⟨_, k, rfl⟩
    obtain ⟨u, hu⟩ := hs_unit
    let uinv : IB := ⟨algebraMap B M (u⁻¹ : Bˣ).1 ^ k, (isIntegral_algebraMap (R := B)).pow k⟩
    refine isUnit_iff_exists_inv.mpr ⟨uinv, Subtype.ext ?_⟩
    change (algebraMap A M s) ^ k * (algebraMap B M (u⁻¹ : Bˣ).1) ^ k = 1
    rw [IsScalarTower.algebraMap_apply A B M, ← hu, ← mul_pow, ← map_mul, Units.mul_inv, map_one, one_pow]
  · intro x
    obtain ⟨p, hp_mon, hp_eval⟩ := x.2
    let n := p.natDegree
    have hcoeff_clear : ∀ k : Fin n, ∃ N : ℕ, ∃ a : A, algebraMap A B s ^ N * p.coeff k.1 = algebraMap A B a :=
      fun k => hclear (p.coeff k.1)
    let N : ℕ := Finset.univ.sup fun k : Fin n => Classical.choose (hcoeff_clear k)
    let y : M := algebraMap A M s ^ N * x.1
    have hy_int : IsIntegral A y := by
      let cA : Fin n → A := fun k =>
        s ^ (N * (n - k.1) - Classical.choose (hcoeff_clear k)) *
          Classical.choose (Classical.choose_spec (hcoeff_clear k))
      let q : Polynomial A :=
        Polynomial.X ^ n + ∑ k : Fin n, Polynomial.C (cA k) * Polynomial.X ^ k.1
      have hq_mon : q.Monic := by
        by_cases hnt : Nontrivial A
        · have hlt : (∑ k : Fin n, Polynomial.C (cA k) * Polynomial.X ^ k.1).degree <
              (Polynomial.X ^ n : Polynomial A).degree := by
            rw [Polynomial.degree_X_pow]
            refine (Polynomial.degree_sum_le _ _).trans_lt ?_
            refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun k _ => ?_
            calc (Polynomial.C (cA k) * Polynomial.X ^ k.1).degree
                ≤ (Polynomial.C (cA k)).degree + (Polynomial.X ^ k.1).degree := Polynomial.degree_mul_le _ _
              _ ≤ 0 + (k.1 : WithBot ℕ) := by
                  rw [Polynomial.degree_X_pow]
                  exact add_le_add Polynomial.degree_C_le le_rfl
              _ < (n : WithBot ℕ) := by rw [zero_add]; exact WithBot.coe_lt_coe.mpr k.2
          have hmonX : (Polynomial.X ^ n : Polynomial A).Monic := Polynomial.monic_X_pow n
          change (Polynomial.X ^ n + ∑ k : Fin n, Polynomial.C (cA k) * Polynomial.X ^ k.1).Monic
          rw [add_comm]
          exact hmonX.add_of_right hlt
        · rw [not_nontrivial_iff_subsingleton] at hnt
          exact Subsingleton.elim _ _
      have hq_eval : Polynomial.eval₂ (algebraMap A M) y q = 0 := by
        have hp_sum : Polynomial.eval₂ (algebraMap B M) x.1 p =
            x.1 ^ n + ∑ k : Fin n, algebraMap B M (p.coeff k.1) * x.1 ^ k.1 := by
          conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow p]
          rw [Finset.sum_range_succ, hp_mon.coeff_natDegree, Polynomial.eval₂_add,
            Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, map_one, one_mul, add_comm]
          congr 1
          change Polynomial.eval₂RingHom (algebraMap B M) x.1 (∑ i ∈ Finset.range n, _) = _
          rw [map_sum, ← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun k _ => ?_
          change Polynomial.eval₂ (algebraMap B M) x.1 (Polynomial.C (p.coeff k.1) * Polynomial.X ^ k.1) = _
          rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
        have h0 : algebraMap A M s ^ (N * n) * Polynomial.eval₂ (algebraMap B M) x.1 p = 0 := by
          rw [hp_eval, mul_zero]
        rw [hp_sum, mul_add, Finset.mul_sum] at h0
        have hterm : ∀ k : Fin n,
            algebraMap A M (cA k) * y ^ k.1 =
              algebraMap A M s ^ (N * n) * (algebraMap B M (p.coeff k.1) * x.1 ^ k.1) := by
          intro k
          let Nk := Classical.choose (hcoeff_clear k)
          let ak := Classical.choose (Classical.choose_spec (hcoeff_clear k))
          have hak : algebraMap A B s ^ Nk * p.coeff k.1 = algebraMap A B ak :=
            Classical.choose_spec (Classical.choose_spec (hcoeff_clear k))
          have hNk_le : Nk ≤ N := Finset.le_sup (f := fun j : Fin n => Classical.choose (hcoeff_clear j))
            (Finset.mem_univ k)
          have hsub_le : Nk ≤ N * (n - k.1) := by
            have hk_pos : 1 ≤ n - k.1 := by omega
            calc Nk ≤ N := hNk_le
              _ = N * 1 := (mul_one N).symm
              _ ≤ N * (n - k.1) := Nat.mul_le_mul_left N hk_pos
          have hcoeff_M : algebraMap A M (cA k) =
              algebraMap A M s ^ (N * (n - k.1)) * algebraMap B M (p.coeff k.1) := by
            change algebraMap A M (s ^ (N * (n - k.1) - Nk) * ak) = _
            rw [map_mul, map_pow, IsScalarTower.algebraMap_apply A B M ak, ← hak,
              map_mul, map_pow, ← IsScalarTower.algebraMap_apply A B M s,
              ← mul_assoc, ← pow_add, Nat.sub_add_cancel hsub_le]
          rw [hcoeff_M]
          change (algebraMap A M s ^ (N * (n - k.1)) * algebraMap B M (p.coeff k.1)) *
              (algebraMap A M s ^ N * x.1) ^ k.1 = _
          rw [mul_pow, ← pow_mul]
          have hexp : N * (n - k.1) + N * k.1 = N * n := by
            rw [← mul_add, Nat.sub_add_cancel (le_of_lt k.2)]
          calc (algebraMap A M s ^ (N * (n - k.1)) * algebraMap B M (p.coeff k.1)) *
                (algebraMap A M s ^ (N * k.1) * x.1 ^ k.1)
              = (algebraMap A M s ^ (N * (n - k.1)) * algebraMap A M s ^ (N * k.1)) *
                  (algebraMap B M (p.coeff k.1) * x.1 ^ k.1) := by ring
            _ = algebraMap A M s ^ (N * n) * (algebraMap B M (p.coeff k.1) * x.1 ^ k.1) := by
                  rw [← pow_add, hexp]
        rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow]
        have hyn : y ^ n = algebraMap A M s ^ (N * n) * x.1 ^ n := by
          simp only [y, mul_pow, ← pow_mul]
        rw [hyn]
        have hsum_eq : Polynomial.eval₂ (algebraMap A M) y (∑ k : Fin n, Polynomial.C (cA k) * Polynomial.X ^ k.1) =
            ∑ k : Fin n, algebraMap A M s ^ (N * n) * (algebraMap B M (p.coeff k.1) * x.1 ^ k.1) := by
          change Polynomial.eval₂RingHom (algebraMap A M) y (∑ k : Fin n, _) = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          change Polynomial.eval₂ (algebraMap A M) y (Polynomial.C (cA k) * Polynomial.X ^ k.1) = _
          rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, hterm k]
        rw [hsum_eq, h0]
      exact ⟨q, hq_mon, hq_eval⟩
    refine ⟨⟨⟨y, hy_int⟩, ⟨sIA ^ N, N, rfl⟩⟩, Subtype.ext ?_⟩
    change x.1 * (algebraMap A M s) ^ N = algebraMap A M s ^ N * x.1
    ring

/-- Clearing negative powers of `T` in `D[T;T⁻¹]` into `D[X]`. -/
lemma laurent_clear_T {D : Type*} [CommRing D] (b : D[T;T⁻¹]) :
    ∃ N : ℕ, ∃ a : D[X], (LaurentPolynomial.T (1 : ℤ) : D[T;T⁻¹]) ^ N * b = Polynomial.toLaurent a := by
  induction b using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨N₁, a₁, h₁⟩ := hp
    obtain ⟨N₂, a₂, h₂⟩ := hq
    refine ⟨max N₁ N₂, Polynomial.X ^ (max N₁ N₂ - N₁) * a₁ + Polynomial.X ^ (max N₁ N₂ - N₂) * a₂, ?_⟩
    have hm1 : max N₁ N₂ - N₁ + N₁ = max N₁ N₂ := Nat.sub_add_cancel (le_max_left N₁ N₂)
    have hm2 : max N₁ N₂ - N₂ + N₂ = max N₁ N₂ := Nat.sub_add_cancel (le_max_right N₁ N₂)
    rw [mul_add, map_add, map_mul, map_mul, map_pow, map_pow, Polynomial.toLaurent_X,
      ← h₁, ← h₂, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, hm1, hm2]
  | C_mul_T n d =>
    let N : ℕ := (-n).toNat
    have hge : (0 : ℤ) ≤ (N : ℤ) + n := by dsimp [N]; omega
    refine ⟨N, Polynomial.C d * Polynomial.X ^ ((N : ℤ) + n).toNat, ?_⟩
    rw [map_mul, map_pow, Polynomial.toLaurent_C, Polynomial.toLaurent_X,
      LaurentPolynomial.T_pow, LaurentPolynomial.T_pow, mul_one, mul_one,
      Int.toNat_of_nonneg hge, ← mul_assoc, mul_comm (LaurentPolynomial.T (N : ℤ)), mul_assoc,
      ← LaurentPolynomial.T_add]

/-- Clearing positive powers of `T` in `D[T;T⁻¹]` into `range (FptCech.toLaurentInvAlgHom K D)`. -/
lemma laurent_clear_Tinv {K D : Type} [CommRing K] [CommRing D] [Algebra K D] (b : D[T;T⁻¹]) :
    ∃ N : ℕ, ∃ a : D[X],
      (LaurentPolynomial.T (-1 : ℤ) : D[T;T⁻¹]) ^ N * b = FptCech.toLaurentInvAlgHom K D a := by
  induction b using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨N₁, a₁, h₁⟩ := hp
    obtain ⟨N₂, a₂, h₂⟩ := hq
    refine ⟨max N₁ N₂, Polynomial.X ^ (max N₁ N₂ - N₁) * a₁ + Polynomial.X ^ (max N₁ N₂ - N₂) * a₂, ?_⟩
    have hm1 : max N₁ N₂ - N₁ + N₁ = max N₁ N₂ := Nat.sub_add_cancel (le_max_left N₁ N₂)
    have hm2 : max N₁ N₂ - N₂ + N₂ = max N₁ N₂ := Nat.sub_add_cancel (le_max_right N₁ N₂)
    rw [mul_add, map_add, map_mul, map_mul, map_pow, map_pow, FptCech.toLaurentInvAlgHom_X,
      ← h₁, ← h₂, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, hm1, hm2]
  | C_mul_T n d =>
    let N : ℕ := n.toNat
    have hge : (0 : ℤ) ≤ (N : ℤ) - n := by dsimp [N]; omega
    refine ⟨N, Polynomial.C d * Polynomial.X ^ ((N : ℤ) - n).toNat, ?_⟩
    rw [map_mul, map_pow, FptCech.toLaurentInvAlgHom_C, FptCech.toLaurentInvAlgHom_X,
      LaurentPolynomial.T_pow, LaurentPolynomial.T_pow,
      Int.toNat_of_nonneg hge, ← mul_assoc, mul_comm (LaurentPolynomial.T _), mul_assoc,
      ← LaurentPolynomial.T_add]
    congr 2; ring

/-- Clearing denominators in `L[X]` by powers of `ϖ` when `IsLocalization.Away ϖ L`. -/
lemma poly_clear_away {D L : Type*} [CommRing D] [CommRing L] [Algebra D L]
    {ϖ : D} [IsLocalization.Away ϖ L] (p : L[X]) :
    ∃ N : ℕ, ∃ a : D[X], Polynomial.C (algebraMap D L ϖ) ^ N * p = Polynomial.map (algebraMap D L) a := by
  classical
  have hcoeff : ∀ k : ℕ, ∃ N : ℕ, ∃ d : D, algebraMap D L ϖ ^ N * p.coeff k = algebraMap D L d := fun k => by
    obtain ⟨⟨d, ⟨_, N, rfl⟩⟩, h⟩ := IsLocalization.surj (Submonoid.powers ϖ) (p.coeff k)
    exact ⟨N, d, by rw [← map_pow, mul_comm]; exact h⟩
  let N : ℕ := p.support.sup fun k => Classical.choose (hcoeff k)
  let a : D[X] := ∑ k ∈ p.support,
    Polynomial.C (ϖ ^ (N - Classical.choose (hcoeff k)) * Classical.choose (Classical.choose_spec (hcoeff k))) *
      Polynomial.X ^ k
  refine ⟨N, a, ?_⟩
  conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow p]
  rw [Finset.mul_sum]
  simp only [a, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
  refine Finset.sum_congr rfl fun k hk => ?_
  let Nk := Classical.choose (hcoeff k)
  let dk := Classical.choose (Classical.choose_spec (hcoeff k))
  have hdk : algebraMap D L ϖ ^ Nk * p.coeff k = algebraMap D L dk :=
    Classical.choose_spec (Classical.choose_spec (hcoeff k))
  have hle : Nk ≤ N := Finset.le_sup (f := fun j => Classical.choose (hcoeff j)) hk
  change Polynomial.C (algebraMap D L ϖ) ^ N * (Polynomial.C (p.coeff k) * Polynomial.X ^ k) =
    Polynomial.C (algebraMap D L (ϖ ^ (N - Nk) * dk)) * Polynomial.X ^ k
  rw [← mul_assoc]
  congr 1
  rw [← Polynomial.C_pow, ← Polynomial.C_mul]
  congr 1
  rw [map_mul, map_pow, ← hdk, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]

/-- Clearing denominators in `L[T;T⁻¹]` by powers of `ϖ` when `IsLocalization.Away ϖ L`. -/
lemma laurent_clear_away {K D L : Type} [CommRing K] [CommRing D] [CommRing L]
    [Algebra K D] [Algebra K L] [Algebra D L] [IsScalarTower K D L]
    {ϖ : D} [IsLocalization.Away ϖ L] (b : L[T;T⁻¹]) :
    ∃ N : ℕ, ∃ a : D[T;T⁻¹],
      (LaurentPolynomial.C (algebraMap D L ϖ) : L[T;T⁻¹]) ^ N * b =
        FptCech.laurentBaseChangeAlgHom K D L a := by
  induction b using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨N₁, a₁, h₁⟩ := hp
    obtain ⟨N₂, a₂, h₂⟩ := hq
    refine ⟨max N₁ N₂,
      LaurentPolynomial.C ϖ ^ (max N₁ N₂ - N₁) * a₁ + LaurentPolynomial.C ϖ ^ (max N₁ N₂ - N₂) * a₂, ?_⟩
    have hm1 : max N₁ N₂ - N₁ + N₁ = max N₁ N₂ := Nat.sub_add_cancel (le_max_left N₁ N₂)
    have hm2 : max N₁ N₂ - N₂ + N₂ = max N₁ N₂ := Nat.sub_add_cancel (le_max_right N₁ N₂)
    rw [mul_add, map_add, map_mul, map_mul, map_pow, map_pow, FptCech.laurentBaseChangeAlgHom_C,
      ← h₁, ← h₂, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, hm1, hm2]
  | C_mul_T n c =>
    obtain ⟨⟨d, ⟨_, N, rfl⟩⟩, hc⟩ := IsLocalization.surj (Submonoid.powers ϖ) c
    refine ⟨N, LaurentPolynomial.C d * LaurentPolynomial.T n, ?_⟩
    rw [map_mul, FptCech.laurentBaseChangeAlgHom_C, FptCech.laurentBaseChangeAlgHom_T,
      ← mul_assoc, ← map_pow, ← map_mul]
    congr 2
    rw [mul_comm, ← map_pow]; exact hc

namespace GlueTwoAffineData

variable {K : Type} [CommRing K] (G : GlueTwoAffineData K)

private lemma isClosedImmersion_diag_pullback (i j : Bool) :
    IsClosedImmersion
      ((Limits.pullbackDiagonalMapIdIso (G.glueData.ι i) (G.glueData.ι j) G.sX).inv ≫
        Limits.pullback.snd (Limits.pullback.diagonal G.sX)
          (Limits.pullback.map (G.glueData.ι i ≫ G.sX) (G.glueData.ι j ≫ G.sX) G.sX G.sX
            (G.glueData.ι i) (G.glueData.ι j) (𝟙 (Spec (CommRingCat.of K))) (Category.comp_id _)
            (Category.comp_id _))) := by
  let e₂ : Limits.pullback (G.glueData.ι i) (G.glueData.ι j) ≅ G.glueData.V (i, j) :=
    Limits.IsLimit.conePointUniqueUpToIso (Limits.limit.isLimit _) (G.glueData.vPullbackConeIsLimit i j)
  have he₂_fst : e₂.inv ≫ Limits.pullback.fst (G.glueData.ι i) (G.glueData.ι j) = G.glueData.f i j :=
    Limits.IsLimit.conePointUniqueUpToIso_inv_comp _ _ Limits.WalkingCospan.left
  have he₂_snd : e₂.inv ≫ Limits.pullback.snd (G.glueData.ι i) (G.glueData.ι j) =
      G.glueData.t i j ≫ G.glueData.f j i :=
    Limits.IsLimit.conePointUniqueUpToIso_inv_comp _ _ Limits.WalkingCospan.right
  cases i <;> cases j
  · let e₁ : Limits.pullback (G.glueData.ι false ≫ G.sX) (G.glueData.ι false ≫ G.sX) ≅
        Spec (CommRingCat.of (G.B₀ ⊗[K] G.B₀)) :=
      Limits.pullback.congrHom G.ι_false_comp_sX G.ι_false_comp_sX ≪≫ pullbackSpecIso K G.B₀ G.B₀
    rw [← MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion) _ e₁.hom,
      ← MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion) e₂.inv]
    let F : G.B₀ ⊗[K] G.B₀ →+* G.B₀ :=
      (Algebra.TensorProduct.lift (AlgHom.id K G.B₀) (AlgHom.id K G.B₀) (fun _ _ => .all _ _)).toRingHom
    have hsurj : Function.Surjective F := fun a => ⟨a ⊗ₜ 1, by simp [F]⟩
    have hspec : IsClosedImmersion (Spec.map (CommRingCat.ofHom (R := G.B₀ ⊗[K] G.B₀) (S := G.B₀) F)) :=
      IsClosedImmersion.spec_of_surjective _ hsurj
    convert hspec using 1
    rw [← cancel_mono (pullbackSpecIso K G.B₀ G.B₀).inv]
    apply Limits.pullback.hom_ext
    · simp only [Iso.trans_hom, Limits.pullback.congrHom_hom, Category.assoc, Iso.hom_inv_id,
        Category.comp_id, Limits.pullback.lift_fst, e₁,
        pullbackSpecIso_inv_fst, ← Spec.map_comp]
      rw [Limits.pullbackDiagonalMapIdIso_inv_snd_fst, he₂_fst]
      change 𝟙 (Spec (CommRingCat.of G.B₀)) = Spec.map _
      rw [← Spec.map_id]; congr 1
      apply CommRingCat.hom_ext; apply RingHom.ext; intro x; simp [F]
    · simp only [Iso.trans_hom, Limits.pullback.congrHom_hom, Category.assoc, Iso.hom_inv_id,
        Category.comp_id, Limits.pullback.lift_snd, e₁,
        pullbackSpecIso_inv_snd, ← Spec.map_comp]
      rw [Limits.pullbackDiagonalMapIdIso_inv_snd_snd, he₂_snd]
      change 𝟙 (Spec (CommRingCat.of G.B₀)) ≫ 𝟙 _ = Spec.map _
      rw [Category.comp_id, ← Spec.map_id]; congr 1
      apply CommRingCat.hom_ext; apply RingHom.ext; intro x; simp [F]
  · let e₁ : Limits.pullback (G.glueData.ι false ≫ G.sX) (G.glueData.ι true ≫ G.sX) ≅
        Spec (CommRingCat.of (G.B₀ ⊗[K] G.B₁)) :=
      Limits.pullback.congrHom G.ι_false_comp_sX G.ι_true_comp_sX ≪≫ pullbackSpecIso K G.B₀ G.B₁
    rw [← MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion) _ e₁.hom,
      ← MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion) e₂.inv]
    let F : G.B₀ ⊗[K] G.B₁ →+* G.B₀₁ :=
      (Algebra.TensorProduct.lift G.inc₀ G.inc₁ (fun _ _ => .all _ _)).toRingHom
    have hsurj : Function.Surjective F := by
      let _ : Algebra G.B₀ G.B₀₁ := G.inc₀.toRingHom.toAlgebra
      have _ : IsLocalization.Away G.s₀ G.B₀₁ := G.hloc₀
      intro z
      obtain ⟨⟨a, ⟨_, k, rfl⟩⟩, hzk⟩ := IsLocalization.surj (Submonoid.powers G.s₀) z
      refine ⟨a ⊗ₜ (G.s₁ ^ k), ?_⟩
      change G.inc₀ a * G.inc₁ (G.s₁ ^ k) = z
      have hzk' : z * G.inc₀ G.s₀ ^ k = G.inc₀ a := by
        change z * G.inc₀ (G.s₀ ^ k) = G.inc₀ a at hzk
        rwa [map_pow] at hzk
      rw [← hzk', map_pow, mul_assoc, ← mul_pow, G.hinv, one_pow, mul_one]
    have hspec : IsClosedImmersion (Spec.map (CommRingCat.ofHom (R := G.B₀ ⊗[K] G.B₁) (S := G.B₀₁) F)) :=
      IsClosedImmersion.spec_of_surjective _ hsurj
    convert hspec using 1
    rw [← cancel_mono (pullbackSpecIso K G.B₀ G.B₁).inv]
    apply Limits.pullback.hom_ext
    · simp only [Iso.trans_hom, Limits.pullback.congrHom_hom, Category.assoc, Iso.hom_inv_id,
        Category.comp_id, Limits.pullback.lift_fst, e₁,
        pullbackSpecIso_inv_fst, ← Spec.map_comp]
      rw [Limits.pullbackDiagonalMapIdIso_inv_snd_fst, he₂_fst]
      change Spec.map (CommRingCat.ofHom G.inc₀.toRingHom) = Spec.map _
      congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro x; simp [F]
    · simp only [Iso.trans_hom, Limits.pullback.congrHom_hom, Category.assoc, Iso.hom_inv_id,
        Category.comp_id, Limits.pullback.lift_snd, e₁,
        pullbackSpecIso_inv_snd, ← Spec.map_comp]
      rw [Limits.pullbackDiagonalMapIdIso_inv_snd_snd, he₂_snd]
      change 𝟙 _ ≫ Spec.map (CommRingCat.ofHom G.inc₁.toRingHom) = Spec.map _
      rw [Category.id_comp]; congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro x; simp [F]
  · let e₁ : Limits.pullback (G.glueData.ι true ≫ G.sX) (G.glueData.ι false ≫ G.sX) ≅
        Spec (CommRingCat.of (G.B₁ ⊗[K] G.B₀)) :=
      Limits.pullback.congrHom G.ι_true_comp_sX G.ι_false_comp_sX ≪≫ pullbackSpecIso K G.B₁ G.B₀
    rw [← MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion) _ e₁.hom,
      ← MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion) e₂.inv]
    let F : G.B₁ ⊗[K] G.B₀ →+* G.B₀₁ :=
      (Algebra.TensorProduct.lift G.inc₁ G.inc₀ (fun _ _ => .all _ _)).toRingHom
    have hsurj : Function.Surjective F := by
      let _ : Algebra G.B₁ G.B₀₁ := G.inc₁.toRingHom.toAlgebra
      have _ : IsLocalization.Away G.s₁ G.B₀₁ := G.hloc₁
      intro z
      obtain ⟨⟨b, ⟨_, k, rfl⟩⟩, hzk⟩ := IsLocalization.surj (Submonoid.powers G.s₁) z
      refine ⟨b ⊗ₜ (G.s₀ ^ k), ?_⟩
      change G.inc₁ b * G.inc₀ (G.s₀ ^ k) = z
      have hzk' : z * G.inc₁ G.s₁ ^ k = G.inc₁ b := by
        change z * G.inc₁ (G.s₁ ^ k) = G.inc₁ b at hzk
        rwa [map_pow] at hzk
      rw [← hzk', map_pow, mul_assoc, ← mul_pow, mul_comm (G.inc₁ G.s₁), G.hinv, one_pow, mul_one]
    have hspec : IsClosedImmersion (Spec.map (CommRingCat.ofHom (R := G.B₁ ⊗[K] G.B₀) (S := G.B₀₁) F)) :=
      IsClosedImmersion.spec_of_surjective _ hsurj
    convert hspec using 1
    rw [← cancel_mono (pullbackSpecIso K G.B₁ G.B₀).inv]
    apply Limits.pullback.hom_ext
    · simp only [Iso.trans_hom, Limits.pullback.congrHom_hom, Category.assoc, Iso.hom_inv_id,
        Category.comp_id, Limits.pullback.lift_fst, e₁,
        pullbackSpecIso_inv_fst, ← Spec.map_comp]
      rw [Limits.pullbackDiagonalMapIdIso_inv_snd_fst, he₂_fst]
      change Spec.map (CommRingCat.ofHom G.inc₁.toRingHom) = Spec.map _
      congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro x; simp [F]
    · simp only [Iso.trans_hom, Limits.pullback.congrHom_hom, Category.assoc, Iso.hom_inv_id,
        Category.comp_id, Limits.pullback.lift_snd, e₁,
        pullbackSpecIso_inv_snd, ← Spec.map_comp]
      rw [Limits.pullbackDiagonalMapIdIso_inv_snd_snd, he₂_snd]
      change 𝟙 _ ≫ Spec.map (CommRingCat.ofHom G.inc₀.toRingHom) = Spec.map _
      rw [Category.id_comp]; congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro x; simp [F]
  · let e₁ : Limits.pullback (G.glueData.ι true ≫ G.sX) (G.glueData.ι true ≫ G.sX) ≅
        Spec (CommRingCat.of (G.B₁ ⊗[K] G.B₁)) :=
      Limits.pullback.congrHom G.ι_true_comp_sX G.ι_true_comp_sX ≪≫ pullbackSpecIso K G.B₁ G.B₁
    rw [← MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion) _ e₁.hom,
      ← MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion) e₂.inv]
    let F : G.B₁ ⊗[K] G.B₁ →+* G.B₁ :=
      (Algebra.TensorProduct.lift (AlgHom.id K G.B₁) (AlgHom.id K G.B₁) (fun _ _ => .all _ _)).toRingHom
    have hsurj : Function.Surjective F := fun b => ⟨b ⊗ₜ 1, by simp [F]⟩
    have hspec : IsClosedImmersion (Spec.map (CommRingCat.ofHom (R := G.B₁ ⊗[K] G.B₁) (S := G.B₁) F)) :=
      IsClosedImmersion.spec_of_surjective _ hsurj
    convert hspec using 1
    rw [← cancel_mono (pullbackSpecIso K G.B₁ G.B₁).inv]
    apply Limits.pullback.hom_ext
    · simp only [Iso.trans_hom, Limits.pullback.congrHom_hom, Category.assoc, Iso.hom_inv_id,
        Category.comp_id, Limits.pullback.lift_fst, e₁,
        pullbackSpecIso_inv_fst, ← Spec.map_comp]
      rw [Limits.pullbackDiagonalMapIdIso_inv_snd_fst, he₂_fst]
      change 𝟙 (Spec (CommRingCat.of G.B₁)) = Spec.map _
      rw [← Spec.map_id]; congr 1
      apply CommRingCat.hom_ext; apply RingHom.ext; intro x; simp [F]
    · simp only [Iso.trans_hom, Limits.pullback.congrHom_hom, Category.assoc, Iso.hom_inv_id,
        Category.comp_id, Limits.pullback.lift_snd, e₁,
        pullbackSpecIso_inv_snd, ← Spec.map_comp]
      rw [Limits.pullbackDiagonalMapIdIso_inv_snd_snd, he₂_snd]
      change 𝟙 (Spec (CommRingCat.of G.B₁)) ≫ 𝟙 _ = Spec.map _
      rw [Category.comp_id, ← Spec.map_id]; congr 1
      apply CommRingCat.hom_ext; apply RingHom.ext; intro x; simp [F]

instance isSeparated_sX : IsSeparated G.sX := by
  refine ⟨IsZariskiLocalAtTarget.of_openCover (Scheme.Pullback.openCoverOfLeftRight
    G.openCover G.openCover G.sX G.sX) ?_⟩
  intro ⟨i, j⟩
  dsimp [Scheme, Scheme.Cover.pullbackHom]
  refine (MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion)
    (f := (Limits.pullbackDiagonalMapIdIso ..).inv) _).mp ?_
  exact G.isClosedImmersion_diag_pullback i j

instance isSeparated_scheme : G.scheme.IsSeparated := ⟨by
  have : IsSeparated (G.sX ≫ Limits.terminal.from (Spec (CommRingCat.of K))) := inferInstance
  rwa [Subsingleton.elim (G.sX ≫ Limits.terminal.from (Spec (CommRingCat.of K)))
    (Limits.terminal.from G.scheme)] at this⟩

lemma secEquiv01_res_left (x : HodgeComputer.CechDeRham.Sec G.sX G.U₀) :
    G.secEquiv01 (HodgeComputer.CechDeRham.secRes G.sX inf_le_left x) = G.inc₀ (G.secEquiv0 x) := by
  have hImg01 : G.ι₀₁ ''ᵁ ⊤ = G.U₀ ⊓ G.U₁ := by
    rw [← G.opensRange_ι₀₁]; apply Opens.ext; ext y; simp [Scheme.Hom.opensRange]
  have hImg0 : G.glueData.ι false ''ᵁ ⊤ = G.U₀ := by
    apply Opens.ext; ext y; simp [U₀, Scheme.Hom.opensRange]
  unfold secEquiv01 secEquiv0
  rw [secEquivOfOpenImmersion_apply _ _ _ _ hImg01, secEquivOfOpenImmersion_apply _ _ _ _ hImg0]
  have hnat : G.scheme.presheaf.map (homOfLE (inf_le_left : G.U₀ ⊓ G.U₁ ≤ G.U₀)).op ≫
      G.scheme.presheaf.map (eqToHom hImg01).op ≫
      G.ι₀₁.appLE (G.ι₀₁ ''ᵁ ⊤) ⊤ (Scheme.Hom.preimage_image_eq G.ι₀₁ ⊤).ge ≫
      (Scheme.ΓSpecIso (CommRingCat.of G.B₀₁)).hom =
      G.scheme.presheaf.map (eqToHom hImg0).op ≫
      (G.glueData.ι false).appLE (G.glueData.ι false ''ᵁ ⊤) ⊤ (Scheme.Hom.preimage_image_eq (G.glueData.ι false) ⊤).ge ≫
      (Scheme.ΓSpecIso (CommRingCat.of G.B₀)).hom ≫ CommRingCat.ofHom G.inc₀.toRingHom := by
    have hle : G.ι₀₁ ''ᵁ ⊤ ≤ G.glueData.ι false ''ᵁ ⊤ := by rw [hImg01, hImg0]; exact inf_le_left
    have hcomp : (G.glueData.ι false).appLE (G.glueData.ι false ''ᵁ ⊤) ⊤
          (Scheme.Hom.preimage_image_eq (G.glueData.ι false) ⊤).ge ≫ G.f₀.appTop =
        G.scheme.presheaf.map (homOfLE hle).op ≫
          G.ι₀₁.appLE (G.ι₀₁ ''ᵁ ⊤) ⊤ (Scheme.Hom.preimage_image_eq G.ι₀₁ ⊤).ge := by
      rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE, Scheme.Hom.map_appLE]
      exact Scheme.Hom.appLE_comp_appLE G.f₀ (G.glueData.ι false) _ _ _ _ _
    have hSpec : (Scheme.ΓSpecIso (CommRingCat.of G.B₀)).hom ≫ CommRingCat.ofHom G.inc₀.toRingHom =
        G.f₀.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of G.B₀₁)).hom := by
      rw [f₀, ← Scheme.ΓSpecIso_naturality]
    rw [hSpec, ← Category.assoc ((G.glueData.ι false).appLE _ _ _), hcomp]
    simp only [← Category.assoc, ← Functor.map_comp, ← op_comp]
    rfl
  exact congrArg (fun φ => φ.hom x) hnat

lemma secEquiv01_res_right (x : HodgeComputer.CechDeRham.Sec G.sX G.U₁) :
    G.secEquiv01 (HodgeComputer.CechDeRham.secRes G.sX inf_le_right x) = G.inc₁ (G.secEquiv1 x) := by
  have hImg01 : G.ι₀₁ ''ᵁ ⊤ = G.U₀ ⊓ G.U₁ := by
    rw [← G.opensRange_ι₀₁]; apply Opens.ext; ext y; simp [Scheme.Hom.opensRange]
  have hImg1 : G.glueData.ι true ''ᵁ ⊤ = G.U₁ := by
    apply Opens.ext; ext y; simp [U₁, Scheme.Hom.opensRange]
  unfold secEquiv01 secEquiv1
  rw [secEquivOfOpenImmersion_apply _ _ _ _ hImg01, secEquivOfOpenImmersion_apply _ _ _ _ hImg1]
  have hnat : G.scheme.presheaf.map (homOfLE (inf_le_right : G.U₀ ⊓ G.U₁ ≤ G.U₁)).op ≫
      G.scheme.presheaf.map (eqToHom hImg01).op ≫
      G.ι₀₁.appLE (G.ι₀₁ ''ᵁ ⊤) ⊤ (Scheme.Hom.preimage_image_eq G.ι₀₁ ⊤).ge ≫
      (Scheme.ΓSpecIso (CommRingCat.of G.B₀₁)).hom =
      G.scheme.presheaf.map (eqToHom hImg1).op ≫
      (G.glueData.ι true).appLE (G.glueData.ι true ''ᵁ ⊤) ⊤ (Scheme.Hom.preimage_image_eq (G.glueData.ι true) ⊤).ge ≫
      (Scheme.ΓSpecIso (CommRingCat.of G.B₁)).hom ≫ CommRingCat.ofHom G.inc₁.toRingHom := by
    have hle : G.ι₀₁ ''ᵁ ⊤ ≤ G.glueData.ι true ''ᵁ ⊤ := by rw [hImg01, hImg1]; exact inf_le_right
    have hcomp : (G.glueData.ι true).appLE (G.glueData.ι true ''ᵁ ⊤) ⊤
          (Scheme.Hom.preimage_image_eq (G.glueData.ι true) ⊤).ge ≫ G.f₁.appTop =
        G.scheme.presheaf.map (homOfLE hle).op ≫
          G.ι₀₁.appLE (G.ι₀₁ ''ᵁ ⊤) ⊤ (Scheme.Hom.preimage_image_eq G.ι₀₁ ⊤).ge := by
      have hι : G.ι₀₁ = G.f₁ ≫ G.glueData.ι true := G.ι₀₁_eq_right
      have hf1 : G.f₁.appTop = G.f₁.appLE ⊤ ⊤ le_top := Scheme.Hom.app_eq_appLE G.f₁
      rw [hf1, Scheme.Hom.map_appLE]
      have hEq : ∀ {f g : Spec (CommRingCat.of G.B₀₁) ⟶ G.scheme} (h : f = g)
          (U : G.scheme.Opens) (V : (Spec (CommRingCat.of G.B₀₁)).Opens)
          (ef : V ≤ f ⁻¹ᵁ U) (eg : V ≤ g ⁻¹ᵁ U), f.appLE U V ef = g.appLE U V eg := by
        intro f g h; subst h; intros; rfl
      exact (Scheme.Hom.appLE_comp_appLE G.f₁ (G.glueData.ι true) _ _ _ _ _).trans
        (hEq hι.symm _ _ _ _)
    have hSpec : (Scheme.ΓSpecIso (CommRingCat.of G.B₁)).hom ≫ CommRingCat.ofHom G.inc₁.toRingHom =
        G.f₁.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of G.B₀₁)).hom := by
      rw [f₁, ← Scheme.ΓSpecIso_naturality]
    rw [hSpec, ← Category.assoc ((G.glueData.ι true).appLE _ _ _), hcomp]
    simp only [← Category.assoc, ← Functor.map_comp, ← op_comp]
    rfl
  exact congrArg (fun φ => φ.hom x) hnat

lemma secEquiv0_globalSecOfPair (ϖ₀ : G.B₀) (ϖ₁ : G.B₁) (hϖ : G.inc₀ ϖ₀ = G.inc₁ ϖ₁) :
    G.secEquiv0 (HodgeComputer.CechDeRham.secRes G.sX le_top (G.globalSecOfPair ϖ₀ ϖ₁ hϖ)) = ϖ₀ := by
  let φ₀ : Spec (CommRingCat.of G.B₀) ⟶ Spec (CommRingCat.of K[X]) :=
    Spec.map (CommRingCat.ofHom (Polynomial.aeval ϖ₀ : K[X] →ₐ[K] G.B₀).toRingHom)
  let φ₁ : Spec (CommRingCat.of G.B₁) ⟶ Spec (CommRingCat.of K[X]) :=
    Spec.map (CommRingCat.ofHom (Polynomial.aeval ϖ₁ : K[X] →ₐ[K] G.B₁).toRingHom)
  have hcompat : G.f₀ ≫ φ₀ = G.f₁ ≫ φ₁ := by
    rw [f₀, f₁, ← Spec.map_comp, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext
    have h1 : G.inc₀.comp (Polynomial.aeval ϖ₀) = G.inc₁.comp (Polynomial.aeval ϖ₁) := by
      apply Polynomial.algHom_ext; simp [hϖ]
    exact congrArg AlgHom.toRingHom h1
  let g := G.glueHom φ₀ φ₁ hcompat
  have hg₀ : G.glueData.ι false ≫ g = φ₀ := G.ι_false_comp_glueHom φ₀ φ₁ hcompat
  have hImg0 : G.glueData.ι false ''ᵁ ⊤ = G.U₀ := by
    apply Opens.ext; ext y; simp [U₀, Scheme.Hom.opensRange]
  unfold secEquiv0
  rw [secEquivOfOpenImmersion_apply _ _ _ _ hImg0]
  have hcomp : g.appTop ≫ G.scheme.presheaf.map (homOfLE (le_top : G.U₀ ≤ ⊤)).op ≫
      G.scheme.presheaf.map (eqToHom hImg0).op ≫
      (G.glueData.ι false).appLE (G.glueData.ι false ''ᵁ ⊤) ⊤
        (Scheme.Hom.preimage_image_eq (G.glueData.ι false) ⊤).ge = φ₀.appTop := by
    rw [← hg₀, Scheme.Hom.comp_appTop, Scheme.Hom.map_appLE, Scheme.Hom.map_appLE]
    congr 1
  have hSpec : (Scheme.ΓSpecIso (CommRingCat.of K[X])).inv ≫ φ₀.appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of G.B₀)).hom =
      CommRingCat.ofHom (Polynomial.aeval ϖ₀ : K[X] →ₐ[K] G.B₀).toRingHom := by
    rw [Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  have hval := congrArg (fun f : CommRingCat.of K[X] ⟶ CommRingCat.of G.B₀ => f.hom Polynomial.X) (by
    calc (Scheme.ΓSpecIso (CommRingCat.of K[X])).inv ≫
          (g.appTop ≫ G.scheme.presheaf.map (homOfLE (le_top : G.U₀ ≤ ⊤)).op ≫
            G.scheme.presheaf.map (eqToHom hImg0).op ≫
            (G.glueData.ι false).appLE (G.glueData.ι false ''ᵁ ⊤) ⊤
              (Scheme.Hom.preimage_image_eq (G.glueData.ι false) ⊤).ge) ≫
          (Scheme.ΓSpecIso (CommRingCat.of G.B₀)).hom
        = (Scheme.ΓSpecIso (CommRingCat.of K[X])).inv ≫ φ₀.appTop ≫
            (Scheme.ΓSpecIso (CommRingCat.of G.B₀)).hom := by rw [hcomp]
      _ = CommRingCat.ofHom (Polynomial.aeval ϖ₀ : K[X] →ₐ[K] G.B₀).toRingHom := hSpec)
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    RingHom.coe_comp, Function.comp_apply, Polynomial.aeval_X] at hval
  exact hval

lemma secEquiv1_globalSecOfPair (ϖ₀ : G.B₀) (ϖ₁ : G.B₁) (hϖ : G.inc₀ ϖ₀ = G.inc₁ ϖ₁) :
    G.secEquiv1 (HodgeComputer.CechDeRham.secRes G.sX le_top (G.globalSecOfPair ϖ₀ ϖ₁ hϖ)) = ϖ₁ := by
  let φ₀ : Spec (CommRingCat.of G.B₀) ⟶ Spec (CommRingCat.of K[X]) :=
    Spec.map (CommRingCat.ofHom (Polynomial.aeval ϖ₀ : K[X] →ₐ[K] G.B₀).toRingHom)
  let φ₁ : Spec (CommRingCat.of G.B₁) ⟶ Spec (CommRingCat.of K[X]) :=
    Spec.map (CommRingCat.ofHom (Polynomial.aeval ϖ₁ : K[X] →ₐ[K] G.B₁).toRingHom)
  have hcompat : G.f₀ ≫ φ₀ = G.f₁ ≫ φ₁ := by
    rw [f₀, f₁, ← Spec.map_comp, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext
    have h1 : G.inc₀.comp (Polynomial.aeval ϖ₀) = G.inc₁.comp (Polynomial.aeval ϖ₁) := by
      apply Polynomial.algHom_ext; simp [hϖ]
    exact congrArg AlgHom.toRingHom h1
  let g := G.glueHom φ₀ φ₁ hcompat
  have hg₁ : G.glueData.ι true ≫ g = φ₁ := G.ι_true_comp_glueHom φ₀ φ₁ hcompat
  have hImg1 : G.glueData.ι true ''ᵁ ⊤ = G.U₁ := by
    apply Opens.ext; ext y; simp [U₁, Scheme.Hom.opensRange]
  unfold secEquiv1
  rw [secEquivOfOpenImmersion_apply _ _ _ _ hImg1]
  have hcomp : g.appTop ≫ G.scheme.presheaf.map (homOfLE (le_top : G.U₁ ≤ ⊤)).op ≫
      G.scheme.presheaf.map (eqToHom hImg1).op ≫
      (G.glueData.ι true).appLE (G.glueData.ι true ''ᵁ ⊤) ⊤
        (Scheme.Hom.preimage_image_eq (G.glueData.ι true) ⊤).ge = φ₁.appTop := by
    rw [← hg₁, Scheme.Hom.comp_appTop, Scheme.Hom.map_appLE, Scheme.Hom.map_appLE]
    congr 1
  have hSpec : (Scheme.ΓSpecIso (CommRingCat.of K[X])).inv ≫ φ₁.appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of G.B₁)).hom =
      CommRingCat.ofHom (Polynomial.aeval ϖ₁ : K[X] →ₐ[K] G.B₁).toRingHom := by
    rw [Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  have hval := congrArg (fun f : CommRingCat.of K[X] ⟶ CommRingCat.of G.B₁ => f.hom Polynomial.X) (by
    calc (Scheme.ΓSpecIso (CommRingCat.of K[X])).inv ≫
          (g.appTop ≫ G.scheme.presheaf.map (homOfLE (le_top : G.U₁ ≤ ⊤)).op ≫
            G.scheme.presheaf.map (eqToHom hImg1).op ≫
            (G.glueData.ι true).appLE (G.glueData.ι true ''ᵁ ⊤) ⊤
              (Scheme.Hom.preimage_image_eq (G.glueData.ι true) ⊤).ge) ≫
          (Scheme.ΓSpecIso (CommRingCat.of G.B₁)).hom
        = (Scheme.ΓSpecIso (CommRingCat.of K[X])).inv ≫ φ₁.appTop ≫
            (Scheme.ΓSpecIso (CommRingCat.of G.B₁)).hom := by rw [hcomp]
      _ = CommRingCat.ofHom (Polynomial.aeval ϖ₁ : K[X] →ₐ[K] G.B₁).toRingHom := hSpec)
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    RingHom.coe_comp, Function.comp_apply, Polynomial.aeval_X] at hval
  exact hval

lemma secEquiv01_globalSecOfPair (ϖ₀ : G.B₀) (ϖ₁ : G.B₁) (hϖ : G.inc₀ ϖ₀ = G.inc₁ ϖ₁) :
    G.secEquiv01 (HodgeComputer.CechDeRham.secRes G.sX (le_top : G.U₀ ⊓ G.U₁ ≤ ⊤) (G.globalSecOfPair ϖ₀ ϖ₁ hϖ)) = G.inc₀ ϖ₀ := by
  have hres : HodgeComputer.CechDeRham.secRes G.sX (le_top : G.U₀ ⊓ G.U₁ ≤ ⊤) (G.globalSecOfPair ϖ₀ ϖ₁ hϖ) =
      HodgeComputer.CechDeRham.secRes G.sX (inf_le_left : G.U₀ ⊓ G.U₁ ≤ G.U₀)
        (HodgeComputer.CechDeRham.secRes G.sX (le_top : G.U₀ ≤ ⊤) (G.globalSecOfPair ϖ₀ ϖ₁ hϖ)) :=
    (AlgHom.congr_fun (HodgeComputer.CechDeRham.secRes_comp G.sX (inf_le_left : G.U₀ ⊓ G.U₁ ≤ G.U₀) (le_top : G.U₀ ≤ ⊤))
      (G.globalSecOfPair ϖ₀ ϖ₁ hϖ)).symm
  rw [hres, G.secEquiv01_res_left, G.secEquiv0_globalSecOfPair]

lemma secEquivBasicOpenAway_pullback {X : Scheme.{0}} (sX : X ⟶ Spec (CommRingCat.of K))
    (r : Γ(X, ⊤)) {V : X.Opens} (hV : IsAffineOpen V)
    {B BL : Type} [CommRing B] [CommRing BL] [Algebra K B] [Algebra K BL]
    (eV : HodgeComputer.CechDeRham.Sec sX V ≃ₐ[K] B) (incL : B →ₐ[K] BL)
    (hloc : @IsLocalization.Away B _ (eV (HodgeComputer.CechDeRham.secRes sX le_top r)) BL _ incL.toRingHom.toAlgebra)
    (x : HodgeComputer.CechDeRham.Sec sX V) :
    secEquivBasicOpenAway sX r hV eV incL hloc
      (HodgeComputer.CechDeRham.secPullback (f := (X.basicOpen r).ι) (sX := (X.basicOpen r).ι ≫ sX) (sY := sX) rfl
        (U := V) (V := (X.basicOpen r).ι ⁻¹ᵁ V) le_rfl x) =
      incL (eV x) := by
  let j := (X.basicOpen r).ι
  let rV : Γ(X, V) := HodgeComputer.CechDeRham.secRes sX le_top r
  have hImg : j ''ᵁ (j ⁻¹ᵁ V) = X.basicOpen rV := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_comm,
      ← Scheme.basicOpen_res _ _ (homOfLE le_top).op]
    rfl
  let _ : Algebra Γ(X, V) Γ(X, X.basicOpen rV) :=
    (X.presheaf.map (homOfLE (X.basicOpen_le rV)).op).hom.toAlgebra
  have _ : IsLocalization.Away rV Γ(X, X.basicOpen rV) :=
    hV.isLocalization_basicOpen rV
  let _ : Algebra Γ(X, V) BL := (incL.toRingHom.comp eV.toRingHom).toAlgebra
  have _ : IsLocalization.Away rV BL := by
    let _ : Algebra B BL := incL.toRingHom.toAlgebra
    have _ : IsLocalization.Away (eV rV) BL := hloc
    let eVR : Γ(X, V) ≃+* B := eV.toRingEquiv
    exact
      { map_units := fun ⟨_, k, rfl⟩ => by
          change IsUnit (incL (eVR (rV ^ k)))
          rw [map_pow, map_pow]
          exact (IsLocalization.Away.algebraMap_isUnit (S := BL) (eV rV)).pow k
        surj := fun z => by
          obtain ⟨⟨b, ⟨_, k, rfl⟩⟩, hb⟩ := IsLocalization.surj (Submonoid.powers (eV rV)) z
          refine ⟨⟨eVR.symm b, ⟨rV ^ k, k, rfl⟩⟩, ?_⟩
          change z * incL (eVR (rV ^ k)) = incL (eVR (eVR.symm b))
          rw [map_pow, map_pow, eVR.apply_symm_apply]
          change z * algebraMap B BL (eV rV) ^ k = algebraMap B BL b
          simpa only [map_pow] using hb
        exists_of_eq := fun {x y} hxy => by
          obtain ⟨⟨_, k, rfl⟩, hk⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers (eV rV)) (x := eVR x) (y := eVR y) hxy
          refine ⟨⟨rV ^ k, k, rfl⟩, eVR.injective ?_⟩
          rw [map_mul, map_pow, map_mul, map_pow]
          exact hk }
  have hstep1 : ((j.appIso (j ⁻¹ᵁ V)).symm ≪≫ X.presheaf.mapIso (eqToIso hImg.symm).op).hom.hom
      ((j.appLE V (j ⁻¹ᵁ V) le_rfl).hom x) =
      algebraMap Γ(X, V) Γ(X, X.basicOpen rV) x := by
    have hcomp : j.appLE V (j ⁻¹ᵁ V) le_rfl ≫ (j.appIso (j ⁻¹ᵁ V)).inv ≫
        X.presheaf.map (eqToHom hImg.symm).op =
        X.presheaf.map (homOfLE (X.basicOpen_le rV)).op := by
      rw [← Category.assoc, Scheme.Hom.appLE_appIso_inv, ← Functor.map_comp, ← op_comp]
      rfl
    have hval := congrArg (fun φ => φ.hom x) hcomp
    simp only [CommRingCat.hom_comp, RingHom.coe_comp] at hval
    exact hval
  change IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers rV) (T := Submonoid.powers rV)
      (S := Γ(X, X.basicOpen rV)) (Q := BL) (RingEquiv.refl _) (by simp)
      (((j.appIso (j ⁻¹ᵁ V)).symm ≪≫ X.presheaf.mapIso (eqToIso hImg.symm).op).hom.hom
        ((j.appLE V (j ⁻¹ᵁ V) le_rfl).hom x)) = incL (eV x)
  rw [hstep1]
  exact IsLocalization.ringEquivOfRingEquiv_eq (M := Submonoid.powers rV)
    (T := Submonoid.powers rV)
    (S := Γ(X, X.basicOpen rV)) (Q := BL)
    (j := RingEquiv.refl _) (H := by simp) x

/-- Compatibility of `secEquivBasicOpenAway` with restriction `V ≤ U` along `j ⁻¹ᵁ V ≤ j ⁻¹ᵁ U`. -/
lemma secEquivBasicOpenAway_res {X : Scheme.{0}} (sX : X ⟶ Spec (CommRingCat.of K))
    (r : Γ(X, ⊤)) {U V : X.Opens} (hVU : V ≤ U)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    {B B' BL B'L : Type} [CommRing B] [CommRing B'] [CommRing BL] [CommRing B'L]
    [Algebra K B] [Algebra K B'] [Algebra K BL] [Algebra K B'L]
    (eU : HodgeComputer.CechDeRham.Sec sX U ≃ₐ[K] B) (eV : HodgeComputer.CechDeRham.Sec sX V ≃ₐ[K] B')
    (inc : B →ₐ[K] B') (hres : ∀ x, eV (HodgeComputer.CechDeRham.secRes sX hVU x) = inc (eU x))
    (incL : B →ₐ[K] BL) (incL' : B' →ₐ[K] B'L) (jL : BL →ₐ[K] B'L)
    (hjL : ∀ b, jL (incL b) = incL' (inc b))
    (hlocU : @IsLocalization.Away B _ (eU (HodgeComputer.CechDeRham.secRes sX le_top r)) BL _ incL.toRingHom.toAlgebra)
    (hlocV : @IsLocalization.Away B' _ (eV (HodgeComputer.CechDeRham.secRes sX le_top r)) B'L _ incL'.toRingHom.toAlgebra)
    (x : HodgeComputer.CechDeRham.Sec ((X.basicOpen r).ι ≫ sX) ((X.basicOpen r).ι ⁻¹ᵁ U)) :
    secEquivBasicOpenAway sX r hV eV incL' hlocV
      (HodgeComputer.CechDeRham.secRes ((X.basicOpen r).ι ≫ sX) (fun _ hx => hVU hx) x) =
      jL (secEquivBasicOpenAway sX r hU eU incL hlocU x) := by
  let j := (X.basicOpen r).ι
  let rU : HodgeComputer.CechDeRham.Sec sX U := HodgeComputer.CechDeRham.secRes sX le_top r
  let rV : HodgeComputer.CechDeRham.Sec sX V := HodgeComputer.CechDeRham.secRes sX le_top r
  have hrVU : HodgeComputer.CechDeRham.secRes sX hVU rU = rV := AlgHom.congr_fun (HodgeComputer.CechDeRham.secRes_comp sX hVU le_top) r
  have hinc_r : inc (eU rU) = eV rV := by rw [← hres rU, hrVU]
  let _ : Algebra B BL := incL.toRingHom.toAlgebra
  have _ : IsLocalization.Away (eU rU) BL := hlocU
  let _ : Algebra B' B'L := incL'.toRingHom.toAlgebra
  have _ : IsLocalization.Away (eV rV) B'L := hlocV
  let eUL := secEquivBasicOpenAway sX r hU eU incL hlocU
  let eVL := secEquivBasicOpenAway sX r hV eV incL' hlocV
  obtain ⟨⟨b, ⟨_, k, rfl⟩⟩, hb⟩ := IsLocalization.surj (Submonoid.powers (eU rU)) (eUL x)
  have hx_eq : x * HodgeComputer.CechDeRham.secPullback (f := j) (sX := j ≫ sX) (sY := sX) rfl le_rfl (rU ^ k) =
      HodgeComputer.CechDeRham.secPullback (f := j) (sX := j ≫ sX) (sY := sX) rfl le_rfl (eU.symm b) := by
    apply eUL.injective
    rw [map_mul, secEquivBasicOpenAway_pullback, secEquivBasicOpenAway_pullback,
      map_pow, map_pow, eU.apply_symm_apply]
    change eUL x * algebraMap B BL (eU rU) ^ k = algebraMap B BL b
    simpa only [map_pow] using hb
  have hpb_res : ∀ y : HodgeComputer.CechDeRham.Sec sX U,
      HodgeComputer.CechDeRham.secRes (j ≫ sX) (fun _ hx => hVU hx)
        (HodgeComputer.CechDeRham.secPullback (f := j) (sX := j ≫ sX) (sY := sX) rfl le_rfl y) =
      HodgeComputer.CechDeRham.secPullback (f := j) (sX := j ≫ sX) (sY := sX) rfl le_rfl (HodgeComputer.CechDeRham.secRes sX hVU y) := fun y => by
    have hcomp : j.appLE U (j ⁻¹ᵁ U) le_rfl ≫
        (X.basicOpen r).toScheme.presheaf.map (homOfLE (fun _ hx => hVU hx : j ⁻¹ᵁ V ≤ j ⁻¹ᵁ U)).op =
        X.presheaf.map (homOfLE hVU).op ≫ j.appLE V (j ⁻¹ᵁ V) le_rfl := by
      rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
    exact congrArg (fun φ => φ.hom y) hcomp
  have h1 := congrArg (fun z => eVL (HodgeComputer.CechDeRham.secRes (j ≫ sX) (fun _ hx => hVU hx) z)) hx_eq
  rw [map_mul, map_mul, hpb_res, hpb_res, secEquivBasicOpenAway_pullback, secEquivBasicOpenAway_pullback,
    map_pow, hrVU, hres (eU.symm b), eU.apply_symm_apply, map_pow, map_pow, ← hjL b] at h1
  have h2 : jL (eUL x) * incL' (eV rV) ^ k = jL (incL b) := by
    have hhb := congrArg jL hb
    rw [map_mul] at hhb
    have hrpow : jL (algebraMap B BL (eU rU ^ k)) = incL' (eV rV) ^ k := by
      change jL (incL (eU rU ^ k)) = _
      rw [map_pow, map_pow, hjL, hinc_r]
    exact (congrArg (jL (eUL x) * ·) hrpow.symm).trans hhb
  have hunit : IsUnit (incL' (eV rV) ^ k) :=
    (IsLocalization.Away.algebraMap_isUnit (S := B'L) (eV rV)).pow k
  exact hunit.mul_right_cancel (h1.trans h2.symm)

end GlueTwoAffineData

private theorem glueTwoAffineBundle_proof : GlueTwoAffineBundle where
  isLocalization_away_of_dvr_irreducible := @isLocalization_away_of_dvr_irreducible.{0, 0}
  isLocalization_away_integralClosure_of_clear := @isLocalization_away_integralClosure_of_clear.{0, 0, 0}
  laurent_clear_T := @laurent_clear_T.{0}
  laurent_clear_Tinv := @laurent_clear_Tinv
  poly_clear_away := @poly_clear_away.{0, 0}
  laurent_clear_away := @laurent_clear_away
  isSeparated_sX := @GlueTwoAffineData.isSeparated_sX
  secEquiv01_res_left := @GlueTwoAffineData.secEquiv01_res_left
  secEquiv01_res_right := @GlueTwoAffineData.secEquiv01_res_right
  secEquiv0_globalSecOfPair := @GlueTwoAffineData.secEquiv0_globalSecOfPair
  secEquiv1_globalSecOfPair := @GlueTwoAffineData.secEquiv1_globalSecOfPair
  secEquiv01_globalSecOfPair := @GlueTwoAffineData.secEquiv01_globalSecOfPair
  secEquivBasicOpenAway_pullback := @GlueTwoAffineData.secEquivBasicOpenAway_pullback
  secEquivBasicOpenAway_res := @GlueTwoAffineData.secEquivBasicOpenAway_res

end GlueTwoAffineProof

end FptGlobalOneForm

theorem solution : FptGlobalOneForm.GlueTwoAffineBundle :=
  FptGlobalOneForm.glueTwoAffineBundle_proof
