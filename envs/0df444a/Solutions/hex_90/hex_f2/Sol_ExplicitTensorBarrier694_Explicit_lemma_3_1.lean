-- Prove2me | solution 1 for ExplicitTensorBarrier694.Explicit.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T19:06:33.274304+00:00
-- url     : https://prove2.me/submissions/75a6d924-37f1-4b11-8769-65a76cd567c4

import Mathlib
import Definitions.hex_b3.hex_3a.Def_ExplicitTensorBarrier694_Explicit_Koszul

namespace L31Aux

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

open ExteriorAlgebra

lemma wedge_cons {p : ℕ} (x : M) (v : Fin p → M) :
    ι ℂ x * ιMulti ℂ p v = ιMulti ℂ (p+1) (Fin.cons x v) := by
  rw [ιMulti_succ_apply]
  rfl

lemma wedge_zero {s p : ℕ} (f : Fin s → M) (I : Finset (Fin s)) (hI : I.card = p) (l : Fin s)
    (hl : l ∈ I) :
    ι ℂ (f l) * ιMulti ℂ p (f ∘ I.orderEmbOfFin hI) = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, I.orderEmbOfFin hI k = l := by
    have : l ∈ Set.range (I.orderEmbOfFin hI) := by
      rw [Finset.range_orderEmbOfFin]; exact hl
    exact this
  rw [wedge_cons]
  apply ιMulti_eq_zero_of_not_inj
  intro hinj
  have := @hinj 0 k.succ (by simp [hk])
  exact Fin.succ_ne_zero k this.symm

lemma card_filter_lt_orderEmb {s q : ℕ} (J : Finset (Fin s)) (hJ : J.card = q) (k : Fin q) :
    (J.filter (· < J.orderEmbOfFin hJ k)).card = (k : ℕ) := by
  set g := J.orderEmbOfFin hJ
  have : J.filter (· < g k) = (Finset.Iio k).map g.toEmbedding := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Iio]
    constructor
    · rintro ⟨hx, hlt⟩
      have : x ∈ Set.range g := by rw [Finset.range_orderEmbOfFin]; exact hx
      obtain ⟨j, rfl⟩ := this
      exact ⟨j, g.strictMono.lt_iff_lt.mp hlt, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem J hJ j, g.strictMono hj⟩
  rw [this, Finset.card_map, Fin.card_Iio]

lemma wedge_sign {s p : ℕ} (f : Fin s → M) (I : Finset (Fin s)) (hI : I.card = p) (l : Fin s)
    (hl : l ∉ I) (hJ : (insert l I).card = p + 1) :
    ι ℂ (f l) * ιMulti ℂ p (f ∘ I.orderEmbOfFin hI) =
      ((-1 : ℂ) ^ (I.filter (· < l)).card) •
        ιMulti ℂ (p+1) (f ∘ (insert l I).orderEmbOfFin hJ) := by
  set J := insert l I with hJdef
  set g := J.orderEmbOfFin hJ with hg
  obtain ⟨k, hk⟩ : ∃ k, g k = l := by
    have : l ∈ Set.range g := by
      rw [hg, Finset.range_orderEmbOfFin]; exact Finset.mem_insert_self l I
    exact this
  have hrem : (fun j => g (k.succAbove j)) = (I.orderEmbOfFin hI : Fin p → Fin s) := by
    apply Finset.orderEmbOfFin_unique
    · intro j
      have hmem : g (k.succAbove j) ∈ J := Finset.orderEmbOfFin_mem J hJ _
      have hne : g (k.succAbove j) ≠ l := by
        rw [← hk]; intro h; exact Fin.succAbove_ne k j (g.injective h)
      rcases Finset.mem_insert.mp hmem with h | h
      · exact absurd h hne
      · exact h
    · exact g.strictMono.comp (Fin.strictMono_succAbove k)
  have hcons : (Fin.cons (f l) (f ∘ I.orderEmbOfFin hI) : Fin (p+1) → M) =
      (f ∘ g) ∘ k.cycleRange.symm := by
    rw [← Fin.cons_removeNth_eq_comp_cycleRange_symm]
    congr 1
    · simp [hk]
    · rw [← hrem]; rfl
  have hcount : (I.filter (· < l)).card = (k : ℕ) := by
    have h1 : I.filter (· < l) = J.filter (· < l) := by
      rw [hJdef, Finset.filter_insert]; simp
    rw [h1, ← hk, card_filter_lt_orderEmb]
  rw [wedge_cons, hcons, AlternatingMap.map_perm, Equiv.Perm.sign_symm, Fin.sign_cycleRange,
    hcount]
  rw [Units.smul_def]
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  rw [← Int.cast_smul_eq_zsmul ℂ]
  push_cast
  rfl


open ExplicitTensorBarrier694.Explicit

def wpc (s p : ℕ) : WedgeIndex s p ≃ Set.powersetCard (Fin s) p where
  toFun I := ⟨I.1, Set.powersetCard.mem_iff.mpr I.2⟩
  invFun P := ⟨P.1, Set.powersetCard.mem_iff.mp P.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def wb {s : ℕ} (z : Module.Basis (Fin s) ℂ (Fin s → ℂ)) (p : ℕ) :
    Module.Basis (WedgeIndex s p) ℂ (⋀[ℂ]^p (Fin s → ℂ)) :=
  (z.exteriorPower p).reindex (wpc s p).symm

lemma wb_coe {s : ℕ} (z : Module.Basis (Fin s) ℂ (Fin s → ℂ)) (p : ℕ) (I : WedgeIndex s p) :
    ((wb z p I : ⋀[ℂ]^p (Fin s → ℂ)) : ExteriorAlgebra ℂ (Fin s → ℂ)) =
      ιMulti ℂ p (⇑z ∘ I.1.orderEmbOfFin I.2) := by
  simp only [wb, Module.Basis.reindex_apply, Equiv.symm_symm, exteriorPower.basis_apply,
    exteriorPower.ιMulti_family, exteriorPower.ιMulti_apply_coe]
  rfl

noncomputable def sg {s p : ℕ} (l : Fin s) (I : WedgeIndex s p) (J : WedgeIndex s (p+1)) : ℂ :=
  if l ∉ I.1 ∧ insert l I.1 = J.1 then (-1 : ℂ) ^ (I.1.filter (· < l)).card else 0

lemma wedge_wb {s : ℕ} (z : Module.Basis (Fin s) ℂ (Fin s → ℂ)) (p : ℕ) (I : WedgeIndex s p)
    (l : Fin s) :
    ι ℂ (z l) * ((wb z p I : ⋀[ℂ]^p (Fin s → ℂ)) : ExteriorAlgebra ℂ (Fin s → ℂ)) =
      ((∑ J, sg l I J • wb z (p+1) J : ⋀[ℂ]^(p+1) (Fin s → ℂ)) :
        ExteriorAlgebra ℂ (Fin s → ℂ)) := by
  rw [wb_coe]
  by_cases hl : l ∈ I.1
  · rw [wedge_zero (⇑z) I.1 I.2 l hl]
    simp [sg, hl]
  · have hJ : (insert l I.1).card = p + 1 := by rw [Finset.card_insert_of_notMem hl, I.2]
    rw [wedge_sign (⇑z) I.1 I.2 l hl hJ, Finset.sum_eq_single (⟨insert l I.1, hJ⟩ : WedgeIndex s (p+1))]
    · simp only [sg, hl, not_false_eq_true, true_and, if_true, Submodule.coe_smul, wb_coe]
    · intro J _ hne
      have : ¬ (l ∉ I.1 ∧ insert l I.1 = J.1) := fun h => hne (Subtype.ext h.2.symm)
      simp [sg, this]
    · simp

lemma koszul_eq {s b c p : ℕ} (T : Tensor s b c) (J : WedgeIndex s (p+1)) (v : Fin c)
    (I : WedgeIndex s p) (u : Fin b) :
    koszul p T (J, v) (I, u) = ∑ l, sg l I J * T l u v := by
  unfold koszul sg
  refine Finset.sum_congr rfl (fun l _ => ?_)
  split_ifs <;> simp

lemma sum4 {α β γ δ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [AddCommMonoid M] (f : α → β → γ → δ → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ d, ∑ c, ∑ b, ∑ a, f a b c d := by
  calc _ = ∑ a, ∑ b, ∑ d, ∑ c, f a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
  _ = ∑ a, ∑ d, ∑ b, ∑ c, f a b c d := Finset.sum_congr rfl fun a _ => Finset.sum_comm
  _ = ∑ d, ∑ a, ∑ b, ∑ c, f a b c d := Finset.sum_comm
  _ = ∑ d, ∑ a, ∑ c, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
  _ = ∑ d, ∑ c, ∑ a, ∑ b, f a b c d := Finset.sum_congr rfl fun d _ => Finset.sum_comm
  _ = ∑ d, ∑ c, ∑ b, ∑ a, f a b c d :=
        Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm

lemma claimA {s e p : ℕ} (T : Tensor s e e) (w : WedgeIndex s p × Fin e → ℂ) (v : Fin e) :
    ((∑ J, (koszul p T).mulVec w (J, v) • wb (Pi.basisFun ℂ (Fin s)) (p+1) J :
        ⋀[ℂ]^(p+1) (Fin s → ℂ)) : ExteriorAlgebra ℂ (Fin s → ℂ)) =
      ∑ l, ∑ u, T l u v • (ι ℂ (Pi.basisFun ℂ (Fin s) l) *
        ((∑ I, w (I, u) • wb (Pi.basisFun ℂ (Fin s)) p I : ⋀[ℂ]^p (Fin s → ℂ)) :
          ExteriorAlgebra ℂ (Fin s → ℂ))) := by
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.mul_sum, mul_smul_comm, wedge_wb,
    Finset.smul_sum, smul_smul]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, koszul_eq, Finset.sum_mul,
    Finset.sum_smul]
  rw [sum4]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  congr 1
  ring

lemma sum3 {α β γ M : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [AddCommMonoid M] (f : α → β → γ → M) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, ∑ a, f a b c := by
  calc _ = ∑ a, ∑ c, ∑ b, f a b c := Finset.sum_congr rfl fun a _ => Finset.sum_comm
  _ = ∑ c, ∑ a, ∑ b, f a b c := Finset.sum_comm
  _ = ∑ c, ∑ b, ∑ a, f a b c := Finset.sum_congr rfl fun c _ => Finset.sum_comm

lemma claimA2 {s e : ℕ} (z : Fin s → Fin s → ℂ) (b c : Fin s → Fin e → ℂ)
    (X : Fin e → ExteriorAlgebra ℂ (Fin s → ℂ)) (v : Fin e) :
    ∑ l, ∑ u, (∑ ℓ, pure (z ℓ) (b ℓ) (c ℓ) : Tensor s e e) l u v •
        (ι ℂ (Pi.basisFun ℂ (Fin s) l) * X u) =
      ∑ ℓ, c ℓ v • (ι ℂ (z ℓ) * ∑ u, b ℓ u • X u) := by
  have hz : ∀ ℓ, ι ℂ (z ℓ) = ∑ l, z ℓ l • ι ℂ (Pi.basisFun ℂ (Fin s) l) := by
    intro ℓ
    conv_lhs => rw [← (Pi.basisFun ℂ (Fin s)).sum_repr (z ℓ)]
    simp [map_sum, map_smul]
  simp only [hz, Finset.sum_apply, ExplicitTensorBarrier694.Explicit.pure, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
    mul_smul_comm, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [sum3]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => ?_
  congr 1
  ring

lemma repr_combo {s p : ℕ} (z : Module.Basis (Fin s) ℂ (Fin s → ℂ)) (c : WedgeIndex s p → ℂ)
    (I : WedgeIndex s p) : (wb z p).repr (∑ J, c J • wb z p J) I = c I := by
  rw [← (wb z p).equivFun_symm_apply, ← (wb z p).equivFun_apply, LinearEquiv.apply_symm_apply]

/-- Core of the paper's argument in the z-wedge basis. -/
lemma claimC {s p e : ℕ} (he : p + 1 = e) (z : Module.Basis (Fin s) ℂ (Fin s → ℂ))
    (c : Fin s → Fin e → ℂ) (hc : GeneralPosition c) (η : Fin s → ⋀[ℂ]^p (Fin s → ℂ))
    (hη : ∀ v, ∑ ℓ, c ℓ v • (ι ℂ (z ℓ) * ((η ℓ : ⋀[ℂ]^p (Fin s → ℂ)) :
      ExteriorAlgebra ℂ (Fin s → ℂ))) = 0)
    (I0 : WedgeIndex s p) (j : Fin s) (hj : j ∉ I0.1) :
    (wb z p).repr (η j) I0 = 0 := by
  classical
  set β : Fin s → WedgeIndex s p → ℂ := fun ℓ I => (wb z p).repr (η ℓ) I with hβ
  have hJ0 : (insert j I0.1).card = p + 1 := by rw [Finset.card_insert_of_notMem hj, I0.2]
  set J0 : WedgeIndex s (p+1) := ⟨insert j I0.1, hJ0⟩ with hJ0def
  -- expansion
  have hexp : ∀ ℓ, ((η ℓ : ⋀[ℂ]^p (Fin s → ℂ)) : ExteriorAlgebra ℂ (Fin s → ℂ)) =
      ∑ I, β ℓ I • ((wb z p I : ⋀[ℂ]^p (Fin s → ℂ)) : ExteriorAlgebra ℂ (Fin s → ℂ)) := by
    intro ℓ
    have h := congrArg Subtype.val ((wb z p).sum_repr (η ℓ))
    conv_lhs => rw [← h]
    simp only [Submodule.coe_sum, Submodule.coe_smul, hβ]
  -- X v
  have hX : ∀ v, (∑ J, (∑ ℓ, ∑ I, c ℓ v * β ℓ I * sg ℓ I J) • wb z (p+1) J :
      ⋀[ℂ]^(p+1) (Fin s → ℂ)) = 0 := by
    intro v
    apply Subtype.ext
    rw [ZeroMemClass.coe_zero, ← hη v]
    simp only [hexp, Finset.mul_sum, mul_smul_comm, wedge_wb, Submodule.coe_sum,
      Submodule.coe_smul, Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    congr 1
    ring
  -- coefficients at J0
  have hcoef : ∀ v, ∑ ℓ, c ℓ v * (∑ I, β ℓ I * sg ℓ I J0) = 0 := by
    intro v
    have := congrArg (fun x => (wb z (p+1)).repr x J0) (hX v)
    simp only [repr_combo, map_zero, Finsupp.coe_zero, Pi.zero_apply] at this
    rw [← this]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    ring
  set κ : Fin s → ℂ := fun ℓ => ∑ I, β ℓ I * sg ℓ I J0 with hκ
  have hκ0 : ∀ ℓ, ℓ ∉ J0.1 → κ ℓ = 0 := by
    intro ℓ hℓ
    refine Finset.sum_eq_zero fun I _ => ?_
    have : ¬ (ℓ ∉ I.1 ∧ insert ℓ I.1 = J0.1) := by
      rintro ⟨_, h⟩; exact hℓ (h ▸ Finset.mem_insert_self ℓ I.1)
    simp [sg, this]
  have hκj : κ j = β j I0 * (-1 : ℂ) ^ (I0.1.filter (· < j)).card := by
    rw [hκ]
    dsimp only
    rw [Finset.sum_eq_single I0]
    · simp [sg, hj, hJ0def]
    · intro I _ hne
      have : ¬ (j ∉ I.1 ∧ insert j I.1 = J0.1) := by
        rintro ⟨hjI, h⟩
        apply hne
        apply Subtype.ext
        rw [← Finset.erase_insert hjI, ← Finset.erase_insert hj, h]
      simp [sg, this]
    · simp
  -- linear independence of c on J0
  have hJ0e : J0.1.card = e := by rw [J0.2, he]
  have hli := hc J0.1 hJ0e
  rw [Fintype.linearIndependent_iff] at hli
  have hsum : ∑ i : J0.1, κ i • c i = 0 := by
    funext v
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [Finset.sum_coe_sort J0.1 (fun i => κ i * c i v)]
    rw [Finset.sum_subset (Finset.subset_univ J0.1)]
    · rw [← hcoef v]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [hκ]; ring
    · intro ℓ _ hℓ
      rw [hκ0 ℓ hℓ, zero_mul]
  have := hli _ hsum ⟨j, Finset.mem_insert_self j I0.1⟩
  simp only at this
  rw [hκj] at this
  rcases mul_eq_zero.mp this with h | h
  · exact h
  · exact absurd h (pow_ne_zero _ (by norm_num))

lemma vec_zero {s e : ℕ} (b : Fin s → Fin e → ℂ) (hb : GeneralPosition b) (I0 : Finset (Fin s))
    (hcard : I0ᶜ.card = e) (α : Fin e → ℂ) (h : ∀ j, j ∉ I0 → ∑ u, b j u * α u = 0) :
    α = 0 := by
  classical
  have hli := hb I0ᶜ hcard
  have hspan := hli.span_eq_top_of_card_eq_finrank' (by
    rw [Module.finrank_fin_fun, Fintype.card_coe, hcard])
  let φ : (Fin e → ℂ) →ₗ[ℂ] ℂ := ∑ u, α u • (LinearMap.proj u : (Fin e → ℂ) →ₗ[ℂ] ℂ)
  have hφ : ∀ x, φ x = ∑ u, x u * α u := by
    intro x; simp [φ, mul_comm]
  have hker : Submodule.span ℂ (Set.range (fun l : {x // x ∈ I0ᶜ} => b l.1)) ≤ LinearMap.ker φ := by
    rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    have hl : (l : Fin s) ∉ I0 := Finset.mem_compl.mp l.2
    simp [hφ, h l hl]
  rw [hspan] at hker
  funext u
  have := hker (Submodule.mem_top (x := Pi.single u 1))
  simp only [LinearMap.mem_ker, hφ] at this
  simpa [Pi.single_apply] using this

theorem koszul_inj {s e p : ℕ} (hs : s = p + e) (he : p + 1 = e)
    (z : Module.Basis (Fin s) ℂ (Fin s → ℂ)) (b c : Fin s → Fin e → ℂ)
    (hb : GeneralPosition b) (hc : GeneralPosition c) (w : WedgeIndex s p × Fin e → ℂ)
    (hw : (koszul p (∑ ℓ, ExplicitTensorBarrier694.Explicit.pure (z ℓ) (b ℓ) (c ℓ) :
      Tensor s e e)).mulVec w = 0) : w = 0 := by
  classical
  set e0 := Pi.basisFun ℂ (Fin s)
  set Ωs : Fin e → ⋀[ℂ]^p (Fin s → ℂ) := fun u => ∑ I, w (I, u) • wb e0 p I with hΩs
  set η : Fin s → ⋀[ℂ]^p (Fin s → ℂ) := fun ℓ => ∑ u, b ℓ u • Ωs u with hηdef
  have hη : ∀ v, ∑ ℓ, c ℓ v • (ι ℂ (z ℓ) * ((η ℓ : ⋀[ℂ]^p (Fin s → ℂ)) :
      ExteriorAlgebra ℂ (Fin s → ℂ))) = 0 := by
    intro v
    have hA := claimA (∑ ℓ, ExplicitTensorBarrier694.Explicit.pure (z ℓ) (b ℓ) (c ℓ) :
      Tensor s e e) w v
    rw [hw] at hA
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, ZeroMemClass.coe_zero] at hA
    rw [claimA2 (⇑z) b c (fun u => ((Ωs u : ⋀[ℂ]^p (Fin s → ℂ)) :
      ExteriorAlgebra ℂ (Fin s → ℂ))) v] at hA
    rw [hA]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    simp only [hηdef, Submodule.coe_sum, Submodule.coe_smul]
  have hα : ∀ I0 : WedgeIndex s p, ∀ u, (wb z p).repr (Ωs u) I0 = 0 := by
    intro I0
    have hcard : I0.1ᶜ.card = e := by
      rw [Finset.card_compl, Fintype.card_fin, I0.2]; omega
    have := vec_zero b hb I0.1 hcard (fun u => (wb z p).repr (Ωs u) I0) (by
      intro j hj
      have h := claimC he z c hc η hη I0 j hj
      simpa [hηdef, map_sum, map_smul] using h)
    intro u
    exact congrFun this u
  have hΩ : ∀ u, Ωs u = 0 := by
    intro u
    apply (wb z p).repr.injective
    ext I0
    simp [hα I0 u]
  funext ⟨I, u⟩
  have := repr_combo e0 (fun I => w (I, u)) I
  have h0 : (∑ J, w (J, u) • wb e0 p J) = 0 := hΩ u
  rw [h0] at this
  simpa using this.symm

end L31Aux

open ExplicitTensorBarrier694.Explicit in
theorem solution (e : ℕ) (he : 2 ≤ e)
    (z : Module.Basis (Fin (2 * e - 1)) ℂ (Fin (2 * e - 1) → ℂ))
    (b c : Fin (2 * e - 1) → Fin e → ℂ)
    (hb : GeneralPosition b) (hc : GeneralPosition c) :
    KoszulInvertible (e - 1) (generalPositionTensor z b c) := by
  unfold KoszulInvertible generalPositionTensor
  have hinj : Function.Injective (koszul (e - 1) (∑ l, pure (z l) (b l) (c l))).mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    exact L31Aux.koszul_inj (s := 2 * e - 1) (p := e - 1) (by omega) (by omega) z b c hb hc w hw
  refine ⟨hinj, ?_⟩
  rwa [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_finset_len, Fintype.card_finset_len,
    Fintype.card_fin]
  congr 1
  exact Nat.choose_symm_of_eq_add (by omega)
