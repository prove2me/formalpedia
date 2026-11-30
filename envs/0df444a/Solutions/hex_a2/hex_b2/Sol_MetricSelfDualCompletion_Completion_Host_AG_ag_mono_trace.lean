-- Prove2me | solution 1 for MetricSelfDualCompletion.Completion.Host.AG.ag_mono_trace
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:37:48.741021+00:00
-- url     : https://prove2.me/submissions/a42c89ab-1980-45ca-8a8b-9c287b2157cd

import Mathlib
import Definitions.hex_6f.hex_81.Def_MetricSelfDualCompletion_Completion_Host_AGModel
import Theorems.hex_6d.hex_8e.Thm_MetricSelfDualCompletion_Completion_Host_AG_fibre_power_sum
import Theorems.hex_ca.hex_f0.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_sourceRecursion_equation
open QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
open MetricSelfDualCompletion.Completion.Host.AG
namespace MonoTraceF16
theorem card_F256 : Fintype.card F256 = 256 := by
  have hf : QEC.Coding.f256Modulus ≠ 0 := QEC.Coding.f256Modulus_monic.ne_zero
  have h1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := F256)
  have h2 : Module.finrank (ZMod 2) F256 = 8 := by
    rw [(AdjoinRoot.powerBasis hf).finrank, AdjoinRoot.powerBasis_dim, QEC.Coding.f256Modulus_natDegree]
  rw [h1, h2, ZMod.card]; norm_num
instance charP2 : CharP F256 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) F256).injective 2
theorem pow256 (x : F256) : x ^ 256 = x := by
  have := FiniteField.pow_card x; rwa [card_F256] at this
theorem frob16_add (a b : F256) : (a + b) ^ 16 = a ^ 16 + b ^ 16 := by
  have := add_pow_char_pow (R := F256) (p := 2) a b (n := 4); norm_num at this; exact this
noncomputable def T : F256 →+ F256 where
  toFun y := y ^ 16 + y
  map_zero' := by simp
  map_add' a b := by rw [frob16_add]; ring
theorem T_apply (y : F256) : T y = y ^ 16 + y := rfl
theorem neg_eq (a : F256) : -a = a := CharTwo.neg_eq a
theorem T_eq_zero_iff (y : F256) : T y = 0 ↔ y ^ 16 = y := by
  rw [T_apply, add_eq_zero_iff_eq_neg, neg_eq]
theorem T_pow16 (y : F256) : (T y) ^ 16 = T y := by
  rw [T_apply, frob16_add, ← pow_mul, pow256]; ring
theorem card_S_le : (Finset.univ.filter (fun c : F256 => c ^ 16 = c)).card ≤ 16 := by
  classical
  have hp : (Polynomial.X ^ 16 - Polynomial.X : Polynomial F256) ≠ 0 := by
    intro h0
    have := congrArg Polynomial.natDegree h0
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] at this <;> simp at this ⊢
  have hdeg : (Polynomial.X ^ 16 - Polynomial.X : Polynomial F256).natDegree = 16 := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp
  calc (Finset.univ.filter (fun c : F256 => c ^ 16 = c)).card
      ≤ (Polynomial.X ^ 16 - Polynomial.X : Polynomial F256).roots.toFinset.card := by
        apply Finset.card_le_card
        intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        simp [Multiset.mem_toFinset, Polynomial.mem_roots hp, hc]
    _ ≤ (Polynomial.X ^ 16 - Polynomial.X : Polynomial F256).roots.card :=
        Multiset.toFinset_card_le _
    _ ≤ 16 := (Polynomial.card_roots' _).trans hdeg.le
theorem card_fiber (c : F256) (hc : c ^ 16 = c) :
    Fintype.card {y : F256 // y ^ 16 + y = c} = 16 := by
  classical
  set S := Finset.univ.filter (fun c : F256 => c ^ 16 = c)
  have hker : ∀ y, T y = 0 ↔ y ∈ S := by
    intro y; simp [S, T_eq_zero_iff]
  have hfib : ∀ y0 : F256, (Finset.univ.filter (fun y => T y = T y0)).card = S.card := by
    intro y0
    apply Finset.card_bij (fun y _ => y - y0)
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      rw [← hker, map_sub, hy, sub_self]
    · intro a _ b _ hab; simpa using hab
    · intro z hz
      refine ⟨z + y0, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [map_add, (hker z).2 hz, zero_add]
  have himS : Finset.univ.image T ⊆ S := by
    intro c hc'
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hc'
    obtain ⟨y, rfl⟩ := hc'
    simp [S, T_pow16]
  have hsum : (Finset.univ : Finset F256).card = (Finset.univ.image T).card * S.card := by
    rw [Finset.card_eq_sum_card_image T Finset.univ]
    rw [Finset.sum_const_nat]
    intro c hc'
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hc'
    obtain ⟨y0, rfl⟩ := hc'
    rw [← hfib y0]
  rw [Finset.card_univ, card_F256] at hsum
  have hle := Finset.card_le_card himS
  have hS16 : S.card ≤ 16 := card_S_le
  have hSeq : S.card = 16 := by
    by_contra hne
    have : S.card ≤ 15 := by omega
    have : (Finset.univ.image T).card * S.card ≤ 15 * 15 :=
      Nat.mul_le_mul (le_trans hle this) this
    omega
  have himeq : Finset.univ.image T = S := by
    apply Finset.eq_of_subset_of_card_le himS
    rw [hSeq]; nlinarith [hsum, hSeq]
  have hcS : c ∈ Finset.univ.image T := by rw [himeq]; simp [S, hc]
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at hcS
  obtain ⟨y0, rfl⟩ := hcS
  have hf := hfib y0
  rw [hSeq] at hf
  rw [Fintype.card_subtype]
  refine Eq.trans ?_ hf
  exact Finset.card_bij (fun y _ => y)
    (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have := (Finset.mem_filter.mp hy).2; simpa [T_apply] using this⟩)
    (by intros; assumption)
    (fun y hy => ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have := (Finset.mem_filter.mp hy).2; simpa [T_apply] using this⟩, rfl⟩)
end MonoTraceF16
namespace MonoTrace
open MonoTraceF16
noncomputable section
def F16 : Subfield F256 := RingHom.eqLocusField (iterateFrobenius F256 2 4) (RingHom.id F256)
theorem mem_F16 (x : F256) : x ∈ F16 ↔ x ^ 16 = x := by
  show (iterateFrobenius F256 2 4) x = x ↔ _
  rw [iterateFrobenius_def]; norm_num
instance : Fintype F16 := Fintype.ofFinite _
theorem card_F16 : Fintype.card F16 = 2 ^ 4 := by
  classical
  have e : F16 ≃ {y : F256 // y ^ 16 + y = 0} :=
    { toFun := fun x => ⟨x.1, by rw [(mem_F16 _).1 x.2, CharTwo.add_self_eq_zero]⟩
      invFun := fun y => ⟨y.1, (mem_F16 _).2 (by
        have := y.2; rw [add_eq_zero_iff_eq_neg, neg_eq] at this; exact this)⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl }
  rw [Fintype.card_congr e, card_fiber 0 (by simp)]; norm_num
abbrev Lm (m : ℕ) := AdjoinRoot (sourceStepPolynomial (sourceDistinguishedPlace m)
  (sourceDistinguishedCoordinate m) (sourceDistinguishedCoordinate_order m))
theorem finrank_step (m : ℕ) : Module.finrank (SourceField m) (Lm m) = 16 := by
  rw [(AdjoinRoot.powerBasis (sourceStepPolynomial_monic _ _ _).ne_zero).finrank,
    AdjoinRoot.powerBasis_dim, sourceStepPolynomial_natDegree]
def Jv (R : Type) [Field R] (e : ℕ) : R := (if e = 15 then 1 else 0) + (if e = 30 then 1 else 0)
theorem Jv_map {R S : Type} [Field R] [Field S] (φ : R →+* S) (e : ℕ) : φ (Jv R e) = Jv S e := by
  unfold Jv; rw [map_add]; congr 1 <;> split_ifs <;> simp
theorem trace_step_gen (m e : ℕ) (he : e ≤ 30) (x : Lm m)
    (hxeq : x ^ 16 + x = algebraMap (SourceField m) (Lm m)
      (sourceStepRhs (sourceDistinguishedCoordinate m)))
    (hr : AdjoinRoot.root (sourceStepPolynomial (sourceDistinguishedPlace m)
        (sourceDistinguishedCoordinate m) (sourceDistinguishedCoordinate_order m)) = x⁻¹) :
    Algebra.trace (SourceField m) (Lm m) (x ^ e) = Jv (SourceField m) e := by
  classical
  let E := AlgebraicClosure (Lm m)
  haveI : CharP (Lm m) 2 := charP_of_injective_algebraMap (algebraMap F256 (Lm m)).injective 2
  haveI : CharP E 2 := charP_of_injective_algebraMap (algebraMap (Lm m) E).injective 2
  let ι0 : (Lm m) →ₐ[(SourceField m)] E := IsScalarTower.toAlgHom (SourceField m) (Lm m) E
  let jE : F256 →+* E := (algebraMap (Lm m) E).comp (algebraMap F256 (Lm m))
  letI : Algebra F16 E := (jE.comp F16.subtype).toAlgebra
  have hroots : ∀ σ : (Lm m) →ₐ[(SourceField m)] E, ∃ β : F16, σ x = ι0 x + algebraMap F16 E β := by
    intro σ
    set δ := σ x - ι0 x
    have hσ : (σ x) ^ 16 + σ x = ι0 x ^ 16 + ι0 x := by
      rw [← map_pow, ← map_add, hxeq, ← map_pow, ← map_add, hxeq, AlgHom.commutes,
        AlgHom.commutes]
    have hδ : δ ^ 16 = δ := by
      have h16 : (σ x - ι0 x) ^ 16 = σ x ^ 16 - ι0 x ^ 16 := by
        have := sub_pow_char_pow (R := E) (p := 2) (σ x) (ι0 x) (n := 4); norm_num at this; exact this
      show (σ x - ι0 x) ^ 16 = σ x - ι0 x
      have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
      rw [h16]; linear_combination hσ + (ι0 x - σ x) * h2
    let img : Finset E := Finset.univ.image (fun β : F16 => algebraMap F16 E β)
    have himg_card : img.card = 16 := by
      rw [Finset.card_image_of_injective _ (algebraMap F16 E).injective, Finset.card_univ,
        card_F16]; norm_num
    have hp : (Polynomial.X ^ 16 - Polynomial.X : Polynomial E) ≠ 0 := by
      intro h0
      have := congrArg Polynomial.natDegree h0
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] at this <;> simp at this ⊢
    have hdeg : (Polynomial.X ^ 16 - Polynomial.X : Polynomial E).natDegree = 16 := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp
    have hsub : insert δ img ⊆ (Polynomial.X ^ 16 - Polynomial.X : Polynomial E).roots.toFinset := by
      intro z hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
      simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
      rcases Finset.mem_insert.mp hz with rfl | hz
      · rw [hδ, sub_self]
      · obtain ⟨β, -, rfl⟩ := Finset.mem_image.mp hz
        rw [← map_pow, (mem_F16 _).1 β.2 |> fun h => (show (β ^ 16 : F16) = β from Subtype.ext h),
          sub_self]
    have hle := (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
      (hdeg ▸ Polynomial.card_roots' _))
    by_contra hne
    push Not at hne
    have hnot : δ ∉ img := by
      intro hmem
      obtain ⟨β, -, hβ⟩ := Finset.mem_image.mp hmem
      exact hne β (by rw [hβ]; ring)
    rw [Finset.card_insert_of_notMem hnot, himg_card] at hle
    omega
  choose Φ hΦ using hroots
  have hinj : Function.Injective Φ := by
    intro σ τ h
    have hστ : σ x = τ x := by rw [hΦ σ, hΦ τ, h]
    apply AdjoinRoot.algHom_ext
    rw [hr, map_inv₀, map_inv₀, hστ]
  have hcard : Fintype.card ((Lm m) →ₐ[(SourceField m)] E) = Fintype.card F16 := by
    rw [AlgHom.card, finrank_step, card_F16]; norm_num
  have hbij : Function.Bijective Φ := (Fintype.bijective_iff_injective_and_card Φ).2 ⟨hinj, hcard⟩
  apply (algebraMap (SourceField m) E).injective
  rw [trace_eq_sum_embeddings E, Jv_map]
  have hsum : ∑ σ : (Lm m) →ₐ[(SourceField m)] E, σ (x ^ e) = ∑ β : F16, (ι0 x + algebraMap F16 E β) ^ e := by
    rw [← hbij.sum_comp]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_pow, hΦ σ]
  rw [hsum, fibre_power_sum 4 F16 E card_F16 (by norm_num) (ι0 x) e (by norm_num; omega)]
  unfold Jv
  by_cases h15 : e = 15
  · subst h15; norm_num
  · by_cases h30 : e = 30
    · subst h30; norm_num
    · simp [h15, h30]
@[reducible] def cast1 {m : ℕ} (z : SourceField (m + 1)) : Lm m := z
theorem trace_step (m e : ℕ) (he : e ≤ 30) :
    Algebra.trace (SourceField m) (Lm m) (cast1 (sourceDistinguishedCoordinate (m + 1)) ^ e) =
      Jv (SourceField m) e :=
  trace_step_gen m e he _ (sourceRecursion_equation m)
    (by show _ = (sourceStepReciprocalRoot _ _ _)⁻¹⁻¹; rw [inv_inv]; rfl)
theorem mono_succ (h : ℕ) (a : Fin (h + 1) → Fin 16) :
    agMono (h + 1) a =
      sourceRecursionEmbedding h (agMono h (fun r => a (Fin.castSucc r))) *
        sourceDistinguishedCoordinate (h + 1) ^ (a (Fin.last h) : ℕ) := by
  unfold agMono
  rw [Fin.prod_univ_castSucc, map_prod]
  congr 1
  · refine Finset.prod_congr rfl fun r _ => ?_
    rw [map_pow]
    congr 1
    exact sourceCoordinates_succ_of_le h ((r : ℕ) + 1) (by omega)
  · congr 1
    simp only [Fin.val_last]
    exact sourceCoordinates_last (h + 1)
theorem mono_trace (h : ℕ) (a b : Fin h → Fin 16) :
    Algebra.trace (RatFunc F256) (SourceField h) (agMono h a * agMono h b) =
      ∏ r, (((if (a r : ℕ) + (b r : ℕ) = 15 then 1 else 0) +
          (if (a r : ℕ) + (b r : ℕ) = 30 then 1 else 0) : RatFunc F256)) := by
  induction h with
  | zero =>
    simp only [agMono, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    show Algebra.trace (RatFunc F256) (RatFunc F256) 1 = 1
    rw [Algebra.trace_self]; rfl
  | succ h ih =>
    set y := agMono h (fun r => a (Fin.castSucc r)) * agMono h (fun r => b (Fin.castSucc r))
    have e1 : agMono (h + 1) a * agMono (h + 1) b =
        sourceRecursionEmbedding h y * sourceDistinguishedCoordinate (h + 1) ^
            ((a (Fin.last h) : ℕ) + (b (Fin.last h) : ℕ)) := by
      rw [mono_succ, mono_succ, map_mul, pow_add]; ring
    rw [e1]
    show Algebra.trace (RatFunc F256) (Lm h)
      (algebraMap (SourceField h) (Lm h) y * cast1 (sourceDistinguishedCoordinate (h + 1)) ^
            ((a (Fin.last h) : ℕ) + (b (Fin.last h) : ℕ))) = _
    rw [← Algebra.trace_trace (S := SourceField h), ← Algebra.smul_def, LinearMap.map_smul,
      trace_step h _ (by omega), smul_eq_mul, ← Jv_map (algebraMap (RatFunc F256) (SourceField h)),
      mul_comm, ← Algebra.smul_def, LinearMap.map_smul, ih, Fin.prod_univ_castSucc, smul_eq_mul,
      mul_comm]
    rfl
end
end MonoTrace
theorem solution (h : ℕ) (a b : Fin h → Fin 16) :
    Algebra.trace (RatFunc F256) (SourceField h) (agMono h a * agMono h b) =
      ∏ r, (((if (a r : ℕ) + (b r : ℕ) = 15 then 1 else 0) +
          (if (a r : ℕ) + (b r : ℕ) = 30 then 1 else 0) : RatFunc F256)) :=
  MonoTrace.mono_trace h a b
