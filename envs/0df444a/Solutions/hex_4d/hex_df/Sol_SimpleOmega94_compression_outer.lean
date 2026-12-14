-- Prove2me | solution 1 for SimpleOmega94.compression_outer
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T14:56:08.723214+00:00
-- url     : https://prove2.me/submissions/bf63bc5f-e64a-4a82-99a0-704b1c6b43f1

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Theorems.hex_ba.hex_26.Thm_SimpleOmega94_sorting_and_batched_lookup
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic

set_option autoImplicit false

noncomputable section

open BigOperators
open scoped Classical

namespace SimpleOmega94.CompressionOuter

/-! ## Section 1: Basic `TensorNet`, `bitsToNat`, and `natToBits` utilities -/

private def mapHom {k K : Type} [Field k] [Field K] {nExt : ℕ}
    (ι : k →+* K) (N : TensorNet k nExt) : TensorNet K nExt where
  numVerts := N.numVerts
  numIntEdges := N.numIntEdges
  deg := N.deg
  wire := N.wire
  int_deg_le_two := N.int_deg_le_two
  ext_deg_le_one := N.ext_deg_le_one
  table v a := ι (N.table v a)

private lemma mapHom_isTrivalent {k K : Type} [Field k] [Field K] {nExt : ℕ}
    (ι : k →+* K) (N : TensorNet k nExt) (h : N.isTrivalent) :
    (mapHom ι N).isTrivalent := h

private lemma mapHom_size {k K : Type} [Field k] [Field K] {nExt : ℕ}
    (ι : k →+* K) (N : TensorNet k nExt) :
    (mapHom ι N).size = N.size := rfl

private lemma mapHom_eval {k K : Type} [Field k] [Field K] {nExt : ℕ}
    (ι : k →+* K) (N : TensorNet k nExt) (x : Fin nExt → Bool) :
    (mapHom ι N).eval x = ι (N.eval x) := by
  unfold TensorNet.eval mapHom
  rw [map_sum]
  refine Finset.sum_congr rfl fun assign _ => ?_
  rw [map_prod]

private lemma sum_equiv_arrow {α β : Type} {iα : Fintype α} [Fintype β] {M : Type} [AddCommMonoid M]
    (e : α ≃ β) (f : α → M) :
    (@Finset.sum α M _ (@Finset.univ α iα) f) = ∑ b : β, f (e.symm b) :=
  @Fintype.sum_equiv α β M iα _ _ e f (fun b => f (e.symm b)) (fun a => by rw [e.symm_apply_apply])

private lemma netVol_le_of_exists {K : Type} [Field K] {nExt : ℕ}
    {U : (Fin nExt → Bool) → K} (N : TensorNet K nExt)
    (htriv : N.isTrivalent) (heval : N.eval = U) :
    netVol K U ≤ N.size :=
  Nat.sInf_le ⟨N, htriv, heval, rfl⟩

private lemma netVol_ge_nExt {K : Type} [Field K] {nExt : ℕ}
    {U : (Fin nExt → Bool) → K}
    (hne : ∃ N : TensorNet K nExt, N.isTrivalent ∧ N.eval = U) :
    nExt ≤ netVol K U := by
  obtain ⟨N₀, ht₀, he₀⟩ := hne
  have hS : { s : ℕ | ∃ N : TensorNet K nExt, N.isTrivalent ∧ N.eval = U ∧ N.size = s }.Nonempty :=
    ⟨N₀.size, N₀, ht₀, he₀, rfl⟩
  obtain ⟨N, _, _, hsz⟩ := Nat.sInf_mem hS
  unfold netVol
  rw [← hsz]
  unfold TensorNet.size
  omega

/-- Reindex external wires of a `TensorNet` along an equivalence `e : Fin n₁ ≃ Fin n₂`. -/
private def reindexExt {K : Type} [Field K] {n₁ n₂ : ℕ}
    (e : Fin n₁ ≃ Fin n₂) (N : TensorNet K n₁) : TensorNet K n₂ where
  numVerts := N.numVerts
  numIntEdges := N.numIntEdges
  deg := N.deg
  wire v p := Sum.map id e (N.wire v p)
  int_deg_le_two edge := by
    have heq : (Finset.univ.filter fun vp : Σ v : Fin N.numVerts, Fin (N.deg v) =>
        Sum.map id e (N.wire vp.1 vp.2) = Sum.inl edge) =
        (Finset.univ.filter fun vp : Σ v : Fin N.numVerts, Fin (N.deg v) =>
          N.wire vp.1 vp.2 = Sum.inl edge) := by
      ext vp; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      cases N.wire vp.1 vp.2 <;> simp
    rw [heq]; exact N.int_deg_le_two edge
  ext_deg_le_one b := by
    have heq : (Finset.univ.filter fun vp : Σ v : Fin N.numVerts, Fin (N.deg v) =>
        Sum.map id e (N.wire vp.1 vp.2) = Sum.inr b) =
        (Finset.univ.filter fun vp : Σ v : Fin N.numVerts, Fin (N.deg v) =>
          N.wire vp.1 vp.2 = Sum.inr (e.symm b)) := by
      ext vp; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      cases h : N.wire vp.1 vp.2 with
      | inl _ => simp
      | inr b' =>
        simp only [Sum.map_inr, Sum.inr.injEq]
        exact ⟨fun h1 => by rw [← h1, e.symm_apply_apply], fun h1 => by rw [h1, e.apply_symm_apply]⟩
    rw [heq]; exact N.ext_deg_le_one (e.symm b)
  table := N.table

private lemma reindexExt_eval {K : Type} [Field K] {n₁ n₂ : ℕ}
    (e : Fin n₁ ≃ Fin n₂) (N : TensorNet K n₁) (x : Fin n₂ → Bool) :
    (reindexExt e N).eval x = N.eval (x ∘ e) := by
  unfold TensorNet.eval reindexExt
  refine Finset.sum_congr rfl fun assign _ => Finset.prod_congr rfl fun v _ => ?_
  congr 1; funext p
  cases hw : N.wire v p <;> simp [hw]

private lemma reindexExt_size {K : Type} [Field K] {n₁ n₂ : ℕ}
    (e : Fin n₁ ≃ Fin n₂) (N : TensorNet K n₁) :
    (reindexExt e N).size = N.size := by
  dsimp only [TensorNet.size, reindexExt]
  have h : n₁ = n₂ := by simpa using Fintype.card_congr e
  omega

/-- Double counting: sum of all vertex degrees is at most `2 * numIntEdges + nExt ≤ 2 * size`. -/
private lemma sum_deg_le_two_size {K : Type} [Field K] {nExt : ℕ} (N : TensorNet K nExt) :
    (∑ v : Fin N.numVerts, N.deg v) ≤ 2 * N.size := by
  let P := Σ v : Fin N.numVerts, Fin (N.deg v)
  have hcard : Fintype.card P = ∑ v : Fin N.numVerts, N.deg v := by
    simp [P, Fintype.card_sigma]
  rw [← hcard]
  have hpart :
      (Finset.univ : Finset P).card =
        ∑ w : Fin N.numIntEdges ⊕ Fin nExt,
          (Finset.univ.filter (fun vp : P => N.wire vp.1 vp.2 = w)).card := by
    simpa using (Finset.card_eq_sum_card_fiberwise
      (f := fun vp : P => N.wire vp.1 vp.2)
      (s := (Finset.univ : Finset P))
      (t := (Finset.univ : Finset (Fin N.numIntEdges ⊕ Fin nExt)))
      (fun vp _ => Finset.mem_univ _))
  rw [← Finset.card_univ, hpart, Fintype.sum_sum_type]
  have h1 : (∑ e : Fin N.numIntEdges,
      (Finset.univ.filter (fun vp : P => N.wire vp.1 vp.2 = Sum.inl e)).card) ≤
      ∑ _e : Fin N.numIntEdges, 2 :=
    Finset.sum_le_sum fun e _ => N.int_deg_le_two e
  have h2 : (∑ b : Fin nExt,
      (Finset.univ.filter (fun vp : P => N.wire vp.1 vp.2 = Sum.inr b)).card) ≤
      ∑ _b : Fin nExt, 1 :=
    Finset.sum_le_sum fun b _ => N.ext_deg_le_one b
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1 h2
  unfold TensorNet.size
  omega

/-- Disjoint `j`-fold tensor power of a `TensorNet`. -/
private def tensorPowNet {K : Type} [Field K] {n : ℕ} (j : ℕ)
    (N : TensorNet K n) : TensorNet K (j * n) where
  numVerts := j * N.numVerts
  numIntEdges := j * N.numIntEdges
  deg v := N.deg (finProdFinEquiv.symm v).2
  wire v p :=
    let rv := finProdFinEquiv.symm v
    match N.wire rv.2 p with
    | Sum.inl e => Sum.inl (finProdFinEquiv (rv.1, e))
    | Sum.inr b => Sum.inr (finProdFinEquiv (rv.1, b))
  int_deg_le_two e := by
    let re := finProdFinEquiv.symm e
    let S := Finset.univ.filter fun vp : Σ v : Fin N.numVerts, Fin (N.deg v) =>
      N.wire vp.1 vp.2 = Sum.inl re.2
    let f : (Σ v : Fin N.numVerts, Fin (N.deg v)) →
        (Σ v : Fin (j * N.numVerts), Fin (N.deg (finProdFinEquiv.symm v).2)) :=
      fun vp => ⟨finProdFinEquiv (re.1, vp.1),
        Fin.cast (by simp) vp.2⟩
    have hsub :
        (Finset.univ.filter fun vp : Σ v : Fin (j * N.numVerts), Fin (N.deg (finProdFinEquiv.symm v).2) =>
          (match N.wire (finProdFinEquiv.symm vp.1).2 vp.2 with
            | Sum.inl e' => Sum.inl (finProdFinEquiv ((finProdFinEquiv.symm vp.1).1, e'))
            | Sum.inr b' => Sum.inr (finProdFinEquiv ((finProdFinEquiv.symm vp.1).1, b'))) =
            Sum.inl e) ⊆ S.image f := by
      intro vp hvp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvp
      rcases vp with ⟨v, p⟩
      cases hw : N.wire (finProdFinEquiv.symm v).2 p with
      | inl e' =>
        rw [hw] at hvp
        simp only [Sum.inl.injEq] at hvp
        have hpair : ((finProdFinEquiv.symm v).1, e') = re :=
          finProdFinEquiv.injective (hvp.trans (finProdFinEquiv.apply_symm_apply e).symm)
        have hr1 : (finProdFinEquiv.symm v).1 = re.1 := congrArg Prod.fst hpair
        have he1 : e' = re.2 := congrArg Prod.snd hpair
        refine Finset.mem_image.mpr ⟨⟨(finProdFinEquiv.symm v).2, p⟩, ?_, ?_⟩
        · simp [S, hw, he1]
        · dsimp only [f]
          have hv : finProdFinEquiv (re.1, (finProdFinEquiv.symm v).2) = v := by
            rw [← hr1, Prod.mk.eta, finProdFinEquiv.apply_symm_apply]
          refine Sigma.ext hv ?_
          apply (Fin.heq_ext_iff (congrArg (fun u => N.deg (finProdFinEquiv.symm u).2) hv)).mpr
          simp
      | inr b' => rw [hw] at hvp; simp at hvp
    exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans (N.int_deg_le_two re.2)
  ext_deg_le_one b := by
    let rb := finProdFinEquiv.symm b
    let S := Finset.univ.filter fun vp : Σ v : Fin N.numVerts, Fin (N.deg v) =>
      N.wire vp.1 vp.2 = Sum.inr rb.2
    let f : (Σ v : Fin N.numVerts, Fin (N.deg v)) →
        (Σ v : Fin (j * N.numVerts), Fin (N.deg (finProdFinEquiv.symm v).2)) :=
      fun vp => ⟨finProdFinEquiv (rb.1, vp.1), Fin.cast (by simp) vp.2⟩
    have hsub :
        (Finset.univ.filter fun vp : Σ v : Fin (j * N.numVerts), Fin (N.deg (finProdFinEquiv.symm v).2) =>
          (match N.wire (finProdFinEquiv.symm vp.1).2 vp.2 with
            | Sum.inl e' => Sum.inl (finProdFinEquiv ((finProdFinEquiv.symm vp.1).1, e'))
            | Sum.inr b' => Sum.inr (finProdFinEquiv ((finProdFinEquiv.symm vp.1).1, b'))) =
            Sum.inr b) ⊆ S.image f := by
      intro vp hvp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvp
      rcases vp with ⟨v, p⟩
      cases hw : N.wire (finProdFinEquiv.symm v).2 p with
      | inl e' => rw [hw] at hvp; simp at hvp
      | inr b' =>
        rw [hw] at hvp
        simp only [Sum.inr.injEq] at hvp
        have hpair : ((finProdFinEquiv.symm v).1, b') = rb :=
          finProdFinEquiv.injective (hvp.trans (finProdFinEquiv.apply_symm_apply b).symm)
        have hr1 : (finProdFinEquiv.symm v).1 = rb.1 := congrArg Prod.fst hpair
        have hb1 : b' = rb.2 := congrArg Prod.snd hpair
        refine Finset.mem_image.mpr ⟨⟨(finProdFinEquiv.symm v).2, p⟩, ?_, ?_⟩
        · simp [S, hw, hb1]
        · dsimp only [f]
          have hv : finProdFinEquiv (rb.1, (finProdFinEquiv.symm v).2) = v := by
            rw [← hr1, Prod.mk.eta, finProdFinEquiv.apply_symm_apply]
          refine Sigma.ext hv ?_
          apply (Fin.heq_ext_iff (congrArg (fun u => N.deg (finProdFinEquiv.symm u).2) hv)).mpr
          simp
    exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans (N.ext_deg_le_one rb.2)
  table v := N.table (finProdFinEquiv.symm v).2

private lemma tensorPowNet_isTrivalent {K : Type} [Field K] {n : ℕ} (j : ℕ)
    (N : TensorNet K n) (h : N.isTrivalent) :
    (tensorPowNet j N).isTrivalent :=
  fun v => h (finProdFinEquiv.symm v).2

private lemma tensorPowNet_size {K : Type} [Field K] {n : ℕ} (j : ℕ)
    (N : TensorNet K n) :
    (tensorPowNet j N).size = j * N.size := by
  unfold TensorNet.size tensorPowNet; ring

private lemma tensorPowNet_eval {K : Type} [Field K] {n : ℕ} (j : ℕ)
    (N : TensorNet K n) (x : Fin (j * n) → Bool) :
    (tensorPowNet j N).eval x = tensorPowFun j N.eval x := by
  unfold TensorNet.eval tensorPowNet tensorPowFun
  let eAssign : (Fin (j * N.numIntEdges) → Bool) ≃ (Fin j → Fin N.numIntEdges → Bool) :=
    (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans (Equiv.curry _ _ _)
  rw [← eAssign.symm.sum_comp]
  have hterm : ∀ g : Fin j → Fin N.numIntEdges → Bool,
      (∏ v : Fin (j * N.numVerts),
        N.table (finProdFinEquiv.symm v).2
          (fun p => Sum.elim (eAssign.symm g) x
            (match N.wire (finProdFinEquiv.symm v).2 p with
              | Sum.inl e => Sum.inl (finProdFinEquiv ((finProdFinEquiv.symm v).1, e))
              | Sum.inr b => Sum.inr (finProdFinEquiv ((finProdFinEquiv.symm v).1, b))))) =
      ∏ r : Fin j, ∏ v : Fin N.numVerts,
        N.table v (fun p => Sum.elim (g r) (fun i => x (finProdFinEquiv (r, i))) (N.wire v p)) := by
    intro g
    rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun r _ => Finset.prod_congr rfl fun v _ => ?_
    generalize hrv' : finProdFinEquiv.symm (finProdFinEquiv (r, v)) = rv
    have hrv : rv = (r, v) := hrv'.symm.trans (finProdFinEquiv.symm_apply_apply (r, v))
    subst hrv
    congr 1; funext p
    cases hw : N.wire v p with
    | inl e => simp [eAssign]
    | inr b => rfl
  simp_rw [hterm]
  rw [Fintype.prod_sum]

/-- Associativity of `tensorPowFun` under `Fin.cast`. -/
private lemma tensorPowFun_mul {K : Type} [Field K] {n : ℕ} (a b : ℕ)
    (U : (Fin n → Bool) → K) (x : Fin ((a * b) * n) → Bool) :
    tensorPowFun (a * b) U x =
      tensorPowFun a (tensorPowFun b U) (x ∘ Fin.cast (Nat.mul_assoc a b n).symm) := by
  unfold tensorPowFun
  rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun r₁ _ => Finset.prod_congr rfl fun r₂ _ => ?_
  congr 1; funext i
  simp only [Function.comp_apply]
  congr 1
  ext
  simp [finProdFinEquiv]
  ring

private def natToBits (m x : ℕ) : Fin m → Bool :=
  fun i => x.testBit i.1

private lemma bitsToNat_succ {m : ℕ} (b : Fin (m + 1) → Bool) :
    bitsToNat b = (if b 0 then 1 else 0) + 2 * bitsToNat (fun i : Fin m => b i.succ) := by
  unfold bitsToNat
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

private lemma bitsToNat_castSucc_add {m : ℕ} (b : Fin (m + 1) → Bool) :
    bitsToNat b = bitsToNat (fun i : Fin m => b i.castSucc) +
      (if b (Fin.last m) then 2 ^ m else 0) := by
  unfold bitsToNat
  rw [Fin.sum_univ_castSucc]
  simp

private lemma bitsToNat_natToBits {m x : ℕ} (hx : x < 2 ^ m) :
    bitsToNat (natToBits m x) = x := by
  induction m generalizing x with
  | zero =>
    simp only [pow_zero] at hx
    have hx0 : x = 0 := by omega
    subst hx0; simp [bitsToNat]
  | succ m ih =>
    rw [bitsToNat_succ]
    have hdiv : x / 2 < 2 ^ m := by rw [pow_succ'] at hx; omega
    have hshift : (fun i : Fin m => natToBits (m + 1) x i.succ) = natToBits m (x / 2) := by
      funext i; simp [natToBits, Nat.testBit_div_two]
    rw [hshift, ih hdiv]
    simp only [natToBits, Fin.val_zero, Nat.testBit_zero]
    have hmod := Nat.div_add_mod x 2
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h] <;> omega

private lemma natToBits_bitsToNat {m : ℕ} (b : Fin m → Bool) :
    natToBits m (bitsToNat b) = b := by
  induction m with
  | zero => funext i; exact Fin.elim0 i
  | succ m ih =>
    funext i
    rw [bitsToNat_succ]
    cases i using Fin.cases with
    | zero =>
      simp only [natToBits, Fin.val_zero, Nat.testBit_zero]
      cases h0 : b 0 <;> simp
    | succ j =>
      simp only [natToBits, Fin.val_succ, Nat.testBit_succ]
      have hdiv : ((if b 0 then 1 else 0) + 2 * bitsToNat (fun k : Fin m => b k.succ)) / 2 =
          bitsToNat (fun k : Fin m => b k.succ) := by
        cases b 0 <;> simp; omega
      rw [hdiv]
      exact congrFun (ih (fun k : Fin m => b k.succ)) j

private lemma bitsToNat_injective {m : ℕ} : Function.Injective (bitsToNat (m := m)) := by
  intro a b h
  rw [← natToBits_bitsToNat a, ← natToBits_bitsToNat b, h]

private lemma bitsToNat_const_false (m : ℕ) : bitsToNat (fun _ : Fin m => false) = 0 := by
  simp [bitsToNat]

private lemma bitsToNat_eq_zero_iff {m : ℕ} (b : Fin m → Bool) :
    bitsToNat b = 0 ↔ b = fun _ => false := by
  constructor
  · intro h; exact bitsToNat_injective (by rw [h, bitsToNat_const_false])
  · rintro rfl; exact bitsToNat_const_false m

private lemma bitsToNat_append {m n : ℕ} (lo : Fin m → Bool) (hi : Fin n → Bool) :
    bitsToNat (Fin.append lo hi) = bitsToNat lo + 2 ^ m * bitsToNat hi := by
  unfold bitsToNat
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Fin.val_castAdd, Fin.val_natAdd, pow_add,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

private lemma bitsToNat_append_lt_iff {m n : ℕ}
    (lo₁ lo₂ : Fin m → Bool) (hi₁ hi₂ : Fin n → Bool) :
    bitsToNat (Fin.append lo₁ hi₁) < bitsToNat (Fin.append lo₂ hi₂) ↔
      bitsToNat hi₁ < bitsToNat hi₂ ∨
        (bitsToNat hi₁ = bitsToNat hi₂ ∧ bitsToNat lo₁ < bitsToNat lo₂) := by
  rw [bitsToNat_append, bitsToNat_append]
  have h1 := bitsToNat_lt lo₁
  have h2 := bitsToNat_lt lo₂
  constructor
  · intro h
    by_cases hlt : bitsToNat hi₁ < bitsToNat hi₂
    · exact Or.inl hlt
    · by_cases heq : bitsToNat hi₁ = bitsToNat hi₂
      · exact Or.inr ⟨heq, by rw [heq] at h; omega⟩
      · have hgt : bitsToNat hi₂ + 1 ≤ bitsToNat hi₁ := by omega
        have hmul : 2 ^ m * (bitsToNat hi₂ + 1) ≤ 2 ^ m * bitsToNat hi₁ :=
          Nat.mul_le_mul_left _ hgt
        rw [mul_add, mul_one] at hmul; omega
  · rintro (hlt | ⟨heq, hlo⟩)
    · have hle : bitsToNat hi₁ + 1 ≤ bitsToNat hi₂ := hlt
      have hmul : 2 ^ m * (bitsToNat hi₁ + 1) ≤ 2 ^ m * bitsToNat hi₂ :=
        Nat.mul_le_mul_left _ hle
      rw [mul_add, mul_one] at hmul; omega
    · rw [heq]; omega

private lemma bitsToNat_lt_step {m : ℕ} (a b : Fin (m + 1) → Bool) :
    decide (bitsToNat a < bitsToNat b) =
      ((!a (Fin.last m) && b (Fin.last m)) ||
        ((a (Fin.last m) == b (Fin.last m)) &&
          decide (bitsToNat (fun i : Fin m => a i.castSucc) <
            bitsToNat (fun i : Fin m => b i.castSucc)))) := by
  rw [bitsToNat_castSucc_add a, bitsToNat_castSucc_add b]
  have ha := bitsToNat_lt (fun i : Fin m => a i.castSucc)
  have hb := bitsToNat_lt (fun i : Fin m => b i.castSucc)
  cases h1 : a (Fin.last m) <;> cases h2 : b (Fin.last m) <;> simp <;> omega

/-! ## Section 2: `AbstractNet`, `AbstractModNet`, and binary-tree table expansion -/

private structure AbstractNet (K : Type) [Field K] (nExt : ℕ) where
  V : Type
  E : Type
  [fV : Fintype V]
  [fE : Fintype E]
  [dV : DecidableEq V]
  [dE : DecidableEq E]
  deg : V → ℕ
  wire : ∀ v : V, Fin (deg v) → E ⊕ Fin nExt
  int_deg_le_two : ∀ e : E,
    (Finset.univ.filter fun vp : Σ v : V, Fin (deg v) => wire vp.1 vp.2 = Sum.inl e).card ≤ 2
  ext_deg_le_one : ∀ b : Fin nExt,
    (Finset.univ.filter fun vp : Σ v : V, Fin (deg v) => wire vp.1 vp.2 = Sum.inr b).card ≤ 1
  table : ∀ v : V, (Fin (deg v) → Bool) → K

attribute [instance] AbstractNet.fV AbstractNet.fE AbstractNet.dV AbstractNet.dE

private def AbstractNet.eval {K : Type} [Field K] {nExt : ℕ}
    (A : AbstractNet K nExt) (x : Fin nExt → Bool) : K :=
  ∑ assign : A.E → Bool, ∏ v : A.V, A.table v (fun p => Sum.elim assign x (A.wire v p))

private def AbstractNet.isTrivalent {K : Type} [Field K] {nExt : ℕ}
    (A : AbstractNet K nExt) : Prop :=
  ∀ v : A.V, A.deg v ≤ 3

private lemma AbstractNet.toTensorNet_exists {K : Type} [Field K] {nExt : ℕ}
    (A : AbstractNet K nExt) (htriv : A.isTrivalent) :
    ∃ N : TensorNet K nExt,
      N.isTrivalent ∧
      N.eval = A.eval ∧
      N.size = Fintype.card A.V + Fintype.card A.E + nExt := by
  let eV : A.V ≃ Fin (Fintype.card A.V) := Fintype.equivFin A.V
  let eE : A.E ≃ Fin (Fintype.card A.E) := Fintype.equivFin A.E
  let eVP : (Σ v : Fin (Fintype.card A.V), Fin (A.deg (eV.symm v))) ≃
      (Σ v : A.V, Fin (A.deg v)) :=
    { toFun := fun ⟨v, p⟩ => ⟨eV.symm v, p⟩
      invFun := fun ⟨v, p⟩ => ⟨eV v, Fin.cast (congrArg A.deg (eV.symm_apply_apply v).symm) p⟩
      left_inv := fun ⟨v, p⟩ => by
        refine Sigma.ext (eV.apply_symm_apply v) ?_
        apply (Fin.heq_ext_iff (congrArg (fun u => A.deg (eV.symm u)) (eV.apply_symm_apply v))).mpr
        rfl
      right_inv := fun ⟨v, p⟩ => by
        refine Sigma.ext (eV.symm_apply_apply v) ?_
        apply (Fin.heq_ext_iff (congrArg A.deg (eV.symm_apply_apply v))).mpr
        rfl }
  let N : TensorNet K nExt :=
    { numVerts := Fintype.card A.V
      numIntEdges := Fintype.card A.E
      deg := fun v => A.deg (eV.symm v)
      wire := fun v p => Sum.map eE id (A.wire (eV.symm v) p)
      int_deg_le_two := fun e => by
        have hcard :
            (Finset.univ.filter fun vp : Σ v : Fin (Fintype.card A.V), Fin (A.deg (eV.symm v)) =>
              Sum.map eE id (A.wire (eV.symm vp.1) vp.2) = Sum.inl e).card =
            (Finset.univ.filter fun vp : Σ v : A.V, Fin (A.deg v) =>
              A.wire vp.1 vp.2 = Sum.inl (eE.symm e)).card := by
          refine Finset.card_bij (fun vp _ => eVP vp) ?_ ?_ ?_
          · intro vp hvp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvp ⊢
            rcases vp with ⟨v, p⟩
            dsimp only [eVP, Equiv.coe_fn_mk]
            cases hw : A.wire (eV.symm v) p with
            | inl e' =>
              rw [hw] at hvp; simp only [Sum.map_inl, Sum.inl.injEq] at hvp; simp [← hvp]
            | inr _ => rw [hw] at hvp; simp at hvp
          · intro a _ b _ h; exact eVP.injective h
          · intro vp hvp
            refine ⟨eVP.symm vp, ?_, eVP.apply_symm_apply vp⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvp ⊢
            have hrew : A.wire (eV.symm (eVP.symm vp).1) (eVP.symm vp).2 = A.wire vp.1 vp.2 :=
              congrArg (fun u : Σ v : A.V, Fin (A.deg v) => A.wire u.1 u.2) (eVP.apply_symm_apply vp)
            rw [hrew, hvp]; simp
        rw [hcard]; exact A.int_deg_le_two (eE.symm e)
      ext_deg_le_one := fun b => by
        have hcard :
            (Finset.univ.filter fun vp : Σ v : Fin (Fintype.card A.V), Fin (A.deg (eV.symm v)) =>
              Sum.map eE id (A.wire (eV.symm vp.1) vp.2) = Sum.inr b).card =
            (Finset.univ.filter fun vp : Σ v : A.V, Fin (A.deg v) =>
              A.wire vp.1 vp.2 = Sum.inr b).card := by
          refine Finset.card_bij (fun vp _ => eVP vp) ?_ ?_ ?_
          · intro vp hvp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvp ⊢
            rcases vp with ⟨v, p⟩
            dsimp only [eVP, Equiv.coe_fn_mk]
            cases hw : A.wire (eV.symm v) p with
            | inl _ => rw [hw] at hvp; simp at hvp
            | inr b' =>
              rw [hw] at hvp; simp only [Sum.map_inr, id_eq, Sum.inr.injEq] at hvp; simp [hvp]
          · intro a _ b _ h; exact eVP.injective h
          · intro vp hvp
            refine ⟨eVP.symm vp, ?_, eVP.apply_symm_apply vp⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvp ⊢
            have hrew : A.wire (eV.symm (eVP.symm vp).1) (eVP.symm vp).2 = A.wire vp.1 vp.2 :=
              congrArg (fun u : Σ v : A.V, Fin (A.deg v) => A.wire u.1 u.2) (eVP.apply_symm_apply vp)
            rw [hrew, hvp]; simp
        rw [hcard]; exact A.ext_deg_le_one b
      table := fun v => A.table (eV.symm v) }
  refine ⟨N, fun v => htriv (eV.symm v), ?_, rfl⟩
  funext x
  simp only [TensorNet.eval, AbstractNet.eval, N]
  let eAssign : (Fin (Fintype.card A.E) → Bool) ≃ (A.E → Bool) :=
    Equiv.arrowCongr eE.symm (Equiv.refl Bool)
  rw [← eAssign.sum_comp]
  refine Finset.sum_congr rfl fun assign _ => ?_
  rw [← eV.symm.prod_comp]
  refine Finset.prod_congr rfl fun v _ => ?_
  congr 1; funext p
  cases hw : A.wire (eV.symm v) p with
  | inl e' => simp [eAssign]
  | inr b => simp

private structure AbstractModNet (K : Type) [Field K] (nExt : ℕ)
    (IntVar Mod : Type) [Fintype IntVar] [Fintype Mod] where
  arity : Mod → ℕ
  net : ∀ i : Mod, TensorNet K (arity i)
  triv : ∀ i : Mod, (net i).isTrivalent
  wire : ∀ i : Mod, Fin (arity i) → IntVar ⊕ Fin nExt

private def AbstractModNet.eval {K : Type} [Field K] {nExt : ℕ}
    {IntVar Mod : Type} [Fintype IntVar] [Fintype Mod]
    (M : AbstractModNet K nExt IntVar Mod) (x : Fin nExt → Bool) : K :=
  ∑ assign : IntVar → Bool,
    ∏ i : Mod, (M.net i).eval (fun p => Sum.elim assign x (M.wire i p))

private def spiderVal {d : ℕ} (val : Bool) (out : Fin d → Bool) (chain : Fin (d - 1) → Bool)
    (j : Fin d) (c : Fin (if j.1 + 1 < d then 3 else 2)) : Bool :=
  if h0 : c.1 = 0 then
    if h : j.1 = 0 then val else chain ⟨j.1 - 1, by omega⟩
  else if h1 : c.1 = 1 then
    out j
  else
    chain ⟨j.1, by have hc := c.2; split_ifs at hc <;> omega⟩

private lemma spider_chain_prod {K : Type} [Field K] {d : ℕ}
    (val : Bool) (out : Fin d → Bool) (chain : Fin (d - 1) → Bool) :
    (∏ j : Fin d,
      (if ∀ a b : Fin (if j.1 + 1 < d then 3 else 2),
        spiderVal val out chain j a = spiderVal val out chain j b then (1 : K) else 0)) =
    if (∀ j : Fin d, out j = val) ∧ (∀ k : Fin (d - 1), chain k = val) then 1 else 0 := by
  by_cases hall : (∀ j : Fin d, out j = val) ∧ (∀ k : Fin (d - 1), chain k = val)
  · rw [if_pos hall]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [if_pos]
    intro a b
    have hval : ∀ c : Fin (if j.1 + 1 < d then 3 else 2), spiderVal val out chain j c = val := by
      intro c; unfold spiderVal
      by_cases h0 : c.1 = 0
      · simp only [h0, ↓reduceDIte]
        by_cases hj0 : j.1 = 0
        · simp [hj0]
        · simp only [hj0, ↓reduceDIte]; exact hall.2 ⟨j.1 - 1, by omega⟩
      · by_cases h1 : c.1 = 1
        · simp only [h1, ↓reduceDIte]; exact hall.1 j
        · simp only [h0, h1, ↓reduceDIte]
          exact hall.2 ⟨j.1, by have hc := c.2; split_ifs at hc <;> omega⟩
    rw [hval a, hval b]
  · rw [if_neg hall]
    by_contra hne
    have h1 : ∀ j : Fin d,
        ∀ a b : Fin (if j.1 + 1 < d then 3 else 2),
          spiderVal val out chain j a = spiderVal val out chain j b := by
      intro j; by_contra hj
      exact hne (Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj))
    have hind : ∀ n (hn : n < d),
        out ⟨n, hn⟩ = val ∧ (∀ hlt : n + 1 < d, chain ⟨n, by omega⟩ = val) := by
      intro n
      induction n with
      | zero =>
        intro hn
        have h01 := h1 ⟨0, hn⟩ ⟨0, by split_ifs <;> omega⟩ ⟨1, by split_ifs <;> omega⟩
        simp only [spiderVal, ↓reduceDIte, one_ne_zero] at h01
        refine ⟨h01.symm, fun hlt => ?_⟩
        have h02 := h1 ⟨0, hn⟩ ⟨0, by rw [if_pos hlt]; omega⟩ ⟨2, by rw [if_pos hlt]; omega⟩
        simp only [spiderVal, ↓reduceDIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff] at h02
        exact h02.symm
      | succ n ih =>
        intro hn
        have hprev := (ih (by omega)).2 hn
        have h01 := h1 ⟨n + 1, hn⟩ ⟨0, by split_ifs <;> omega⟩ ⟨1, by split_ifs <;> omega⟩
        simp only [spiderVal, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          Nat.add_sub_cancel] at h01
        rw [hprev] at h01
        refine ⟨h01.symm, fun hlt => ?_⟩
        have h02 := h1 ⟨n + 1, hn⟩ ⟨0, by rw [if_pos hlt]; omega⟩ ⟨2, by rw [if_pos hlt]; omega⟩
        simp only [spiderVal, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          Nat.add_sub_cancel, OfNat.ofNat_ne_zero, Nat.reduceEqDiff] at h02
        rw [hprev] at h02
        exact h02.symm
    exact hall ⟨fun j => (hind j.1 j.2).1, fun k => (hind k.1 (by omega)).2 (by omega)⟩

private inductive SpiderEdge {Mod IntVar Port Var : Type}
    (modEdge : Mod → ℕ) (d : Var → ℕ) : Type
  | mod (i : Mod) (e : Fin (modEdge i))
  | out (ip : Port)
  | root (iv : IntVar)
  | chain (w : Var) (k : Fin (d w - 1))

private def spiderEdgeEquiv {Mod IntVar Port Var : Type}
    (modEdge : Mod → ℕ) (d : Var → ℕ) :
    SpiderEdge (IntVar := IntVar) (Port := Port) modEdge d ≃
      (Σ i : Mod, Fin (modEdge i)) ⊕ Port ⊕ IntVar ⊕ (Σ w : Var, Fin (d w - 1)) where
  toFun
    | .mod i e => Sum.inl ⟨i, e⟩
    | .out ip => Sum.inr (Sum.inl ip)
    | .root iv => Sum.inr (Sum.inr (Sum.inl iv))
    | .chain w k => Sum.inr (Sum.inr (Sum.inr ⟨w, k⟩))
  invFun
    | Sum.inl ⟨i, e⟩ => .mod i e
    | Sum.inr (Sum.inl ip) => .out ip
    | Sum.inr (Sum.inr (Sum.inl iv)) => .root iv
    | Sum.inr (Sum.inr (Sum.inr ⟨w, k⟩)) => .chain w k
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨i, e⟩ | ip | iv | ⟨w, k⟩ <;> rfl

private lemma AbstractModNet.compile_exists {K : Type} [Field K] {nExt : ℕ}
    {IntVar Mod : Type} [Fintype IntVar] [Fintype Mod]
    (M : AbstractModNet K nExt IntVar Mod) :
    ∃ N : TensorNet K nExt,
      N.isTrivalent ∧
      N.eval = M.eval ∧
      N.size ≤ (∑ i : Mod, ((M.net i).numVerts + (M.net i).numIntEdges + 3 * M.arity i)) +
        Fintype.card IntVar + nExt := by
  let Port := Σ i : Mod, Fin (M.arity i)
  let Var := IntVar ⊕ Fin nExt
  let tgt : Port → Var := fun ip => M.wire ip.1 ip.2
  let fiber (w : Var) := { ip : Port // tgt ip = w }
  let d (w : Var) : ℕ := Fintype.card (fiber w)
  let eFiber (w : Var) : fiber w ≃ Fin (d w) := Fintype.equivFin (fiber w)
  let V := (Σ i : Mod, Fin (M.net i).numVerts) ⊕ (Σ w : Var, Fin (d w))
  let E := SpiderEdge (IntVar := IntVar) (Port := Port) (fun i => (M.net i).numIntEdges) d
  let _ : Fintype E := Fintype.ofEquiv _ (spiderEdgeEquiv (IntVar := IntVar) (Port := Port)
    (fun i => (M.net i).numIntEdges) d).symm
  let degV : V → ℕ
    | Sum.inl ⟨i, v⟩ => (M.net i).deg v
    | Sum.inr ⟨w, j⟩ => if j.1 + 1 < d w then 3 else 2
  let wireV : ∀ v : V, Fin (degV v) → E ⊕ Fin nExt
    | Sum.inl ⟨i, v⟩, q =>
      match (M.net i).wire v q with
      | Sum.inl e => Sum.inl (.mod i e)
      | Sum.inr p => Sum.inl (.out ⟨i, p⟩)
    | Sum.inr ⟨w, j⟩, q =>
      if hq0 : q.1 = 0 then
        if h : j.1 = 0 then
          match w with
          | Sum.inl iv => Sum.inl (.root iv)
          | Sum.inr b => Sum.inr b
        else Sum.inl (.chain w ⟨j.1 - 1, by omega⟩)
      else if hq1 : q.1 = 1 then
        Sum.inl (.out ((eFiber w).symm j).1)
      else
        Sum.inl (.chain w ⟨j.1, by
          have hq2 : q.1 < degV (Sum.inr ⟨w, j⟩) := q.2
          dsimp [degV] at hq2
          split_ifs at hq2 <;> omega⟩)
  let tableV : ∀ v : V, (Fin (degV v) → Bool) → K
    | Sum.inl ⟨i, v⟩, f => (M.net i).table v f
    | Sum.inr ⟨_, _⟩, f => if ∀ a b, f a = f b then 1 else 0
  have hint : ∀ e : E,
      (Finset.univ.filter fun vp : Σ v : V, Fin (degV v) => wireV vp.1 vp.2 = Sum.inl e).card ≤ 2 := by
    intro e
    cases e with
    | mod i₀ e₀ =>
      let S := Finset.univ.filter fun vp : Σ v : Fin (M.net i₀).numVerts, Fin ((M.net i₀).deg v) =>
        (M.net i₀).wire vp.1 vp.2 = Sum.inl e₀
      have hsub :
          (Finset.univ.filter fun vp : Σ v : V, Fin (degV v) =>
            wireV vp.1 vp.2 = Sum.inl (.mod i₀ e₀)) ⊆
          S.image (fun vp => ⟨Sum.inl ⟨i₀, vp.1⟩, vp.2⟩) := by
        intro vp hvp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvp
        rcases vp with ⟨(⟨i, v⟩ | ⟨w, j⟩), q⟩
        · dsimp [wireV] at hvp
          cases hw : (M.net i).wire v q with
          | inl e' =>
            rw [hw] at hvp; injection hvp with h1; cases h1
            exact Finset.mem_image.mpr ⟨⟨v, q⟩, by simp [S, hw], rfl⟩
          | inr _ => rw [hw] at hvp; simp at hvp
        · dsimp [wireV] at hvp
          by_cases hq0 : q.1 = 0
          · simp only [hq0, ↓reduceDIte] at hvp
            by_cases hj0 : j.1 = 0
            · simp only [hj0, ↓reduceDIte] at hvp; cases w <;> simp at hvp
            · simp only [hj0, ↓reduceDIte] at hvp; simp at hvp
          · by_cases hq1 : q.1 = 1
            · simp only [hq1, ↓reduceDIte] at hvp; simp at hvp
            · simp only [hq0, hq1, ↓reduceDIte] at hvp; simp at hvp
      exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans
        ((M.net i₀).int_deg_le_two e₀)
    | out ip₀ =>
      rcases ip₀ with ⟨i₀, p₀⟩
      let S := Finset.univ.filter fun vp : Σ v : Fin (M.net i₀).numVerts, Fin ((M.net i₀).deg v) =>
        (M.net i₀).wire vp.1 vp.2 = Sum.inr p₀
      let w₀ : Var := tgt ⟨i₀, p₀⟩
      let j₀ : Fin (d w₀) := eFiber w₀ ⟨⟨i₀, p₀⟩, rfl⟩
      let sp : Σ v : V, Fin (degV v) :=
        ⟨Sum.inr ⟨w₀, j₀⟩, ⟨1, by dsimp [degV]; split_ifs <;> omega⟩⟩
      have hsub :
          (Finset.univ.filter fun vp : Σ v : V, Fin (degV v) =>
            wireV vp.1 vp.2 = Sum.inl (.out ⟨i₀, p₀⟩)) ⊆
          S.image (fun vp => ⟨Sum.inl ⟨i₀, vp.1⟩, vp.2⟩) ∪ {sp} := by
        intro vp hvp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvp
        rcases vp with ⟨(⟨i, v⟩ | ⟨w, j⟩), q⟩
        · dsimp [wireV] at hvp
          cases hw : (M.net i).wire v q with
          | inl _ => rw [hw] at hvp; simp at hvp
          | inr p' =>
            rw [hw] at hvp; injection hvp with h1; injection h1 with hsig
            rcases Sigma.mk.inj_iff.mp hsig with ⟨rfl, hp⟩; cases eq_of_heq hp
            exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨v, q⟩, by simp [S, hw], rfl⟩)
        · dsimp [wireV] at hvp
          by_cases hq0 : q.1 = 0
          · simp only [hq0, ↓reduceDIte] at hvp
            by_cases hj0 : j.1 = 0
            · simp only [hj0, ↓reduceDIte] at hvp; cases w <;> simp at hvp
            · simp only [hj0, ↓reduceDIte] at hvp; simp at hvp
          · by_cases hq1 : q.1 = 1
            · simp only [hq1, ↓reduceDIte] at hvp; injection hvp with h1; injection h1 with hEq
              have hw : w = w₀ := by
                have h2 := ((eFiber w).symm j).2; rw [hEq] at h2; exact h2.symm
              subst hw
              have hj : j = j₀ := by
                apply (eFiber w₀).symm.injective
                exact Subtype.ext (hEq.trans (congrArg Subtype.val
                  ((eFiber w₀).symm_apply_apply ⟨⟨i₀, p₀⟩, rfl⟩).symm))
              subst hj
              have hqeq : q = sp.2 := Fin.ext hq1
              exact Finset.mem_union_right _ (by simp [sp, hqeq])
            · simp only [hq0, hq1, ↓reduceDIte] at hvp; simp at hvp
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h1 : (S.image (fun vp => (⟨Sum.inl ⟨i₀, vp.1⟩, vp.2⟩ : Σ v : V, Fin (degV v)))).card ≤ 1 :=
        Finset.card_image_le.trans ((M.net i₀).ext_deg_le_one p₀)
      have h2 : ({sp} : Finset (Σ v : V, Fin (degV v))).card = 1 := Finset.card_singleton sp
      exact hle.trans (by omega)
    | root iv₀ =>
      by_cases hd : 0 < d (Sum.inl iv₀)
      · let sp : Σ v : V, Fin (degV v) :=
          ⟨Sum.inr ⟨Sum.inl iv₀, ⟨0, hd⟩⟩, ⟨0, by dsimp [degV]; split_ifs <;> omega⟩⟩
        have hsub :
            (Finset.univ.filter fun vp : Σ v : V, Fin (degV v) =>
              wireV vp.1 vp.2 = Sum.inl (.root iv₀)) ⊆ {sp} := by
          intro vp hvp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvp
          rcases vp with ⟨(⟨i, v⟩ | ⟨w, j⟩), q⟩
          · dsimp [wireV] at hvp; cases hw : (M.net i).wire v q <;> rw [hw] at hvp <;> simp at hvp
          · dsimp [wireV] at hvp
            by_cases hq0 : q.1 = 0
            · simp only [hq0, ↓reduceDIte] at hvp
              by_cases hj0 : j.1 = 0
              · simp only [hj0, ↓reduceDIte] at hvp
                cases w with
                | inl iv =>
                  injection hvp with h1; injection h1 with h2; subst h2
                  have hj : j = ⟨0, hd⟩ := Fin.ext hj0; subst hj
                  exact Finset.mem_singleton.mpr (Sigma.ext rfl (heq_of_eq (Fin.ext hq0)))
                | inr _ => simp at hvp
              · simp only [hj0, ↓reduceDIte] at hvp; simp at hvp
            · by_cases hq1 : q.1 = 1
              · simp only [hq1, ↓reduceDIte] at hvp; simp at hvp
              · simp only [hq0, hq1, ↓reduceDIte] at hvp; simp at hvp
        have hcard : (Finset.univ.filter fun vp : Σ v : V, Fin (degV v) =>
            wireV vp.1 vp.2 = Sum.inl (.root iv₀)).card ≤ 1 :=
          (Finset.card_le_card hsub).trans (by simp)
        exact hcard.trans (by omega)
      · have hempty :
            (Finset.univ.filter fun vp : Σ v : V, Fin (degV v) =>
              wireV vp.1 vp.2 = Sum.inl (.root iv₀)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro vp _ hvp
          rcases vp with ⟨(⟨i, v⟩ | ⟨w, j⟩), q⟩
          · dsimp [wireV] at hvp; cases hw : (M.net i).wire v q <;> rw [hw] at hvp <;> simp at hvp
          · dsimp [wireV] at hvp
            by_cases hq0 : q.1 = 0
            · simp only [hq0, ↓reduceDIte] at hvp
              by_cases hj0 : j.1 = 0
              · simp only [hj0, ↓reduceDIte] at hvp
                cases w with
                | inl iv =>
                  injection hvp with h1; injection h1 with h2; subst h2
                  exact hd (Nat.pos_of_ne_zero (by omega))
                | inr _ => simp at hvp
              · simp only [hj0, ↓reduceDIte] at hvp; simp at hvp
            · by_cases hq1 : q.1 = 1
              · simp only [hq1, ↓reduceDIte] at hvp; simp at hvp
              · simp only [hq0, hq1, ↓reduceDIte] at hvp; simp at hvp
        rw [hempty]; simp
    | chain w₀ k₀ =>
      have hk1 : k₀.1 + 1 < d w₀ := by omega
      let sp1 : Σ v : V, Fin (degV v) :=
        ⟨Sum.inr ⟨w₀, ⟨k₀.1, by omega⟩⟩, ⟨2, by dsimp [degV]; rw [if_pos hk1]; omega⟩⟩
      let sp2 : Σ v : V, Fin (degV v) :=
        ⟨Sum.inr ⟨w₀, ⟨k₀.1 + 1, hk1⟩⟩, ⟨0, by dsimp [degV]; split_ifs <;> omega⟩⟩
      have hsub :
          (Finset.univ.filter fun vp : Σ v : V, Fin (degV v) =>
            wireV vp.1 vp.2 = Sum.inl (.chain w₀ k₀)) ⊆ {sp1, sp2} := by
        intro vp hvp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvp
        rcases vp with ⟨(⟨i, v⟩ | ⟨w, j⟩), q⟩
        · dsimp [wireV] at hvp; cases hw : (M.net i).wire v q <;> rw [hw] at hvp <;> simp at hvp
        · dsimp [wireV] at hvp
          by_cases hq0 : q.1 = 0
          · simp only [hq0, ↓reduceDIte] at hvp
            by_cases hj0 : j.1 = 0
            · simp only [hj0, ↓reduceDIte] at hvp; cases w <;> simp at hvp
            · simp only [hj0, ↓reduceDIte] at hvp; injection hvp with h1; cases h1
              have hj : j = ⟨j.1 - 1 + 1, hk1⟩ := Fin.ext (show j.1 = j.1 - 1 + 1 by omega)
              exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr
                (Sigma.ext (congrArg Sum.inr (Sigma.ext rfl (heq_of_eq hj)))
                  ((Fin.heq_ext_iff (congrArg (fun u => degV (Sum.inr ⟨w₀, u⟩)) hj)).mpr hq0)))
          · by_cases hq1 : q.1 = 1
            · simp only [hq1, ↓reduceDIte] at hvp; simp at hvp
            · simp only [hq0, hq1, ↓reduceDIte] at hvp
              have hq2 : q.1 < degV (Sum.inr ⟨w, j⟩) := q.2
              dsimp [degV] at hq2
              have hqeq : q.1 = 2 := by split_ifs at hq2 <;> omega
              injection hvp with h1; cases h1
              exact Finset.mem_insert_self sp1 _ |> fun h => by
                convert h using 1; exact Sigma.ext rfl (heq_of_eq (Fin.ext hqeq))
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hext : ∀ b : Fin nExt,
      (Finset.univ.filter fun vp : Σ v : V, Fin (degV v) => wireV vp.1 vp.2 = Sum.inr b).card ≤ 1 := by
    intro b
    by_cases hd : 0 < d (Sum.inr b)
    · let sp : Σ v : V, Fin (degV v) :=
        ⟨Sum.inr ⟨Sum.inr b, ⟨0, hd⟩⟩, ⟨0, by dsimp [degV]; split_ifs <;> omega⟩⟩
      have hsub :
          (Finset.univ.filter fun vp : Σ v : V, Fin (degV v) =>
            wireV vp.1 vp.2 = Sum.inr b) ⊆ {sp} := by
        intro vp hvp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvp
        rcases vp with ⟨(⟨i, v⟩ | ⟨w, j⟩), q⟩
        · dsimp [wireV] at hvp; cases hw : (M.net i).wire v q <;> rw [hw] at hvp <;> simp at hvp
        · dsimp [wireV] at hvp
          by_cases hq0 : q.1 = 0
          · simp only [hq0, ↓reduceDIte] at hvp
            by_cases hj0 : j.1 = 0
            · simp only [hj0, ↓reduceDIte] at hvp
              cases w with
              | inl _ => simp at hvp
              | inr b' =>
                simp only [Sum.inr.injEq] at hvp; subst hvp
                have hj : j = ⟨0, hd⟩ := Fin.ext hj0; subst hj
                exact Finset.mem_singleton.mpr (Sigma.ext rfl (heq_of_eq (Fin.ext hq0)))
            · simp only [hj0, ↓reduceDIte] at hvp; simp at hvp
          · by_cases hq1 : q.1 = 1
            · simp only [hq1, ↓reduceDIte] at hvp; simp at hvp
            · simp only [hq0, hq1, ↓reduceDIte] at hvp; simp at hvp
      exact (Finset.card_le_card hsub).trans (by simp)
    · have hempty :
          (Finset.univ.filter fun vp : Σ v : V, Fin (degV v) =>
            wireV vp.1 vp.2 = Sum.inr b) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro vp _ hvp
        rcases vp with ⟨(⟨i, v⟩ | ⟨w, j⟩), q⟩
        · dsimp [wireV] at hvp; cases hw : (M.net i).wire v q <;> rw [hw] at hvp <;> simp at hvp
        · dsimp [wireV] at hvp
          by_cases hq0 : q.1 = 0
          · simp only [hq0, ↓reduceDIte] at hvp
            by_cases hj0 : j.1 = 0
            · simp only [hj0, ↓reduceDIte] at hvp
              cases w with
              | inl _ => simp at hvp
              | inr b' =>
                simp only [Sum.inr.injEq] at hvp; subst hvp
                exact hd (Nat.pos_of_ne_zero (by omega))
            · simp only [hj0, ↓reduceDIte] at hvp; simp at hvp
          · by_cases hq1 : q.1 = 1
            · simp only [hq1, ↓reduceDIte] at hvp; simp at hvp
            · simp only [hq0, hq1, ↓reduceDIte] at hvp; simp at hvp
      rw [hempty]; simp
  let A : AbstractNet K nExt :=
    { V := V, E := E, deg := degV, wire := wireV,
      int_deg_le_two := hint, ext_deg_le_one := hext, table := tableV }
  have htriv : A.isTrivalent := by
    rintro (⟨i, v⟩ | ⟨w, j⟩)
    · exact M.triv i v
    · dsimp [A, degV]; split_ifs <;> omega
  obtain ⟨N, hNtriv, hNeval, hNsize⟩ := A.toTensorNet_exists htriv
  refine ⟨N, hNtriv, ?_, ?_⟩
  · rw [hNeval]; funext x
    simp only [AbstractNet.eval, AbstractModNet.eval, A]
    let eAssign : (E → Bool) ≃
        ((i : Mod) → Fin (M.net i).numIntEdges → Bool) ×
        ((Port → Bool) × ((IntVar → Bool) × ((w : Var) → Fin (d w - 1) → Bool))) :=
      { toFun := fun f =>
          (fun i e => f (.mod i e), fun ip => f (.out ip),
            fun iv => f (.root iv), fun w k => f (.chain w k))
        invFun := fun ⟨fMod, fOut, fRoot, fChain⟩ e =>
          match e with
          | .mod i e => fMod i e
          | .out ip => fOut ip
          | .root iv => fRoot iv
          | .chain w k => fChain w k
        left_inv := fun f => by funext e; cases e <;> rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    rw [← eAssign.symm.sum_comp]
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    trans ∑ assignOut : Port → Bool, ∑ assignRoot : IntVar → Bool,
        ∑ assignChain : (w : Var) → Fin (d w - 1) → Bool,
        ∑ assignMod : (i : Mod) → Fin (M.net i).numIntEdges → Bool,
          (∏ v : V, tableV v (fun p => Sum.elim (eAssign.symm (assignMod, assignOut, assignRoot, assignChain)) x (wireV v p)))
    · refine Finset.sum_congr rfl fun assignOut _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun assignRoot _ => ?_
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun assignRoot _ => ?_
    let val : Var → Bool := Sum.elim assignRoot x
    have hfact : ∀ assignOut assignChain assignMod,
        (∏ v : V, tableV v (fun p => Sum.elim (eAssign.symm (assignMod, assignOut, assignRoot, assignChain)) x (wireV v p))) =
        (∏ i : Mod, ∏ v : Fin (M.net i).numVerts,
          (M.net i).table v (fun q => Sum.elim (assignMod i) (fun p => assignOut ⟨i, p⟩) ((M.net i).wire v q))) *
        (if (∀ w : Var, ∀ j : Fin (d w), assignOut ((eFiber w).symm j).1 = val w) ∧
            (∀ w : Var, ∀ k : Fin (d w - 1), assignChain w k = val w) then (1 : K) else 0) := by
      intro assignOut assignChain assignMod
      rw [Fintype.prod_sum_type, Fintype.prod_sigma, Fintype.prod_sigma]
      congr 1
      · refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun v _ => ?_
        dsimp only [tableV]; congr 1; funext q; dsimp [wireV]
        cases hw : (M.net i).wire v q <;> rfl
      · have hsp : ∀ w : Var,
            (∏ j : Fin (d w),
              tableV (Sum.inr ⟨w, j⟩)
                (fun p => Sum.elim (eAssign.symm (assignMod, assignOut, assignRoot, assignChain)) x
                  (wireV (Sum.inr ⟨w, j⟩) p))) =
            if (∀ j : Fin (d w), assignOut ((eFiber w).symm j).1 = val w) ∧
               (∀ k : Fin (d w - 1), assignChain w k = val w) then (1 : K) else 0 := by
          intro w
          have hrew := spider_chain_prod (K := K) (val w)
            (fun j => assignOut ((eFiber w).symm j).1) (assignChain w)
          rw [← hrew]
          refine Finset.prod_congr rfl fun j _ => ?_
          dsimp [tableV]
          have harg : ∀ c : Fin (degV (Sum.inr ⟨w, j⟩)),
              Sum.elim (eAssign.symm (assignMod, assignOut, assignRoot, assignChain)) x
                (wireV (Sum.inr ⟨w, j⟩) c) =
              spiderVal (val w) (fun j => assignOut ((eFiber w).symm j).1) (assignChain w) j c := by
            intro c; dsimp [wireV, spiderVal]
            by_cases hq0 : c.1 = 0
            · simp only [hq0, ↓reduceDIte]
              by_cases hj0 : j.1 = 0
              · simp only [hj0, ↓reduceDIte]; cases w <;> rfl
              · simp only [hj0, ↓reduceDIte]; rfl
            · by_cases hq1 : c.1 = 1
              · simp only [hq1, ↓reduceDIte]; rfl
              · simp only [hq0, hq1, ↓reduceDIte]; rfl
          simp only [harg]; rfl
        simp_rw [hsp]
        by_cases hall : (∀ w : Var, ∀ j : Fin (d w), assignOut ((eFiber w).symm j).1 = val w) ∧
            (∀ w : Var, ∀ k : Fin (d w - 1), assignChain w k = val w)
        · rw [if_pos hall]; exact Finset.prod_eq_one fun w _ => if_pos ⟨hall.1 w, hall.2 w⟩
        · rw [if_neg hall]
          have hex : ∃ w : Var, ¬ ((∀ j : Fin (d w), assignOut ((eFiber w).symm j).1 = val w) ∧
              (∀ k : Fin (d w - 1), assignChain w k = val w)) := by
            by_contra h; push Not at h
            exact hall ⟨fun w => (h w).1, fun w => (h w).2⟩
          obtain ⟨w, hw⟩ := hex
          exact Finset.prod_eq_zero (Finset.mem_univ w) (if_neg hw)
    simp_rw [hfact]
    let goodOut : Port → Bool := fun ip => val (tgt ip)
    let goodChain : (w : Var) → Fin (d w - 1) → Bool := fun w _ => val w
    have hcond : ∀ assignOut assignChain,
        ((∀ w : Var, ∀ j : Fin (d w), assignOut ((eFiber w).symm j).1 = val w) ∧
          (∀ w : Var, ∀ k : Fin (d w - 1), assignChain w k = val w)) ↔
        (assignOut = goodOut ∧ assignChain = goodChain) := by
      intro assignOut assignChain
      constructor
      · rintro ⟨ho, hc⟩
        refine ⟨funext fun ip => ?_, funext fun w => funext fun k => hc w k⟩
        have h1 := ho (tgt ip) (eFiber (tgt ip) ⟨ip, rfl⟩)
        simpa [goodOut] using h1
      · rintro ⟨rfl, rfl⟩
        refine ⟨fun w j => ?_, fun _ _ => rfl⟩
        dsimp [goodOut]; rw [((eFiber w).symm j).2]
    have hcollapse :
        (∑ assignOut : Port → Bool, ∑ assignChain : (w : Var) → Fin (d w - 1) → Bool,
          ∑ assignMod : (i : Mod) → Fin (M.net i).numIntEdges → Bool,
            (∏ i : Mod, ∏ v : Fin (M.net i).numVerts,
              (M.net i).table v (fun q => Sum.elim (assignMod i) (fun p => assignOut ⟨i, p⟩) ((M.net i).wire v q))) *
            (if (∀ w : Var, ∀ j : Fin (d w), assignOut ((eFiber w).symm j).1 = val w) ∧
                (∀ w : Var, ∀ k : Fin (d w - 1), assignChain w k = val w) then (1 : K) else 0)) =
        ∑ assignMod : (i : Mod) → Fin (M.net i).numIntEdges → Bool,
          ∏ i : Mod, ∏ v : Fin (M.net i).numVerts,
            (M.net i).table v (fun q => Sum.elim (assignMod i) (fun p => goodOut ⟨i, p⟩) ((M.net i).wire v q)) := by
      rw [Finset.sum_eq_single goodOut]
      · rw [Finset.sum_eq_single goodChain]
        · refine Finset.sum_congr rfl fun assignMod _ => ?_
          rw [if_pos ((hcond goodOut goodChain).mpr ⟨rfl, rfl⟩), mul_one]
        · intro ch _ hch
          refine Finset.sum_eq_zero fun assignMod _ => ?_
          rw [if_neg (fun h => hch ((hcond goodOut ch).mp h).2), mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro ao _ hao
        refine Finset.sum_eq_zero fun ch _ => Finset.sum_eq_zero fun assignMod _ => ?_
        rw [if_neg (fun h => hao ((hcond ao ch).mp h).1), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hcollapse]
    symm
    simp only [TensorNet.eval]
    rw [Fintype.prod_sum]
  · rw [hNsize]
    have hsum_d : (∑ w : Var, d w) = ∑ i : Mod, M.arity i := by
      have h1 : (∑ w : Var, d w) = Fintype.card Port := by
        simpa [d, fiber, Fintype.card_sigma] using
          (Fintype.card_congr (Equiv.sigmaFiberEquiv tgt))
      rw [h1]; simp [Port, Fintype.card_sigma]
    have hcardV : Fintype.card V = (∑ i : Mod, (M.net i).numVerts) + ∑ i : Mod, M.arity i := by
      simp only [V, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, hsum_d]
    have hcardE : Fintype.card E =
        (∑ i : Mod, (M.net i).numIntEdges) + (∑ i : Mod, M.arity i) +
          Fintype.card IntVar + (∑ w : Var, (d w - 1)) := by
      rw [Fintype.card_congr (spiderEdgeEquiv (IntVar := IntVar) (Port := Port)
        (fun i => (M.net i).numIntEdges) d)]
      simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Port]
      omega
    have hchain_le : (∑ w : Var, (d w - 1)) ≤ ∑ i : Mod, M.arity i := by
      rw [← hsum_d]; exact Finset.sum_le_sum fun w _ => Nat.sub_le _ _
    have hsum_split :
        (∑ i : Mod, ((M.net i).numVerts + (M.net i).numIntEdges + 3 * M.arity i)) =
        (∑ i : Mod, (M.net i).numVerts) + (∑ i : Mod, (M.net i).numIntEdges) +
          3 * ∑ i : Mod, M.arity i := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hcardV, hcardE, hsum_split]
    omega

/-- Single-vertex trivalent `TensorNet` for any table on `d ≤ 3` bits. -/
private def singleVertNet {K : Type} [Field K] (d : ℕ) (f : (Fin d → Bool) → K) :
    TensorNet K d where
  numVerts := 1
  numIntEdges := 0
  deg _ := d
  wire _ p := Sum.inr p
  int_deg_le_two e := Fin.elim0 e
  ext_deg_le_one b := by
    have hsub :
        (Finset.univ.filter fun vp : Σ _v : Fin 1, Fin d => (Sum.inr vp.2 : Fin 0 ⊕ Fin d) = Sum.inr b) ⊆
        {⟨0, b⟩} := by
      intro vp hvp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sum.inr.injEq] at hvp
      rcases vp with ⟨v, p⟩
      have hv : v = 0 := Subsingleton.elim v 0
      subst hv; subst hvp; simp
    exact (Finset.card_le_card hsub).trans (by simp)
  table _ := f

private lemma singleVertNet_eval {K : Type} [Field K] (d : ℕ) (f : (Fin d → Bool) → K)
    (x : Fin d → Bool) :
    (singleVertNet d f).eval x = f x := by
  unfold TensorNet.eval singleVertNet
  have h1 : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
    ext g; simp [funext_iff]
  rw [h1, Finset.sum_singleton, Fin.prod_univ_one]
  rfl

private lemma singleVertNet_isTrivalent {K : Type} [Field K] {d : ℕ} (hd : d ≤ 3)
    (f : (Fin d → Bool) → K) :
    (singleVertNet d f).isTrivalent :=
  fun _ => hd

/-- Binary-tree indicator expansion: every `t`-bit table `f : (Fin t → Bool) → K` has a trivalent
`TensorNet K t` of size `≤ 35 * 2 ^ t + t + 10`. -/
private lemma tableTreeNet_exists {K : Type} [Field K] (t : ℕ) (f : (Fin t → Bool) → K) :
    ∃ N : TensorNet K t,
      N.isTrivalent ∧ N.eval = f ∧ N.size ≤ 35 * 2 ^ t + t + 10 := by
  let Node := Σ k : Fin (t + 1), (Fin k.1 → Bool)
  let Mod := Unit ⊕ (Σ k : Fin t, (Fin k.1 → Bool) × Bool) ⊕ (Fin t → Bool)
  let rootNode : Node := ⟨0, Fin.elim0⟩
  let childNode (k : Fin t) (w : Fin k.1 → Bool) (bit : Bool) : Node :=
    ⟨⟨k.1 + 1, by omega⟩, Fin.snoc w bit⟩
  let arity : Mod → ℕ
    | Sum.inl () => 1
    | Sum.inr (Sum.inl _) => 3
    | Sum.inr (Sum.inr _) => 1
  let net : ∀ m : Mod, TensorNet K (arity m)
    | Sum.inl () => singleVertNet 1 (fun a => if a 0 = true then 1 else 0)
    | Sum.inr (Sum.inl ⟨_, _, bit⟩) =>
        singleVertNet 3 (fun a => if a 2 = (a 0 && (a 1 == bit)) then 1 else 0)
    | Sum.inr (Sum.inr z) =>
        singleVertNet 1 (fun a => if a 0 then f z else 1)
  let wire : ∀ m : Mod, Fin (arity m) → Node ⊕ Fin t
    | Sum.inl (), _ => Sum.inl rootNode
    | Sum.inr (Sum.inl ⟨k, w, bit⟩), q =>
        if q.1 = 0 then Sum.inl ⟨⟨k.1, by omega⟩, w⟩
        else if q.1 = 1 then Sum.inr k
        else Sum.inl (childNode k w bit)
    | Sum.inr (Sum.inr z), _ => Sum.inl ⟨⟨t, by omega⟩, z⟩
  let M : AbstractModNet K t Node Mod :=
    { arity := arity
      net := net
      triv := fun m => by
        rcases m with ⟨⟩ | ⟨k, w, bit⟩ | z <;>
          (dsimp only [arity, net]; exact singleVertNet_isTrivalent (by omega) _)
      wire := wire }
  obtain ⟨N, hNtriv, hNeval, hNsize⟩ := M.compile_exists
  refine ⟨N, hNtriv, ?_, ?_⟩
  · rw [hNeval]; funext x
    unfold AbstractModNet.eval
    let good : Node → Bool := fun ⟨k, w⟩ => decide (∀ i : Fin k.1, x ⟨i.1, by omega⟩ = w i)
    have hterm : ∀ assign : Node → Bool,
        (∏ m : Mod, (M.net m).eval (fun p => Sum.elim assign x (M.wire m p))) =
        if assign = good then f x else 0 := by
      intro assign
      dsimp only [M]
      rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_unique]
      have hroot : (net (Sum.inl ())).eval (fun p => Sum.elim assign x (wire (Sum.inl ()) p)) =
          if assign rootNode = true then 1 else 0 := by
        dsimp only [arity, net, wire]
        exact singleVertNet_eval 1 _ _
      have hint : (∏ p : Σ k : Fin t, (Fin k.1 → Bool) × Bool,
          (net (Sum.inr (Sum.inl p))).eval
            (fun q => Sum.elim assign x (wire (Sum.inr (Sum.inl p)) q))) =
          if ∀ (k : Fin t) (w : Fin k.1 → Bool) (bit : Bool),
            assign (childNode k w bit) = (assign ⟨⟨k.1, by omega⟩, w⟩ && (x k == bit))
          then 1 else 0 := by
        have hstep : ∀ p : Σ k : Fin t, (Fin k.1 → Bool) × Bool,
            (net (Sum.inr (Sum.inl p))).eval
              (fun q => Sum.elim assign x (wire (Sum.inr (Sum.inl p)) q)) =
            if assign (childNode p.1 p.2.1 p.2.2) =
              (assign ⟨⟨p.1.1, by omega⟩, p.2.1⟩ && (x p.1 == p.2.2)) then 1 else 0 := by
          rintro ⟨k, w, bit⟩
          dsimp only [arity, net, wire]
          rw [singleVertNet_eval 3]; simp
        simp_rw [hstep]
        by_cases hall : ∀ (k : Fin t) (w : Fin k.1 → Bool) (bit : Bool),
            assign (childNode k w bit) = (assign ⟨⟨k.1, by omega⟩, w⟩ && (x k == bit))
        · rw [if_pos hall]; exact Finset.prod_eq_one fun ⟨k, w, bit⟩ _ => if_pos (hall k w bit)
        · rw [if_neg hall]
          push Not at hall
          obtain ⟨k, w, bit, hne⟩ := hall
          exact Finset.prod_eq_zero (Finset.mem_univ ⟨k, w, bit⟩) (if_neg hne)
      have hleaf : (∏ z : Fin t → Bool,
          (net (Sum.inr (Sum.inr z))).eval
            (fun q => Sum.elim assign x (wire (Sum.inr (Sum.inr z)) q))) =
          ∏ z : Fin t → Bool, (if assign ⟨⟨t, by omega⟩, z⟩ then f z else 1) := by
        refine Finset.prod_congr rfl fun z _ => ?_
        dsimp only [arity, net, wire]
        exact singleVertNet_eval 1 _ _
      rw [hroot, hint, hleaf]
      have hiff : (assign rootNode = true ∧
          ∀ (k : Fin t) (w : Fin k.1 → Bool) (bit : Bool),
            assign (childNode k w bit) = (assign ⟨⟨k.1, by omega⟩, w⟩ && (x k == bit))) ↔
          assign = good := by
        constructor
        · rintro ⟨hr, hs⟩
          funext ⟨k, w⟩
          rcases k with ⟨k, hk⟩
          induction k with
          | zero =>
            have hw : w = Fin.elim0 := funext fun i => Fin.elim0 i
            subst hw
            have hgood0 : good ⟨⟨0, hk⟩, Fin.elim0⟩ = true := by
              simp [good]
            rw [hgood0]; exact hr
          | succ k ih =>
            let wInit : Fin k → Bool := fun i => w i.castSucc
            let bit : Bool := w (Fin.last k)
            have hw : w = Fin.snoc wInit bit := by
              funext i
              refine Fin.lastCases ?_ (fun j => ?_) i
              · simp [bit]
              · simp [wInit]
            have hnode : (⟨⟨k + 1, hk⟩, w⟩ : Node) = childNode ⟨k, by omega⟩ wInit bit := by
              dsimp [childNode]; congr 1
            rw [hnode, hs ⟨k, by omega⟩ wInit bit, ih (by omega) wInit]
            dsimp [good, childNode]
            rw [Bool.eq_iff_iff]
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
            constructor
            · rintro ⟨h1, h2⟩ i
              refine Fin.lastCases ?_ (fun j => ?_) i
              · simpa [Fin.snoc_last] using h2
              · simpa [Fin.snoc_castSucc] using h1 j
            · intro h
              refine ⟨fun j => ?_, ?_⟩
              · have := h j.castSucc; simpa [Fin.snoc_castSucc] using this
              · have := h (Fin.last k); simpa [Fin.snoc_last] using this
        · rintro rfl
          refine ⟨by simp [good, rootNode], fun k w bit => ?_⟩
          dsimp [good, childNode]
          rw [Bool.eq_iff_iff]
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
          constructor
          · intro h
            refine ⟨fun j => ?_, ?_⟩
            · have := h j.castSucc; simpa [Fin.snoc_castSucc] using this
            · have := h (Fin.last k.1); simpa [Fin.snoc_last] using this
          · rintro ⟨h1, h2⟩ i
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simpa [Fin.snoc_last] using h2
            · simpa [Fin.snoc_castSucc] using h1 j
      by_cases heq : assign = good
      · rw [if_pos heq]
        have hcond := hiff.mpr heq
        rw [if_pos hcond.1, if_pos hcond.2, one_mul, one_mul, heq]
        rw [Finset.prod_eq_single x]
        · have hx : good ⟨⟨t, by omega⟩, x⟩ = true := by simp [good]
          rw [hx]; simp
        · intro z _ hzx
          have hz : good ⟨⟨t, by omega⟩, z⟩ = false := by
            simp only [good, decide_eq_false_iff_not]
            intro hall; apply hzx; funext i; exact (hall i).symm
          rw [hz]; simp
        · intro h; exact absurd (Finset.mem_univ x) h
      · rw [if_neg heq]
        have hnot : ¬ (assign rootNode = true ∧
            ∀ (k : Fin t) (w : Fin k.1 → Bool) (bit : Bool),
              assign (childNode k w bit) = (assign ⟨⟨k.1, by omega⟩, w⟩ && (x k == bit))) :=
          fun h => heq (hiff.mp h)
        by_cases hr : assign rootNode = true
        · have hs : ¬ ∀ (k : Fin t) (w : Fin k.1 → Bool) (bit : Bool),
              assign (childNode k w bit) = (assign ⟨⟨k.1, by omega⟩, w⟩ && (x k == bit)) :=
            fun h => hnot ⟨hr, h⟩
          rw [if_pos hr, if_neg hs]; simp
        · rw [if_neg hr]; simp
    simp_rw [hterm]
    rw [Finset.sum_ite_eq']
    simp
  · have hsum_pow : ∀ m : ℕ, (∑ k : Fin m, 2 ^ k.1) + 1 = 2 ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Fin.sum_univ_castSucc, pow_succ]
        simp only [Fin.val_castSucc, Fin.val_last]
        omega
    have hcardNode : Fintype.card Node = 2 ^ (t + 1) - 1 := by
      have h1 : Fintype.card Node = ∑ k : Fin (t + 1), 2 ^ k.1 := by
        simp [Node, Fintype.card_sigma, Fintype.card_fin]
      have h2 := hsum_pow (t + 1)
      omega
    have hsumMod :
        (∑ m : Mod, ((M.net m).numVerts + (M.net m).numIntEdges + 3 * M.arity m)) =
        4 + 20 * (2 ^ t - 1) + 4 * 2 ^ t := by
      dsimp only [M]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique]
      have h1 : (net (Sum.inl ())).numVerts + (net (Sum.inl ())).numIntEdges + 3 * arity (Sum.inl ()) = 4 := rfl
      have h2 : (∑ p : Σ k : Fin t, (Fin k.1 → Bool) × Bool,
          ((net (Sum.inr (Sum.inl p))).numVerts + (net (Sum.inr (Sum.inl p))).numIntEdges +
            3 * arity (Sum.inr (Sum.inl p)))) = 20 * (2 ^ t - 1) := by
        have hconst : ∀ p : Σ k : Fin t, (Fin k.1 → Bool) × Bool,
            ((net (Sum.inr (Sum.inl p))).numVerts + (net (Sum.inr (Sum.inl p))).numIntEdges +
              3 * arity (Sum.inr (Sum.inl p))) = 10 := fun _ => rfl
        simp_rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul]
        have hcard : Fintype.card (Σ k : Fin t, (Fin k.1 → Bool) × Bool) = 2 * (2 ^ t - 1) := by
          simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, ← Finset.sum_mul]
          have hsp := hsum_pow t
          omega
        rw [hcard]; ring
      have h3 : (∑ z : Fin t → Bool,
          ((net (Sum.inr (Sum.inr z))).numVerts + (net (Sum.inr (Sum.inr z))).numIntEdges +
            3 * arity (Sum.inr (Sum.inr z)))) = 4 * 2 ^ t := by
        have hconst : ∀ z : Fin t → Bool,
            ((net (Sum.inr (Sum.inr z))).numVerts + (net (Sum.inr (Sum.inr z))).numIntEdges +
              3 * arity (Sum.inr (Sum.inr z))) = 4 := fun _ => rfl
        simp_rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul,
          Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        ring
      rw [h1, h2, h3]; ring
    have hpow1 : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ']
    calc N.size
        ≤ (∑ m : Mod, ((M.net m).numVerts + (M.net m).numIntEdges + 3 * M.arity m)) +
            Fintype.card Node + t := hNsize
      _ = 4 + 20 * (2 ^ t - 1) + 4 * 2 ^ t + (2 ^ (t + 1) - 1) + t := by
          rw [hsumMod, hcardNode]
      _ ≤ 35 * 2 ^ t + t + 10 := by omega

/-- Every Boolean-indexed tensor over a field admits an optimal trivalent `TensorNet`. -/
private lemma netVol_exists_optimal {K : Type} [Field K] {nExt : ℕ}
    (U : (Fin nExt → Bool) → K) :
    ∃ N : TensorNet K nExt, N.isTrivalent ∧ N.eval = U ∧ N.size = netVol K U := by
  obtain ⟨N₀, ht₀, he₀, _⟩ := tableTreeNet_exists nExt U
  exact Nat.sInf_mem
    (s := { s : ℕ | ∃ N : TensorNet K nExt, N.isTrivalent ∧ N.eval = U ∧ N.size = s })
    ⟨N₀.size, N₀, ht₀, he₀, rfl⟩

private lemma netVol_ge_nExt' {K : Type} [Field K] {nExt : ℕ}
    (U : (Fin nExt → Bool) → K) :
    nExt ≤ netVol K U := by
  obtain ⟨N₀, ht₀, he₀, _⟩ := tableTreeNet_exists nExt U
  exact netVol_ge_nExt ⟨N₀, ht₀, he₀⟩

private lemma netVol_tensorPow_le {K : Type} [Field K] {n : ℕ} (j : ℕ)
    (U : (Fin n → Bool) → K) :
    netVol K (tensorPowFun j U) ≤ j * netVol K U := by
  obtain ⟨N, ht, he, hsz⟩ := netVol_exists_optimal U
  have he' : (tensorPowNet j N).eval = tensorPowFun j U := by
    funext x; rw [tensorPowNet_eval, he]
  calc netVol K (tensorPowFun j U)
      ≤ (tensorPowNet j N).size := netVol_le_of_exists _ (tensorPowNet_isTrivalent j N ht) he'
    _ = j * netVol K U := by rw [tensorPowNet_size, hsz]

private lemma netVol_reindex_eq {K : Type} [Field K] {n₁ n₂ : ℕ}
    (e : Fin n₁ ≃ Fin n₂) (U : (Fin n₂ → Bool) → K) :
    netVol K (fun x => U (x ∘ e.symm)) = netVol K U := by
  apply le_antisymm
  · obtain ⟨N, ht, he, hsz⟩ := netVol_exists_optimal U
    have he' : (reindexExt e.symm N).eval = fun x => U (x ∘ e.symm) := by
      funext x; rw [reindexExt_eval, he]
    calc netVol K (fun x => U (x ∘ e.symm))
        ≤ (reindexExt e.symm N).size := netVol_le_of_exists _ ht he'
      _ = netVol K U := by rw [reindexExt_size, hsz]
  · obtain ⟨N, ht, he, hsz⟩ := netVol_exists_optimal (fun x => U (x ∘ e.symm))
    have he' : (reindexExt e N).eval = U := by
      funext x
      rw [reindexExt_eval, he]
      dsimp only
      congr 1; funext i; simp
    calc netVol K U
        ≤ (reindexExt e N).size := netVol_le_of_exists _ ht he'
      _ = netVol K (fun x => U (x ∘ e.symm)) := by rw [reindexExt_size, hsz]

/-! ## Section 3: Field descent (`k₁ → ZMod p`) -/

/-- For any finite field extension `K / k`, `1 ≤ [K : k]` and there exists a `k`-basis of `K`
whose `0`-th basis vector is `1`. -/
private lemma exists_basis_zero_eq_one (k K : Type) [Field k] [Field K]
    [Algebra k K] [FiniteDimensional k K] :
    ∃ (hD : 1 ≤ Module.finrank k K) (B : Module.Basis (Fin (Module.finrank k K)) k K),
      B ⟨0, hD⟩ = 1 := by
  set D := Module.finrank k K
  have hDpos : 0 < D := Module.finrank_pos
  have hD : 1 ≤ D := hDpos
  let B₀ : Module.Basis (Fin D) k K := Module.finBasis k K
  have h1ne : B₀.repr (1 : K) ≠ 0 := by
    intro h
    have : (1 : K) = 0 := by simpa using congrArg B₀.repr.symm h
    exact one_ne_zero this
  have hex : ∃ i₀ : Fin D, B₀.repr (1 : K) i₀ ≠ 0 := by
    by_contra hall; push Not at hall
    apply h1ne; ext i; exact hall i
  obtain ⟨i₀, hi₀⟩ := hex
  let z0 : Fin D := ⟨0, hD⟩
  let B₁ : Module.Basis (Fin D) k K := B₀.reindex (Equiv.swap i₀ z0)
  have hc0 : B₁.repr (1 : K) z0 ≠ 0 := by
    have hr : B₁.repr (1 : K) z0 = B₀.repr (1 : K) ((Equiv.swap i₀ z0).symm z0) := by
      simp [B₁]
    rw [hr, Equiv.symm_swap, Equiv.swap_apply_right]
    exact hi₀
  set c0 : k := B₁.repr (1 : K) z0
  let L : K →ₗ[k] K := B₁.constr k (fun i => if i = z0 then (1 : K) else B₁ i)
  let tail : K := ∑ j ∈ Finset.univ.erase z0, (B₁.repr (1 : K) j) • B₁ j
  have h1decomp : (1 : K) = c0 • B₁ z0 + tail := by
    have hsum := (B₁.sum_repr (1 : K)).symm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)] at hsum
    exact hsum
  let Linv : K →ₗ[k] K :=
    B₁.constr k (fun i => if i = z0 then c0⁻¹ • (B₁ z0 - tail) else B₁ i)
  have hL_basis : ∀ i : Fin D, L (B₁ i) = if i = z0 then (1 : K) else B₁ i :=
    fun i => Module.Basis.constr_basis B₁ k _ i
  have hLinv_basis : ∀ i : Fin D, Linv (B₁ i) = if i = z0 then c0⁻¹ • (B₁ z0 - tail) else B₁ i :=
    fun i => Module.Basis.constr_basis B₁ k _ i
  have hL_tail : L tail = tail := by
    dsimp [tail]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjne : j ≠ z0 := (Finset.mem_erase.mp hj).1
    rw [map_smul, hL_basis, if_neg hjne]
  have hLinv_tail : Linv tail = tail := by
    dsimp [tail]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjne : j ≠ z0 := (Finset.mem_erase.mp hj).1
    rw [map_smul, hLinv_basis, if_neg hjne]
  have hLLinv : L.comp Linv = LinearMap.id := by
    apply B₁.ext; intro i
    simp only [LinearMap.comp_apply, LinearMap.id_apply, hLinv_basis]
    by_cases hi : i = z0
    · subst hi
      rw [if_pos rfl, map_smul, map_sub, hL_tail, hL_basis, if_pos rfl,
        h1decomp, add_sub_cancel_right, inv_smul_smul₀ hc0]
    · rw [if_neg hi, hL_basis, if_neg hi]
  have hLinvL : Linv.comp L = LinearMap.id := by
    apply B₁.ext; intro i
    simp only [LinearMap.comp_apply, LinearMap.id_apply, hL_basis]
    by_cases hi : i = z0
    · subst hi
      rw [if_pos rfl, h1decomp, map_add, map_smul, hLinv_tail, hLinv_basis, if_pos rfl,
        smul_inv_smul₀ hc0, sub_add_cancel]
    · rw [if_neg hi, hLinv_basis, if_neg hi]
  let e : K ≃ₗ[k] K := LinearEquiv.ofLinearMap L Linv hLLinv hLinvL
  refine ⟨hD, B₁.map e, ?_⟩
  change e (B₁ z0) = 1
  change L (B₁ z0) = 1
  rw [hL_basis, if_pos rfl]

/-- Matrix chain expansion of the `j`-th coordinate of a product in a `k`-basis with `B 0 = 1`. -/
private lemma basis_repr_prod {k K : Type} [Field k] [Field K] [Algebra k K]
    {D : ℕ} (hD : 1 ≤ D) (B : Module.Basis (Fin D) k K) (hB0 : B ⟨0, hD⟩ = 1)
    (m : ℕ) (α : Fin m → K) (j : Fin D) :
    B.repr (∏ r : Fin m, α r) j =
      ∑ idx : Fin (m + 1) → Fin D,
        if idx 0 = ⟨0, hD⟩ ∧ idx (Fin.last m) = j then
          ∏ r : Fin m, B.repr (B (idx r.castSucc) * α r) (idx r.succ)
        else 0 := by
  induction m generalizing j with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    have hrepr1 : B.repr (1 : K) j = if (⟨0, hD⟩ : Fin D) = j then 1 else 0 := by
      rw [← hB0, B.repr_self]
      simp [Finsupp.single_apply]
    rw [hrepr1]
    have hconst : ∀ idx : Fin 1 → Fin D,
        (idx 0 = ⟨0, hD⟩ ∧ idx (Fin.last 0) = j) ↔
        (idx = (fun _ => ⟨0, hD⟩) ∧ (⟨0, hD⟩ : Fin D) = j) := by
      intro idx
      constructor
      · rintro ⟨h0, h1⟩
        refine ⟨funext fun u => ?_, by rwa [← h0]⟩
        have hu : u = 0 := Subsingleton.elim u 0
        rw [hu, h0]
      · rintro ⟨rfl, h0j⟩
        exact ⟨rfl, h0j⟩
    by_cases hj : (⟨0, hD⟩ : Fin D) = j
    · rw [if_pos hj]
      rw [Finset.sum_eq_single (fun _ : Fin 1 => (⟨0, hD⟩ : Fin D))]
      · rw [if_pos ⟨rfl, hj⟩]
      · intro idx _ hne
        rw [if_neg]; intro h; exact hne ((hconst idx).mp h).1
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hj]
      refine (Finset.sum_eq_zero fun idx _ => ?_).symm
      rw [if_neg]; intro h; exact hj ((hconst idx).mp h).2
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]
    set P : K := ∏ r : Fin m, α r.castSucc
    have hdecomp : P = ∑ i : Fin D, (B.repr P i) • B i := (B.sum_repr P).symm
    have hstep : B.repr (P * α (Fin.last m)) j =
        ∑ i : Fin D, B.repr P i * B.repr (B i * α (Fin.last m)) j := by
      conv_lhs => rw [hdecomp]
      rw [Finset.sum_mul, map_sum]
      simp only [Finsupp.coe_finsetSum, Finset.sum_apply, smul_mul_assoc, map_smul,
        Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [hstep]
    dsimp only [P]
    simp_rw [ih (fun r => α r.castSucc)]
    let eIdx : (Fin (m + 2) → Fin D) ≃ (Fin (m + 1) → Fin D) × Fin D :=
      { toFun := fun f => (fun k => f k.castSucc, f (Fin.last (m + 1)))
        invFun := fun ⟨g, last⟩ => Fin.snoc g last
        left_inv := fun f => by
          funext k
          refine Fin.lastCases ?_ (fun r => ?_) k
          · simp
          · simp
        right_inv := fun ⟨g, last⟩ => by
          ext k
          · simp
          · simp }
    conv_rhs => rw [← eIdx.symm.sum_comp, Fintype.sum_prod_type]
    have hsum_last :
        (∑ g : Fin (m + 1) → Fin D, ∑ last : Fin D,
          if Fin.snoc (α := fun _ => Fin D) g last 0 = ⟨0, hD⟩ ∧
              Fin.snoc (α := fun _ => Fin D) g last (Fin.last (m + 1)) = j then
            ∏ r : Fin (m + 1), B.repr (B (Fin.snoc (α := fun _ => Fin D) g last r.castSucc) * α r)
              (Fin.snoc (α := fun _ => Fin D) g last r.succ)
          else 0) =
        ∑ g : Fin (m + 1) → Fin D,
          if g 0 = ⟨0, hD⟩ then
            (∏ r : Fin m, B.repr (B (g r.castSucc) * α r.castSucc) (g r.succ)) *
              B.repr (B (g (Fin.last m)) * α (Fin.last m)) j
          else 0 := by
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.sum_eq_single j]
      · have h0 : Fin.snoc (α := fun _ => Fin D) g j (0 : Fin (m + 2)) = g 0 := by
          change Fin.snoc (α := fun _ => Fin D) g j (0 : Fin (m + 1)).castSucc = g 0
          simp
        have hl : Fin.snoc (α := fun _ => Fin D) g j (Fin.last (m + 1)) = j := by simp
        rw [h0, hl]
        by_cases hg0 : g 0 = ⟨0, hD⟩
        · rw [if_pos ⟨hg0, rfl⟩, if_pos hg0, Fin.prod_univ_castSucc]
          congr 1
          · refine Finset.prod_congr rfl fun r _ => ?_
            have h1 : Fin.snoc (α := fun _ => Fin D) g j r.castSucc.castSucc = g r.castSucc := by simp
            have h2 : Fin.snoc (α := fun _ => Fin D) g j r.castSucc.succ = g r.succ := by
              have hidx : r.castSucc.succ = r.succ.castSucc := Fin.ext (by simp)
              have hcongr := congrArg (Fin.snoc (α := fun _ => Fin D) g j) hidx
              rw [hcongr, Fin.snoc_castSucc]
            rw [h1, h2]
          · have h1 : Fin.snoc (α := fun _ => Fin D) g j (Fin.last m).castSucc = g (Fin.last m) := by simp
            have h2 : Fin.snoc (α := fun _ => Fin D) g j (Fin.last m).succ = j := by
              have hidx : ((Fin.last m).succ : Fin (m + 2)) = Fin.last (m + 1) := by ext; simp
              have hcongr := congrArg (Fin.snoc (α := fun _ => Fin D) g j) hidx
              exact hcongr.trans (by simp)
            rw [h1, h2]
        · rw [if_neg (fun h => hg0 h.1), if_neg hg0]
      · intro last _ hne
        rw [if_neg]; intro h; exact hne (by simpa using h.2)
      · intro h; exact absurd (Finset.mem_univ j) h
    have heIdx_symm : ∀ (g : Fin (m + 1) → Fin D) (last : Fin D),
        eIdx.symm (g, last) = Fin.snoc (α := fun _ => Fin D) g last := fun _ _ => rfl
    simp_rw [heIdx_symm]
    rw [hsum_last]
    have hsplit :
        (∑ i : Fin D,
          (∑ g : Fin (m + 1) → Fin D,
            if g 0 = ⟨0, hD⟩ ∧ g (Fin.last m) = i then
              ∏ r : Fin m, B.repr (B (g r.castSucc) * α r.castSucc) (g r.succ)
            else 0) * B.repr (B i * α (Fin.last m)) j) =
        ∑ g : Fin (m + 1) → Fin D,
          if g 0 = ⟨0, hD⟩ then
            (∏ r : Fin m, B.repr (B (g r.castSucc) * α r.castSucc) (g r.succ)) *
              B.repr (B (g (Fin.last m)) * α (Fin.last m)) j
          else 0 := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.sum_eq_single (g (Fin.last m))]
      · by_cases hg0 : g 0 = ⟨0, hD⟩
        · rw [if_pos ⟨hg0, rfl⟩, if_pos hg0]
        · rw [if_neg (fun h => hg0 h.1), if_neg hg0, zero_mul]
      · intro i _ hi
        rw [if_neg (fun h => hi h.2.symm), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact hsplit

/-- Helper evaluation for `field_descent`: matching the matrix-chain sum over `r`-bit indices
against `basis_repr_prod`. -/
private lemma field_descent_sum_bij {k K : Type} [Field k] [Field K] [Algebra k K]
    {D₁ r m : ℕ} (hD₁ : 1 ≤ D₁) (hD₁_le : D₁ ≤ 2 ^ r)
    (B : Module.Basis (Fin D₁) k K) (α : Fin m → K) :
    (∑ fb : Fin (m + 1) → Fin r → Bool,
      if hbd : (∀ t : Fin (m + 1), bitsToNat (fb t) < D₁) ∧
          bitsToNat (fb 0) = 0 ∧ bitsToNat (fb (Fin.last m)) = 0 then
        ∏ v : Fin m,
          B.repr (B ⟨bitsToNat (fb v.castSucc), hbd.1 v.castSucc⟩ * α v)
            ⟨bitsToNat (fb v.succ), hbd.1 v.succ⟩
      else 0) =
    ∑ idx : Fin (m + 1) → Fin D₁,
      if idx 0 = ⟨0, hD₁⟩ ∧ idx (Fin.last m) = ⟨0, hD₁⟩ then
        ∏ v : Fin m, B.repr (B (idx v.castSucc) * α v) (idx v.succ)
      else 0 := by
  let P : (Fin (m + 1) → Fin r → Bool) → Prop := fun fb =>
    (∀ t, bitsToNat (fb t) < D₁) ∧ bitsToNat (fb 0) = 0 ∧ bitsToNat (fb (Fin.last m)) = 0
  let Q : (Fin (m + 1) → Fin D₁) → Prop := fun idx =>
    idx 0 = ⟨0, hD₁⟩ ∧ idx (Fin.last m) = ⟨0, hD₁⟩
  have hlhs :
      (∑ fb : Fin (m + 1) → Fin r → Bool,
        if hbd : P fb then
          ∏ v : Fin m, B.repr (B ⟨bitsToNat (fb v.castSucc), hbd.1 v.castSucc⟩ * α v)
            ⟨bitsToNat (fb v.succ), hbd.1 v.succ⟩
        else 0) =
      ∑ fb ∈ Finset.univ.filter P,
        if hbd : P fb then
          ∏ v : Fin m, B.repr (B ⟨bitsToNat (fb v.castSucc), hbd.1 v.castSucc⟩ * α v)
            ⟨bitsToNat (fb v.succ), hbd.1 v.succ⟩
        else 0 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun fb _ hnot => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    exact dif_neg hnot
  have hrhs :
      (∑ idx : Fin (m + 1) → Fin D₁,
        if Q idx then ∏ v : Fin m, B.repr (B (idx v.castSucc) * α v) (idx v.succ) else 0) =
      ∑ idx ∈ Finset.univ.filter Q,
        ∏ v : Fin m, B.repr (B (idx v.castSucc) * α v) (idx v.succ) := by
    rw [Finset.sum_filter]
  rw [hlhs, hrhs]
  refine Finset.sum_bij (fun fb hfb =>
    fun t => ⟨bitsToNat (fb t), ((Finset.mem_filter.mp hfb).2).1 t⟩) ?_ ?_ ?_ ?_
  · intro fb hfb
    have h := (Finset.mem_filter.mp hfb).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q]
    exact ⟨Fin.ext h.2.1, Fin.ext h.2.2⟩
  · intro fb₁ _ fb₂ _ heq
    funext t
    exact bitsToNat_injective (congrArg Fin.val (congrFun heq t))
  · intro idx hidx
    have h := (Finset.mem_filter.mp hidx).2
    refine ⟨fun t => natToBits r (idx t).1, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]
      have hbt : ∀ t, bitsToNat (natToBits r (idx t).1) = (idx t).1 := fun t =>
        bitsToNat_natToBits (lt_of_lt_of_le (idx t).2 hD₁_le)
      refine ⟨fun t => by rw [hbt]; exact (idx t).2,
        by rw [hbt, h.1], by rw [hbt, h.2]⟩
    · funext t; apply Fin.ext
      exact bitsToNat_natToBits (lt_of_lt_of_le (idx t).2 hD₁_le)
  · intro fb hfb
    have h := (Finset.mem_filter.mp hfb).2
    rw [dif_pos h]

/-- Helper size arithmetic for `field_descent`. -/
private lemma field_descent_size_arith (D₁ r numV numE nExt : ℕ)
    (hD₁ : 1 ≤ D₁) (hpow_le : 2 ^ r ≤ 2 * D₁) (hr_le : r ≤ D₁)
    (deg : Fin numV → ℕ) (hdeg : ∀ v, deg v ≤ 3)
    (sz : Fin numV → ℕ)
    (hsz : ∀ v, sz v ≤ 35 * 2 ^ (deg v + r + r) + (deg v + r + r) + 10) :
    (8 * r + ∑ v : Fin numV, 3 * sz v) + (numE + (numV + 1) * r) + nExt ≤
      4000 * D₁ ^ 2 * ((numV + numE + nExt) + nExt + 1) := by
  have hDsq : D₁ ≤ D₁ ^ 2 := by nlinarith
  have h1le : 1 ≤ D₁ ^ 2 := by nlinarith
  have hvert : (∑ v : Fin numV, 3 * sz v) ≤ 3500 * D₁ ^ 2 * numV := by
    have h1 : ∀ v : Fin numV, 3 * sz v ≤ 3500 * D₁ ^ 2 := by
      intro v
      have hdv := hdeg v
      have hsv := hsz v
      have hpow_v : 2 ^ (deg v + r + r) ≤ 32 * D₁ ^ 2 := by
        have h2a : 2 ^ (deg v) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) hdv
        have h2r : 2 ^ r * 2 ^ r ≤ (2 * D₁) * (2 * D₁) := Nat.mul_le_mul hpow_le hpow_le
        calc 2 ^ (deg v + r + r)
            = 2 ^ deg v * (2 ^ r * 2 ^ r) := by rw [pow_add, pow_add, mul_assoc]
          _ ≤ 8 * ((2 * D₁) * (2 * D₁)) := Nat.mul_le_mul h2a h2r
          _ = 32 * D₁ ^ 2 := by ring
      calc 3 * sz v
          ≤ 3 * (35 * (32 * D₁ ^ 2) + (3 + D₁ + D₁) + 10) := by omega
        _ ≤ 3500 * D₁ ^ 2 := by nlinarith
    calc (∑ v : Fin numV, 3 * sz v)
        ≤ ∑ _v : Fin numV, 3500 * D₁ ^ 2 := Finset.sum_le_sum fun v _ => h1 v
      _ = 3500 * D₁ ^ 2 * numV := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_comm]
  have hmul_r : (numV + 1) * r ≤ (numV + 1) * D₁ := Nat.mul_le_mul_left _ hr_le
  nlinarith

/-- Field descent (Section 7.4): descending a trivalent `K`-network computing `algebraMap k K ∘ U`
to a trivalent `k`-network computing `U` multiplies volume by at most `C_desc * [K : k]^2`. -/
private lemma field_descent (k K : Type) [Field k] [Field K]
    [Algebra k K] [FiniteDimensional k K]
    (nExt : ℕ) (U : (Fin nExt → Bool) → k) :
    let D₁ : ℕ := Module.finrank k K
    netVol k U ≤
      4000 * D₁ ^ 2 * (netVol K (fun x => algebraMap k K (U x)) + nExt + 1) := by
  intro D₁
  obtain ⟨hD₁, B, hB0⟩ := exists_basis_zero_eq_one k K
  obtain ⟨N, hNtriv, hNeval, hNsize⟩ := netVol_exists_optimal (fun x => algebraMap k K (U x))
  set r : ℕ := Nat.clog 2 D₁
  have hD₁_le : D₁ ≤ 2 ^ r := Nat.le_pow_clog (by omega) D₁
  have hpow_le : 2 ^ r ≤ 2 * D₁ := by
    by_cases h1 : D₁ ≤ 1
    · have hD1 : D₁ = 1 := by omega
      simp [r, hD1]
    · have hlt : 2 ^ (r - 1) < D₁ := Nat.pow_pred_clog_lt_self (by omega) (by omega)
      have hrpos : 1 ≤ r := Nat.clog_pos (by omega) (by omega)
      have h2 : 2 ^ r = 2 * 2 ^ (r - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hrpos, pow_succ']
      omega
  have hr_le : r ≤ D₁ := by
    by_cases h1 : D₁ ≤ 1
    · have hD1 : D₁ = 1 := by omega
      simp [r, hD1]
    · have hlt : 2 ^ (r - 1) < D₁ := Nat.pow_pred_clog_lt_self (by omega) (by omega)
      have hlt2 : r - 1 < 2 ^ (r - 1) := Nat.lt_two_pow_self
      omega
  let vertTable (v : Fin N.numVerts) (arg : Fin (N.deg v + r + r) → Bool) : k :=
    let z : Fin (N.deg v) → Bool := fun p => arg ⟨p.1, by omega⟩
    let bPrev : Fin r → Bool := fun j => arg ⟨N.deg v + j.1, by omega⟩
    let bNext : Fin r → Bool := fun j => arg ⟨N.deg v + r + j.1, by omega⟩
    if h1 : bitsToNat bPrev < D₁ then
      if h2 : bitsToNat bNext < D₁ then
        B.repr (B ⟨bitsToNat bPrev, h1⟩ * N.table v z) ⟨bitsToNat bNext, h2⟩
      else 0
    else 0
  have hVT : ∀ v : Fin N.numVerts,
      ∃ Mv : TensorNet k (N.deg v + r + r),
        Mv.isTrivalent ∧ Mv.eval = vertTable v ∧
        Mv.size ≤ 35 * 2 ^ (N.deg v + r + r) + (N.deg v + r + r) + 10 :=
    fun v => tableTreeNet_exists (N.deg v + r + r) (vertTable v)
  let vertNet (v : Fin N.numVerts) : TensorNet k (N.deg v + r + r) := Classical.choose (hVT v)
  have hVN_triv : ∀ v, (vertNet v).isTrivalent := fun v => (Classical.choose_spec (hVT v)).1
  have hVN_eval : ∀ v, (vertNet v).eval = vertTable v := fun v => (Classical.choose_spec (hVT v)).2.1
  have hVN_size : ∀ v, (vertNet v).size ≤ 35 * 2 ^ (N.deg v + r + r) + (N.deg v + r + r) + 10 :=
    fun v => (Classical.choose_spec (hVT v)).2.2
  let IntVar := Fin N.numIntEdges ⊕ (Fin (N.numVerts + 1) × Fin r)
  let Mod := (Bool × Fin r) ⊕ Fin N.numVerts
  let arity : Mod → ℕ
    | Sum.inl _ => 1
    | Sum.inr v => N.deg v + r + r
  let modNet : ∀ m : Mod, TensorNet k (arity m)
    | Sum.inl _ => singleVertNet 1 (fun a => if a 0 = false then 1 else 0)
    | Sum.inr v => vertNet v
  let modWire : ∀ m : Mod, Fin (arity m) → IntVar ⊕ Fin nExt
    | Sum.inl (false, j), _ => Sum.inl (Sum.inr (0, j))
    | Sum.inl (true, j), _ => Sum.inl (Sum.inr (Fin.last N.numVerts, j))
    | Sum.inr v, q =>
      if hq1 : q.1 < N.deg v then
        match N.wire v ⟨q.1, hq1⟩ with
        | Sum.inl e => Sum.inl (Sum.inl e)
        | Sum.inr b => Sum.inr b
      else if hq2 : q.1 < N.deg v + r then
        Sum.inl (Sum.inr (v.castSucc, ⟨q.1 - N.deg v, by omega⟩))
      else
        Sum.inl (Sum.inr (v.succ, ⟨q.1 - (N.deg v + r), by
          have hq := q.2; dsimp only [arity] at hq; omega⟩))
  let M : AbstractModNet k nExt IntVar Mod :=
    { arity := arity
      net := modNet
      triv := fun m => by
        cases m with
        | inl _ => dsimp only [arity, modNet]; exact singleVertNet_isTrivalent (by omega) _
        | inr v => exact hVN_triv v
      wire := modWire }
  obtain ⟨Nout, hNout_triv, hNout_eval, hNout_size⟩ := M.compile_exists
  have hUeq : Nout.eval = U := by
    rw [hNout_eval]; funext x
    have hUx : U x = B.repr (N.eval x) ⟨0, hD₁⟩ := by
      have h1 : N.eval x = algebraMap k K (U x) := congrFun hNeval x
      rw [h1, Algebra.algebraMap_eq_smul_one, ← hB0, map_smul, B.repr_self]; simp
    rw [hUx]; unfold TensorNet.eval
    rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    unfold AbstractModNet.eval
    let eIV : (IntVar → Bool) ≃
        (Fin N.numIntEdges → Bool) × (Fin (N.numVerts + 1) → Fin r → Bool) :=
      { toFun := fun f => (fun e => f (Sum.inl e), fun t j => f (Sum.inr (t, j)))
        invFun := fun ⟨fe, fb⟩ w =>
          match w with
          | Sum.inl e => fe e
          | Sum.inr (t, j) => fb t j
        left_inv := fun f => by funext w; rcases w with e | ⟨t, j⟩ <;> rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [sum_equiv_arrow eIV, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun assign _ => ?_
    rw [basis_repr_prod hD₁ B hB0 N.numVerts
      (fun v => N.table v (fun p => Sum.elim assign x (N.wire v p))) ⟨0, hD₁⟩]
    rw [← field_descent_sum_bij hD₁ hD₁_le B]
    refine Finset.sum_congr rfl fun fb _ => ?_
    dsimp only [M]
    rw [Fintype.prod_sum_type, Fintype.prod_prod_type]
    have hpin :
        (∏ b : Bool, ∏ j : Fin r,
          (modNet (Sum.inl (b, j))).eval
            (fun p => Sum.elim (eIV.symm (assign, fb)) x (modWire (Sum.inl (b, j)) p))) =
        if bitsToNat (fb 0) = 0 ∧ bitsToNat (fb (Fin.last N.numVerts)) = 0 then 1 else 0 := by
      have hbool : ∀ b : Bool,
          (∏ j : Fin r,
            (modNet (Sum.inl (b, j))).eval
              (fun p => Sum.elim (eIV.symm (assign, fb)) x (modWire (Sum.inl (b, j)) p))) =
          if (∀ j : Fin r, fb (if b then Fin.last N.numVerts else 0) j = false) then 1 else 0 := by
        intro b
        have hf : ∀ j : Fin r,
            (modNet (Sum.inl (b, j))).eval
              (fun p => Sum.elim (eIV.symm (assign, fb)) x (modWire (Sum.inl (b, j)) p)) =
            if fb (if b then Fin.last N.numVerts else 0) j = false then 1 else 0 := by
          intro j; cases b <;> (dsimp only [arity, modNet, modWire]; exact singleVertNet_eval 1 _ _)
        simp_rw [hf]
        by_cases hall : ∀ j : Fin r, fb (if b then Fin.last N.numVerts else 0) j = false
        · rw [if_pos hall]; exact Finset.prod_eq_one fun j _ => if_pos (hall j)
        · rw [if_neg hall]; push Not at hall; obtain ⟨j, hj⟩ := hall
          exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
      rw [Fintype.prod_bool, hbool true, hbool false]
      simp only [↓reduceIte, Bool.false_eq_true]
      have h0iff : (∀ j : Fin r, fb 0 j = false) ↔ bitsToNat (fb 0) = 0 := by
        rw [bitsToNat_eq_zero_iff, funext_iff]
      have hliff : (∀ j : Fin r, fb (Fin.last N.numVerts) j = false) ↔
          bitsToNat (fb (Fin.last N.numVerts)) = 0 := by
        rw [bitsToNat_eq_zero_iff, funext_iff]
      simp only [h0iff, hliff]
      by_cases h0 : bitsToNat (fb 0) = 0 <;> by_cases hl : bitsToNat (fb (Fin.last N.numVerts)) = 0 <;>
        simp [h0, hl]
    have hver : ∀ v : Fin N.numVerts,
        (modNet (Sum.inr v)).eval
          (fun p => Sum.elim (eIV.symm (assign, fb)) x (modWire (Sum.inr v) p)) =
        if h1 : bitsToNat (fb v.castSucc) < D₁ then
          if h2 : bitsToNat (fb v.succ) < D₁ then
            B.repr (B ⟨bitsToNat (fb v.castSucc), h1⟩ *
              N.table v (fun p => Sum.elim assign x (N.wire v p)))
              ⟨bitsToNat (fb v.succ), h2⟩
          else 0
        else 0 := by
      intro v
      dsimp only [modNet]; rw [hVN_eval v]; dsimp only [vertTable]
      have hprev : (fun j : Fin r =>
          Sum.elim (eIV.symm (assign, fb)) x
            (modWire (Sum.inr v) ⟨N.deg v + j.1, by dsimp only [arity]; omega⟩)) = fb v.castSucc := by
        funext j; dsimp only [modWire]
        rw [dif_neg (by omega), dif_pos (by omega)]
        have hsub : N.deg v + j.1 - N.deg v = j.1 := by omega
        simp [eIV, hsub]
      have hnext : (fun j : Fin r =>
          Sum.elim (eIV.symm (assign, fb)) x
            (modWire (Sum.inr v) ⟨N.deg v + r + j.1, by dsimp only [arity]; omega⟩)) = fb v.succ := by
        funext j; dsimp only [modWire]
        rw [dif_neg (by omega), dif_neg (by omega)]
        have hsub : N.deg v + r + j.1 - (N.deg v + r) = j.1 := by omega
        simp [eIV, hsub]
      have hz : (fun p : Fin (N.deg v) =>
          Sum.elim (eIV.symm (assign, fb)) x
            (modWire (Sum.inr v) ⟨p.1, by dsimp only [arity]; omega⟩)) =
          (fun p : Fin (N.deg v) => Sum.elim assign x (N.wire v p)) := by
        funext p; dsimp only [modWire]; rw [dif_pos p.2]
        cases hw : N.wire v p <;> simp [eIV]
      rw [hprev, hnext, hz]
    rw [hpin]
    simp_rw [hver]
    by_cases hbd : (∀ t : Fin (N.numVerts + 1), bitsToNat (fb t) < D₁) ∧
        bitsToNat (fb 0) = 0 ∧ bitsToNat (fb (Fin.last N.numVerts)) = 0
    · rw [dif_pos hbd, if_pos hbd.2, one_mul]
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [dif_pos (hbd.1 v.castSucc), dif_pos (hbd.1 v.succ)]
    · rw [dif_neg hbd]
      by_cases hpin0 : bitsToNat (fb 0) = 0 ∧ bitsToNat (fb (Fin.last N.numVerts)) = 0
      · rw [if_pos hpin0, one_mul]
        have hex : ∃ t : Fin (N.numVerts + 1), ¬ (bitsToNat (fb t) < D₁) := by
          by_contra hall; push Not at hall; exact hbd ⟨hall, hpin0⟩
        obtain ⟨t, ht⟩ := hex
        cases t using Fin.cases with
        | zero => exfalso; apply ht; rw [hpin0.1]; exact hD₁
        | succ v =>
          refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
          by_cases h1 : bitsToNat (fb v.castSucc) < D₁
          · rw [dif_pos h1, dif_neg ht]
          · rw [dif_neg h1]
      · rw [if_neg hpin0, zero_mul]
  -- Size bound (delegated to clean arithmetic helper)
  have hvol : netVol k U ≤ Nout.size := netVol_le_of_exists Nout hNout_triv hUeq
  have hmod_le :
      (∑ m : Mod, ((M.net m).numVerts + (M.net m).numIntEdges + 3 * M.arity m)) ≤
      8 * r + ∑ v : Fin N.numVerts, 3 * (vertNet v).size := by
    dsimp only [M]
    rw [Fintype.sum_sum_type]
    have h1 : (∑ p : Bool × Fin r,
        ((modNet (Sum.inl p)).numVerts + (modNet (Sum.inl p)).numIntEdges + 3 * arity (Sum.inl p))) =
        8 * r := by
      have hc : ∀ p : Bool × Fin r,
          ((modNet (Sum.inl p)).numVerts + (modNet (Sum.inl p)).numIntEdges + 3 * arity (Sum.inl p)) = 4 :=
        fun _ => rfl
      simp_rw [hc, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      ring
    have h2 : (∑ v : Fin N.numVerts,
        ((modNet (Sum.inr v)).numVerts + (modNet (Sum.inr v)).numIntEdges + 3 * arity (Sum.inr v))) ≤
        ∑ v : Fin N.numVerts, 3 * (vertNet v).size := by
      refine Finset.sum_le_sum fun v _ => ?_
      dsimp only [modNet, arity]; unfold TensorNet.size; omega
    omega
  have hcardIV : Fintype.card IntVar = N.numIntEdges + (N.numVerts + 1) * r := by
    simp [IntVar]
  have harith := field_descent_size_arith D₁ r N.numVerts N.numIntEdges nExt
    hD₁ hpow_le hr_le N.deg hNtriv (fun v => (vertNet v).size) hVN_size
  have hNsz : N.numVerts + N.numIntEdges + nExt = netVol K (fun x => algebraMap k K (U x)) := hNsize
  rw [hNsz] at harith
  exact hvol.trans (hNout_size.trans (by rw [hcardIV]; omega))

/-! ## Section 4: Wide stable sorting and 1-to-1 chunk-routing bijection -/

/-- Trivalent `K`-network of size `≤ 2000 * (m + 1)` computing the strict `<` comparison
`bitsToNat a < bitsToNat b` on two `m`-bit vectors `a, b` packed into `Fin (2 * m)`. -/
private lemma ltChainNet_exists (K : Type) [Field K] (m : ℕ) :
    ∃ N : TensorNet K (2 * m),
      N.isTrivalent ∧
      (∀ x : Fin (2 * m) → Bool,
        N.eval x =
          if bitsToNat (fun i : Fin m => x ⟨i.1, by omega⟩) <
             bitsToNat (fun i : Fin m => x ⟨m + i.1, by omega⟩) then 1 else 0) ∧
      N.size ≤ 1900 * (m + 1) := by
  let stepFn : (Fin 4 → Bool) → K := fun y =>
    if y 3 = ((!y 0 && y 1) || ((y 0 == y 1) && y 2)) then 1 else 0
  obtain ⟨Snet, hStriv, hSeval, hSsize⟩ := tableTreeNet_exists 4 stepFn
  let IntVar := Fin (m + 1)
  let Mod := Bool ⊕ Fin m
  let arity : Mod → ℕ
    | Sum.inl _ => 1
    | Sum.inr _ => 4
  let modNet : ∀ u : Mod, TensorNet K (arity u)
    | Sum.inl false => singleVertNet 1 (fun y => if y 0 = false then 1 else 0)
    | Sum.inl true => singleVertNet 1 (fun y => if y 0 = true then 1 else 0)
    | Sum.inr _ => Snet
  let modWire : ∀ u : Mod, Fin (arity u) → IntVar ⊕ Fin (2 * m)
    | Sum.inl false, _ => Sum.inl 0
    | Sum.inl true, _ => Sum.inl (Fin.last m)
    | Sum.inr k, q =>
      if q.1 = 0 then Sum.inr ⟨k.1, by omega⟩
      else if q.1 = 1 then Sum.inr ⟨m + k.1, by omega⟩
      else if q.1 = 2 then Sum.inl k.castSucc
      else Sum.inl k.succ
  let M : AbstractModNet K (2 * m) IntVar Mod :=
    { arity := arity
      net := modNet
      triv := fun u => by
        rcases u with b | k
        · cases b <;> (dsimp only [arity, modNet]; exact singleVertNet_isTrivalent (by omega) _)
        · exact hStriv
      wire := modWire }
  obtain ⟨N, hNtriv, hNeval, hNsize⟩ := M.compile_exists
  refine ⟨N, hNtriv, ?_, ?_⟩
  · intro x
    rw [hNeval]
    unfold AbstractModNet.eval
    let a : Fin m → Bool := fun i => x ⟨i.1, by omega⟩
    let b : Fin m → Bool := fun i => x ⟨m + i.1, by omega⟩
    let prefLt (k : Fin (m + 1)) : Bool :=
      decide (bitsToNat (fun i : Fin k.1 => a ⟨i.1, by omega⟩) <
        bitsToNat (fun i : Fin k.1 => b ⟨i.1, by omega⟩))
    have hterm : ∀ c : Fin (m + 1) → Bool,
        (∏ u : Mod, (M.net u).eval (fun p => Sum.elim c x (M.wire u p))) =
        if c = prefLt ∧ prefLt (Fin.last m) = true then 1 else 0 := by
      intro c
      dsimp only [M]
      rw [Fintype.prod_sum_type, Fintype.prod_bool]
      have hfalse : (modNet (Sum.inl false)).eval
          (fun p => Sum.elim c x (modWire (Sum.inl false) p)) =
          if c 0 = false then 1 else 0 := by
        dsimp only [arity, modNet, modWire]; exact singleVertNet_eval 1 _ _
      have htrue : (modNet (Sum.inl true)).eval
          (fun p => Sum.elim c x (modWire (Sum.inl true) p)) =
          if c (Fin.last m) = true then 1 else 0 := by
        dsimp only [arity, modNet, modWire]; exact singleVertNet_eval 1 _ _
      have hsteps : (∏ k : Fin m, (modNet (Sum.inr k)).eval
          (fun p => Sum.elim c x (modWire (Sum.inr k) p))) =
          if ∀ k : Fin m, c k.succ = ((!a k && b k) || ((a k == b k) && c k.castSucc)) then 1 else 0 := by
        have hk : ∀ k : Fin m,
            (modNet (Sum.inr k)).eval (fun p => Sum.elim c x (modWire (Sum.inr k) p)) =
            if c k.succ = ((!a k && b k) || ((a k == b k) && c k.castSucc)) then 1 else 0 := by
          intro k
          dsimp only [arity, modNet, modWire]
          rw [hSeval]; dsimp only [stepFn]; simp [a, b]
        simp_rw [hk]
        by_cases hall : ∀ k : Fin m, c k.succ = ((!a k && b k) || ((a k == b k) && c k.castSucc))
        · rw [if_pos hall]; exact Finset.prod_eq_one fun k _ => if_pos (hall k)
        · rw [if_neg hall]; push Not at hall; obtain ⟨k, hk⟩ := hall
          exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)
      rw [htrue, hfalse, hsteps]
      have hiff : (c 0 = false ∧
          ∀ k : Fin m, c k.succ = ((!a k && b k) || ((a k == b k) && c k.castSucc))) ↔
          c = prefLt := by
        constructor
        · rintro ⟨hc0, hcs⟩
          funext k
          rcases k with ⟨k, hk⟩
          induction k with
          | zero =>
            have h0 : prefLt ⟨0, hk⟩ = false := by
              simp only [prefLt, bitsToNat, Fin.sum_univ_zero, lt_self_iff_false, decide_false]
            rw [h0]; exact hc0
          | succ k ih =>
            have hk' : k < m := by omega
            have hstep := hcs ⟨k, hk'⟩
            have hih := ih (by omega)
            have h1 : (⟨k + 1, hk⟩ : Fin (m + 1)) = (⟨k, hk'⟩ : Fin m).succ := rfl
            have h2 : (⟨k, by omega⟩ : Fin (m + 1)) = (⟨k, hk'⟩ : Fin m).castSucc := rfl
            rw [h1, hstep, ← h2, hih]
            dsimp only [prefLt]
            have hlt := bitsToNat_lt_step
              (fun i : Fin (k + 1) => a ⟨i.1, by omega⟩)
              (fun i : Fin (k + 1) => b ⟨i.1, by omega⟩)
            exact hlt.symm
        · rintro rfl
          refine ⟨?_, fun k => ?_⟩
          · change decide (bitsToNat (fun i : Fin 0 => a ⟨i.1, by omega⟩) <
              bitsToNat (fun i : Fin 0 => b ⟨i.1, by omega⟩)) = false
            simp [bitsToNat]
          dsimp only [prefLt]
          exact bitsToNat_lt_step
            (fun i : Fin (k.1 + 1) => a ⟨i.1, by omega⟩)
            (fun i : Fin (k.1 + 1) => b ⟨i.1, by omega⟩)
      by_cases hcond : c = prefLt ∧ prefLt (Fin.last m) = true
      · rw [if_pos hcond]
        have h0s := hiff.mpr hcond.1
        rw [if_pos (by rw [hcond.1]; exact hcond.2), if_pos h0s.1, if_pos h0s.2, mul_one, mul_one]
      · rw [if_neg hcond]
        by_cases hc : c = prefLt
        · have hne : prefLt (Fin.last m) ≠ true := fun ht => hcond ⟨hc, ht⟩
          rw [if_neg (by rw [hc]; exact hne)]; simp
        · have hnot : ¬ (c 0 = false ∧
              ∀ k : Fin m, c k.succ = ((!a k && b k) || ((a k == b k) && c k.castSucc))) :=
            fun h => hc (hiff.mp h)
          by_cases hc0 : c 0 = false
          · have hns : ¬ ∀ k : Fin m, c k.succ = ((!a k && b k) || ((a k == b k) && c k.castSucc)) :=
              fun hs => hnot ⟨hc0, hs⟩
            rw [if_neg hns, mul_zero]
          · rw [if_neg hc0]; simp
    simp_rw [hterm]
    by_cases hlt : bitsToNat a < bitsToNat b
    · have hp : prefLt (Fin.last m) = true := by simp [prefLt, hlt]
      rw [if_pos hlt]
      simp_rw [hp, and_true]
      rw [Finset.sum_ite_eq']
      simp
    · have hp : prefLt (Fin.last m) = false := by simp [prefLt, hlt]
      rw [if_neg hlt]
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [if_neg]; simp [hp]
  · have hmod : (∑ u : Mod, ((M.net u).numVerts + (M.net u).numIntEdges + 3 * M.arity u)) ≤
        8 + m * (3 * Snet.size) := by
      dsimp only [M]
      rw [Fintype.sum_sum_type, Fintype.sum_bool]
      have h1 : (modNet (Sum.inl true)).numVerts + (modNet (Sum.inl true)).numIntEdges +
          3 * arity (Sum.inl true) = 4 := rfl
      have h2 : (modNet (Sum.inl false)).numVerts + (modNet (Sum.inl false)).numIntEdges +
          3 * arity (Sum.inl false) = 4 := rfl
      have h3 : (∑ k : Fin m,
          ((modNet (Sum.inr k)).numVerts + (modNet (Sum.inr k)).numIntEdges + 3 * arity (Sum.inr k))) ≤
          m * (3 * Snet.size) := by
        have hle : ∀ k : Fin m,
            ((modNet (Sum.inr k)).numVerts + (modNet (Sum.inr k)).numIntEdges + 3 * arity (Sum.inr k)) ≤
            3 * Snet.size := by
          intro k; dsimp only [modNet, arity]; unfold TensorNet.size; omega
        calc (∑ k : Fin m, _) ≤ ∑ _k : Fin m, 3 * Snet.size := Finset.sum_le_sum fun k _ => hle k
          _ = m * (3 * Snet.size) := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      omega
    have hSbd : Snet.size ≤ 600 := by
      calc Snet.size ≤ 35 * 2 ^ 4 + 4 + 10 := hSsize
        _ = 574 := by norm_num
        _ ≤ 600 := by omega
    have hIV : Fintype.card IntVar = m + 1 := by simp [IntVar]
    have hmul : m * (3 * Snet.size) ≤ m * 1800 := Nat.mul_le_mul_left m (by omega)
    calc N.size
        ≤ (∑ u : Mod, ((M.net u).numVerts + (M.net u).numIntEdges + 3 * M.arity u)) +
            Fintype.card IntVar + 2 * m := hNsize
      _ ≤ (8 + m * 1800) + (m + 1) + 2 * m := by omega
      _ ≤ 1900 * (m + 1) := by omega

/-- Two strictly monotone maps `Fin N → ℕ` with the same image are equal. -/
private lemma strictMono_eq_of_image_eq {N : ℕ} {α β : Fin N → ℕ}
    (hα : StrictMono α) (hβ : StrictMono β)
    (him : Finset.univ.image α = Finset.univ.image β) : α = β := by
  by_contra hne
  have hex : ∃ k : ℕ, ∃ hk : k < N, α ⟨k, hk⟩ ≠ β ⟨k, hk⟩ := by
    by_contra hall; push Not at hall
    exact hne (funext fun i => hall i.1 i.2)
  set k := Nat.find hex
  have hk_spec : ∃ hk : k < N, α ⟨k, hk⟩ ≠ β ⟨k, hk⟩ := Nat.find_spec hex
  obtain ⟨hkN, hkne⟩ := hk_spec
  have hprev : ∀ j : Fin N, j.1 < k → α j = β j := by
    intro j hj
    by_contra hne'
    have := Nat.find_min hex hj
    exact this ⟨j.2, hne'⟩
  have hmemA : α ⟨k, hkN⟩ ∈ Finset.univ.image β := by
    rw [← him]; exact Finset.mem_image_of_mem α (Finset.mem_univ _)
  have hmemB : β ⟨k, hkN⟩ ∈ Finset.univ.image α := by
    rw [him]; exact Finset.mem_image_of_mem β (Finset.mem_univ _)
  rcases lt_or_gt_of_ne hkne with hlt | hgt
  · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmemA
    by_cases hjk : j.1 < k
    · have heq := hprev j hjk
      have h1 : α j < α ⟨k, hkN⟩ := hα (show j < ⟨k, hkN⟩ from hjk)
      rw [heq, hj] at h1; exact lt_irrefl _ h1
    · have hle : (⟨k, hkN⟩ : Fin N) ≤ j := Fin.le_def.mpr (by dsimp only; omega)
      have h1 : β ⟨k, hkN⟩ ≤ β j := hβ.monotone hle
      rw [hj] at h1; omega
  · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmemB
    by_cases hjk : j.1 < k
    · have heq := hprev j hjk
      have h1 : β j < β ⟨k, hkN⟩ := hβ (show j < ⟨k, hkN⟩ from hjk)
      rw [← heq, hj] at h1; exact lt_irrefl _ h1
    · have hle : (⟨k, hkN⟩ : Fin N) ≤ j := Fin.le_def.mpr (by dsimp only; omega)
      have h1 : α ⟨k, hkN⟩ ≤ α j := hα.monotone hle
      rw [hj] at h1; omega

/-- Two monotone maps `Fin N → ℕ` that are permutations of each other are equal. -/
private lemma monotone_eq_of_perm {N : ℕ} {α β : Fin N → ℕ}
    (hα : Monotone α) (hβ : Monotone β)
    (σ : Fin N ≃ Fin N) (hperm : ∀ i, β i = α (σ i)) : α = β := by
  by_contra hne
  have hex : ∃ k : Fin N, α k ≠ β k := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨k, hkne⟩ := hex
  have hcard_eq : ∀ t : ℕ,
      (Finset.univ.filter fun i : Fin N => α i ≤ t).card =
      (Finset.univ.filter fun i : Fin N => β i ≤ t).card := by
    intro t
    refine Finset.card_bij (fun i _ => σ.symm i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [hperm, Equiv.apply_symm_apply]; exact hi
    · intro a _ b _ h; exact σ.symm.injective h
    · intro j hj
      refine ⟨σ j, ?_, σ.symm_apply_apply j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rwa [← hperm]
  have hle_fin : ∀ (m : ℕ) (hm : m ≤ N),
      (Finset.univ.filter fun i : Fin N => i.1 < m).card = m := by
    intro m hm
    have hbij : (Finset.univ.filter fun i : Fin N => i.1 < m).card = (Finset.range m).card := by
      refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_range.mpr hi
      · intro a _ b _ h; exact Fin.ext h
      · intro n hn
        have hn' : n < m := Finset.mem_range.mp hn
        exact ⟨⟨n, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hn', rfl⟩
    rw [hbij, Finset.card_range]
  rcases lt_or_gt_of_ne hkne with hlt | hgt
  · have hge : k.1 + 1 ≤ (Finset.univ.filter fun i : Fin N => α i ≤ α k).card := by
      have hsub : (Finset.univ.filter fun i : Fin N => i.1 < k.1 + 1) ⊆
          (Finset.univ.filter fun i : Fin N => α i ≤ α k) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hα (Fin.le_def.mpr (by omega))
      rw [← hle_fin (k.1 + 1) (by omega)]; exact Finset.card_le_card hsub
    have hle : (Finset.univ.filter fun i : Fin N => β i ≤ α k).card ≤ k.1 := by
      have hsub : (Finset.univ.filter fun i : Fin N => β i ≤ α k) ⊆
          (Finset.univ.filter fun i : Fin N => i.1 < k.1) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        by_contra hge'
        have h1 : β k ≤ β i := hβ (Fin.le_def.mpr (by omega))
        omega
      rw [← hle_fin k.1 (by omega)]; exact Finset.card_le_card hsub
    have := hcard_eq (α k); omega
  · have hge : k.1 + 1 ≤ (Finset.univ.filter fun i : Fin N => β i ≤ β k).card := by
      have hsub : (Finset.univ.filter fun i : Fin N => i.1 < k.1 + 1) ⊆
          (Finset.univ.filter fun i : Fin N => β i ≤ β k) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hβ (Fin.le_def.mpr (by omega))
      rw [← hle_fin (k.1 + 1) (by omega)]; exact Finset.card_le_card hsub
    have hle : (Finset.univ.filter fun i : Fin N => α i ≤ β k).card ≤ k.1 := by
      have hsub : (Finset.univ.filter fun i : Fin N => α i ≤ β k) ⊆
          (Finset.univ.filter fun i : Fin N => i.1 < k.1) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        by_contra hge'
        have h1 : α k ≤ α i := hα (Fin.le_def.mpr (by omega))
        omega
      rw [← hle_fin k.1 (by omega)]; exact Finset.card_le_card hsub
    have := hcard_eq (β k); omega

/-- Uniqueness of the stable-sorting permutation `π` for any key function `key : Fin N → ℕ`. -/
private lemma stable_sort_perm_unique {N : ℕ} (key : Fin N → ℕ)
    (π₁ π₂ : Fin N ≃ Fin N)
    (h1 : ∀ i j : Fin N, i < j →
      key (π₁ i) < key (π₁ j) ∨ (key (π₁ i) = key (π₁ j) ∧ π₁ i < π₁ j))
    (h2 : ∀ i j : Fin N, i < j →
      key (π₂ i) < key (π₂ j) ∨ (key (π₂ i) = key (π₂ j) ∧ π₂ i < π₂ j)) :
    π₁ = π₂ := by
  let enc (i : Fin N) : ℕ := key i * N + i.1
  have henc_inj : Function.Injective enc := by
    intro a b hab
    have ha := a.2; have hb := b.2
    have hmod : a.1 = b.1 := by
      have h1' : (key a * N + a.1) % N = a.1 := by
        rw [Nat.mul_add_mod_of_lt ha]
      have h2' : (key b * N + b.1) % N = b.1 := by
        rw [Nat.mul_add_mod_of_lt hb]
      rw [← h1', ← h2']; exact congrArg (· % N) hab
    exact Fin.ext hmod
  have hsm1 : StrictMono (enc ∘ π₁) := by
    intro i j hij
    dsimp only [Function.comp_apply, enc]
    rcases h1 i j hij with hlt | ⟨heq, hlt⟩
    · have hle : key (π₁ i) + 1 ≤ key (π₁ j) := hlt
      have hmul : (key (π₁ i) + 1) * N ≤ key (π₁ j) * N := Nat.mul_le_mul_right N hle
      have hltN : (π₁ i).1 < N := (π₁ i).2
      rw [add_mul, one_mul] at hmul; omega
    · rw [heq]; have : (π₁ i).1 < (π₁ j).1 := hlt; omega
  have hsm2 : StrictMono (enc ∘ π₂) := by
    intro i j hij
    dsimp only [Function.comp_apply, enc]
    rcases h2 i j hij with hlt | ⟨heq, hlt⟩
    · have hle : key (π₂ i) + 1 ≤ key (π₂ j) := hlt
      have hmul : (key (π₂ i) + 1) * N ≤ key (π₂ j) * N := Nat.mul_le_mul_right N hle
      have hltN : (π₂ i).1 < N := (π₂ i).2
      rw [add_mul, one_mul] at hmul; omega
    · rw [heq]; have : (π₂ i).1 < (π₂ j).1 := hlt; omega
  have him : Finset.univ.image (enc ∘ π₁) = Finset.univ.image (enc ∘ π₂) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨π₂.symm (π₁ i), by simp⟩
    · rintro ⟨i, rfl⟩; exact ⟨π₁.symm (π₂ i), by simp⟩
  have heq_comp := strictMono_eq_of_image_eq hsm1 hsm2 him
  ext i
  exact congrArg Fin.val (henc_inj (congrFun heq_comp i))

/-- Existence of a canonical stable-sorting permutation for any `key : Fin N → ℕ`. -/
private lemma exists_stable_sort_perm {N : ℕ} (key : Fin N → ℕ) :
    ∃ π : Fin N ≃ Fin N,
      ∀ i j : Fin N, i < j →
        key (π i) < key (π j) ∨ (key (π i) = key (π j) ∧ π i < π j) := by
  let enc (i : Fin N) : ℕ := key i * N + i.1
  have henc_inj : Function.Injective enc := by
    intro a b hab
    have h1' : (key a * N + a.1) % N = a.1 := Nat.mul_add_mod_of_lt a.2
    have h2' : (key b * N + b.1) % N = b.1 := Nat.mul_add_mod_of_lt b.2
    exact Fin.ext (by rw [← h1', ← h2']; exact congrArg (· % N) hab)
  let S : Finset ℕ := Finset.univ.image enc
  have hScard : S.card = N := by
    rw [Finset.card_image_of_injective _ henc_inj, Finset.card_univ, Fintype.card_fin]
  let eS : Fin N ≃o S := S.orderIsoOfFin hScard
  have hmem : ∀ k : Fin N, ∃ i : Fin N, enc i = (eS k).1 := fun k => by
    have h := (eS k).2
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    exact ⟨i, hi⟩
  let toF : Fin N → Fin N := fun k => Classical.choose (hmem k)
  have htoF : ∀ k : Fin N, enc (toF k) = (eS k).1 := fun k => Classical.choose_spec (hmem k)
  have hinj : Function.Injective toF := by
    intro a b hab
    have h1 : (eS a).1 = (eS b).1 := by rw [← htoF a, ← htoF b, hab]
    exact eS.injective (Subtype.ext h1)
  have hbij : Function.Bijective toF := Finite.injective_iff_bijective.mp hinj
  let π : Fin N ≃ Fin N := Equiv.ofBijective toF hbij
  refine ⟨π, fun i j hij => ?_⟩
  have hlt : enc (π i) < enc (π j) := by
    change enc (toF i) < enc (toF j)
    rw [htoF i, htoF j]
    exact eS.strictMono hij
  dsimp only [enc] at hlt
  have hiN : (π i).1 < N := (π i).2
  have hjN : (π j).1 < N := (π j).2
  by_cases hk : key (π i) < key (π j)
  · exact Or.inl hk
  · by_cases heq : key (π i) = key (π j)
    · exact Or.inr ⟨heq, by rw [heq] at hlt; exact Fin.lt_def.mpr (by omega)⟩
    · exfalso
      have hge : key (π j) + 1 ≤ key (π i) := by omega
      have hmul : (key (π j) + 1) * N ≤ key (π i) * N := Nat.mul_le_mul_right N hge
      rw [add_mul, one_mul] at hmul; omega

/-- Reduction of `Sort(h, lkey, v)` to `Tag(h, lkey + v)` plus adjacent `(h + lkey)`-bit scans:
`netVol K (sortFun K h lkey v) ≤ 3 * netVol K (tagFun K h (lkey + v)) + 6000 * 2^h * (h + lkey + v + 1)`. -/
private lemma sortFun_le_tagFun (K : Type) [Field K] (h lkey v : ℕ) :
    netVol K (sortFun K h lkey v) ≤
      3 * netVol K (tagFun K h (lkey + v)) + 6000 * 2 ^ h * (h + lkey + v + 1) := by
  let N := 2 ^ h
  have hNpos : 1 ≤ N := Nat.one_le_two_pow
  obtain ⟨Ntag, hTtriv, hTeval, hTsize⟩ := netVol_exists_optimal (tagFun K h (lkey + v))
  obtain ⟨Nlt, hLtriv, hLeval, hLsize⟩ := ltChainNet_exists K (h + lkey)
  let nExt := N * (2 * (lkey + v))
  let IntVar := Fin N × Fin h
  let Mod := Unit ⊕ Fin (N - 1)
  let arity : Mod → ℕ
    | Sum.inl () => N * (h + 2 * (lkey + v))
    | Sum.inr _ => 2 * (h + lkey)
  let modNet : ∀ m : Mod, TensorNet K (arity m)
    | Sum.inl () => Ntag
    | Sum.inr _ => Nlt
  let modWire : ∀ m : Mod, Fin (arity m) → IntVar ⊕ Fin nExt
    | Sum.inl (), q =>
      let idx := finProdFinEquiv.symm q
      let i : Fin N := idx.1
      let pos : Fin (h + 2 * (lkey + v)) := idx.2
      if hp1 : pos.1 < h then
        Sum.inl (i, ⟨pos.1, hp1⟩)
      else if hp2 : pos.1 < h + (lkey + v) then
        -- srcPay i := outRec i
        Sum.inr (finProdFinEquiv (i, ⟨lkey + v + (pos.1 - h), by omega⟩))
      else
        -- dstPay i := inRec i
        Sum.inr (finProdFinEquiv (i, ⟨pos.1 - (h + (lkey + v)), by omega⟩))
    | Sum.inr j, q =>
      let j0 : Fin N := ⟨j.1, by omega⟩
      let j1 : Fin N := ⟨j.1 + 1, by omega⟩
      if hq1 : q.1 < h then
        Sum.inl (j0, ⟨q.1, hq1⟩)
      else if hq2 : q.1 < h + lkey then
        Sum.inr (finProdFinEquiv (j0, ⟨lkey + v + (q.1 - h), by omega⟩))
      else if hq3 : q.1 < 2 * h + lkey then
        Sum.inl (j1, ⟨q.1 - (h + lkey), by omega⟩)
      else
        Sum.inr (finProdFinEquiv (j1, ⟨lkey + v + (q.1 - (2 * h + lkey)), by
          have hq := q.2; dsimp only [arity] at hq; omega⟩))
  let M : AbstractModNet K nExt IntVar Mod :=
    { arity := arity
      net := modNet
      triv := fun m => by cases m with | inl _ => exact hTtriv | inr _ => exact hLtriv
      wire := modWire }
  obtain ⟨Nout, hOtriv, hOeval, hOsize⟩ := M.compile_exists
  have heval_eq : Nout.eval = sortFun K h lkey v := by
    rw [hOeval]; funext input
    unfold AbstractModNet.eval sortFun
    dsimp only
    let inRec (i : Fin N) (b : Fin (lkey + v)) : Bool :=
      input (finProdFinEquiv (i, ⟨b.1, by omega⟩))
    let outRec (i : Fin N) (b : Fin (lkey + v)) : Bool :=
      input (finProdFinEquiv (i, ⟨lkey + v + b.1, by omega⟩))
    let outKey (i : Fin N) : ℕ :=
      bitsToNat (fun b : Fin lkey => outRec i ⟨b.1, by omega⟩)
    let eG : (IntVar → Bool) ≃ (Fin N → Fin h → Bool) := Equiv.curry _ _ _
    rw [sum_equiv_arrow eG]
    have hterm : ∀ g : Fin N → Fin h → Bool,
        (∏ m : Mod, (M.net m).eval (fun p => Sum.elim (eG.symm g) input (M.wire m p))) =
        let tag (j : Fin N) : Fin N := ⟨bitsToNat (g j), bitsToNat_lt _⟩
        if (Function.Bijective tag ∧ ∀ j : Fin N, inRec (tag j) = outRec j) ∧
           (∀ j : Fin (N - 1),
             outKey ⟨j.1, by omega⟩ < outKey ⟨j.1 + 1, by omega⟩ ∨
             (outKey ⟨j.1, by omega⟩ = outKey ⟨j.1 + 1, by omega⟩ ∧
               bitsToNat (g ⟨j.1, by omega⟩) < bitsToNat (g ⟨j.1 + 1, by omega⟩)))
        then 1 else 0 := by
      intro g
      dsimp only [M]
      rw [Fintype.prod_sum_type, Fintype.prod_unique]
      have htag : (modNet (Sum.inl ())).eval
          (fun p => Sum.elim (eG.symm g) input (modWire (Sum.inl ()) p)) =
          if Function.Bijective (fun j : Fin N => (⟨bitsToNat (g j), bitsToNat_lt _⟩ : Fin N)) ∧
             ∀ j : Fin N, inRec ⟨bitsToNat (g j), bitsToNat_lt _⟩ = outRec j
          then 1 else 0 := by
        dsimp only [modNet]
        rw [hTeval]; unfold tagFun; dsimp only
        have h1 : ∀ i : Fin N,
            (fun b : Fin h => Sum.elim (eG.symm g) input
              (modWire (Sum.inl ()) (finProdFinEquiv (i, (⟨b.1, by omega⟩ : Fin (h + 2 * (lkey + v))))))) = g i := by
          intro i; funext b
          simp only [modWire, Equiv.symm_apply_apply, b.2, ↓reduceDIte]
          rfl
        have h2 : ∀ i : Fin N,
            (fun b : Fin (lkey + v) => Sum.elim (eG.symm g) input
              (modWire (Sum.inl ()) (finProdFinEquiv (i, (⟨h + b.1, by omega⟩ : Fin (h + 2 * (lkey + v))))))) = outRec i := by
          intro i; funext b
          have h1' : ¬ (h + b.1 < h) := by omega
          have h2' : h + b.1 < h + (lkey + v) := by omega
          simp only [modWire, Equiv.symm_apply_apply, h1', h2', ↓reduceDIte, Sum.elim_inr]
          simp [outRec]
        have h3 : ∀ i : Fin N,
            (fun b : Fin (lkey + v) => Sum.elim (eG.symm g) input
              (modWire (Sum.inl ()) (finProdFinEquiv (i, (⟨h + (lkey + v) + b.1, by omega⟩ : Fin (h + 2 * (lkey + v))))))) = inRec i := by
          intro i; funext b
          have h1' : ¬ (h + (lkey + v) + b.1 < h) := by omega
          have h2' : ¬ (h + (lkey + v) + b.1 < h + (lkey + v)) := by omega
          simp only [modWire, Equiv.symm_apply_apply, h1', h2', ↓reduceDIte, Sum.elim_inr]
          simp [inRec]
        simp only [h1, h2, h3]
        rfl
      have hcmp : (∏ j : Fin (N - 1), (modNet (Sum.inr j)).eval
          (fun p => Sum.elim (eG.symm g) input (modWire (Sum.inr j) p))) =
          if ∀ j : Fin (N - 1),
            outKey ⟨j.1, by omega⟩ < outKey ⟨j.1 + 1, by omega⟩ ∨
            (outKey ⟨j.1, by omega⟩ = outKey ⟨j.1 + 1, by omega⟩ ∧
              bitsToNat (g ⟨j.1, by omega⟩) < bitsToNat (g ⟨j.1 + 1, by omega⟩))
          then 1 else 0 := by
        have hj : ∀ j : Fin (N - 1),
            (modNet (Sum.inr j)).eval
              (fun p => Sum.elim (eG.symm g) input (modWire (Sum.inr j) p)) =
            if outKey ⟨j.1, by omega⟩ < outKey ⟨j.1 + 1, by omega⟩ ∨
               (outKey ⟨j.1, by omega⟩ = outKey ⟨j.1 + 1, by omega⟩ ∧
                 bitsToNat (g ⟨j.1, by omega⟩) < bitsToNat (g ⟨j.1 + 1, by omega⟩))
            then 1 else 0 := by
          intro j
          dsimp only [modNet]
          rw [hLeval]
          have hleft : (fun q : Fin (h + lkey) => Sum.elim (eG.symm g) input
              (modWire (Sum.inr j) ⟨q.1, by dsimp only [arity]; omega⟩)) =
              Fin.append (g ⟨j.1, by omega⟩)
                (fun b : Fin lkey => outRec ⟨j.1, by omega⟩ ⟨b.1, by omega⟩) := by
            funext q
            refine Fin.addCases (fun a => ?_) (fun b => ?_) q
            · dsimp only [modWire]
              rw [Fin.append_left]
              simp only [Fin.val_castAdd, a.2, ↓reduceDIte]; rfl
            · dsimp only [modWire]
              rw [Fin.append_right]
              simp only [Fin.val_natAdd]
              rw [dif_neg (by omega), dif_pos (by omega)]
              simp [outRec]
          have hright : (fun q : Fin (h + lkey) => Sum.elim (eG.symm g) input
              (modWire (Sum.inr j) ⟨h + lkey + q.1, by dsimp only [arity]; omega⟩)) =
              Fin.append (g ⟨j.1 + 1, by omega⟩)
                (fun b : Fin lkey => outRec ⟨j.1 + 1, by omega⟩ ⟨b.1, by omega⟩) := by
            funext q
            refine Fin.addCases (fun a => ?_) (fun b => ?_) q
            · dsimp only [modWire]
              rw [Fin.append_left]
              simp only [Fin.val_castAdd]
              rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
              have hsub : h + lkey + a.1 - (h + lkey) = a.1 := by omega
              simp only [Sum.elim_inl, hsub]
              rfl
            · dsimp only [modWire]
              rw [Fin.append_right]
              simp only [Fin.val_natAdd]
              rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
              have hsub : h + lkey + (h + b.1) - (2 * h + lkey) = b.1 := by omega
              simp [outRec, hsub]
          simp only [hleft, hright, bitsToNat_append_lt_iff]
          rfl
        simp_rw [hj]
        by_cases hall : ∀ j : Fin (N - 1),
            outKey ⟨j.1, by omega⟩ < outKey ⟨j.1 + 1, by omega⟩ ∨
            (outKey ⟨j.1, by omega⟩ = outKey ⟨j.1 + 1, by omega⟩ ∧
              bitsToNat (g ⟨j.1, by omega⟩) < bitsToNat (g ⟨j.1 + 1, by omega⟩))
        · rw [if_pos hall]; exact Finset.prod_eq_one fun j _ => if_pos (hall j)
        · rw [if_neg hall]
          obtain ⟨j, hj'⟩ := not_forall.mp hall
          exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj')
      rw [htag, hcmp]
      split_ifs <;> simp_all
    simp_rw [hterm]
    -- Helper: adjacent lex-increase implies all-pairs lex-increase
    have hadj_iff : ∀ (tag : Fin N → Fin N),
        (∀ j : Fin (N - 1),
          outKey ⟨j.1, by omega⟩ < outKey ⟨j.1 + 1, by omega⟩ ∨
          (outKey ⟨j.1, by omega⟩ = outKey ⟨j.1 + 1, by omega⟩ ∧
            (tag ⟨j.1, by omega⟩).1 < (tag ⟨j.1 + 1, by omega⟩).1)) ↔
        (∀ i j : Fin N, i < j →
          outKey i < outKey j ∨ (outKey i = outKey j ∧ tag i < tag j)) := by
      intro tag
      constructor
      · intro hadj i j hij
        have hstep : ∀ d : ℕ, ∀ (a : ℕ) (ha : a + d + 1 < N),
            outKey ⟨a, by omega⟩ < outKey ⟨a + d + 1, ha⟩ ∨
            (outKey ⟨a, by omega⟩ = outKey ⟨a + d + 1, ha⟩ ∧
              (tag ⟨a, by omega⟩).1 < (tag ⟨a + d + 1, ha⟩).1) := by
          intro d
          induction d with
          | zero => intro a ha; exact hadj ⟨a, by omega⟩
          | succ d ih =>
            intro a ha
            have h1 := ih a (by omega)
            have h2 := hadj ⟨a + d + 1, by omega⟩
            dsimp only at h2
            have hfin : (⟨a + d + 1 + 1, by omega⟩ : Fin N) = ⟨a + (d + 1) + 1, ha⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hfin] at h2
            rcases h1 with h1 | ⟨he1, h1'⟩ <;> rcases h2 with h2 | ⟨he2, h2'⟩
            · exact Or.inl (lt_trans h1 h2)
            · exact Or.inl (by rw [← he2]; exact h1)
            · exact Or.inl (by rw [he1]; exact h2)
            · exact Or.inr ⟨he1.trans he2, lt_trans h1' h2'⟩
        have hd : i.1 + (j.1 - i.1 - 1) + 1 = j.1 := by have : i.1 < j.1 := hij; omega
        have hres := hstep (j.1 - i.1 - 1) i.1 (by rw [hd]; exact j.2)
        have hi_eq : (⟨i.1, by omega⟩ : Fin N) = i := Fin.ext rfl
        have hj_eq : (⟨i.1 + (j.1 - i.1 - 1) + 1, by rw [hd]; exact j.2⟩ : Fin N) = j := Fin.ext hd
        rw [hi_eq, hj_eq] at hres
        exact hres
      · intro hall j
        exact hall ⟨j.1, by omega⟩ ⟨j.1 + 1, by omega⟩ (Fin.lt_def.mpr (by simp))
    by_cases hex : ∃ π : Fin N ≃ Fin N,
        (∀ i, outRec i = inRec (π i)) ∧
        (∀ i j : Fin N, i < j →
          outKey i < outKey j ∨ (outKey i = outKey j ∧ π i < π j))
    · rw [if_pos hex]
      obtain ⟨π₀, hπ₀_rec, hπ₀_ord⟩ := hex
      let g₀ : Fin N → Fin h → Bool := fun j => natToBits h (π₀ j).1
      rw [Finset.sum_eq_single g₀]
      · have htag0 : (fun j : Fin N => (⟨bitsToNat (g₀ j), bitsToNat_lt _⟩ : Fin N)) = π₀ := by
          funext j; apply Fin.ext; exact bitsToNat_natToBits (π₀ j).2
        rw [if_pos]
        refine ⟨⟨by rw [htag0]; exact π₀.bijective, fun j => by
          have : (⟨bitsToNat (g₀ j), bitsToNat_lt _⟩ : Fin N) = π₀ j := congrFun htag0 j
          rw [this, ← hπ₀_rec j]⟩, ?_⟩
        have hord := (hadj_iff π₀).mpr hπ₀_ord
        intro j
        have h1 : bitsToNat (g₀ ⟨j.1, by omega⟩) = (π₀ ⟨j.1, by omega⟩).1 :=
          bitsToNat_natToBits (π₀ ⟨j.1, by omega⟩).2
        have h2 : bitsToNat (g₀ ⟨j.1 + 1, by omega⟩) = (π₀ ⟨j.1 + 1, by omega⟩).1 :=
          bitsToNat_natToBits (π₀ ⟨j.1 + 1, by omega⟩).2
        rw [h1, h2]; exact hord j
      · intro g _ hne
        rw [if_neg]
        rintro ⟨⟨hbij, hrec⟩, hadj⟩
        let π : Fin N ≃ Fin N :=
          Equiv.ofBijective (fun j : Fin N => (⟨bitsToNat (g j), bitsToNat_lt _⟩ : Fin N)) hbij
        have hπ_ord : ∀ i j : Fin N, i < j →
            outKey i < outKey j ∨ (outKey i = outKey j ∧ π i < π j) :=
          (hadj_iff π).mp hadj
        let inKey (i : Fin N) : ℕ := bitsToNat (fun b : Fin lkey => inRec i ⟨b.1, by omega⟩)
        have hkey1 : ∀ i, outKey i = inKey (π₀ i) := fun i => by
          dsimp only [outKey, inKey]; congr 1; funext b; exact congrFun (hπ₀_rec i) _
        have hkey2 : ∀ i, outKey i = inKey (π i) := fun i => by
          dsimp only [outKey, inKey]; congr 1; funext b; exact (congrFun (hrec i) _).symm
        have hπeq : π = π₀ := stable_sort_perm_unique inKey π π₀
          (fun i j hij => by simpa [← hkey2] using hπ_ord i j hij)
          (fun i j hij => by simpa [← hkey1] using hπ₀_ord i j hij)
        apply hne; funext j
        have hval : bitsToNat (g j) = (π₀ j).1 := by
          have := congrArg Fin.val (congrFun (congrArg DFunLike.coe hπeq) j)
          exact this
        rw [← natToBits_bitsToNat (g j), hval]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hex]
      refine Finset.sum_eq_zero fun g _ => ?_
      rw [if_neg]
      rintro ⟨⟨hbij, hrec⟩, hadj⟩
      let π : Fin N ≃ Fin N :=
        Equiv.ofBijective (fun j : Fin N => (⟨bitsToNat (g j), bitsToNat_lt _⟩ : Fin N)) hbij
      exact hex ⟨π, fun i => (hrec i).symm, (hadj_iff π).mp hadj⟩
  -- Size bound
  have hvol : netVol K (sortFun K h lkey v) ≤ Nout.size :=
    netVol_le_of_exists Nout hOtriv heval_eq
  have hmod : (∑ m : Mod, ((M.net m).numVerts + (M.net m).numIntEdges + 3 * M.arity m)) ≤
      3 * Ntag.size + N * (3 * Nlt.size) := by
    dsimp only [M]
    rw [Fintype.sum_sum_type, Fintype.sum_unique]
    have h1 : Ntag.numVerts + Ntag.numIntEdges + 3 * arity (Sum.inl ()) ≤ 3 * Ntag.size := by
      dsimp only [arity, N]; unfold TensorNet.size; omega
    have h2 : (∑ j : Fin (N - 1),
        (Nlt.numVerts + Nlt.numIntEdges + 3 * arity (Sum.inr j))) ≤ N * (3 * Nlt.size) := by
      have hle : ∀ j : Fin (N - 1),
          Nlt.numVerts + Nlt.numIntEdges + 3 * arity (Sum.inr j) ≤ 3 * Nlt.size := by
        intro j; dsimp only [arity]; unfold TensorNet.size; omega
      calc (∑ j : Fin (N - 1), _)
          ≤ ∑ _j : Fin (N - 1), 3 * Nlt.size := Finset.sum_le_sum fun j _ => hle j
        _ = (N - 1) * (3 * Nlt.size) := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ N * (3 * Nlt.size) := Nat.mul_le_mul_right _ (Nat.sub_le N 1)
    have hdef : (default : Unit) = () := rfl
    simp only [hdef]
    dsimp only [modNet]
    omega
  have hIV : Fintype.card IntVar = N * h := by simp [IntVar]
  have hLmul : N * (3 * Nlt.size) ≤ N * (5700 * (h + lkey + 1)) :=
    Nat.mul_le_mul_left N (by omega)
  have hbound :
      3 * Ntag.size + N * (5700 * (h + lkey + 1)) + N * h + N * (2 * (lkey + v)) ≤
      3 * netVol K (tagFun K h (lkey + v)) + 6000 * N * (h + lkey + v + 1) := by
    rw [hTsize]
    nlinarith
  calc netVol K (sortFun K h lkey v)
      ≤ Nout.size := hvol
    _ ≤ (∑ m : Mod, ((M.net m).numVerts + (M.net m).numIntEdges + 3 * M.arity m)) +
          Fintype.card IntVar + nExt := hOsize
    _ ≤ 3 * Ntag.size + N * (3 * Nlt.size) + N * h + N * (2 * (lkey + v)) := by
        rw [hIV]; dsimp only [nExt]; omega
    _ ≤ 3 * netVol K (tagFun K h (lkey + v)) + 6000 * 2 ^ h * (h + lkey + v + 1) := by
        dsimp only [N] at hbound hLmul ⊢; omega

/-- Canonical nondecreasing sorting of `2^h` records of width `w` bits. -/
private def sortedRecords {h w : ℕ} (f : Fin (2 ^ h) → (Fin w → Bool)) :
    Fin (2 ^ h) → (Fin w → Bool) :=
  let π := Classical.choose (exists_stable_sort_perm (fun i : Fin (2 ^ h) => bitsToNat (f i)))
  fun i => f (π i)

private lemma sortedRecords_spec {h w : ℕ} (f : Fin (2 ^ h) → (Fin w → Bool)) :
    ∃ π : Fin (2 ^ h) ≃ Fin (2 ^ h),
      (∀ i, sortedRecords f i = f (π i)) ∧
      (∀ i j : Fin (2 ^ h), i < j →
        bitsToNat (sortedRecords f i) < bitsToNat (sortedRecords f j) ∨
        (bitsToNat (sortedRecords f i) = bitsToNat (sortedRecords f j) ∧ π i < π j)) := by
  let π := Classical.choose (exists_stable_sort_perm (fun i : Fin (2 ^ h) => bitsToNat (f i)))
  have hπ := Classical.choose_spec (exists_stable_sort_perm (fun i : Fin (2 ^ h) => bitsToNat (f i)))
  exact ⟨π, fun _ => rfl, hπ⟩

private lemma sortedRecords_monotone {h w : ℕ} (f : Fin (2 ^ h) → (Fin w → Bool)) :
    Monotone (fun i => bitsToNat (sortedRecords f i)) := by
  obtain ⟨π, _, hord⟩ := sortedRecords_spec f
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · rcases hord i j hlt with h | ⟨heq, _⟩
    · exact le_of_lt h
    · exact le_of_eq heq

private lemma sortFun_zero_eq_ite (K : Type) [Field K] (h w : ℕ)
    (input : Fin (2 ^ h * (2 * (w + 0))) → Bool) :
    let inRec (i : Fin (2 ^ h)) (b : Fin w) : Bool :=
      input (finProdFinEquiv (i, ⟨b.1, by omega⟩))
    let outRec (i : Fin (2 ^ h)) (b : Fin w) : Bool :=
      input (finProdFinEquiv (i, ⟨w + b.1, by omega⟩))
    sortFun K h w 0 input = if outRec = sortedRecords inRec then 1 else 0 := by
  intro inRec outRec
  unfold sortFun
  dsimp only
  have hiff :
      (∃ π : Fin (2 ^ h) ≃ Fin (2 ^ h),
        (∀ i, (fun b : Fin (w + 0) => input (finProdFinEquiv (i, ⟨w + 0 + b.1, by omega⟩))) =
              (fun b : Fin (w + 0) => input (finProdFinEquiv (π i, ⟨b.1, by omega⟩)))) ∧
        (∀ i j : Fin (2 ^ h), i < j →
          bitsToNat (fun b : Fin w => input (finProdFinEquiv (i, ⟨w + 0 + b.1, by omega⟩))) <
            bitsToNat (fun b : Fin w => input (finProdFinEquiv (j, ⟨w + 0 + b.1, by omega⟩))) ∨
          (bitsToNat (fun b : Fin w => input (finProdFinEquiv (i, ⟨w + 0 + b.1, by omega⟩))) =
            bitsToNat (fun b : Fin w => input (finProdFinEquiv (j, ⟨w + 0 + b.1, by omega⟩))) ∧
            π i < π j))) ↔
      outRec = sortedRecords inRec := by
    constructor
    · rintro ⟨π, hrec, hord⟩
      obtain ⟨π₀, hrec₀, hord₀⟩ := sortedRecords_spec inRec
      have hrec' : ∀ i, outRec i = inRec (π i) := fun i => by
        funext b
        have := congrFun (hrec i) ⟨b.1, by omega⟩
        simpa [outRec, inRec] using this
      have hπeq : π = π₀ := stable_sort_perm_unique (fun i => bitsToNat (inRec i)) π π₀
        (fun i j hij => by
          have h := hord i j hij
          have hi : (fun b : Fin w => input (finProdFinEquiv (i, ⟨w + 0 + b.1, by omega⟩))) = inRec (π i) := by
            rw [← hrec' i]; rfl
          have hj : (fun b : Fin w => input (finProdFinEquiv (j, ⟨w + 0 + b.1, by omega⟩))) = inRec (π j) := by
            rw [← hrec' j]; rfl
          rwa [hi, hj] at h)
        (fun i j hij => by
          have h := hord₀ i j hij
          simpa [hrec₀] using h)
      funext i; rw [hrec' i, hπeq, ← hrec₀ i]
    · intro heq
      obtain ⟨π₀, hrec₀, hord₀⟩ := sortedRecords_spec inRec
      refine ⟨π₀, ?_, ?_⟩
      · intro i; funext b
        have h1 := congrFun (congrFun heq i) ⟨b.1, by omega⟩
        have h2 := congrFun (hrec₀ i) ⟨b.1, by omega⟩
        simpa [outRec, inRec] using h1.trans h2
      · intro i j hij
        have hi : (fun b : Fin w => input (finProdFinEquiv (i, ⟨w + 0 + b.1, by omega⟩))) = sortedRecords inRec i := by
          rw [← heq]; rfl
        have hj : (fun b : Fin w => input (finProdFinEquiv (j, ⟨w + 0 + b.1, by omega⟩))) = sortedRecords inRec j := by
          rw [← heq]; rfl
        rw [hi, hj]; exact hord₀ i j hij
  by_cases hcond : outRec = sortedRecords inRec
  · rw [if_pos (hiff.mpr hcond), if_pos hcond]
  · rw [if_neg (fun h => hcond (hiff.mp h)), if_neg hcond]

private lemma sortedRecords_eq_iff {h w : ℕ} (src dst : Fin (2 ^ h) → (Fin w → Bool)) :
    sortedRecords src = sortedRecords dst ↔
      ∃ π : Fin (2 ^ h) ≃ Fin (2 ^ h), ∀ i, dst i = src (π i) := by
  obtain ⟨πs, hπs, _⟩ := sortedRecords_spec src
  obtain ⟨πd, hπd, _⟩ := sortedRecords_spec dst
  constructor
  · intro heq
    refine ⟨πd.symm.trans πs, fun i => ?_⟩
    have h1 : sortedRecords src (πd.symm i) = sortedRecords dst (πd.symm i) := congrFun heq _
    rw [hπs, hπd, Equiv.apply_symm_apply] at h1
    exact h1.symm
  · rintro ⟨π, hπ⟩
    let σ : Fin (2 ^ h) ≃ Fin (2 ^ h) := πd.trans (π.trans πs.symm)
    have hperm : ∀ i, bitsToNat (sortedRecords dst i) = bitsToNat (sortedRecords src (σ i)) := by
      intro i
      dsimp only [σ, Equiv.trans_apply]
      rw [hπd i, hπ (πd i), hπs, Equiv.apply_symm_apply]
    have hbits := monotone_eq_of_perm (sortedRecords_monotone src) (sortedRecords_monotone dst) σ hperm
    funext i
    exact bitsToNat_injective (congrFun hbits i)

/-- 1-to-1 chunk-routing bijection indicator on `2^h` outgoing and `2^h` incoming `w`-bit chunks. -/
private def bijFun (K : Type) [Field K] (h w : ℕ) :
    (Fin (2 ^ h * (2 * w)) → Bool) → K :=
  fun input =>
    let src (i : Fin (2 ^ h)) (b : Fin w) : Bool :=
      input (finProdFinEquiv (i, ⟨b.1, by omega⟩))
    let dst (i : Fin (2 ^ h)) (b : Fin w) : Bool :=
      input (finProdFinEquiv (i, ⟨w + b.1, by omega⟩))
    if ∃ π : Fin (2 ^ h) ≃ Fin (2 ^ h), ∀ i, dst i = src (π i) then 1 else 0

/-- Two copies of `sortFun K h w 0` glued on `2^h * w` internal wires compute `bijFun K h w`. -/
private lemma bijFun_le_sortFun (K : Type) [Field K] (h w : ℕ) :
    netVol K (bijFun K h w) ≤ 6 * netVol K (sortFun K h w 0) + 3 * 2 ^ h * w := by
  let N := 2 ^ h
  obtain ⟨Ns, hStriv, hSeval, hSsize⟩ := netVol_exists_optimal (sortFun K h w 0)
  let IntVar := Fin N × Fin w
  let Mod := Bool
  let arity : Mod → ℕ := fun _ => N * (2 * (w + 0))
  let modNet : ∀ m : Mod, TensorNet K (arity m) := fun _ => Ns
  let modWire : ∀ m : Mod, Fin (arity m) → IntVar ⊕ Fin (N * (2 * w))
    | false, q =>
      let idx := finProdFinEquiv.symm q
      if hp : idx.2.1 < w then
        Sum.inr (finProdFinEquiv (idx.1, ⟨idx.2.1, by omega⟩))
      else
        Sum.inl (idx.1, ⟨idx.2.1 - w, by omega⟩)
    | true, q =>
      let idx := finProdFinEquiv.symm q
      if hp : idx.2.1 < w then
        Sum.inr (finProdFinEquiv (idx.1, ⟨w + idx.2.1, by omega⟩))
      else
        Sum.inl (idx.1, ⟨idx.2.1 - w, by omega⟩)
  let M : AbstractModNet K (N * (2 * w)) IntVar Mod :=
    { arity := arity, net := modNet, triv := fun _ => hStriv, wire := modWire }
  obtain ⟨Nout, hOtriv, hOeval, hOsize⟩ := M.compile_exists
  have heval_eq : Nout.eval = bijFun K h w := by
    rw [hOeval]; funext input
    unfold AbstractModNet.eval bijFun
    dsimp only
    let src (i : Fin N) (b : Fin w) : Bool := input (finProdFinEquiv (i, ⟨b.1, by omega⟩))
    let dst (i : Fin N) (b : Fin w) : Bool := input (finProdFinEquiv (i, ⟨w + b.1, by omega⟩))
    let eMid : (IntVar → Bool) ≃ (Fin N → Fin w → Bool) := Equiv.curry _ _ _
    rw [sum_equiv_arrow eMid]
    have hterm : ∀ mid : Fin N → Fin w → Bool,
        (∏ m : Mod, (M.net m).eval (fun p => Sum.elim (eMid.symm mid) input (M.wire m p))) =
        if mid = sortedRecords src ∧ mid = sortedRecords dst then 1 else 0 := by
      intro mid
      dsimp only [M]
      rw [Fintype.prod_bool]
      have hfalse : (modNet false).eval
          (fun p => Sum.elim (eMid.symm mid) input (modWire false p)) =
          if mid = sortedRecords src then 1 else 0 := by
        dsimp only [modNet]; rw [hSeval, sortFun_zero_eq_ite]
        have h1 : (fun (i : Fin N) (b : Fin w) => Sum.elim (eMid.symm mid) input
            (modWire false (finProdFinEquiv (i, (⟨b.1, by omega⟩ : Fin (2 * (w + 0))))))) = src := by
          funext i b
          simp only [modWire, Equiv.symm_apply_apply, b.2, ↓reduceDIte, Sum.elim_inr]
          rfl
        have h2 : (fun (i : Fin N) (b : Fin w) => Sum.elim (eMid.symm mid) input
            (modWire false (finProdFinEquiv (i, (⟨w + b.1, by omega⟩ : Fin (2 * (w + 0))))))) = mid := by
          funext i b
          have hlt : ¬ (w + b.1 < w) := by omega
          simp only [modWire, Equiv.symm_apply_apply, hlt, ↓reduceDIte, Sum.elim_inl]
          have hsub : w + b.1 - w = b.1 := by omega
          simp only [hsub]
          rfl
        rw [h1, h2]
      have htrue : (modNet true).eval
          (fun p => Sum.elim (eMid.symm mid) input (modWire true p)) =
          if mid = sortedRecords dst then 1 else 0 := by
        dsimp only [modNet]; rw [hSeval, sortFun_zero_eq_ite]
        have h1 : (fun (i : Fin N) (b : Fin w) => Sum.elim (eMid.symm mid) input
            (modWire true (finProdFinEquiv (i, (⟨b.1, by omega⟩ : Fin (2 * (w + 0))))))) = dst := by
          funext i b
          simp only [modWire, Equiv.symm_apply_apply, b.2, ↓reduceDIte, Sum.elim_inr]
          rfl
        have h2 : (fun (i : Fin N) (b : Fin w) => Sum.elim (eMid.symm mid) input
            (modWire true (finProdFinEquiv (i, (⟨w + b.1, by omega⟩ : Fin (2 * (w + 0))))))) = mid := by
          funext i b
          have hlt : ¬ (w + b.1 < w) := by omega
          simp only [modWire, Equiv.symm_apply_apply, hlt, ↓reduceDIte, Sum.elim_inl]
          have hsub : w + b.1 - w = b.1 := by omega
          simp only [hsub]
          rfl
        rw [h1, h2]
      rw [htrue, hfalse]
      by_cases h1 : mid = sortedRecords src <;> by_cases h2 : mid = sortedRecords dst <;>
        simp [h1, h2]
    simp_rw [hterm]
    by_cases hbij : ∃ π : Fin N ≃ Fin N, ∀ i, dst i = src (π i)
    · rw [if_pos hbij]
      have hsr := (sortedRecords_eq_iff src dst).mpr hbij
      rw [Finset.sum_eq_single (sortedRecords src)]
      · rw [if_pos ⟨rfl, hsr⟩]
      · intro mid _ hne; rw [if_neg]; rintro ⟨h1, _⟩; exact hne h1
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hbij]
      have hsr : sortedRecords src ≠ sortedRecords dst :=
        fun h => hbij ((sortedRecords_eq_iff src dst).mp h)
      refine Finset.sum_eq_zero fun mid _ => ?_
      rw [if_neg]; rintro ⟨rfl, h2⟩; exact hsr h2
  have hvol : netVol K (bijFun K h w) ≤ Nout.size :=
    netVol_le_of_exists Nout hOtriv heval_eq
  have hmod : (∑ m : Mod, ((M.net m).numVerts + (M.net m).numIntEdges + 3 * M.arity m)) ≤
      6 * Ns.size := by
    dsimp only [M]
    rw [Fintype.sum_bool]
    have h1 : Ns.numVerts + Ns.numIntEdges + 3 * (N * (2 * (w + 0))) ≤ 3 * Ns.size := by
      dsimp only [N]; unfold TensorNet.size; omega
    dsimp only [modNet, arity]; omega
  have hIV : Fintype.card IntVar = N * w := by simp [IntVar]
  calc netVol K (bijFun K h w)
      ≤ Nout.size := hvol
    _ ≤ (∑ m : Mod, ((M.net m).numVerts + (M.net m).numIntEdges + 3 * M.arity m)) +
          Fintype.card IntVar + N * (2 * w) := hOsize
    _ ≤ 6 * Ns.size + N * w + N * (2 * w) := by rw [hIV]; omega
    _ = 6 * netVol K (sortFun K h w 0) + 3 * 2 ^ h * w := by rw [hSsize]; dsimp only [N]; ring

/-- Base-change bound: `netVol K (ι ∘ U) ≤ netVol k U`. -/
private lemma netVol_mapHom_le {k K : Type} [Field k] [Field K] {nExt : ℕ}
    (ι : k →+* K) (U : (Fin nExt → Bool) → k) :
    netVol K (fun x => ι (U x)) ≤ netVol k U := by
  obtain ⟨N, ht, he, hsz⟩ := netVol_exists_optimal U
  have he' : (mapHom ι N).eval = fun x => ι (U x) := by
    funext x; rw [mapHom_eval, he]
  calc netVol K (fun x => ι (U x))
      ≤ (mapHom ι N).size := netVol_le_of_exists _ (mapHom_isTrivalent ι N ht) he'
    _ = netVol k U := by rw [mapHom_size, hsz]

/-- Part 3: Wide stable sorting and 1-to-1 chunk-routing bijection from `hWide` over `ZMod p`,
lifted to any field `K` admitting `ZMod p →+* K`. -/
private lemma wide_sort_and_bij
    (p : ℕ) [Fact (Nat.Prime p)]
    (hWide : ∀ ζ : ℝ, 0 < ζ →
      ∃ (a : ℕ) (C : ℝ), 2 ≤ a ∧ 0 < C ∧
        ∀ h w : ℕ, 1 ≤ h → h ^ a ≤ w →
          (netVol (ZMod p) (tagFun (ZMod p) h w) : ℝ) ≤
            C * (2 ^ h : ℝ) * (w : ℝ) * (h : ℝ) ^ ζ) :
    ∀ ζ : ℝ, 0 < ζ →
      ∃ (a : ℕ) (C : ℝ), 2 ≤ a ∧ 0 < C ∧
        ∀ (K : Type) [Field K], (ZMod p →+* K) →
          ∀ (h : ℕ), 1 ≤ h →
            (∀ (lkey v : ℕ), h ^ a ≤ lkey + v →
              (netVol K (sortFun K h lkey v) : ℝ) ≤
                C * (2 ^ h : ℝ) * ((lkey + v : ℕ) : ℝ) * (h : ℝ) ^ ζ) ∧
            (∀ (w : ℕ), h ^ a ≤ w →
              (netVol K (bijFun K h w) : ℝ) ≤
                C * (2 ^ h : ℝ) * (w : ℝ) * (h : ℝ) ^ ζ) := by
  intro ζ hζ
  obtain ⟨a, Cw, ha, hCw, hW⟩ := hWide ζ hζ
  let C : ℝ := 18 * Cw + 110000
  refine ⟨a, C, ha, by positivity, fun K _ ι h hh => ?_⟩
  have h1_le_hζ : (1 : ℝ) ≤ (h : ℝ) ^ ζ :=
    Real.one_le_rpow (by exact_mod_cast hh) (le_of_lt hζ)
  have hsort : ∀ (lkey v : ℕ), h ^ a ≤ lkey + v →
      (netVol K (sortFun K h lkey v) : ℝ) ≤
        (3 * Cw + 18000) * (2 ^ h : ℝ) * ((lkey + v : ℕ) : ℝ) * (h : ℝ) ^ ζ := by
    intro lkey v hlv
    have hlift : sortFun K h lkey v = fun x => ι (sortFun (ZMod p) h lkey v x) := by
      funext x; unfold sortFun; dsimp only; split_ifs <;> simp
    have hvol_nat : netVol K (sortFun K h lkey v) ≤
        3 * netVol (ZMod p) (tagFun (ZMod p) h (lkey + v)) + 6000 * 2 ^ h * (h + lkey + v + 1) := by
      rw [hlift]
      exact (netVol_mapHom_le ι _).trans (sortFun_le_tagFun (ZMod p) h lkey v)
    have h_le_lv : h ≤ lkey + v := by
      have : h ^ 1 ≤ h ^ a := Nat.pow_le_pow_right hh (by omega)
      simp only [pow_one] at this; omega
    have hsum_le : h + lkey + v + 1 ≤ 3 * (lkey + v) := by omega
    have htag := hW h (lkey + v) hh hlv
    have hvolR : (netVol K (sortFun K h lkey v) : ℝ) ≤
        3 * (netVol (ZMod p) (tagFun (ZMod p) h (lkey + v)) : ℝ) +
          6000 * (2 ^ h : ℝ) * ((3 * (lkey + v) : ℕ) : ℝ) := by
      have hnat2 : netVol K (sortFun K h lkey v) ≤
          3 * netVol (ZMod p) (tagFun (ZMod p) h (lkey + v)) +
            6000 * 2 ^ h * (3 * (lkey + v)) :=
        hvol_nat.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hsum_le) _)
      exact_mod_cast hnat2
    have hlin : (6000 : ℝ) * (2 ^ h : ℝ) * ((3 * (lkey + v) : ℕ) : ℝ) ≤
        18000 * (2 ^ h : ℝ) * ((lkey + v : ℕ) : ℝ) * (h : ℝ) ^ ζ := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      have hpos : (0 : ℝ) ≤ 18000 * (2 ^ h : ℝ) * ((lkey + v : ℕ) : ℝ) := by positivity
      calc (6000 : ℝ) * (2 ^ h : ℝ) * (3 * ((lkey + v : ℕ) : ℝ))
          = 18000 * (2 ^ h : ℝ) * ((lkey + v : ℕ) : ℝ) * 1 := by ring
        _ ≤ 18000 * (2 ^ h : ℝ) * ((lkey + v : ℕ) : ℝ) * (h : ℝ) ^ ζ :=
            mul_le_mul_of_nonneg_left h1_le_hζ hpos
    nlinarith
  refine ⟨fun lkey v hlv => ?_, fun w hw => ?_⟩
  · have hs := hsort lkey v hlv
    have hpos : (0 : ℝ) ≤ (2 ^ h : ℝ) * ((lkey + v : ℕ) : ℝ) * (h : ℝ) ^ ζ := by positivity
    have hle : (3 * Cw + 18000 : ℝ) ≤ C := by dsimp only [C]; linarith
    nlinarith
  · have hlift : bijFun K h w = fun x => ι (bijFun (ZMod p) h w x) := by
      funext x; unfold bijFun; dsimp only; split_ifs <;> simp
    have hvol_nat : netVol K (bijFun K h w) ≤
        6 * netVol (ZMod p) (sortFun (ZMod p) h w 0) + 3 * 2 ^ h * w := by
      rw [hlift]
      exact (netVol_mapHom_le ι _).trans (bijFun_le_sortFun (ZMod p) h w)
    have hvolR : (netVol K (bijFun K h w) : ℝ) ≤
        6 * (netVol (ZMod p) (sortFun (ZMod p) h w 0) : ℝ) + 3 * (2 ^ h : ℝ) * (w : ℝ) := by
      exact_mod_cast hvol_nat
    have hs0 : (netVol (ZMod p) (sortFun (ZMod p) h w 0) : ℝ) ≤
        (3 * Cw + 18000) * (2 ^ h : ℝ) * (w : ℝ) * (h : ℝ) ^ ζ := by
      have hlift0 : sortFun (ZMod p) h w 0 = fun x => (RingHom.id (ZMod p)) (sortFun (ZMod p) h w 0 x) := rfl
      have hvol0 : netVol (ZMod p) (sortFun (ZMod p) h w 0) ≤
          3 * netVol (ZMod p) (tagFun (ZMod p) h (w + 0)) + 6000 * 2 ^ h * (h + w + 0 + 1) :=
        sortFun_le_tagFun (ZMod p) h w 0
      have h_le_w : h ≤ w := by
        have : h ^ 1 ≤ h ^ a := Nat.pow_le_pow_right hh (by omega)
        simp only [pow_one] at this; omega
      have hsum_le : h + w + 0 + 1 ≤ 3 * w := by omega
      have htag := hW h w hh hw
      have hvol0R : (netVol (ZMod p) (sortFun (ZMod p) h w 0) : ℝ) ≤
          3 * (netVol (ZMod p) (tagFun (ZMod p) h w) : ℝ) + 6000 * (2 ^ h : ℝ) * ((3 * w : ℕ) : ℝ) := by
        have hnat2 : netVol (ZMod p) (sortFun (ZMod p) h w 0) ≤
            3 * netVol (ZMod p) (tagFun (ZMod p) h w) + 6000 * 2 ^ h * (3 * w) := by
          simpa using hvol0.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hsum_le) _)
        exact_mod_cast hnat2
      have hlin : (6000 : ℝ) * (2 ^ h : ℝ) * ((3 * w : ℕ) : ℝ) ≤
          18000 * (2 ^ h : ℝ) * (w : ℝ) * (h : ℝ) ^ ζ := by
        rw [Nat.cast_mul, Nat.cast_ofNat]
        have hpos : (0 : ℝ) ≤ 18000 * (2 ^ h : ℝ) * (w : ℝ) := by positivity
        calc (6000 : ℝ) * (2 ^ h : ℝ) * (3 * (w : ℝ))
            = 18000 * (2 ^ h : ℝ) * (w : ℝ) * 1 := by ring
          _ ≤ 18000 * (2 ^ h : ℝ) * (w : ℝ) * (h : ℝ) ^ ζ :=
              mul_le_mul_of_nonneg_left h1_le_hζ hpos
      nlinarith
    have hlin3 : (3 : ℝ) * (2 ^ h : ℝ) * (w : ℝ) ≤ 3 * (2 ^ h : ℝ) * (w : ℝ) * (h : ℝ) ^ ζ := by
      have hpos : (0 : ℝ) ≤ 3 * (2 ^ h : ℝ) * (w : ℝ) := by positivity
      calc (3 : ℝ) * (2 ^ h : ℝ) * (w : ℝ)
          = 3 * (2 ^ h : ℝ) * (w : ℝ) * 1 := by ring
        _ ≤ 3 * (2 ^ h : ℝ) * (w : ℝ) * (h : ℝ) ^ ζ := mul_le_mul_of_nonneg_left h1_le_hζ hpos
    have hpos : (0 : ℝ) ≤ (2 ^ h : ℝ) * (w : ℝ) * (h : ℝ) ^ ζ := by positivity
    dsimp only [C]
    nlinarith

/-! ## Section 5: Universal seat-table batching and outer iteration (Prop 7.6 → Thm 7.1) -/

/-- Exact natural-number volume reduction when replacing high-arity seat-table instances
by `2^(u r)`-batched copies padded with `act = false` dummy seats. -/
private lemma seat_table_batching_nat
    (K : Type) [Field K] {nExt : ℕ} (N : TensorNet K nExt)
    (K_seat : ℕ) (u : Fin K_seat → ℕ)
    (W : ∀ r : Fin K_seat, (Fin (u r) → Bool) → K)
    (hu : ∀ r : Fin K_seat, ∃ h1 : 1 ≤ u r,
      ∀ y : Fin (u r) → Bool, y ⟨0, h1⟩ = false → W r y = 1)
    (hverts : ∀ v : Fin N.numVerts,
      N.deg v ≤ 3 ∨
      ∃ (r : Fin K_seat) (hdeg : N.deg v = u r),
        ∀ y : Fin (N.deg v) → Bool,
          N.table v y = W r (fun q => y (Fin.cast hdeg.symm q))) :
    ∃ (c : Fin K_seat → ℕ),
      (∑ r : Fin K_seat, c r * u r) ≤ 2 * N.size ∧
      netVol K N.eval ≤
        10 * N.numVerts + 5 + N.numIntEdges + nExt +
        ∑ r : Fin K_seat,
          3 * ((c r + 2 ^ u r - 1) / 2 ^ u r) * netVol K (tensorPowFun (2 ^ u r) (W r)) := by
  let seatOf (v : Fin N.numVerts) : Option (Fin K_seat) :=
    if h : N.deg v ≤ 3 then none else some (Classical.choose ((hverts v).resolve_left h))
  have hnone : ∀ v : Fin N.numVerts, seatOf v = none → N.deg v ≤ 3 := by
    intro v hv; dsimp only [seatOf] at hv; split_ifs at hv with h
    exact h
  have hsome : ∀ (v : Fin N.numVerts) (r : Fin K_seat), seatOf v = some r →
      ∃ hdeg : N.deg v = u r,
        ∀ y : Fin (N.deg v) → Bool, N.table v y = W r (fun q => y (Fin.cast hdeg.symm q)) := by
    intro v r hv; dsimp only [seatOf] at hv; split_ifs at hv with h
    injection hv with hr; subst hr
    exact Classical.choose_spec ((hverts v).resolve_left h)
  let fiber (r : Fin K_seat) := { v : Fin N.numVerts // seatOf v = some r }
  let c (r : Fin K_seat) : ℕ := Fintype.card (fiber r)
  let eFib (r : Fin K_seat) : Fin (c r) ≃ fiber r := (Fintype.equivFin (fiber r)).symm
  let q (r : Fin K_seat) : ℕ := (c r + 2 ^ u r - 1) / 2 ^ u r
  have hcq : ∀ r : Fin K_seat, c r ≤ q r * 2 ^ u r := by
    intro r
    have hm : 1 ≤ 2 ^ u r := Nat.one_le_two_pow
    have hdm := Nat.div_add_mod (c r + 2 ^ u r - 1) (2 ^ u r)
    have hlt := Nat.mod_lt (c r + 2 ^ u r - 1) (by omega : 0 < 2 ^ u r)
    dsimp only [q]
    have hmul : 2 ^ u r * ((c r + 2 ^ u r - 1) / 2 ^ u r) =
        ((c r + 2 ^ u r - 1) / 2 ^ u r) * 2 ^ u r := mul_comm _ _
    omega
  have hopt : ∀ r : Fin K_seat,
      ∃ B : TensorNet K (2 ^ u r * u r),
        B.isTrivalent ∧ B.eval = tensorPowFun (2 ^ u r) (W r) ∧
        B.size = netVol K (tensorPowFun (2 ^ u r) (W r)) :=
    fun r => netVol_exists_optimal (tensorPowFun (2 ^ u r) (W r))
  let batchNet (r : Fin K_seat) : TensorNet K (2 ^ u r * u r) := Classical.choose (hopt r)
  have hB_triv : ∀ r, (batchNet r).isTrivalent := fun r => (Classical.choose_spec (hopt r)).1
  have hB_eval : ∀ r, (batchNet r).eval = tensorPowFun (2 ^ u r) (W r) :=
    fun r => (Classical.choose_spec (hopt r)).2.1
  have hB_size : ∀ r, (batchNet r).size = netVol K (tensorPowFun (2 ^ u r) (W r)) :=
    fun r => (Classical.choose_spec (hopt r)).2.2
  let TrivV := { v : Fin N.numVerts // seatOf v = none }
  let IntVar := Unit ⊕ Fin N.numIntEdges
  let Mod := Unit ⊕ TrivV ⊕ (Σ r : Fin K_seat, Fin (q r))
  let liftWire : Fin N.numIntEdges ⊕ Fin nExt → IntVar ⊕ Fin nExt
    | Sum.inl e => Sum.inl (Sum.inr e)
    | Sum.inr b => Sum.inr b
  let arity : Mod → ℕ
    | Sum.inl () => 1
    | Sum.inr (Sum.inl v) => N.deg v.1
    | Sum.inr (Sum.inr ⟨r, _⟩) => 2 ^ u r * u r
  let modNet : ∀ m : Mod, TensorNet K (arity m)
    | Sum.inl () => singleVertNet 1 (fun a => if a 0 = false then 1 else 0)
    | Sum.inr (Sum.inl v) => singleVertNet (N.deg v.1) (N.table v.1)
    | Sum.inr (Sum.inr ⟨r, _⟩) => batchNet r
  let modWire : ∀ m : Mod, Fin (arity m) → IntVar ⊕ Fin nExt
    | Sum.inl (), _ => Sum.inl (Sum.inl ())
    | Sum.inr (Sum.inl v), p => liftWire (N.wire v.1 p)
    | Sum.inr (Sum.inr ⟨r, j⟩), qPort =>
      let sp := finProdFinEquiv.symm qPort
      let idx := j.1 * 2 ^ u r + sp.1.1
      if hidx : idx < c r then
        let v := (eFib r ⟨idx, hidx⟩).1
        let hdeg : N.deg v = u r := (hsome v r (eFib r ⟨idx, hidx⟩).2).1
        liftWire (N.wire v (Fin.cast hdeg.symm sp.2))
      else
        Sum.inl (Sum.inl ())
  let M : AbstractModNet K nExt IntVar Mod :=
    { arity := arity
      net := modNet
      triv := fun m => by
        rcases m with ⟨⟩ | v | ⟨r, j⟩
        · dsimp only [arity, modNet]; exact singleVertNet_isTrivalent (by omega) _
        · dsimp only [arity, modNet]; exact singleVertNet_isTrivalent (hnone v.1 v.2) _
        · exact hB_triv r
      wire := modWire }
  obtain ⟨Nout, hOtriv, hOeval, hOsize⟩ := M.compile_exists
  -- Prove evaluation matches N.eval
  have heval_eq : Nout.eval = N.eval := by
    rw [hOeval]; funext x
    unfold AbstractModNet.eval
    conv_rhs => unfold TensorNet.eval
    let eIV : (IntVar → Bool) ≃ Bool × (Fin N.numIntEdges → Bool) :=
      { toFun := fun f => (f (Sum.inl ()), fun e => f (Sum.inr e))
        invFun := fun ⟨d0, a⟩ w => match w with | Sum.inl () => d0 | Sum.inr e => a e
        left_inv := fun f => by funext w; rcases w with ⟨⟩ | e <;> rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [sum_equiv_arrow eIV, Fintype.sum_prod_type, Fintype.sum_bool]
    have htrue_zero :
        (∑ assign : Fin N.numIntEdges → Bool,
          ∏ m : Mod, (M.net m).eval (fun p => Sum.elim (eIV.symm (true, assign)) x (M.wire m p))) = 0 := by
      refine Finset.sum_eq_zero fun assign _ => ?_
      refine Finset.prod_eq_zero (Finset.mem_univ (Sum.inl ())) ?_
      dsimp only [M, arity, modNet, modWire]
      rw [singleVertNet_eval]; simp [eIV]
    rw [htrue_zero, zero_add]
    refine Finset.sum_congr rfl fun assign _ => ?_
    dsimp only [M]
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_unique]
    have hpin : (modNet (Sum.inl ())).eval
        (fun p => Sum.elim (eIV.symm (false, assign)) x (modWire (Sum.inl ()) p)) = 1 := by
      dsimp only [arity, modNet, modWire]; rw [singleVertNet_eval]; simp [eIV]
    simp only [hpin, one_mul]
    have hlift : ∀ w : Fin N.numIntEdges ⊕ Fin nExt,
        Sum.elim (eIV.symm (false, assign)) x (liftWire w) = Sum.elim assign x w := by
      intro w; cases w <;> rfl
    have htriv_prod : (∏ v : TrivV,
        (modNet (Sum.inr (Sum.inl v))).eval
          (fun p => Sum.elim (eIV.symm (false, assign)) x (modWire (Sum.inr (Sum.inl v)) p))) =
        ∏ v : TrivV, N.table v.1 (fun p => Sum.elim assign x (N.wire v.1 p)) := by
      refine Finset.prod_congr rfl fun v _ => ?_
      dsimp only [arity, modNet, modWire]; rw [singleVertNet_eval]
      congr 1; funext p; exact hlift _
    have hseat_prod : (∏ rj : Σ r : Fin K_seat, Fin (q r),
        (modNet (Sum.inr (Sum.inr rj))).eval
          (fun p => Sum.elim (eIV.symm (false, assign)) x (modWire (Sum.inr (Sum.inr rj)) p))) =
        ∏ r : Fin K_seat, ∏ v : fiber r,
          N.table v.1 (fun p => Sum.elim assign x (N.wire v.1 p)) := by
      rw [Fintype.prod_sigma]
      refine Finset.prod_congr rfl fun r _ => ?_
      have hbatch : ∀ j : Fin (q r),
          (modNet (Sum.inr (Sum.inr ⟨r, j⟩))).eval
            (fun p => Sum.elim (eIV.symm (false, assign)) x (modWire (Sum.inr (Sum.inr ⟨r, j⟩)) p)) =
          ∏ slot : Fin (2 ^ u r),
            if hidx : j.1 * 2 ^ u r + slot.1 < c r then
              let v := (eFib r ⟨j.1 * 2 ^ u r + slot.1, hidx⟩).1
              N.table v (fun p => Sum.elim assign x (N.wire v p))
            else 1 := by
        intro j
        dsimp only [modNet]; rw [hB_eval r]; unfold tensorPowFun
        refine Finset.prod_congr rfl fun slot _ => ?_
        by_cases hidx : j.1 * 2 ^ u r + slot.1 < c r
        · rw [dif_pos hidx]
          let v := (eFib r ⟨j.1 * 2 ^ u r + slot.1, hidx⟩).1
          have hspec := hsome v r (eFib r ⟨j.1 * 2 ^ u r + slot.1, hidx⟩).2
          rw [hspec.2]
          congr 1; funext p
          have hpair : finProdFinEquiv.symm (finProdFinEquiv (slot, p)) = (slot, p) :=
            finProdFinEquiv.symm_apply_apply (slot, p)
          have hmw : modWire (Sum.inr (Sum.inr ⟨r, j⟩)) (finProdFinEquiv (slot, p)) =
              liftWire (N.wire v (Fin.cast hspec.1.symm p)) := by
            dsimp only [modWire]; rw [hpair]; exact dif_pos hidx
          dsimp only; rw [hmw]
          exact hlift _
        · rw [dif_neg hidx]
          obtain ⟨h1, hWfalse⟩ := hu r
          apply hWfalse
          have hpair : finProdFinEquiv.symm (finProdFinEquiv (slot, ⟨0, h1⟩)) = (slot, ⟨0, h1⟩) :=
            finProdFinEquiv.symm_apply_apply (slot, ⟨0, h1⟩)
          have hmw : modWire (Sum.inr (Sum.inr ⟨r, j⟩)) (finProdFinEquiv (slot, ⟨0, h1⟩)) =
              Sum.inl (Sum.inl ()) := by
            dsimp only [modWire]; rw [hpair]; exact dif_neg hidx
          dsimp only; rw [hmw]; rfl
      simp_rw [hbatch]
      rw [← Fintype.prod_prod_type
        (f := fun js : Fin (q r) × Fin (2 ^ u r) =>
          if hidx : js.1.1 * 2 ^ u r + js.2.1 < c r then
            let v := (eFib r ⟨js.1.1 * 2 ^ u r + js.2.1, hidx⟩).1
            N.table v (fun p => Sum.elim assign x (N.wire v p))
          else 1)]
      let eIdx : Fin (q r) × Fin (2 ^ u r) ≃ Fin (q r * 2 ^ u r) := finProdFinEquiv
      rw [← eIdx.symm.prod_comp]
      have hsub_prod :
          (∏ k : Fin (q r * 2 ^ u r),
            if hidx : (eIdx.symm k).1.1 * 2 ^ u r + (eIdx.symm k).2.1 < c r then
              let v := (eFib r ⟨(eIdx.symm k).1.1 * 2 ^ u r + (eIdx.symm k).2.1, hidx⟩).1
              N.table v (fun p => Sum.elim assign x (N.wire v p))
            else 1) =
          ∏ k : Fin (c r),
            let v := (eFib r k).1
            N.table v (fun p => Sum.elim assign x (N.wire v p)) := by
        have hkval : ∀ k : Fin (q r * 2 ^ u r),
            (eIdx.symm k).1.1 * 2 ^ u r + (eIdx.symm k).2.1 = k.1 := by
          intro k
          have h1 := congrArg Fin.val (eIdx.apply_symm_apply k)
          simp only [eIdx, finProdFinEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk] at h1 ⊢
          linarith only [h1, Nat.mul_comm (k.1 / 2 ^ u r) (2 ^ u r)]
        have hrew : ∀ k : Fin (q r * 2 ^ u r),
            (if hidx : (eIdx.symm k).1.1 * 2 ^ u r + (eIdx.symm k).2.1 < c r then
              let v := (eFib r ⟨(eIdx.symm k).1.1 * 2 ^ u r + (eIdx.symm k).2.1, hidx⟩).1
              N.table v (fun p => Sum.elim assign x (N.wire v p))
            else 1) =
            if hidx : k.1 < c r then
              let v := (eFib r ⟨k.1, hidx⟩).1
              N.table v (fun p => Sum.elim assign x (N.wire v p))
            else 1 := by
          intro k
          by_cases hlt : k.1 < c r
          · have hlt' : (eIdx.symm k).1.1 * 2 ^ u r + (eIdx.symm k).2.1 < c r := by
              rw [hkval k]; exact hlt
            rw [dif_pos hlt', dif_pos hlt]
            have heq : (⟨(eIdx.symm k).1.1 * 2 ^ u r + (eIdx.symm k).2.1, hlt'⟩ : Fin (c r)) =
                ⟨k.1, hlt⟩ := Fin.ext (hkval k)
            rw [heq]
          · have hlt' : ¬ (eIdx.symm k).1.1 * 2 ^ u r + (eIdx.symm k).2.1 < c r := by
              rw [hkval k]; exact hlt
            rw [dif_neg hlt', dif_neg hlt]
        simp_rw [hrew]
        rw [← Finset.prod_subset
          (Finset.filter_subset (fun k : Fin (q r * 2 ^ u r) => k.1 < c r) Finset.univ)]
        · symm
          refine Finset.prod_bij
            (fun k _ => (⟨k.1, lt_of_lt_of_le k.2 (hcq r)⟩ : Fin (q r * 2 ^ u r)))
            (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩)
            (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun k hk => ⟨⟨k.1, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun k _ => by dsimp only; rw [dif_pos k.2])
        · intro k _ hnot
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
          exact dif_neg hnot
      rw [hsub_prod]
      exact Fintype.prod_equiv (eFib r) _ _ (fun _ => rfl)
    rw [htriv_prod, hseat_prod]
    -- Recombine partition of Fin N.numVerts by seatOf : Fin N.numVerts → Option (Fin K_seat)
    let ePart : (TrivV ⊕ Σ r : Fin K_seat, fiber r) ≃ Fin N.numVerts :=
      { toFun := fun s => match s with | Sum.inl v => v.1 | Sum.inr ⟨_, v⟩ => v.1
        invFun := fun v =>
          if h : seatOf v = none then Sum.inl ⟨v, h⟩
          else Sum.inr ⟨(seatOf v).get (Option.isSome_iff_ne_none.mpr h),
            ⟨v, (Option.some_get (Option.isSome_iff_ne_none.mpr h)).symm⟩⟩
        left_inv := fun s => by
          rcases s with ⟨v, hv⟩ | ⟨r, ⟨v, hv⟩⟩
          · simp [hv]
          · dsimp only
            rw [dif_neg (by rw [hv]; simp)]
            congr 1
            refine Sigma.ext (by simp [hv]) ?_
            exact (Subtype.heq_iff_coe_eq (fun w => by simp [hv])).mpr rfl
        right_inv := fun v => by
          by_cases h : seatOf v = none <;> simp [h] }
    rw [← Fintype.prod_sigma (f := fun rv : Σ r : Fin K_seat, fiber r =>
      N.table rv.2.1 (fun p => Sum.elim assign x (N.wire rv.2.1 p)))]
    let Fpart : TrivV ⊕ (Σ r : Fin K_seat, fiber r) → K := fun s =>
      match s with
      | Sum.inl v => N.table v.1 (fun p => Sum.elim assign x (N.wire v.1 p))
      | Sum.inr rv => N.table rv.2.1 (fun p => Sum.elim assign x (N.wire rv.2.1 p))
    exact (Fintype.prod_sum_type Fpart).symm.trans
      (Fintype.prod_equiv ePart Fpart _ (fun s => by rcases s with ⟨v, _⟩ | ⟨r, ⟨v, _⟩⟩ <;> rfl))
  -- Double counting sum c r * u r ≤ 2 * N.size
  have hdeg_sum : (∑ r : Fin K_seat, c r * u r) ≤ 2 * N.size := by
    have h1 : (∑ r : Fin K_seat, c r * u r) =
        ∑ r : Fin K_seat, ∑ v : fiber r, N.deg v.1 := by
      refine Finset.sum_congr rfl fun r _ => ?_
      have hconst : ∀ v : fiber r, N.deg v.1 = u r := fun v => (hsome v.1 r v.2).1
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      rfl
    rw [h1]
    rw [← Fintype.sum_sigma (f := fun rv : Σ r : Fin K_seat, fiber r => N.deg rv.2.1)]
    have hinj : Function.Injective (fun rv : Σ r : Fin K_seat, fiber r => rv.2.1) := by
      rintro ⟨r1, ⟨v1, hv1⟩⟩ ⟨r2, ⟨v2, hv2⟩⟩ heq
      dsimp only at heq; subst heq
      rw [hv1] at hv2; injection hv2 with hr; subst hr; rfl
    have hle : (∑ rv : Σ r : Fin K_seat, fiber r, N.deg rv.2.1) ≤
        ∑ v : Fin N.numVerts, N.deg v := by
      rw [← Finset.sum_image (f := fun v : Fin N.numVerts => N.deg v)
        (g := fun rv : Σ r : Fin K_seat, fiber r => rv.2.1) (fun a _ b _ h => hinj h)]
      exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    exact hle.trans (sum_deg_le_two_size N)
  -- Size bound
  have hvol : netVol K N.eval ≤ Nout.size := netVol_le_of_exists Nout hOtriv heval_eq
  have hmod_le :
      (∑ m : Mod, ((M.net m).numVerts + (M.net m).numIntEdges + 3 * M.arity m)) ≤
      4 + 10 * N.numVerts +
        ∑ r : Fin K_seat, 3 * q r * netVol K (tensorPowFun (2 ^ u r) (W r)) := by
    dsimp only [M]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sigma]
    have hdef : (default : Unit) = () := rfl
    simp only [hdef]
    have hpin : (modNet (Sum.inl ())).numVerts + (modNet (Sum.inl ())).numIntEdges +
        3 * arity (Sum.inl ()) = 4 := rfl
    have htriv_sz : (∑ v : TrivV,
        ((modNet (Sum.inr (Sum.inl v))).numVerts + (modNet (Sum.inr (Sum.inl v))).numIntEdges +
          3 * arity (Sum.inr (Sum.inl v)))) ≤ 10 * N.numVerts := by
      have hle : ∀ v : TrivV,
          ((modNet (Sum.inr (Sum.inl v))).numVerts + (modNet (Sum.inr (Sum.inl v))).numIntEdges +
            3 * arity (Sum.inr (Sum.inl v))) ≤ 10 := by
        intro v; have hd := hnone v.1 v.2; dsimp only [modNet, arity, singleVertNet]; omega
      calc (∑ v : TrivV, _) ≤ ∑ _v : TrivV, 10 := Finset.sum_le_sum fun v _ => hle v
        _ = Fintype.card TrivV * 10 := by simp [Finset.sum_const, Finset.card_univ]
        _ ≤ N.numVerts * 10 := by
            apply Nat.mul_le_mul_right 10
            simpa using Fintype.card_subtype_le (fun v : Fin N.numVerts => seatOf v = none)
        _ = 10 * N.numVerts := by ring
    have hbatch_sz : (∑ r : Fin K_seat, ∑ j : Fin (q r),
        ((modNet (Sum.inr (Sum.inr ⟨r, j⟩))).numVerts +
          (modNet (Sum.inr (Sum.inr ⟨r, j⟩))).numIntEdges +
          3 * arity (Sum.inr (Sum.inr ⟨r, j⟩)))) ≤
        ∑ r : Fin K_seat, 3 * q r * netVol K (tensorPowFun (2 ^ u r) (W r)) := by
      refine Finset.sum_le_sum fun r _ => ?_
      have h1 : ∀ j : Fin (q r),
          ((modNet (Sum.inr (Sum.inr ⟨r, j⟩))).numVerts +
            (modNet (Sum.inr (Sum.inr ⟨r, j⟩))).numIntEdges +
            3 * arity (Sum.inr (Sum.inr ⟨r, j⟩))) ≤ 3 * (batchNet r).size := by
        intro j; dsimp only [modNet, arity]; unfold TensorNet.size; omega
      calc (∑ j : Fin (q r), _)
          ≤ ∑ _j : Fin (q r), 3 * (batchNet r).size := Finset.sum_le_sum fun j _ => h1 j
        _ = q r * (3 * (batchNet r).size) := by simp [Finset.sum_const, Finset.card_univ]
        _ = 3 * q r * netVol K (tensorPowFun (2 ^ u r) (W r)) := by rw [hB_size r]; ring
    have hcomb := Nat.add_le_add (le_of_eq hpin) (Nat.add_le_add htriv_sz hbatch_sz)
    exact hcomb.trans_eq (by ring)
  have hIV : Fintype.card IntVar = 1 + N.numIntEdges := by simp [IntVar]
  refine ⟨c, hdeg_sum, ?_⟩
  dsimp only [q] at hmod_le
  exact hvol.trans (hOsize.trans (by rw [hIV]; omega))

/-- Real-valued universal seat-table batching bound combining `seat_table_batching_nat` with
`sorting_and_batched_lookup` Part (2). -/
private lemma seat_table_batching
    (K : Type) [Field K] (κ C_lk : ℝ) (hκ0 : 0 < κ) (hClk : 0 < C_lk)
    (hLookup : ∀ (nExt u : ℕ) (T : TensorNet K nExt),
      (∀ v : Fin T.numVerts, T.deg v ≤ u) →
      (netVol K (tensorPowFun (2 ^ u) T.eval) : ℝ) ≤
        C_lk * (2 ^ u : ℝ) * (T.size : ℝ) * ((1 + (u : ℝ)) ^ κ))
    {nExt : ℕ} (N : TensorNet K nExt)
    (K_seat u_max : ℕ) (u : Fin K_seat → ℕ)
    (W : ∀ r : Fin K_seat, (Fin (u r) → Bool) → K)
    (hu : ∀ r : Fin K_seat, ∃ h1 : 1 ≤ u r, u r ≤ u_max ∧
      ∀ y : Fin (u r) → Bool, y ⟨0, h1⟩ = false → W r y = 1)
    (hverts : ∀ v : Fin N.numVerts,
      N.deg v ≤ 3 ∨
      ∃ (r : Fin K_seat) (hdeg : N.deg v = u r),
        ∀ y : Fin (N.deg v) → Bool,
          N.table v y = W r (fun q => y (Fin.cast hdeg.symm q))) :
    (netVol K N.eval : ℝ) ≤
      (15 + 12 * C_lk) * ((N.size + 1 : ℕ) : ℝ) * (1 + (u_max : ℝ)) ^ κ +
      3 * C_lk * (K_seat : ℝ) * (2 : ℝ) ^ u_max * (1 + (u_max : ℝ)) ^ (1 + κ) := by
  obtain ⟨c, hdeg_sum, hvol_nat⟩ :=
    seat_table_batching_nat K N K_seat u W
      (fun r => let ⟨h1, _, hW⟩ := hu r; ⟨h1, hW⟩) hverts
  have h1le_umax : (1 : ℝ) ≤ (1 + (u_max : ℝ)) ^ κ :=
    Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) u_max]) (le_of_lt hκ0)
  have hbase_le : ((10 * N.numVerts + 5 + N.numIntEdges + nExt : ℕ) : ℝ) ≤
      15 * ((N.size + 1 : ℕ) : ℝ) * (1 + (u_max : ℝ)) ^ κ := by
    have hnat : 10 * N.numVerts + 5 + N.numIntEdges + nExt ≤ 15 * (N.size + 1) := by
      unfold TensorNet.size; omega
    have hR : ((10 * N.numVerts + 5 + N.numIntEdges + nExt : ℕ) : ℝ) ≤
        15 * ((N.size + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    have hpos : (0 : ℝ) ≤ 15 * ((N.size + 1 : ℕ) : ℝ) := by positivity
    calc ((10 * N.numVerts + 5 + N.numIntEdges + nExt : ℕ) : ℝ)
        ≤ 15 * ((N.size + 1 : ℕ) : ℝ) * 1 := by linarith
      _ ≤ 15 * ((N.size + 1 : ℕ) : ℝ) * (1 + (u_max : ℝ)) ^ κ :=
          mul_le_mul_of_nonneg_left h1le_umax hpos
  have hterm_le : ∀ r : Fin K_seat,
      ((3 * ((c r + 2 ^ u r - 1) / 2 ^ u r) * netVol K (tensorPowFun (2 ^ u r) (W r)) : ℕ) : ℝ) ≤
      6 * C_lk * ((c r * u r : ℕ) : ℝ) * (1 + (u_max : ℝ)) ^ κ +
      3 * C_lk * (2 : ℝ) ^ u_max * (1 + (u_max : ℝ)) ^ (1 + κ) := by
    intro r
    obtain ⟨h1u, hule, _⟩ := hu r
    let Tr : TensorNet K (u r) := singleVertNet (u r) (W r)
    have hTr_eval : Tr.eval = W r := funext (singleVertNet_eval (u r) (W r))
    have hTr_size : Tr.size = 1 + u r := by dsimp [Tr, TensorNet.size, singleVertNet]
    have hlk := hLookup (u r) (u r) Tr (fun _ => le_rfl)
    rw [hTr_eval, hTr_size] at hlk
    have hq_bound : ((c r + 2 ^ u r - 1) / 2 ^ u r) * 2 ^ u r ≤ c r + 2 ^ u r := by
      have hm : 1 ≤ 2 ^ u r := Nat.one_le_two_pow
      have hdm := Nat.div_add_mod (c r + 2 ^ u r - 1) (2 ^ u r)
      have hmul : 2 ^ u r * ((c r + 2 ^ u r - 1) / 2 ^ u r) =
          ((c r + 2 ^ u r - 1) / 2 ^ u r) * 2 ^ u r := mul_comm _ _
      omega
    have hqR : (((c r + 2 ^ u r - 1) / 2 ^ u r : ℕ) : ℝ) * (2 ^ u r : ℝ) ≤
        (c r : ℝ) + (2 : ℝ) ^ u r := by exact_mod_cast hq_bound
    have h1u_pos : (0 : ℝ) < 1 + (u r : ℝ) := by positivity
    have h1u_le : 1 + (u r : ℝ) ≤ 1 + (u_max : ℝ) := by
      have : (u r : ℝ) ≤ (u_max : ℝ) := by exact_mod_cast hule
      linarith
    have hrpow_le : (1 + (u r : ℝ)) ^ κ ≤ (1 + (u_max : ℝ)) ^ κ :=
      Real.rpow_le_rpow (le_of_lt h1u_pos) h1u_le (le_of_lt hκ0)
    have hrpow1_le : (1 + (u r : ℝ)) ^ (1 + κ) ≤ (1 + (u_max : ℝ)) ^ (1 + κ) :=
      Real.rpow_le_rpow (le_of_lt h1u_pos) h1u_le (by linarith)
    have h1u_rpow : (1 + (u r : ℝ)) * (1 + (u r : ℝ)) ^ κ = (1 + (u r : ℝ)) ^ (1 + κ) := by
      rw [Real.rpow_add h1u_pos, Real.rpow_one]
    have h2pow_le : (2 : ℝ) ^ u r ≤ (2 : ℝ) ^ u_max :=
      pow_le_pow_right₀ (by norm_num) hule
    have h1u_le_2u : 1 + (u r : ℝ) ≤ 2 * (u r : ℝ) := by
      have : (1 : ℝ) ≤ (u r : ℝ) := by exact_mod_cast h1u
      linarith
    have hprod_le :
        ((3 * ((c r + 2 ^ u r - 1) / 2 ^ u r) * netVol K (tensorPowFun (2 ^ u r) (W r)) : ℕ) : ℝ) ≤
        3 * C_lk * ((c r : ℝ) + (2 : ℝ) ^ u r) * (1 + (u r : ℝ)) * (1 + (u r : ℝ)) ^ κ := by
      push_cast
      have hqnn : (0 : ℝ) ≤ 3 * (((c r + 2 ^ u r - 1) / 2 ^ u r : ℕ) : ℝ) := by positivity
      have hmul1 := mul_le_mul_of_nonneg_left hlk hqnn
      have hmul2 : 3 * (((c r + 2 ^ u r - 1) / 2 ^ u r : ℕ) : ℝ) *
            (C_lk * (2 ^ u r : ℝ) * (1 + (u r : ℝ)) * (1 + (u r : ℝ)) ^ κ) =
          3 * C_lk * ((((c r + 2 ^ u r - 1) / 2 ^ u r : ℕ) : ℝ) * (2 ^ u r : ℝ)) *
            (1 + (u r : ℝ)) * (1 + (u r : ℝ)) ^ κ := by ring
      have hmul3 :
          3 * C_lk * ((((c r + 2 ^ u r - 1) / 2 ^ u r : ℕ) : ℝ) * (2 ^ u r : ℝ)) *
            (1 + (u r : ℝ)) * (1 + (u r : ℝ)) ^ κ ≤
          3 * C_lk * ((c r : ℝ) + (2 : ℝ) ^ u r) * (1 + (u r : ℝ)) * (1 + (u r : ℝ)) ^ κ := by
        have hpos : (0 : ℝ) ≤ 3 * C_lk := by positivity
        have hpos2 : (0 : ℝ) ≤ (1 + (u r : ℝ)) * (1 + (u r : ℝ)) ^ κ := by positivity
        nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqR hpos) hpos2]
      push_cast at hmul1
      linarith
    have hpart1 :
        3 * C_lk * (c r : ℝ) * (1 + (u r : ℝ)) * (1 + (u r : ℝ)) ^ κ ≤
        6 * C_lk * ((c r * u r : ℕ) : ℝ) * (1 + (u_max : ℝ)) ^ κ := by
      rw [Nat.cast_mul]
      have hposA : (0 : ℝ) ≤ 3 * C_lk * (c r : ℝ) := by positivity
      have h1 : 3 * C_lk * (c r : ℝ) * (1 + (u r : ℝ)) ≤ 6 * C_lk * ((c r : ℝ) * (u r : ℝ)) := by
        nlinarith [mul_le_mul_of_nonneg_left h1u_le_2u hposA]
      have hposB : (0 : ℝ) ≤ 6 * C_lk * ((c r : ℝ) * (u r : ℝ)) := by positivity
      calc 3 * C_lk * (c r : ℝ) * (1 + (u r : ℝ)) * (1 + (u r : ℝ)) ^ κ
          ≤ 6 * C_lk * ((c r : ℝ) * (u r : ℝ)) * (1 + (u r : ℝ)) ^ κ :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ 6 * C_lk * ((c r : ℝ) * (u r : ℝ)) * (1 + (u_max : ℝ)) ^ κ :=
            mul_le_mul_of_nonneg_left hrpow_le hposB
    have hpart2 :
        3 * C_lk * (2 : ℝ) ^ u r * (1 + (u r : ℝ)) * (1 + (u r : ℝ)) ^ κ ≤
        3 * C_lk * (2 : ℝ) ^ u_max * (1 + (u_max : ℝ)) ^ (1 + κ) := by
      have hrew : 3 * C_lk * (2 : ℝ) ^ u r * (1 + (u r : ℝ)) * (1 + (u r : ℝ)) ^ κ =
          3 * C_lk * ((2 : ℝ) ^ u r * (1 + (u r : ℝ)) ^ (1 + κ)) := by
        rw [← h1u_rpow]; ring
      rw [hrew]
      have hm := mul_le_mul h2pow_le hrpow1_le (by positivity) (by positivity)
      nlinarith
    linarith
  have hsum_R :
      ((∑ r : Fin K_seat,
          3 * ((c r + 2 ^ u r - 1) / 2 ^ u r) * netVol K (tensorPowFun (2 ^ u r) (W r)) : ℕ) : ℝ) ≤
      12 * C_lk * ((N.size + 1 : ℕ) : ℝ) * (1 + (u_max : ℝ)) ^ κ +
      3 * C_lk * (K_seat : ℝ) * (2 : ℝ) ^ u_max * (1 + (u_max : ℝ)) ^ (1 + κ) := by
    rw [Nat.cast_sum]
    calc (∑ r : Fin K_seat,
            ((3 * ((c r + 2 ^ u r - 1) / 2 ^ u r) * netVol K (tensorPowFun (2 ^ u r) (W r)) : ℕ) : ℝ))
        ≤ ∑ r : Fin K_seat,
            (6 * C_lk * ((c r * u r : ℕ) : ℝ) * (1 + (u_max : ℝ)) ^ κ +
              3 * C_lk * (2 : ℝ) ^ u_max * (1 + (u_max : ℝ)) ^ (1 + κ)) :=
          Finset.sum_le_sum fun r _ => hterm_le r
      _ = 6 * C_lk * (∑ r : Fin K_seat, ((c r * u r : ℕ) : ℝ)) * (1 + (u_max : ℝ)) ^ κ +
          3 * C_lk * (K_seat : ℝ) * (2 : ℝ) ^ u_max * (1 + (u_max : ℝ)) ^ (1 + κ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]; ring
      _ ≤ 12 * C_lk * ((N.size + 1 : ℕ) : ℝ) * (1 + (u_max : ℝ)) ^ κ +
          3 * C_lk * (K_seat : ℝ) * (2 : ℝ) ^ u_max * (1 + (u_max : ℝ)) ^ (1 + κ) := by
          have hdegR : (∑ r : Fin K_seat, ((c r * u r : ℕ) : ℝ)) ≤ 2 * ((N.size + 1 : ℕ) : ℝ) := by
            rw [← Nat.cast_sum]
            have hle : (∑ r : Fin K_seat, c r * u r) ≤ 2 * (N.size + 1) := by omega
            exact_mod_cast hle
          have hpos : (0 : ℝ) ≤ 6 * C_lk * (1 + (u_max : ℝ)) ^ κ := by positivity
          nlinarith
  have hvolR : (netVol K N.eval : ℝ) ≤
      ((10 * N.numVerts + 5 + N.numIntEdges + nExt : ℕ) : ℝ) +
      ((∑ r : Fin K_seat,
          3 * ((c r + 2 ^ u r - 1) / 2 ^ u r) * netVol K (tensorPowFun (2 ^ u r) (W r)) : ℕ) : ℝ) := by
    exact_mod_cast hvol_nat
  linarith

/-! ### Elementary asymptotic helpers for real powers and logarithms -/

private lemma exists_nat_le_rpow (C α : ℝ) (hα : 0 < α) :
    ∃ H₀ : ℕ, 2 ≤ H₀ ∧ ∀ h : ℕ, H₀ ≤ h → C ≤ (h : ℝ) ^ α := by
  let M : ℝ := max 1 C
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMC : C ≤ M := le_max_right _ _
  let H₀ : ℕ := max 2 (Nat.ceil (M ^ (1 / α)))
  refine ⟨H₀, le_max_left _ _, fun h hh => ?_⟩
  have hceil : M ^ (1 / α) ≤ (h : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (le_max_right _ _) hh))
  have hpow : (M ^ (1 / α)) ^ α ≤ (h : ℝ) ^ α :=
    Real.rpow_le_rpow (by positivity) hceil (le_of_lt hα)
  have hcancel : (M ^ (1 / α)) ^ α = M := by
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hα), Real.rpow_one]
  linarith

private lemma pow_le_two_pow_linear (B : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x → x ^ B ≤ (2 : ℝ) ^ (c * x) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  let α : ℝ := c * Real.log 2
  have hα : 0 < α := mul_pos hc hlog2
  let X₀ : ℝ := max 2 (((Nat.factorial (B + 1) : ℝ) / α ^ (B + 1)))
  refine ⟨X₀, le_max_left _ _, fun x hx => ?_⟩
  have hx0 : 0 ≤ x := by linarith [le_max_left 2 ((Nat.factorial (B + 1) : ℝ) / α ^ (B + 1))]
  have hfac_pos : (0 : ℝ) < (Nat.factorial (B + 1) : ℝ) := by positivity
  have hα_pos : (0 : ℝ) < α ^ (B + 1) := by positivity
  have hx_ge : (Nat.factorial (B + 1) : ℝ) / α ^ (B + 1) ≤ x :=
    (le_max_right _ _).trans hx
  have h1le : (1 : ℝ) ≤ α ^ (B + 1) * x / (Nat.factorial (B + 1) : ℝ) := by
    rw [le_div_iff₀ hfac_pos, one_mul]
    exact (div_le_iff₀ hα_pos).mp hx_ge |>.trans_eq (mul_comm _ _)
  have hexp : (α * x) ^ (B + 1) / (Nat.factorial (B + 1) : ℝ) ≤ Real.exp (α * x) :=
    Real.pow_div_factorial_le_exp (α * x) (by positivity) (B + 1)
  have htwo : Real.exp (α * x) = (2 : ℝ) ^ (c * x) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1; dsimp only [α]; ring
  have hmul : x ^ B ≤ (α * x) ^ (B + 1) / (Nat.factorial (B + 1) : ℝ) := by
    have hrew : (α * x) ^ (B + 1) / (Nat.factorial (B + 1) : ℝ) =
        x ^ B * (α ^ (B + 1) * x / (Nat.factorial (B + 1) : ℝ)) := by
      rw [mul_pow, pow_succ]; ring
    rw [hrew]
    calc x ^ B = x ^ B * 1 := (mul_one _).symm
      _ ≤ x ^ B * (α ^ (B + 1) * x / (Nat.factorial (B + 1) : ℝ)) :=
          mul_le_mul_of_nonneg_left h1le (by positivity)
  linarith

private lemma log2_sq_le_linear (C c : ℝ) (hC : 0 < C) (hc : 0 < c) :
    ∃ H₀ : ℕ, 2 ≤ H₀ ∧ ∀ h : ℕ, H₀ ≤ h →
      C * ((Nat.log2 h + 1 : ℕ) : ℝ) ^ 2 ≤ c * (h : ℝ) := by
  obtain ⟨X₀, hX₀2, hX₀⟩ := pow_le_two_pow_linear 3 1 (by norm_num)
  let K₀ : ℕ := max (Nat.ceil X₀) (Nat.ceil (2 * C / c)) + 1
  let H₀ : ℕ := max 2 (2 ^ K₀)
  refine ⟨H₀, le_max_left _ _, fun h hh => ?_⟩
  have hpow_le : 2 ^ K₀ ≤ h := (le_max_right _ _).trans hh
  have hk_ge : K₀ ≤ Nat.log2 h := by
    have h1 : 1 ≤ 2 ^ K₀ := Nat.one_le_two_pow
    rw [Nat.le_log2 (by omega)]
    exact hpow_le
  set k : ℕ := Nat.log2 h + 1
  have hk_ge_X₀ : X₀ ≤ (k : ℝ) := by
    have : Nat.ceil X₀ ≤ k := by omega
    exact (Nat.le_ceil X₀).trans (by exact_mod_cast this)
  have hk_ge_C : 2 * C / c ≤ (k : ℝ) := by
    have : Nat.ceil (2 * C / c) ≤ k := by omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast this)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hcube : (k : ℝ) ^ 3 ≤ (2 : ℝ) ^ (k : ℝ) := by
    simpa using hX₀ (k : ℝ) hk_ge_X₀
  have h2k_le : (2 : ℝ) ^ (k : ℝ) ≤ 2 * (h : ℝ) := by
    rw [Real.rpow_natCast]
    have hnat : 2 ^ k ≤ 2 * h := by
      have hlog : 2 ^ Nat.log2 h ≤ h := Nat.log2_self_le (by omega)
      have : 2 ^ k = 2 * 2 ^ Nat.log2 h := by simp [k, pow_succ']
      omega
    exact_mod_cast hnat
  have hC_div : C / (k : ℝ) ≤ c / 2 := by
    rw [div_le_iff₀ hk_pos]
    have := (div_le_iff₀ hc).mp hk_ge_C
    linarith
  have hrew : C * (k : ℝ) ^ 2 = (C / (k : ℝ)) * (k : ℝ) ^ 3 := by
    field_simp
  rw [hrew]
  calc (C / (k : ℝ)) * (k : ℝ) ^ 3
      ≤ (c / 2) * (k : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hC_div (by positivity)
    _ ≤ (c / 2) * (2 * (h : ℝ)) := mul_le_mul_of_nonneg_left (hcube.trans h2k_le) (by positivity)
    _ = c * (h : ℝ) := by ring

private lemma dummy_padding_le_half_n (C_B : ℝ) (hCB : 0 < C_B) (C_seat : ℕ) :
    ∃ H₀ : ℕ, 2 ≤ H₀ ∧ ∀ h : ℕ, H₀ ≤ h →
      C_B * ((C_seat * (Nat.log2 h + 1) : ℕ) : ℝ) *
        (2 : ℝ) ^ (Nat.floor ((h : ℝ) ^ ((3 : ℝ) / 8))) *
        (1 + (h : ℝ) ^ ((3 : ℝ) / 8)) ^ (2 : ℝ) ≤ (2 : ℝ) ^ (h - 1) := by
  let C' : ℝ := 4 * C_B * ((C_seat + 1 : ℕ) : ℝ)
  have hC' : 0 < C' := by positivity
  obtain ⟨X₁, _, hX₁⟩ := pow_le_two_pow_linear 3 (1 / 4 : ℝ) (by norm_num)
  obtain ⟨X₂, _, hX₂⟩ := pow_le_two_pow_linear 1 (1 / 8 : ℝ) (by norm_num)
  let H₀ : ℕ := max 64 (max (Nat.ceil X₁) (max (Nat.ceil X₂) (Nat.ceil C' + 1)))
  refine ⟨H₀, by omega, fun h hh => ?_⟩
  have h64 : 64 ≤ h := le_trans (le_max_left _ _) hh
  have hX₁h : X₁ ≤ (h : ℝ) := (Nat.le_ceil X₁).trans (by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hh)
  have hX₂h : X₂ ≤ (h : ℝ) := (Nat.le_ceil X₂).trans (by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hh)
  have hC'h : C' ≤ (h : ℝ) := (Nat.le_ceil C').trans (by exact_mod_cast (show Nat.ceil C' ≤ h by omega))
  have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast (show 1 ≤ h by omega)
  have h38_le_12 : (h : ℝ) ^ ((3 : ℝ) / 8) ≤ (h : ℝ) ^ ((1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num)
  have h12_le_h8 : (h : ℝ) ^ ((1 : ℝ) / 2) ≤ (h : ℝ) / 8 := by
    have hsq : ((h : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 ≤ ((h : ℝ) / 8) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
      have hh64 : (64 : ℝ) ≤ (h : ℝ) := by exact_mod_cast h64
      nlinarith
    have hnn1 : 0 ≤ (h : ℝ) ^ ((1 : ℝ) / 2) := by positivity
    have hnn2 : 0 ≤ (h : ℝ) / 8 := by positivity
    nlinarith [sq_nonneg ((h : ℝ) ^ ((1 : ℝ) / 2) - (h : ℝ) / 8)]
  have hfloor_le : ((Nat.floor ((h : ℝ) ^ ((3 : ℝ) / 8)) : ℕ) : ℝ) ≤ (h : ℝ) / 8 :=
    (Nat.floor_le (by positivity)).trans (h38_le_12.trans h12_le_h8)
  have hpow2_le : (2 : ℝ) ^ (Nat.floor ((h : ℝ) ^ ((3 : ℝ) / 8))) ≤ (2 : ℝ) ^ ((h : ℝ) / 8) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hfloor_le
  have hlog_le : ((Nat.log2 h + 1 : ℕ) : ℝ) ≤ (h : ℝ) := by
    have : Nat.log2 h + 1 ≤ h := by
      have := Nat.log2_self_le (show h ≠ 0 by omega)
      have := Nat.lt_two_pow_self (n := Nat.log2 h)
      omega
    exact_mod_cast this
  have h1h_le : 1 + (h : ℝ) ^ ((3 : ℝ) / 8) ≤ 2 * (h : ℝ) := by
    have : (h : ℝ) ^ ((3 : ℝ) / 8) ≤ (h : ℝ) := by linarith
    linarith
  have hsq_le : (1 + (h : ℝ) ^ ((3 : ℝ) / 8)) ^ (2 : ℝ) ≤ 4 * (h : ℝ) ^ 2 := by
    have h1 : (1 + (h : ℝ) ^ ((3 : ℝ) / 8)) ^ (2 : ℝ) = (1 + (h : ℝ) ^ ((3 : ℝ) / 8)) ^ (2 : ℕ) := by
      exact_mod_cast Real.rpow_natCast (1 + (h : ℝ) ^ ((3 : ℝ) / 8)) 2
    rw [h1]
    have hnn : 0 ≤ 1 + (h : ℝ) ^ ((3 : ℝ) / 8) := by positivity
    nlinarith
  have hCseat : ((C_seat * (Nat.log2 h + 1) : ℕ) : ℝ) ≤ ((C_seat + 1 : ℕ) : ℝ) * (h : ℝ) := by
    rw [Nat.cast_mul]
    have h1 : (C_seat : ℝ) ≤ ((C_seat + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ C_seat
    exact mul_le_mul h1 hlog_le (by positivity) (by positivity)
  have hpoly : C_B * ((C_seat * (Nat.log2 h + 1) : ℕ) : ℝ) * (1 + (h : ℝ) ^ ((3 : ℝ) / 8)) ^ (2 : ℝ) ≤
      C' * (h : ℝ) ^ 3 := by
    have h1 : C_B * ((C_seat * (Nat.log2 h + 1) : ℕ) : ℝ) ≤
        C_B * (((C_seat + 1 : ℕ) : ℝ) * (h : ℝ)) :=
      mul_le_mul_of_nonneg_left hCseat (le_of_lt hCB)
    calc C_B * ((C_seat * (Nat.log2 h + 1) : ℕ) : ℝ) * (1 + (h : ℝ) ^ ((3 : ℝ) / 8)) ^ (2 : ℝ)
        ≤ (C_B * (((C_seat + 1 : ℕ) : ℝ) * (h : ℝ))) * (4 * (h : ℝ) ^ 2) :=
          mul_le_mul h1 hsq_le (by positivity) (by positivity)
      _ = C' * (h : ℝ) ^ 3 := by dsimp only [C']; ring
  have hC'2 : C' ≤ (2 : ℝ) ^ ((1 / 8 : ℝ) * (h : ℝ)) := by
    have := hX₂ (h : ℝ) hX₂h; simp only [pow_one] at this; linarith
  have hh3 : (h : ℝ) ^ 3 ≤ (2 : ℝ) ^ ((1 / 4 : ℝ) * (h : ℝ)) := hX₁ (h : ℝ) hX₁h
  have hexp_sum : (1 / 8 : ℝ) * (h : ℝ) + (1 / 4 : ℝ) * (h : ℝ) + (h : ℝ) / 8 ≤ ((h - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (show 1 ≤ h by omega), Nat.cast_one]
    have hh64 : (64 : ℝ) ≤ (h : ℝ) := by exact_mod_cast h64
    linarith
  have h2comb :
      (2 : ℝ) ^ ((1 / 8 : ℝ) * (h : ℝ)) * (2 : ℝ) ^ ((1 / 4 : ℝ) * (h : ℝ)) * (2 : ℝ) ^ ((h : ℝ) / 8) ≤
      (2 : ℝ) ^ (h - 1) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_sum
  have hrew :
      C_B * ((C_seat * (Nat.log2 h + 1) : ℕ) : ℝ) *
        (2 : ℝ) ^ (Nat.floor ((h : ℝ) ^ ((3 : ℝ) / 8))) *
        (1 + (h : ℝ) ^ ((3 : ℝ) / 8)) ^ (2 : ℝ) =
      (C_B * ((C_seat * (Nat.log2 h + 1) : ℕ) : ℝ) * (1 + (h : ℝ) ^ ((3 : ℝ) / 8)) ^ (2 : ℝ)) *
        (2 : ℝ) ^ (Nat.floor ((h : ℝ) ^ ((3 : ℝ) / 8))) := by ring
  rw [hrew]
  have h1 : C' * (h : ℝ) ^ 3 ≤ (2 : ℝ) ^ ((1 / 8 : ℝ) * (h : ℝ)) * (2 : ℝ) ^ ((1 / 4 : ℝ) * (h : ℝ)) :=
    mul_le_mul hC'2 hh3 (by positivity) (by positivity)
  calc (C_B * ((C_seat * (Nat.log2 h + 1) : ℕ) : ℝ) * (1 + (h : ℝ) ^ ((3 : ℝ) / 8)) ^ (2 : ℝ)) *
          (2 : ℝ) ^ (Nat.floor ((h : ℝ) ^ ((3 : ℝ) / 8)))
      ≤ (C' * (h : ℝ) ^ 3) * (2 : ℝ) ^ ((h : ℝ) / 8) :=
        mul_le_mul hpoly hpow2_le (by positivity) (by positivity)
    _ ≤ ((2 : ℝ) ^ ((1 / 8 : ℝ) * (h : ℝ)) * (2 : ℝ) ^ ((1 / 4 : ℝ) * (h : ℝ))) * (2 : ℝ) ^ ((h : ℝ) / 8) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ (2 : ℝ) ^ (h - 1) := h2comb

/-- Inner `ν`-step induction at fixed `n` (separated from batching for fast elaboration). -/
private lemma inner_nu_steps_ind
    (k₁ : Type) [Field k₁]
    (δ₀ β A₀ b_top a : ℝ) (ν C_seat n₀ : ℕ) (C_a : ℝ)
    (hδ₀ : 0 < δ₀) (hδ₀_hi : δ₀ ≤ 1 / 10)
    (hA₀ : 0 < A₀) (hb_top : b_top = β + (1 + 2 * δ₀) * A₀) (hb_top_le : b_top ≤ 3 / 8)
    (hν : 1 ≤ ν) (ha : a = A₀ / (ν : ℝ))
    (hCa : 0 < C_a)
    (hStep : ∀ (n : ℕ), n₀ ≤ n →
      let h : ℕ := Nat.clog 2 n
      ∀ (b : ℝ), β ≤ b → b ≤ 1 / 2 →
        ∀ (e m : ℕ), 1 ≤ e → n ≤ m → (m : ℝ) ≤ (n : ℝ) ^ ((11 : ℝ) / 10) →
          (e : ℝ) ≤ (m : ℝ) * (h : ℝ) ^ (-(2 * a)) →
          ∀ (N : TensorNet k₁ e),
            N.size ≤ m →
            (∀ v : Fin N.numVerts, (N.deg v : ℝ) ≤ (h : ℝ) ^ b) →
            (∃ (K_in : ℕ) (u_in : Fin K_in → ℕ)
                (W_in : ∀ r : Fin K_in, (Fin (u_in r) → Bool) → k₁),
              K_in ≤ C_seat * (Nat.log2 h + 1) ∧
              (∀ r : Fin K_in,
                ∃ hu : 1 ≤ u_in r,
                  (u_in r : ℝ) ≤ (h : ℝ) ^ b ∧
                  ∀ y : Fin (u_in r) → Bool,
                    y ⟨0, hu⟩ = false → W_in r y = 1) ∧
              (∀ v : Fin N.numVerts,
                N.deg v ≤ 3 ∨
                ∃ (r : Fin K_in) (hdeg : N.deg v = u_in r),
                  ∀ y : Fin (N.deg v) → Bool,
                    N.table v y = W_in r (fun q => y (Fin.cast hdeg.symm q)))) →
            ∃ (d : ℕ) (N' : TensorNet k₁ (d * e)),
              1 ≤ d ∧
              (d : ℝ) ≤ (2 : ℝ) ^ (C_a * ((Nat.log2 h + 1 : ℕ) : ℝ) ^ 2) ∧
              N'.eval = tensorPowFun d N.eval ∧
              (N'.size : ℝ) ≤ (m : ℝ) * (d : ℝ) * (h : ℝ) ^ (-(1 - δ₀) * a) ∧
              ∃ (K_out : ℕ) (u_out : Fin K_out → ℕ)
                (W_out : ∀ r : Fin K_out, (Fin (u_out r) → Bool) → k₁),
                K_out ≤ C_seat * (Nat.log2 h + 1) ∧
                (∀ r : Fin K_out,
                  ∃ hu : 1 ≤ u_out r,
                    (u_out r : ℝ) ≤ 2 * (h : ℝ) ^ (b + (1 + δ₀) * a) ∧
                    ∀ y : Fin (u_out r) → Bool,
                      y ⟨0, hu⟩ = false → W_out r y = 1) ∧
                (∀ v : Fin N'.numVerts,
                  N'.deg v ≤ 3 ∨
                  ∃ (r : Fin K_out) (hdeg : N'.deg v = u_out r),
                    ∀ y : Fin (N'.deg v) → Bool,
                      N'.table v y = W_out r (fun q => y (Fin.cast hdeg.symm q))))
    (n m : ℕ) (hn_ge_n₀ : n₀ ≤ n) (hn2 : 2 ≤ n)
    (hm_le : (m : ℝ) ≤ (n : ℝ) ^ ((21 : ℝ) / 20))
    (N₀ : TensorNet k₁ n) (hN₀_triv : N₀.isTrivalent) (hN₀_sz : N₀.size ≤ m)
    (h : ℕ) (hh_eq : h = Nat.clog 2 n)
    (hh1 : (1 : ℝ) ≤ (h : ℝ))
    (h3_le : (3 : ℝ) ≤ (h : ℝ) ^ β)
    (h2_δa : (2 : ℝ) ≤ (h : ℝ) ^ (δ₀ * a))
    (h2_1δa : (2 : ℝ) ≤ (h : ℝ) ^ ((1 - δ₀) * a))
    (hD_exp : (ν : ℝ) * C_a * ((Nat.log2 h + 1 : ℕ) : ℝ) ^ 2 ≤ (1 / 100 : ℝ) * (h : ℝ))
    (h2h_le_n : (2 : ℝ) ^ ((1 / 100 : ℝ) * (h : ℝ)) ≤ (n : ℝ) ^ ((1 / 50 : ℝ)))
    (h8h2a_le : 8 * (h : ℝ) ^ (2 * a) ≤ (n : ℝ) ^ ((1 / 50 : ℝ))) :
    ∀ i : ℕ, i ≤ ν →
      ∃ (D : ℕ) (Ni : TensorNet k₁ (D * n)),
        1 ≤ D ∧
        (D : ℝ) ≤ (2 : ℝ) ^ ((i : ℝ) * C_a * ((Nat.log2 h + 1 : ℕ) : ℝ) ^ 2) ∧
        Ni.eval = tensorPowFun D N₀.eval ∧
        (Ni.size : ℝ) ≤ (D : ℝ) * ((m : ℝ) * (h : ℝ) ^ (-(i : ℝ) * (1 - δ₀) * a) +
          4 * (n : ℝ) * (h : ℝ) ^ ((1 + δ₀) * a)) ∧
        (∀ v : Fin Ni.numVerts, (Ni.deg v : ℝ) ≤ (h : ℝ) ^ (β + (i : ℝ) * (1 + 2 * δ₀) * a)) ∧
        ∃ (K_i : ℕ) (u_i : Fin K_i → ℕ) (W_i : ∀ r : Fin K_i, (Fin (u_i r) → Bool) → k₁),
          K_i ≤ C_seat * (Nat.log2 h + 1) ∧
          (∀ r : Fin K_i, ∃ hu : 1 ≤ u_i r,
            (u_i r : ℝ) ≤ (h : ℝ) ^ (β + (i : ℝ) * (1 + 2 * δ₀) * a) ∧
            ∀ y : Fin (u_i r) → Bool, y ⟨0, hu⟩ = false → W_i r y = 1) ∧
          (∀ v : Fin Ni.numVerts, Ni.deg v ≤ 3 ∨
            ∃ (r : Fin K_i) (hdeg : Ni.deg v = u_i r),
              ∀ y : Fin (Ni.deg v) → Bool, Ni.table v y = W_i r (fun q => y (Fin.cast hdeg.symm q))) := by
  have ha_pos : 0 < a := by rw [ha]; positivity
  have hh_pos : (0 : ℝ) < (h : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  intro i hi
  induction i with
  | zero =>
    let e0 : Fin n ≃ Fin (1 * n) := finCongr (one_mul n).symm
    let N1 : TensorNet k₁ (1 * n) := reindexExt e0 N₀
    refine ⟨1, N1, le_rfl, ?_, ?_, ?_, ?_, 0, Fin.elim0, fun r => Fin.elim0 r, Nat.zero_le _,
      fun r => Fin.elim0 r, fun v => Or.inl (hN₀_triv v)⟩
    · simp
    · funext x
      rw [reindexExt_eval]
      unfold tensorPowFun
      rw [Fin.prod_univ_one]
      congr 1
    · have hsz : N1.size = N₀.size := reindexExt_size e0 N₀
      rw [hsz]
      simp only [Nat.cast_one, one_mul, Nat.cast_zero, neg_zero, zero_mul, Real.rpow_zero, mul_one]
      have hm0 : (N₀.size : ℝ) ≤ (m : ℝ) := by exact_mod_cast hN₀_sz
      have hpos : (0 : ℝ) ≤ 4 * (n : ℝ) * (h : ℝ) ^ ((1 + δ₀) * a) := by positivity
      linarith only [hm0, hpos]
    · intro v
      simp only [Nat.cast_zero, zero_mul, add_zero]
      have hv : (N1.deg v : ℝ) ≤ 3 := by exact_mod_cast hN₀_triv v
      linarith only [hv, h3_le]
  | succ i ih =>
    obtain ⟨D, Ni, hD1, hD_bd, hNi_eval, hNi_sz, hNi_deg, K_i, u_i, W_i, hKi_le, hui, hNi_v⟩ :=
      ih (by omega)
    let bi : ℝ := β + (i : ℝ) * (1 + 2 * δ₀) * a
    have hbi_lo : β ≤ bi := by
      dsimp only [bi]
      have hnn : (0 : ℝ) ≤ (i : ℝ) * (1 + 2 * δ₀) * a := by positivity
      linarith only [hnn]
    have hbi_hi : bi ≤ 1 / 2 := by
      have hi_le : (i : ℝ) ≤ (ν : ℝ) := by exact_mod_cast (show i ≤ ν by omega)
      have hmul : (i : ℝ) * a ≤ A₀ := by
        rw [ha, mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < (ν : ℝ))]
        exact (mul_le_mul_of_nonneg_right hi_le (le_of_lt hA₀)).trans_eq (mul_comm _ _)
      have hle_btop : bi ≤ b_top := by
        dsimp only [bi]; rw [hb_top]
        have hrew : (i : ℝ) * (1 + 2 * δ₀) * a = (1 + 2 * δ₀) * ((i : ℝ) * a) := by ring
        rw [hrew]
        nlinarith only [hmul, hδ₀]
      linarith only [hle_btop, hb_top_le]
    let ei : ℕ := D * n
    let Mi : ℕ := max Ni.size (Nat.ceil ((ei : ℝ) * (h : ℝ) ^ (2 * a)))
    have hei_pos : 1 ≤ ei := Nat.mul_pos hD1 (by omega)
    have hn_le_Mi : n ≤ Mi := by
      have h1 : ei ≤ Ni.size := by unfold TensorNet.size; omega
      have h2 : n ≤ ei := Nat.le_mul_of_pos_left n hD1
      exact le_trans (le_trans h2 h1) (le_max_left _ _)
    have hei_le_Mi : (ei : ℝ) ≤ (Mi : ℝ) * (h : ℝ) ^ (-(2 * a)) := by
      have h1 : (ei : ℝ) * (h : ℝ) ^ (2 * a) ≤ (Mi : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
      calc (ei : ℝ) = ((ei : ℝ) * (h : ℝ) ^ (2 * a)) * (h : ℝ) ^ (-(2 * a)) := by
            rw [mul_assoc, ← Real.rpow_add hh_pos, add_neg_cancel, Real.rpow_zero, mul_one]
        _ ≤ (Mi : ℝ) * (h : ℝ) ^ (-(2 * a)) := mul_le_mul_of_nonneg_right h1 (by positivity)
    have hD_le_n50 : (D : ℝ) ≤ (n : ℝ) ^ ((1 / 50 : ℝ)) := by
      have hi_le : (i : ℝ) ≤ (ν : ℝ) := by exact_mod_cast (show i ≤ ν by omega)
      have hexp : (i : ℝ) * C_a * ((Nat.log2 h + 1 : ℕ) : ℝ) ^ 2 ≤ (1 / 100 : ℝ) * (h : ℝ) := by
        have h1 : (i : ℝ) * C_a * ((Nat.log2 h + 1 : ℕ) : ℝ) ^ 2 ≤
            (ν : ℝ) * C_a * ((Nat.log2 h + 1 : ℕ) : ℝ) ^ 2 := by
          gcongr
        linarith only [h1, hD_exp]
      exact hD_bd.trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans h2h_le_n)
    have hMi_sum : (Mi : ℝ) ≤ (Ni.size : ℝ) + 2 * (D : ℝ) * (n : ℝ) * (h : ℝ) ^ (2 * a) := by
      have h1 : (Mi : ℝ) = max (Ni.size : ℝ) ((Nat.ceil ((ei : ℝ) * (h : ℝ) ^ (2 * a)) : ℕ) : ℝ) := by
        simp [Mi]
      rw [h1]
      have hceil : ((Nat.ceil ((ei : ℝ) * (h : ℝ) ^ (2 * a)) : ℕ) : ℝ) ≤
          (ei : ℝ) * (h : ℝ) ^ (2 * a) + 1 :=
        le_of_lt (Nat.ceil_lt_add_one (by positivity))
      have h1le : (1 : ℝ) ≤ (D : ℝ) * (n : ℝ) * (h : ℝ) ^ (2 * a) := by
        have hD' : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
        have h2a : (1 : ℝ) ≤ (h : ℝ) ^ (2 * a) := Real.one_le_rpow hh1 (by positivity)
        have hDn : (1 : ℝ) ≤ (D : ℝ) * (n : ℝ) := by nlinarith only [hD', hn1]
        nlinarith only [hDn, h2a]
      have heiR : (ei : ℝ) = (D : ℝ) * (n : ℝ) := by simp [ei]
      have hceil' : ((Nat.ceil ((ei : ℝ) * (h : ℝ) ^ (2 * a)) : ℕ) : ℝ) ≤
          (D : ℝ) * (n : ℝ) * (h : ℝ) ^ (2 * a) + 1 := by
        rw [← heiR]; exact hceil
      have hnn1 : (0 : ℝ) ≤ 2 * (D : ℝ) * (n : ℝ) * (h : ℝ) ^ (2 * a) := by positivity
      have hnn2 : (0 : ℝ) ≤ (Ni.size : ℝ) := by positivity
      exact max_le (by linarith only [hnn1]) (by linarith only [hceil', h1le, hnn2])
    have hMi_le : (Mi : ℝ) ≤ (n : ℝ) ^ ((11 : ℝ) / 10) := by
      have h1_le_h2a : (1 : ℝ) ≤ (h : ℝ) ^ (2 * a) := Real.one_le_rpow hh1 (by positivity)
      have h1δ_le_2a : (h : ℝ) ^ ((1 + δ₀) * a) ≤ (h : ℝ) ^ (2 * a) :=
        Real.rpow_le_rpow_of_exponent_le hh1 (by nlinarith only [hδ₀_hi, ha_pos])
      have hneg_le1 : (h : ℝ) ^ (-(i : ℝ) * (1 - δ₀) * a) ≤ 1 := by
        apply Real.rpow_le_one_of_one_le_of_nonpos hh1
        have h1 : (0 : ℝ) ≤ (i : ℝ) * (1 - δ₀) := by nlinarith only [Nat.cast_nonneg (α := ℝ) i, hδ₀_hi]
        nlinarith only [h1, ha_pos]
      have hNi_bd2 : (Ni.size : ℝ) ≤ (D : ℝ) * ((m : ℝ) + 4 * (n : ℝ) * (h : ℝ) ^ (2 * a)) := by
        have h1 : (m : ℝ) * (h : ℝ) ^ (-(i : ℝ) * (1 - δ₀) * a) ≤ (m : ℝ) := by
          calc (m : ℝ) * (h : ℝ) ^ (-(i : ℝ) * (1 - δ₀) * a) ≤ (m : ℝ) * 1 :=
                mul_le_mul_of_nonneg_left hneg_le1 (by positivity)
            _ = (m : ℝ) := mul_one _
        have h2 : 4 * (n : ℝ) * (h : ℝ) ^ ((1 + δ₀) * a) ≤ 4 * (n : ℝ) * (h : ℝ) ^ (2 * a) :=
          mul_le_mul_of_nonneg_left h1δ_le_2a (by positivity)
        exact hNi_sz.trans (mul_le_mul_of_nonneg_left (by linarith only [h1, h2]) (by positivity))
      have h6n : 6 * (n : ℝ) * (h : ℝ) ^ (2 * a) ≤ (n : ℝ) ^ ((21 : ℝ) / 20) := by
        have h1 : 6 * (h : ℝ) ^ (2 * a) ≤ (n : ℝ) ^ ((1 / 20 : ℝ)) := by
          have h12 : (n : ℝ) ^ ((1 / 50 : ℝ)) ≤ (n : ℝ) ^ ((1 / 20 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
          linarith only [h8h2a_le, h12, h1_le_h2a]
        calc 6 * (n : ℝ) * (h : ℝ) ^ (2 * a)
            = (n : ℝ) * (6 * (h : ℝ) ^ (2 * a)) := by ring
          _ ≤ (n : ℝ) * (n : ℝ) ^ ((1 / 20 : ℝ)) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (n : ℝ) ^ ((21 : ℝ) / 20) := by
              rw [show (21 : ℝ) / 20 = 1 + 1 / 20 by norm_num, Real.rpow_add hn_pos, Real.rpow_one]
      have h2_le_n50 : (2 : ℝ) ≤ (n : ℝ) ^ ((1 / 50 : ℝ)) := by linarith only [h1_le_h2a, h8h2a_le]
      calc (Mi : ℝ)
          ≤ (D : ℝ) * ((m : ℝ) + 6 * (n : ℝ) * (h : ℝ) ^ (2 * a)) := by linarith only [hMi_sum, hNi_bd2]
        _ ≤ (D : ℝ) * (2 * (n : ℝ) ^ ((21 : ℝ) / 20)) :=
            mul_le_mul_of_nonneg_left (by linarith only [hm_le, h6n]) (by positivity)
        _ ≤ (n : ℝ) ^ ((1 / 50 : ℝ)) * ((n : ℝ) ^ ((1 / 50 : ℝ)) * (n : ℝ) ^ ((21 : ℝ) / 20)) := by
            have h1 := mul_le_mul_of_nonneg_right h2_le_n50 (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ ((21 : ℝ) / 20))
            exact mul_le_mul hD_le_n50 h1 (by positivity) (by positivity)
        _ = (n : ℝ) ^ ((109 : ℝ) / 100) := by
            rw [← mul_assoc, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
            congr 1; norm_num
        _ ≤ (n : ℝ) ^ ((11 : ℝ) / 10) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    have hStepN := hStep n hn_ge_n₀
    dsimp only at hStepN
    rw [← hh_eq] at hStepN
    obtain ⟨d, N', hd1, hd_bd, hN'_eval, hN'_sz, K_out, u_out, W_out, hKout_le, huout, hN'_v⟩ :=
      hStepN bi hbi_lo hbi_hi ei Mi hei_pos hn_le_Mi hMi_le hei_le_Mi Ni
        (le_max_left _ _) hNi_deg ⟨K_i, u_i, W_i, hKi_le, hui, hNi_v⟩
    let eCast : Fin (d * (D * n)) ≃ Fin ((d * D) * n) := finCongr (Nat.mul_assoc d D n).symm
    let Nnext : TensorNet k₁ ((d * D) * n) := reindexExt eCast N'
    have hbi_next : β + ((i + 1 : ℕ) : ℝ) * (1 + 2 * δ₀) * a = bi + (1 + 2 * δ₀) * a := by
      dsimp only [bi]; push_cast; ring
    have hu_step : 2 * (h : ℝ) ^ (bi + (1 + δ₀) * a) ≤ (h : ℝ) ^ (bi + (1 + 2 * δ₀) * a) := by
      have hrew : (h : ℝ) ^ (bi + (1 + 2 * δ₀) * a) =
          (h : ℝ) ^ (δ₀ * a) * (h : ℝ) ^ (bi + (1 + δ₀) * a) := by
        rw [← Real.rpow_add hh_pos]; congr 1; ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right h2_δa (by positivity)
    refine ⟨d * D, Nnext, Nat.mul_pos hd1 hD1, ?_, ?_, ?_, ?_, K_out, u_out, W_out, hKout_le, ?_, ?_⟩
    · rw [Nat.cast_mul]
      calc (d : ℝ) * (D : ℝ)
          ≤ (2 : ℝ) ^ (C_a * ((Nat.log2 h + 1 : ℕ) : ℝ) ^ 2) *
            (2 : ℝ) ^ ((i : ℝ) * C_a * ((Nat.log2 h + 1 : ℕ) : ℝ) ^ 2) :=
            mul_le_mul hd_bd hD_bd (by positivity) (by positivity)
        _ = (2 : ℝ) ^ (((i + 1 : ℕ) : ℝ) * C_a * ((Nat.log2 h + 1 : ℕ) : ℝ) ^ 2) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; push_cast; ring
    · funext x
      rw [reindexExt_eval, hN'_eval, hNi_eval, tensorPowFun_mul]
      rfl
    · have hsz_eq : Nnext.size = N'.size := reindexExt_size eCast N'
      rw [hsz_eq]
      have hneg_half : (h : ℝ) ^ (-(1 - δ₀) * a) ≤ 1 / 2 := by
        rw [show -(1 - δ₀) * a = -((1 - δ₀) * a) by ring, Real.rpow_neg (le_of_lt hh_pos)]
        exact (inv_le_comm₀ (by positivity) (by norm_num)).mpr (by linarith only [h2_1δa])
      have h2a_step : (h : ℝ) ^ (2 * a) * (h : ℝ) ^ (-(1 - δ₀) * a) = (h : ℝ) ^ ((1 + δ₀) * a) := by
        rw [← Real.rpow_add hh_pos]; congr 1; ring
      have hm_step : (h : ℝ) ^ (-(i : ℝ) * (1 - δ₀) * a) * (h : ℝ) ^ (-(1 - δ₀) * a) =
          (h : ℝ) ^ (-((i + 1 : ℕ) : ℝ) * (1 - δ₀) * a) := by
        rw [← Real.rpow_add hh_pos]; congr 1; push_cast; ring
      have hsub : (Mi : ℝ) ≤ (D : ℝ) * ((m : ℝ) * (h : ℝ) ^ (-(i : ℝ) * (1 - δ₀) * a) +
          4 * (n : ℝ) * (h : ℝ) ^ ((1 + δ₀) * a) + 2 * (n : ℝ) * (h : ℝ) ^ (2 * a)) := by
        linarith only [hMi_sum, hNi_sz]
      have h4half :
          4 * (n : ℝ) * (h : ℝ) ^ ((1 + δ₀) * a) * (h : ℝ) ^ (-(1 - δ₀) * a) ≤
          2 * (n : ℝ) * (h : ℝ) ^ ((1 + δ₀) * a) := by
        have hpos : (0 : ℝ) ≤ 4 * (n : ℝ) * (h : ℝ) ^ ((1 + δ₀) * a) := by positivity
        calc 4 * (n : ℝ) * (h : ℝ) ^ ((1 + δ₀) * a) * (h : ℝ) ^ (-(1 - δ₀) * a)
            ≤ 4 * (n : ℝ) * (h : ℝ) ^ ((1 + δ₀) * a) * (1 / 2) :=
              mul_le_mul_of_nonneg_left hneg_half hpos
          _ = 2 * (n : ℝ) * (h : ℝ) ^ ((1 + δ₀) * a) := by ring
      rw [Nat.cast_mul]
      calc (N'.size : ℝ)
          ≤ (Mi : ℝ) * ((d : ℝ) * (h : ℝ) ^ (-(1 - δ₀) * a)) := by linarith only [hN'_sz]
        _ ≤ (D : ℝ) * ((m : ℝ) * (h : ℝ) ^ (-(i : ℝ) * (1 - δ₀) * a) +
              4 * (n : ℝ) * (h : ℝ) ^ ((1 + δ₀) * a) + 2 * (n : ℝ) * (h : ℝ) ^ (2 * a)) *
              ((d : ℝ) * (h : ℝ) ^ (-(1 - δ₀) * a)) :=
            mul_le_mul_of_nonneg_right hsub (by positivity)
        _ = (d : ℝ) * (D : ℝ) *
              ((m : ℝ) * ((h : ℝ) ^ (-(i : ℝ) * (1 - δ₀) * a) * (h : ℝ) ^ (-(1 - δ₀) * a)) +
                4 * (n : ℝ) * (h : ℝ) ^ ((1 + δ₀) * a) * (h : ℝ) ^ (-(1 - δ₀) * a) +
                2 * (n : ℝ) * ((h : ℝ) ^ (2 * a) * (h : ℝ) ^ (-(1 - δ₀) * a))) := by ring
        _ = (d : ℝ) * (D : ℝ) *
              ((m : ℝ) * (h : ℝ) ^ (-((i + 1 : ℕ) : ℝ) * (1 - δ₀) * a) +
                4 * (n : ℝ) * (h : ℝ) ^ ((1 + δ₀) * a) * (h : ℝ) ^ (-(1 - δ₀) * a) +
                2 * (n : ℝ) * (h : ℝ) ^ ((1 + δ₀) * a)) := by rw [hm_step, h2a_step]
        _ ≤ (d : ℝ) * (D : ℝ) *
              ((m : ℝ) * (h : ℝ) ^ (-((i + 1 : ℕ) : ℝ) * (1 - δ₀) * a) +
                4 * (n : ℝ) * (h : ℝ) ^ ((1 + δ₀) * a)) :=
            mul_le_mul_of_nonneg_left (by linarith only [h4half]) (by positivity)
    · intro v
      rw [hbi_next]
      rcases hN'_v v with h3 | ⟨r, hdeg, _⟩
      · have hv3 : (Nnext.deg v : ℝ) ≤ 3 := by exact_mod_cast h3
        have hβ_le : (h : ℝ) ^ β ≤ (h : ℝ) ^ (bi + (1 + 2 * δ₀) * a) :=
          Real.rpow_le_rpow_of_exponent_le hh1 (by linarith only [hbi_lo, show (0 : ℝ) ≤ (1 + 2 * δ₀) * a by positivity])
        linarith only [hv3, h3_le, hβ_le]
      · obtain ⟨_, hu_le, _⟩ := huout r
        have hv : (Nnext.deg v : ℝ) = (u_out r : ℝ) := by exact_mod_cast hdeg
        linarith only [hv, hu_le, hu_step]
    · intro r
      obtain ⟨hu1, hu_le, hW1⟩ := huout r
      exact ⟨hu1, by rw [hbi_next]; linarith only [hu_le, hu_step], hW1⟩
    · exact hN'_v

/-- One outer compression round at fixed `n = e`: run `ν` arity-raising steps of Proposition 7.6
and reset all universal seat tables back to trivalent via `seat_table_batching`. -/
private lemma inner_nu_steps_and_batch
    (k₁ : Type) [Field k₁]
    (κ C_lk δ₀ β A₀ η b_top γ₀ γ a : ℝ) (ν C_seat n₀ : ℕ) (C_a : ℝ)
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hClk : 0 < C_lk)
    (hδ₀ : 0 < δ₀) (hδ₀_hi : δ₀ ≤ 1 / 10)
    (hβ0 : 0 < β) (hA₀ : 0 < A₀) (hη0 : 0 < η)
    (hb_top : b_top = β + (1 + 2 * δ₀) * A₀) (hb_top_le : b_top ≤ 3 / 8)
    (hγ₀ : γ₀ = (1 - δ₀) * A₀ - κ * b_top) (hγ₀_pos : 0 < γ₀) (hγ : γ = γ₀ / 2)
    (hν : 1 ≤ ν) (ha : a = A₀ / (ν : ℝ))
    (ha_eta : (1 + δ₀) * a + κ * b_top ≤ 3 * η / 4)
    (hCa : 0 < C_a) (hCseat : 1 ≤ C_seat) (hn₀ : 2 ≤ n₀)
    (hLookup : ∀ (nExt u : ℕ) (T : TensorNet k₁ nExt),
      (∀ v : Fin T.numVerts, T.deg v ≤ u) →
      (netVol k₁ (tensorPowFun (2 ^ u) T.eval) : ℝ) ≤
        C_lk * (2 ^ u : ℝ) * (T.size : ℝ) * ((1 + (u : ℝ)) ^ κ))
    (hStep : ∀ (n : ℕ), n₀ ≤ n →
      let h : ℕ := Nat.clog 2 n
      ∀ (b : ℝ), β ≤ b → b ≤ 1 / 2 →
        ∀ (e m : ℕ), 1 ≤ e → n ≤ m → (m : ℝ) ≤ (n : ℝ) ^ ((11 : ℝ) / 10) →
          (e : ℝ) ≤ (m : ℝ) * (h : ℝ) ^ (-(2 * a)) →
          ∀ (N : TensorNet k₁ e),
            N.size ≤ m →
            (∀ v : Fin N.numVerts, (N.deg v : ℝ) ≤ (h : ℝ) ^ b) →
            (∃ (K_in : ℕ) (u_in : Fin K_in → ℕ)
                (W_in : ∀ r : Fin K_in, (Fin (u_in r) → Bool) → k₁),
              K_in ≤ C_seat * (Nat.log2 h + 1) ∧
              (∀ r : Fin K_in,
                ∃ hu : 1 ≤ u_in r,
                  (u_in r : ℝ) ≤ (h : ℝ) ^ b ∧
                  ∀ y : Fin (u_in r) → Bool,
                    y ⟨0, hu⟩ = false → W_in r y = 1) ∧
              (∀ v : Fin N.numVerts,
                N.deg v ≤ 3 ∨
                ∃ (r : Fin K_in) (hdeg : N.deg v = u_in r),
                  ∀ y : Fin (N.deg v) → Bool,
                    N.table v y = W_in r (fun q => y (Fin.cast hdeg.symm q)))) →
            ∃ (d : ℕ) (N' : TensorNet k₁ (d * e)),
              1 ≤ d ∧
              (d : ℝ) ≤ (2 : ℝ) ^ (C_a * ((Nat.log2 h + 1 : ℕ) : ℝ) ^ 2) ∧
              N'.eval = tensorPowFun d N.eval ∧
              (N'.size : ℝ) ≤ (m : ℝ) * (d : ℝ) * (h : ℝ) ^ (-(1 - δ₀) * a) ∧
              ∃ (K_out : ℕ) (u_out : Fin K_out → ℕ)
                (W_out : ∀ r : Fin K_out, (Fin (u_out r) → Bool) → k₁),
                K_out ≤ C_seat * (Nat.log2 h + 1) ∧
                (∀ r : Fin K_out,
                  ∃ hu : 1 ≤ u_out r,
                    (u_out r : ℝ) ≤ 2 * (h : ℝ) ^ (b + (1 + δ₀) * a) ∧
                    ∀ y : Fin (u_out r) → Bool,
                      y ⟨0, hu⟩ = false → W_out r y = 1) ∧
                (∀ v : Fin N'.numVerts,
                  N'.deg v ≤ 3 ∨
                  ∃ (r : Fin K_out) (hdeg : N'.deg v = u_out r),
                    ∀ y : Fin (N'.deg v) → Bool,
                      N'.table v y = W_out r (fun q => y (Fin.cast hdeg.symm q)))) :
    ∃ N_in : ℕ, n₀ ≤ N_in ∧
      ∀ (n : ℕ), N_in ≤ n →
        let h : ℕ := Nat.clog 2 n
        ∀ (m : ℕ), n ≤ m → (m : ℝ) ≤ (n : ℝ) ^ ((21 : ℝ) / 20) →
          ∀ (N₀ : TensorNet k₁ n), N₀.isTrivalent → N₀.size ≤ m →
            ∃ D : ℕ, 1 ≤ D ∧
              (D : ℝ) ≤ (2 : ℝ) ^ ((ν : ℝ) * C_a * ((Nat.log2 h + 1 : ℕ) : ℝ) ^ 2) ∧
              (netVol k₁ (tensorPowFun D N₀.eval) : ℝ) ≤
                (D : ℝ) * ((m : ℝ) * (h : ℝ) ^ (-γ) + (n : ℝ) * (h : ℝ) ^ η) := by
  have ha_pos : 0 < a := by rw [ha]; positivity
  have hC_B : 0 < (15 + 12 * C_lk : ℝ) := by positivity
  obtain ⟨H₁, _, hH₁⟩ := exists_nat_le_rpow 3 β hβ0
  obtain ⟨H₂, _, hH₂⟩ := exists_nat_le_rpow 2 (δ₀ * a) (mul_pos hδ₀ ha_pos)
  obtain ⟨H₃, _, hH₃⟩ := exists_nat_le_rpow 2 ((1 - δ₀) * a) (mul_pos (by linarith only [hδ₀_hi]) ha_pos)
  obtain ⟨H₄, _, hH₄⟩ := exists_nat_le_rpow (4 * (15 + 12 * C_lk)) (γ₀ / 2) (by linarith only [hγ₀_pos])
  obtain ⟨H₅, _, hH₅⟩ := exists_nat_le_rpow (32 * (15 + 12 * C_lk)) (η / 4) (by linarith only [hη0])
  obtain ⟨H₆, _, hH₆⟩ := log2_sq_le_linear ((ν : ℝ) * C_a) (1 / 100 : ℝ) (by positivity) (by norm_num)
  obtain ⟨H₇, _, hH₇⟩ := dummy_padding_le_half_n (6 * C_lk) (by positivity) C_seat
  obtain ⟨X₈, _, hX₈⟩ := pow_le_two_pow_linear (Nat.ceil (2 * a) + 2) (1 / 100 : ℝ) (by norm_num)
  let H_all : ℕ := max 100 (max H₁ (max H₂ (max H₃ (max H₄ (max H₅ (max H₆ (max H₇ (Nat.ceil X₈ + 1))))))))
  let N_in : ℕ := max n₀ (2 ^ H_all)
  refine ⟨N_in, le_max_left _ _, fun n hn => ?_⟩
  intro h m _ hm_le N₀ hN₀_triv hN₀_sz
  have hn_ge_n₀ : n₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn_ge_2H : 2 ^ H_all ≤ n := le_trans (le_max_right _ _) hn
  have hh_ge : H_all ≤ h := by
    have h1 : n ≤ 2 ^ h := Nat.le_pow_clog (by omega : 1 < 2) n
    by_contra hlt; push Not at hlt
    have h2 : 2 ^ h < 2 ^ H_all := Nat.pow_lt_pow_right (by omega) hlt
    omega
  have h100_le : 100 ≤ h := le_trans (le_max_left _ _) hh_ge
  have hR1 : max H₁ (max H₂ (max H₃ (max H₄ (max H₅ (max H₆ (max H₇ (Nat.ceil X₈ + 1))))))) ≤ h :=
    le_trans (le_max_right _ _) hh_ge
  have hR2 : max H₂ (max H₃ (max H₄ (max H₅ (max H₆ (max H₇ (Nat.ceil X₈ + 1)))))) ≤ h :=
    le_trans (le_max_right _ _) hR1
  have hR3 : max H₃ (max H₄ (max H₅ (max H₆ (max H₇ (Nat.ceil X₈ + 1))))) ≤ h :=
    le_trans (le_max_right _ _) hR2
  have hR4 : max H₄ (max H₅ (max H₆ (max H₇ (Nat.ceil X₈ + 1)))) ≤ h :=
    le_trans (le_max_right _ _) hR3
  have hR5 : max H₅ (max H₆ (max H₇ (Nat.ceil X₈ + 1))) ≤ h :=
    le_trans (le_max_right _ _) hR4
  have hR6 : max H₆ (max H₇ (Nat.ceil X₈ + 1)) ≤ h :=
    le_trans (le_max_right _ _) hR5
  have hR7 : max H₇ (Nat.ceil X₈ + 1) ≤ h :=
    le_trans (le_max_right _ _) hR6
  have hh_pos : (0 : ℝ) < (h : ℝ) := by positivity
  have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast (show 1 ≤ h by omega)
  have h3_le : (3 : ℝ) ≤ (h : ℝ) ^ β := hH₁ h (le_trans (le_max_left _ _) hR1)
  have h2_δa : (2 : ℝ) ≤ (h : ℝ) ^ (δ₀ * a) := hH₂ h (le_trans (le_max_left _ _) hR2)
  have h2_1δa : (2 : ℝ) ≤ (h : ℝ) ^ ((1 - δ₀) * a) := hH₃ h (le_trans (le_max_left _ _) hR3)
  have h4CB_γ : 4 * (15 + 12 * C_lk) ≤ (h : ℝ) ^ (γ₀ / 2) := hH₄ h (le_trans (le_max_left _ _) hR4)
  have h32CB_η : 32 * (15 + 12 * C_lk) ≤ (h : ℝ) ^ (η / 4) := hH₅ h (le_trans (le_max_left _ _) hR5)
  have hD_exp : (ν : ℝ) * C_a * ((Nat.log2 h + 1 : ℕ) : ℝ) ^ 2 ≤ (1 / 100 : ℝ) * (h : ℝ) :=
    hH₆ h (le_trans (le_max_left _ _) hR6)
  have hpad := hH₇ h (le_trans (le_max_left _ _) hR7)
  have hX8_le : Nat.ceil X₈ + 1 ≤ h := le_trans (le_max_right _ _) hR7
  have hn_ge_pow : (2 : ℝ) ^ (h - 1) ≤ (n : ℝ) := by
    have hlt : 2 ^ (h - 1) < n := Nat.pow_pred_clog_lt_self (by omega) (by omega)
    exact_mod_cast le_of_lt hlt
  have h2h_le_n : (2 : ℝ) ^ ((1 / 100 : ℝ) * (h : ℝ)) ≤ (n : ℝ) ^ ((1 / 50 : ℝ)) := by
    have h1 : (1 / 100 : ℝ) * (h : ℝ) ≤ (1 / 50 : ℝ) * ((h - 1 : ℕ) : ℝ) := by
      have hh100 : (100 : ℝ) ≤ (h : ℝ) := by exact_mod_cast h100_le
      rw [Nat.cast_sub (show 1 ≤ h by omega), Nat.cast_one]; linarith only [hh100]
    calc (2 : ℝ) ^ ((1 / 100 : ℝ) * (h : ℝ))
        ≤ (2 : ℝ) ^ ((1 / 50 : ℝ) * ((h - 1 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
      _ = ((2 : ℝ) ^ ((h - 1 : ℕ) : ℝ)) ^ ((1 / 50 : ℝ)) := by
          rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
      _ = ((2 : ℝ) ^ (h - 1)) ^ ((1 / 50 : ℝ)) := by rw [Real.rpow_natCast]
      _ ≤ (n : ℝ) ^ ((1 / 50 : ℝ)) := Real.rpow_le_rpow (by positivity) hn_ge_pow (by norm_num)
  have h8h2a_le : 8 * (h : ℝ) ^ (2 * a) ≤ (n : ℝ) ^ ((1 / 50 : ℝ)) := by
    have hX : X₈ ≤ (h : ℝ) := (Nat.le_ceil X₈).trans (by exact_mod_cast (show Nat.ceil X₈ ≤ h by omega))
    have hpow := hX₈ (h : ℝ) hX
    have h8h : 8 * (h : ℝ) ^ (2 * a) ≤ (h : ℝ) ^ (Nat.ceil (2 * a) + 2) := by
      have h1 : (h : ℝ) ^ (2 * a) ≤ (h : ℝ) ^ (Nat.ceil (2 * a) : ℕ) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hh1 (Nat.le_ceil _)
      have h8 : (8 : ℝ) ≤ (h : ℝ) ^ 2 := by
        have hh100 : (100 : ℝ) ≤ (h : ℝ) := by exact_mod_cast h100_le
        nlinarith only [hh100]
      calc 8 * (h : ℝ) ^ (2 * a)
          ≤ (h : ℝ) ^ 2 * (h : ℝ) ^ (Nat.ceil (2 * a)) :=
            mul_le_mul h8 h1 (by positivity) (by positivity)
        _ = (h : ℝ) ^ (Nat.ceil (2 * a) + 2) := by rw [pow_add]; ring
    exact h8h.trans (hpow.trans h2h_le_n)
  obtain ⟨D, Nν, hD1, hD_bd, hNν_eval, hNν_sz, _, K_ν, u_ν, W_ν, hKν_le, huν, hNν_v⟩ :=
    inner_nu_steps_ind k₁ δ₀ β A₀ b_top a ν C_seat n₀ C_a hδ₀ hδ₀_hi hA₀ hb_top hb_top_le
      hν ha hCa hStep n m hn_ge_n₀ (by omega) hm_le N₀ hN₀_triv hN₀_sz h rfl hh1 h3_le h2_δa h2_1δa
      hD_exp h2h_le_n h8h2a_le ν le_rfl
  have hνa : (ν : ℝ) * a = A₀ := by rw [ha, mul_div_cancel₀ _ (by positivity)]
  have hbν_eq : β + (ν : ℝ) * (1 + 2 * δ₀) * a = b_top := by
    rw [hb_top]; have : (ν : ℝ) * (1 + 2 * δ₀) * a = (1 + 2 * δ₀) * ((ν : ℝ) * a) := by ring
    rw [this, hνa]
  have hν_exp : -(ν : ℝ) * (1 - δ₀) * a = -(1 - δ₀) * A₀ := by
    have : -(ν : ℝ) * (1 - δ₀) * a = -(1 - δ₀) * ((ν : ℝ) * a) := by ring
    rw [this, hνa]
  let u_max : ℕ := Nat.floor ((h : ℝ) ^ b_top)
  have hu_le_max : ∀ r : Fin K_ν, ∃ h1 : 1 ≤ u_ν r, u_ν r ≤ u_max ∧
      ∀ y : Fin (u_ν r) → Bool, y ⟨0, h1⟩ = false → W_ν r y = 1 := by
    intro r
    obtain ⟨h1, hle, hW1⟩ := huν r
    rw [hbν_eq] at hle
    exact ⟨h1, Nat.le_floor hle, hW1⟩
  have hbatch := seat_table_batching k₁ κ C_lk hκ0 hClk hLookup Nν K_ν u_max u_ν W_ν hu_le_max hNν_v
  rw [hNν_eval] at hbatch
  -- Bound the three terms of hbatch!
  have humax_le : (u_max : ℝ) ≤ (h : ℝ) ^ b_top := Nat.floor_le (by positivity)
  have h1_umax_le : (1 + (u_max : ℝ)) ^ κ ≤ 2 * (h : ℝ) ^ (κ * b_top) := by
    have h1 : 1 + (u_max : ℝ) ≤ 2 * (h : ℝ) ^ b_top := by
      have hbt1 : (1 : ℝ) ≤ (h : ℝ) ^ b_top := Real.one_le_rpow hh1 (by rw [hb_top]; positivity)
      linarith only [humax_le, hbt1]
    calc (1 + (u_max : ℝ)) ^ κ ≤ (2 * (h : ℝ) ^ b_top) ^ κ :=
          Real.rpow_le_rpow (by positivity) h1 (le_of_lt hκ0)
      _ = (2 : ℝ) ^ κ * ((h : ℝ) ^ b_top) ^ κ := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 2 * (h : ℝ) ^ (κ * b_top) := by
          rw [← Real.rpow_mul (le_of_lt hh_pos), mul_comm b_top κ]
          have h2κ : (2 : ℝ) ^ κ ≤ 2 := by
            calc (2 : ℝ) ^ κ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_of_lt hκ1)
              _ = 2 := Real.rpow_one 2
          exact mul_le_mul_of_nonneg_right h2κ (by positivity)
  have hNν_pos : (1 : ℝ) ≤ (Nν.size : ℝ) := by
    have : 1 ≤ Nν.size := by
      have : D * n ≤ Nν.size := by unfold TensorNet.size; omega
      have : 1 ≤ D * n := Nat.mul_pos hD1 (by omega)
      omega
    exact_mod_cast this
  have hNν1_le : ((Nν.size + 1 : ℕ) : ℝ) ≤ 2 * (Nν.size : ℝ) := by
    push_cast; linarith only [hNν_pos]
  have hmain_le :
      (15 + 12 * C_lk) * ((Nν.size + 1 : ℕ) : ℝ) * (1 + (u_max : ℝ)) ^ κ ≤
      (D : ℝ) * ((m : ℝ) * (h : ℝ) ^ (-γ) + (1 / 2) * (n : ℝ) * (h : ℝ) ^ η) := by
    rw [hν_exp] at hNν_sz
    have h1 : (15 + 12 * C_lk) * ((Nν.size + 1 : ℕ) : ℝ) * (1 + (u_max : ℝ)) ^ κ ≤
        4 * (15 + 12 * C_lk) * (Nν.size : ℝ) * (h : ℝ) ^ (κ * b_top) := by
      have hm := mul_le_mul hNν1_le h1_umax_le (by positivity) (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hm (le_of_lt hC_B)
      linarith only [hmul]
    have hterm_m :
        4 * (15 + 12 * C_lk) * ((m : ℝ) * (h : ℝ) ^ (-(1 - δ₀) * A₀)) * (h : ℝ) ^ (κ * b_top) ≤
        (m : ℝ) * (h : ℝ) ^ (-γ) := by
      have hrew : (h : ℝ) ^ (-(1 - δ₀) * A₀) * (h : ℝ) ^ (κ * b_top) = (h : ℝ) ^ (-γ₀) := by
        rw [← Real.rpow_add hh_pos, hγ₀]; congr 1; ring
      have hrew2 : (h : ℝ) ^ (γ₀ / 2) * (h : ℝ) ^ (-γ₀) = (h : ℝ) ^ (-γ) := by
        rw [← Real.rpow_add hh_pos, hγ]; congr 1; ring
      calc 4 * (15 + 12 * C_lk) * ((m : ℝ) * (h : ℝ) ^ (-(1 - δ₀) * A₀)) * (h : ℝ) ^ (κ * b_top)
          = (m : ℝ) * (4 * (15 + 12 * C_lk) * ((h : ℝ) ^ (-(1 - δ₀) * A₀) * (h : ℝ) ^ (κ * b_top))) := by ring
        _ = (m : ℝ) * (4 * (15 + 12 * C_lk) * (h : ℝ) ^ (-γ₀)) := by rw [hrew]
        _ ≤ (m : ℝ) * ((h : ℝ) ^ (γ₀ / 2) * (h : ℝ) ^ (-γ₀)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4CB_γ (by positivity)) (by positivity)
        _ = (m : ℝ) * (h : ℝ) ^ (-γ) := by rw [hrew2]
    have hterm_e :
        4 * (15 + 12 * C_lk) * (4 * (n : ℝ) * (h : ℝ) ^ ((1 + δ₀) * a)) * (h : ℝ) ^ (κ * b_top) ≤
        (1 / 2) * (n : ℝ) * (h : ℝ) ^ η := by
      have hrew : (h : ℝ) ^ ((1 + δ₀) * a) * (h : ℝ) ^ (κ * b_top) ≤ (h : ℝ) ^ (3 * η / 4) := by
        rw [← Real.rpow_add hh_pos]
        exact Real.rpow_le_rpow_of_exponent_le hh1 ha_eta
      have hrew2 : (h : ℝ) ^ (η / 4) * (h : ℝ) ^ (3 * η / 4) = (h : ℝ) ^ η := by
        rw [← Real.rpow_add hh_pos]; congr 1; ring
      calc 4 * (15 + 12 * C_lk) * (4 * (n : ℝ) * (h : ℝ) ^ ((1 + δ₀) * a)) * (h : ℝ) ^ (κ * b_top)
          = (1 / 2) * (n : ℝ) * (32 * (15 + 12 * C_lk) * ((h : ℝ) ^ ((1 + δ₀) * a) * (h : ℝ) ^ (κ * b_top))) := by ring
        _ ≤ (1 / 2) * (n : ℝ) * ((h : ℝ) ^ (η / 4) * (h : ℝ) ^ (3 * η / 4)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h32CB_η hrew (by positivity) (by positivity)) (by positivity)
        _ = (1 / 2) * (n : ℝ) * (h : ℝ) ^ η := by rw [hrew2]
    calc (15 + 12 * C_lk) * ((Nν.size + 1 : ℕ) : ℝ) * (1 + (u_max : ℝ)) ^ κ
        ≤ 4 * (15 + 12 * C_lk) * (Nν.size : ℝ) * (h : ℝ) ^ (κ * b_top) := h1
      _ ≤ 4 * (15 + 12 * C_lk) *
            ((D : ℝ) * ((m : ℝ) * (h : ℝ) ^ (-(1 - δ₀) * A₀) + 4 * (n : ℝ) * (h : ℝ) ^ ((1 + δ₀) * a))) *
            (h : ℝ) ^ (κ * b_top) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNν_sz (by positivity)) (by positivity)
      _ = (D : ℝ) * (4 * (15 + 12 * C_lk) * ((m : ℝ) * (h : ℝ) ^ (-(1 - δ₀) * A₀)) * (h : ℝ) ^ (κ * b_top) +
            4 * (15 + 12 * C_lk) * (4 * (n : ℝ) * (h : ℝ) ^ ((1 + δ₀) * a)) * (h : ℝ) ^ (κ * b_top)) := by ring
      _ ≤ (D : ℝ) * ((m : ℝ) * (h : ℝ) ^ (-γ) + (1 / 2) * (n : ℝ) * (h : ℝ) ^ η) :=
          mul_le_mul_of_nonneg_left (by linarith only [hterm_m, hterm_e]) (by positivity)
  have hdummy_le :
      3 * C_lk * (K_ν : ℝ) * (2 : ℝ) ^ u_max * (1 + (u_max : ℝ)) ^ (1 + κ) ≤
      (1 / 2) * (D : ℝ) * (n : ℝ) * (h : ℝ) ^ η := by
    have hK : (K_ν : ℝ) ≤ ((C_seat * (Nat.log2 h + 1) : ℕ) : ℝ) := by exact_mod_cast hKν_le
    have hbt38 : (h : ℝ) ^ b_top ≤ (h : ℝ) ^ ((3 : ℝ) / 8) :=
      Real.rpow_le_rpow_of_exponent_le hh1 hb_top_le
    have hu_le38 : u_max ≤ Nat.floor ((h : ℝ) ^ ((3 : ℝ) / 8)) := Nat.floor_mono hbt38
    have h2u : (2 : ℝ) ^ u_max ≤ (2 : ℝ) ^ (Nat.floor ((h : ℝ) ^ ((3 : ℝ) / 8))) :=
      pow_le_pow_right₀ (by norm_num) hu_le38
    have h1u2 : (1 + (u_max : ℝ)) ^ (1 + κ) ≤ (1 + (h : ℝ) ^ ((3 : ℝ) / 8)) ^ (2 : ℝ) := by
      have h1 : 1 + (u_max : ℝ) ≤ 1 + (h : ℝ) ^ ((3 : ℝ) / 8) := by linarith only [humax_le, hbt38]
      have hnn38 : (0 : ℝ) ≤ (h : ℝ) ^ ((3 : ℝ) / 8) := by positivity
      calc (1 + (u_max : ℝ)) ^ (1 + κ)
          ≤ (1 + (h : ℝ) ^ ((3 : ℝ) / 8)) ^ (1 + κ) :=
            Real.rpow_le_rpow (by positivity) h1 (by linarith only [hκ0])
        _ ≤ (1 + (h : ℝ) ^ ((3 : ℝ) / 8)) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [hnn38]) (by linarith only [hκ1])
    have hprod :
        6 * C_lk * (K_ν : ℝ) * (2 : ℝ) ^ u_max * (1 + (u_max : ℝ)) ^ (1 + κ) ≤ (2 : ℝ) ^ (h - 1) := by
      have hm1 : 6 * C_lk * (K_ν : ℝ) ≤ 6 * C_lk * ((C_seat * (Nat.log2 h + 1) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hK (by positivity)
      have hm2 := mul_le_mul hm1 h2u (by positivity) (by positivity)
      have hm3 := mul_le_mul hm2 h1u2 (by positivity) (by positivity)
      exact hm3.trans hpad
    have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
    have hη_ge1 : (1 : ℝ) ≤ (h : ℝ) ^ η := Real.one_le_rpow hh1 (le_of_lt hη0)
    have hn_le_Dnh : (n : ℝ) ≤ (D : ℝ) * (n : ℝ) * (h : ℝ) ^ η := by
      have h1 : (1 : ℝ) ≤ (D : ℝ) * (h : ℝ) ^ η := by nlinarith only [hD_ge1, hη_ge1]
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
      nlinarith only [h1, hn0]
    linarith only [hprod, hn_ge_pow, hn_le_Dnh]
  refine ⟨D, hD1, hD_bd, ?_⟩
  linarith only [hbatch, hmain_le, hdummy_le]

/-- Outer `J`-round induction over `k₁` (separated from parameter choice for fast elaboration). -/
private lemma outer_round_ind
    (k₁ : Type) [Field k₁]
    (A ν N_in J M ℓ : ℕ) (ξ ε γ C_a : ℝ)
    (hA : 1 ≤ A) (hξ0 : 0 < ξ) (hε0 : 0 < ε) (hε1 : ε < 1) (hγ_pos : 0 < γ)
    (hℓ4 : 4 ≤ ℓ)
    (hM_ge : (ℓ : ℝ) ^ (ξ / 2) ≤ (M : ℝ))
    (h2M_ge_Nin : N_in ≤ 2 ^ M)
    (h2J_le_ℓ : ((2 ^ J * (M + 2) : ℕ) : ℝ) ≤ (ℓ : ℝ))
    (h3ℓA_le : 3 * (ℓ : ℝ) ^ (A + 1) ≤ ((2 ^ M : ℕ) : ℝ) ^ ((1 / 20 : ℝ)))
    (hℓ_le_2M : ℓ ≤ 2 ^ M)
    (hHD_M : ∀ h : ℕ, M ≤ h → (ν : ℝ) * C_a * ((Nat.log2 h + 1 : ℕ) : ℝ) ^ 2 ≤ (h : ℝ))
    (h2_le_ℓ : (2 : ℝ) ≤ (ℓ : ℝ) ^ (ξ * γ / 2))
    (hInner : ∀ (n : ℕ), N_in ≤ n →
      let h : ℕ := Nat.clog 2 n
      ∀ (m : ℕ), n ≤ m → (m : ℝ) ≤ (n : ℝ) ^ ((21 : ℝ) / 20) →
        ∀ (N₀ : TensorNet k₁ n), N₀.isTrivalent → N₀.size ≤ m →
          ∃ D : ℕ, 1 ≤ D ∧
            (D : ℝ) ≤ (2 : ℝ) ^ ((ν : ℝ) * C_a * ((Nat.log2 h + 1 : ℕ) : ℝ) ^ 2) ∧
            (netVol k₁ (tensorPowFun D N₀.eval) : ℝ) ≤
              (D : ℝ) * ((m : ℝ) * (h : ℝ) ^ (-γ) + (n : ℝ) * (h : ℝ) ^ (ε / 2)))
    (U_lift : (Fin ℓ → Bool) → k₁)
    (hUlift_vol : netVol k₁ U_lift ≤ ℓ ^ A) :
    ∀ r : ℕ, r ≤ J →
      ∃ j_r : ℕ, 1 ≤ j_r ∧ 2 ^ M ≤ j_r * ℓ ∧
        Nat.clog 2 (j_r * ℓ) ≤ 2 ^ r * (M + 2) ∧
        (netVol k₁ (tensorPowFun j_r U_lift) : ℝ) ≤
          (j_r : ℝ) * ((ℓ : ℝ) ^ ((A : ℝ) - (r : ℝ) * (ξ * γ / 2)) + 2 * (ℓ : ℝ) ^ (1 + ε / 2)) := by
  have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (show 1 ≤ ℓ by omega)
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hM1 : 1 ≤ M := by
    have h1 : (1 : ℝ) ≤ (ℓ : ℝ) ^ (ξ / 2) := Real.one_le_rpow hℓ1 (by linarith)
    exact_mod_cast (h1.trans hM_ge)
  intro r hr
  induction r with
  | zero =>
    let j₀ : ℕ := (2 ^ M + ℓ - 1) / ℓ
    have hj₀_mul : 2 ^ M ≤ j₀ * ℓ := by
      have hdm := Nat.div_add_mod (2 ^ M + ℓ - 1) ℓ
      have hlt := Nat.mod_lt (2 ^ M + ℓ - 1) (by omega : 0 < ℓ)
      have hm : ℓ * ((2 ^ M + ℓ - 1) / ℓ) = ((2 ^ M + ℓ - 1) / ℓ) * ℓ := mul_comm _ _
      have h1 : 1 ≤ 2 ^ M := Nat.one_le_two_pow
      dsimp only [j₀]; omega
    have hj₀_pos : 1 ≤ j₀ :=
      Nat.pos_of_ne_zero fun hj0 => by
        rw [hj0, zero_mul] at hj₀_mul
        have : 1 ≤ 2 ^ M := Nat.one_le_two_pow; omega
    have hj₀_upper : j₀ * ℓ ≤ 2 ^ (M + 1) := by
      have hdm := Nat.div_add_mod (2 ^ M + ℓ - 1) ℓ
      have hm : ℓ * ((2 ^ M + ℓ - 1) / ℓ) = ((2 ^ M + ℓ - 1) / ℓ) * ℓ := mul_comm _ _
      have hpow : 2 ^ (M + 1) = 2 ^ M + 2 ^ M := by rw [pow_succ]; ring
      dsimp only [j₀]; omega
    have hclog0 : Nat.clog 2 (j₀ * ℓ) ≤ 2 ^ 0 * (M + 2) := by
      have h1 : Nat.clog 2 (j₀ * ℓ) ≤ M + 1 := Nat.clog_le_of_le_pow hj₀_upper
      simp only [pow_zero, one_mul]; omega
    refine ⟨j₀, hj₀_pos, hj₀_mul, hclog0, ?_⟩
    have hvol : netVol k₁ (tensorPowFun j₀ U_lift) ≤ j₀ * ℓ ^ A :=
      (netVol_tensorPow_le j₀ U_lift).trans (Nat.mul_le_mul_left j₀ hUlift_vol)
    have hvolR : (netVol k₁ (tensorPowFun j₀ U_lift) : ℝ) ≤ (j₀ : ℝ) * (ℓ : ℝ) ^ A := by
      exact_mod_cast hvol
    simp only [Nat.cast_zero, zero_mul, sub_zero, Real.rpow_natCast]
    have hnn : (0 : ℝ) ≤ (j₀ : ℝ) * (2 * (ℓ : ℝ) ^ (1 + ε / 2)) := by positivity
    linarith only [hvolR, hnn]
  | succ r ih =>
    obtain ⟨j_r, hjr1, hjr_2M, hjr_clog, hjr_vol⟩ := ih (by omega)
    let nr : ℕ := j_r * ℓ
    let hr_clog : ℕ := Nat.clog 2 nr
    let mr : ℕ := netVol k₁ (tensorPowFun j_r U_lift)
    have hnr_ge_Nin : N_in ≤ nr := le_trans h2M_ge_Nin hjr_2M
    have hmr_ge_nr : nr ≤ mr := netVol_ge_nExt' (tensorPowFun j_r U_lift)
    have hmr_le : (mr : ℝ) ≤ (nr : ℝ) ^ ((21 : ℝ) / 20) := by
      have h1 : (ℓ : ℝ) ^ ((A : ℝ) - (r : ℝ) * (ξ * γ / 2)) ≤ (ℓ : ℝ) ^ (A + 1) := by
        rw [← Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_le hℓ1
        push_cast
        have hprod : (0 : ℝ) ≤ (r : ℝ) * (ξ * γ / 2) := by positivity
        linarith only [hprod]
      have h2 : (ℓ : ℝ) ^ (1 + ε / 2) ≤ (ℓ : ℝ) ^ (A + 1) := by
        have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
        have hexp : (1 + ε / 2 : ℝ) ≤ ((A + 1 : ℕ) : ℝ) := by
          push_cast; linarith only [hA1, hε0, hε1]
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hℓ1 hexp
      have h3 : (mr : ℝ) ≤ (j_r : ℝ) * (3 * (ℓ : ℝ) ^ (A + 1)) :=
        hjr_vol.trans (mul_le_mul_of_nonneg_left (by linarith only [h1, h2]) (by positivity))
      have h4 : (3 * (ℓ : ℝ) ^ (A + 1)) ≤ (nr : ℝ) ^ ((1 / 20 : ℝ)) := by
        have hnr2M : ((2 ^ M : ℕ) : ℝ) ≤ (nr : ℝ) := by exact_mod_cast hjr_2M
        exact h3ℓA_le.trans (Real.rpow_le_rpow (by positivity) hnr2M (by norm_num))
      have hjr_le_nr : (j_r : ℝ) ≤ (nr : ℝ) := by
        exact_mod_cast Nat.le_mul_of_pos_right j_r (by omega)
      calc (mr : ℝ) ≤ (j_r : ℝ) * (3 * (ℓ : ℝ) ^ (A + 1)) := h3
        _ ≤ (nr : ℝ) * (nr : ℝ) ^ ((1 / 20 : ℝ)) := mul_le_mul hjr_le_nr h4 (by positivity) (by positivity)
        _ = (nr : ℝ) ^ ((21 : ℝ) / 20) := by
            rw [show (21 : ℝ) / 20 = 1 + 1 / 20 by norm_num,
              Real.rpow_add (by positivity : (0 : ℝ) < (nr : ℝ)), Real.rpow_one]
    obtain ⟨Nr, hNr_triv, hNr_eval, hNr_sz⟩ := netVol_exists_optimal (tensorPowFun j_r U_lift)
    obtain ⟨D, hD1, hD_bd, hD_vol⟩ := hInner nr hnr_ge_Nin mr hmr_ge_nr hmr_le Nr hNr_triv (le_of_eq hNr_sz)
    rw [hNr_eval] at hD_vol
    have hvol_eq : netVol k₁ (tensorPowFun (D * j_r) U_lift) =
        netVol k₁ (tensorPowFun D (tensorPowFun j_r U_lift)) := by
      let eMul : Fin ((D * j_r) * ℓ) ≃ Fin (D * (j_r * ℓ)) := finCongr (Nat.mul_assoc D j_r ℓ)
      have hfn : tensorPowFun (D * j_r) U_lift =
          fun x => tensorPowFun D (tensorPowFun j_r U_lift) (x ∘ eMul.symm) := by
        funext x; exact tensorPowFun_mul D j_r U_lift x
      rw [hfn, netVol_reindex_eq eMul]
    have hhr_ge_M : M ≤ hr_clog := by
      dsimp only [hr_clog]
      have h2 : M = Nat.clog 2 (2 ^ M) := (Nat.clog_pow 2 M (by omega)).symm
      rw [h2]; exact Nat.clog_mono_right 2 hjr_2M
    have hhr_le_ℓ : (hr_clog : ℝ) ≤ (ℓ : ℝ) := by
      have h1 : hr_clog ≤ 2 ^ J * (M + 2) :=
        hjr_clog.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))
      exact (by exact_mod_cast h1 : (hr_clog : ℝ) ≤ ((2 ^ J * (M + 2) : ℕ) : ℝ)).trans h2J_le_ℓ
    have hhr1 : 1 ≤ hr_clog := le_trans hM1 hhr_ge_M
    have hhr_pos : (0 : ℝ) < (hr_clog : ℝ) := by positivity
    have hD_le_2hr : D ≤ 2 ^ hr_clog := by
      have hHD' := hHD_M hr_clog hhr_ge_M
      have h1 : (D : ℝ) ≤ (2 : ℝ) ^ (hr_clog : ℝ) :=
        hD_bd.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hHD')
      rw [Real.rpow_natCast] at h1
      exact_mod_cast h1
    have hclog_next : Nat.clog 2 ((D * j_r) * ℓ) ≤ 2 ^ (r + 1) * (M + 2) := by
      have h1 : (D * j_r) * ℓ = D * nr := by dsimp only [nr]; ring
      have h2 : D * nr ≤ 2 ^ (2 * hr_clog) := by
        have hnr_le : nr ≤ 2 ^ hr_clog := Nat.le_pow_clog (by omega) nr
        calc D * nr ≤ 2 ^ hr_clog * 2 ^ hr_clog := Nat.mul_le_mul hD_le_2hr hnr_le
          _ = 2 ^ (2 * hr_clog) := by rw [← pow_add, two_mul]
      have h3 : Nat.clog 2 ((D * j_r) * ℓ) ≤ 2 * hr_clog := by
        rw [h1]; exact Nat.clog_le_of_le_pow h2
      have h4 : 2 * hr_clog ≤ 2 ^ (r + 1) * (M + 2) := by
        calc 2 * hr_clog ≤ 2 * (2 ^ r * (M + 2)) := Nat.mul_le_mul_left 2 hjr_clog
          _ = 2 ^ (r + 1) * (M + 2) := by rw [pow_succ']; ring
      omega
    refine ⟨D * j_r, Nat.mul_pos hD1 hjr1, ?_, hclog_next, ?_⟩
    · calc 2 ^ M ≤ j_r * ℓ := hjr_2M
        _ ≤ D * (j_r * ℓ) := Nat.le_mul_of_pos_left _ hD1
        _ = (D * j_r) * ℓ := by ring
    · rw [hvol_eq]
      have hhr_ge_ℓξ : (ℓ : ℝ) ^ (ξ / 2) ≤ (hr_clog : ℝ) :=
        hM_ge.trans (by exact_mod_cast hhr_ge_M)
      have hhr_neg : (hr_clog : ℝ) ^ (-γ) ≤ (ℓ : ℝ) ^ (-(ξ * γ / 2)) := by
        rw [Real.rpow_neg (le_of_lt hhr_pos), Real.rpow_neg (le_of_lt hℓ_pos)]
        have h1 : (ℓ : ℝ) ^ (ξ * γ / 2) ≤ (hr_clog : ℝ) ^ γ := by
          have h2 := Real.rpow_le_rpow (by positivity) hhr_ge_ℓξ (le_of_lt hγ_pos)
          rw [← Real.rpow_mul (le_of_lt hℓ_pos)] at h2
          simpa [show ξ / 2 * γ = ξ * γ / 2 by ring] using h2
        exact (inv_le_inv₀ (by positivity) (by positivity)).mpr h1
      have hhr_η : (hr_clog : ℝ) ^ (ε / 2) ≤ (ℓ : ℝ) ^ (ε / 2) :=
        Real.rpow_le_rpow (le_of_lt hhr_pos) hhr_le_ℓ (by linarith)
      have hhalf : (ℓ : ℝ) ^ (-(ξ * γ / 2)) ≤ 1 / 2 := by
        rw [Real.rpow_neg (le_of_lt hℓ_pos)]
        exact (inv_le_comm₀ (by positivity) (by norm_num)).mpr (by linarith only [h2_le_ℓ])
      have hstep_rpow :
          (ℓ : ℝ) ^ ((A : ℝ) - (r : ℝ) * (ξ * γ / 2)) * (ℓ : ℝ) ^ (-(ξ * γ / 2)) =
          (ℓ : ℝ) ^ ((A : ℝ) - ((r + 1 : ℕ) : ℝ) * (ξ * γ / 2)) := by
        rw [← Real.rpow_add hℓ_pos]; congr 1; push_cast; ring
      have hnrR : (nr : ℝ) = (j_r : ℝ) * (ℓ : ℝ) := by simp [nr]
      have h1 : (mr : ℝ) * (hr_clog : ℝ) ^ (-γ) ≤
          (j_r : ℝ) * ((ℓ : ℝ) ^ ((A : ℝ) - ((r + 1 : ℕ) : ℝ) * (ξ * γ / 2)) +
            (ℓ : ℝ) ^ (1 + ε / 2)) := by
        have hmul := mul_le_mul hjr_vol hhr_neg (by positivity) (by positivity)
        have h2half : 2 * (ℓ : ℝ) ^ (1 + ε / 2) * (ℓ : ℝ) ^ (-(ξ * γ / 2)) ≤ (ℓ : ℝ) ^ (1 + ε / 2) := by
          calc 2 * (ℓ : ℝ) ^ (1 + ε / 2) * (ℓ : ℝ) ^ (-(ξ * γ / 2))
              ≤ 2 * (ℓ : ℝ) ^ (1 + ε / 2) * (1 / 2) :=
                mul_le_mul_of_nonneg_left hhalf (by positivity)
            _ = (ℓ : ℝ) ^ (1 + ε / 2) := by ring
        calc (mr : ℝ) * (hr_clog : ℝ) ^ (-γ)
            ≤ (j_r : ℝ) * ((ℓ : ℝ) ^ ((A : ℝ) - (r : ℝ) * (ξ * γ / 2)) + 2 * (ℓ : ℝ) ^ (1 + ε / 2)) *
                (ℓ : ℝ) ^ (-(ξ * γ / 2)) := hmul
          _ = (j_r : ℝ) * ((ℓ : ℝ) ^ ((A : ℝ) - (r : ℝ) * (ξ * γ / 2)) * (ℓ : ℝ) ^ (-(ξ * γ / 2)) +
                2 * (ℓ : ℝ) ^ (1 + ε / 2) * (ℓ : ℝ) ^ (-(ξ * γ / 2))) := by ring
          _ ≤ (j_r : ℝ) * ((ℓ : ℝ) ^ ((A : ℝ) - ((r + 1 : ℕ) : ℝ) * (ξ * γ / 2)) +
                (ℓ : ℝ) ^ (1 + ε / 2)) := by
              rw [hstep_rpow]; apply mul_le_mul_of_nonneg_left _ (by positivity); linarith only [h2half]
      have h2 : (nr : ℝ) * (hr_clog : ℝ) ^ (ε / 2) ≤ (j_r : ℝ) * (ℓ : ℝ) ^ (1 + ε / 2) := by
        rw [hnrR, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc (ℓ : ℝ) * (hr_clog : ℝ) ^ (ε / 2)
            ≤ (ℓ : ℝ) * (ℓ : ℝ) ^ (ε / 2) := mul_le_mul_of_nonneg_left hhr_η (by positivity)
          _ = (ℓ : ℝ) ^ (1 + ε / 2) := by rw [Real.rpow_add hℓ_pos, Real.rpow_one]
      calc (netVol k₁ (tensorPowFun D (tensorPowFun j_r U_lift)) : ℝ)
          ≤ (D : ℝ) * ((mr : ℝ) * (hr_clog : ℝ) ^ (-γ) + (nr : ℝ) * (hr_clog : ℝ) ^ (ε / 2)) := hD_vol
        _ ≤ (D : ℝ) * ((j_r : ℝ) * ((ℓ : ℝ) ^ ((A : ℝ) - ((r + 1 : ℕ) : ℝ) * (ξ * γ / 2)) +
              (ℓ : ℝ) ^ (1 + ε / 2)) + (j_r : ℝ) * (ℓ : ℝ) ^ (1 + ε / 2)) :=
            mul_le_mul_of_nonneg_left (by linarith only [h1, h2]) (by positivity)
        _ = ((D * j_r : ℕ) : ℝ) * ((ℓ : ℝ) ^ ((A : ℝ) - ((r + 1 : ℕ) : ℝ) * (ξ * γ / 2)) +
              2 * (ℓ : ℝ) ^ (1 + ε / 2)) := by push_cast; ring

/-- Part 2: Outer iteration from Proposition 7.6 to Theorem 7.1 over `ZMod p`. -/
private lemma prop76_to_thm71
    (p : ℕ) [Fact (Nat.Prime p)]
    (hWide : ∀ ζ : ℝ, 0 < ζ →
      ∃ (a : ℕ) (C : ℝ), 2 ≤ a ∧ 0 < C ∧
        ∀ h w : ℕ, 1 ≤ h → h ^ a ≤ w →
          (netVol (ZMod p) (tagFun (ZMod p) h w) : ℝ) ≤
            C * (2 ^ h : ℝ) * (w : ℝ) * (h : ℝ) ^ ζ)
    (hOneStep : ∀ (δ₀ β : ℝ), 0 < δ₀ → δ₀ ≤ 1 / 10 → 0 < β → β ≤ 1 / 2 →
      ∃ (k₁ : Type) (_instF : Field k₁) (_instAlg : Algebra (ZMod p) k₁)
        (_instFD : FiniteDimensional (ZMod p) k₁) (a₀ : ℝ),
        0 < a₀ ∧
        ∀ (a : ℝ), 0 < a → a ≤ a₀ →
          ∃ (C_a : ℝ) (C_seat n₀ : ℕ), 0 < C_a ∧ 1 ≤ C_seat ∧ 2 ≤ n₀ ∧
            ∀ (n : ℕ), n₀ ≤ n →
              let h : ℕ := Nat.clog 2 n
              ∀ (b : ℝ), β ≤ b → b ≤ 1 / 2 →
                ∀ (e m : ℕ), 1 ≤ e → n ≤ m → (m : ℝ) ≤ (n : ℝ) ^ ((11 : ℝ) / 10) →
                  (e : ℝ) ≤ (m : ℝ) * (h : ℝ) ^ (-(2 * a)) →
                  ∀ (N : TensorNet k₁ e),
                    N.size ≤ m →
                    (∀ v : Fin N.numVerts, (N.deg v : ℝ) ≤ (h : ℝ) ^ b) →
                    (∃ (K_in : ℕ) (u_in : Fin K_in → ℕ)
                        (W_in : ∀ r : Fin K_in, (Fin (u_in r) → Bool) → k₁),
                      K_in ≤ C_seat * (Nat.log2 h + 1) ∧
                      (∀ r : Fin K_in,
                        ∃ hu : 1 ≤ u_in r,
                          (u_in r : ℝ) ≤ (h : ℝ) ^ b ∧
                          ∀ y : Fin (u_in r) → Bool,
                            y ⟨0, hu⟩ = false → W_in r y = 1) ∧
                      (∀ v : Fin N.numVerts,
                        N.deg v ≤ 3 ∨
                        ∃ (r : Fin K_in) (hdeg : N.deg v = u_in r),
                          ∀ y : Fin (N.deg v) → Bool,
                            N.table v y = W_in r (fun q => y (Fin.cast hdeg.symm q)))) →
                    ∃ (d : ℕ) (N' : TensorNet k₁ (d * e)),
                      1 ≤ d ∧
                      (d : ℝ) ≤ (2 : ℝ) ^ (C_a * ((Nat.log2 h + 1 : ℕ) : ℝ) ^ 2) ∧
                      N'.eval = tensorPowFun d N.eval ∧
                      (N'.size : ℝ) ≤ (m : ℝ) * (d : ℝ) * (h : ℝ) ^ (-(1 - δ₀) * a) ∧
                      ∃ (K_out : ℕ) (u_out : Fin K_out → ℕ)
                        (W_out : ∀ r : Fin K_out, (Fin (u_out r) → Bool) → k₁),
                        K_out ≤ C_seat * (Nat.log2 h + 1) ∧
                        (∀ r : Fin K_out,
                          ∃ hu : 1 ≤ u_out r,
                            (u_out r : ℝ) ≤ 2 * (h : ℝ) ^ (b + (1 + δ₀) * a) ∧
                            ∀ y : Fin (u_out r) → Bool,
                              y ⟨0, hu⟩ = false → W_out r y = 1) ∧
                        (∀ v : Fin N'.numVerts,
                          N'.deg v ≤ 3 ∨
                          ∃ (r : Fin K_out) (hdeg : N'.deg v = u_out r),
                            ∀ y : Fin (N'.deg v) → Bool,
                              N'.table v y = W_out r (fun q => y (Fin.cast hdeg.symm q)))) :
    ∀ (A : ℕ) (ξ ε : ℝ), 1 ≤ A → 0 < ξ → ξ < 1 → 0 < ε → ε < 1 →
      ∃ ℓ₀ : ℕ, 1 ≤ ℓ₀ ∧
        ∀ (ℓ : ℕ), ℓ₀ ≤ ℓ →
          ∀ (U : (Fin ℓ → Bool) → ZMod p),
            netVol (ZMod p) U ≤ ℓ ^ A →
            ∃ j : ℕ, 1 ≤ j ∧ (j : ℝ) ≤ (2 : ℝ) ^ ((ℓ : ℝ) ^ ξ) ∧
              (netVol (ZMod p) (tensorPowFun j U) : ℝ) ≤ (j : ℝ) * (ℓ : ℝ) ^ (1 + ε) := by
  obtain ⟨κ, hκ0, hκ1, _, C_lk, hClk, hLookupAll⟩ :=
    SimpleOmega94.sorting_and_batched_lookup (ZMod p) hWide
  intro A ξ ε hA hξ0 hξ1 hε0 hε1
  let δ₀ : ℝ := min (1 / 10 : ℝ) ((1 - κ) / (4 * (1 + κ)))
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hδ₀_hi : δ₀ ≤ 1 / 10 := min_le_left _ _
  have hδ₀_κ : δ₀ ≤ (1 - κ) / (4 * (1 + κ)) := min_le_right _ _
  let Δ : ℝ := (1 - δ₀) - κ * (1 + 2 * δ₀)
  have hΔ_pos : 0 < Δ := by
    have h1 : δ₀ * (4 * (1 + κ)) ≤ 1 - κ := (le_div_iff₀ (by linarith : (0 : ℝ) < 4 * (1 + κ))).mp hδ₀_κ
    have h2 : δ₀ * (1 + 2 * κ) ≤ δ₀ * (2 * (1 + κ)) := by nlinarith only [hδ₀_pos, hκ0]
    dsimp only [Δ]; nlinarith only [h1, h2, hδ₀_pos, hκ0, hκ1]
  let η : ℝ := ε / 2
  have hη0 : 0 < η := by dsimp only [η]; linarith
  let A₀ : ℝ := min (1 / (4 * (1 + 2 * δ₀))) (η / (4 * (1 + 2 * δ₀)))
  have hA₀_pos : 0 < A₀ := lt_min (by positivity) (by positivity)
  have hA₀_1 : (1 + 2 * δ₀) * A₀ ≤ 1 / 4 := by
    have := min_le_left (1 / (4 * (1 + 2 * δ₀))) (η / (4 * (1 + 2 * δ₀)))
    have hpos : (0 : ℝ) < 4 * (1 + 2 * δ₀) := by positivity
    have h2 := (le_div_iff₀ hpos).mp (show A₀ ≤ 1 / (4 * (1 + 2 * δ₀)) from this)
    linarith only [h2]
  have hA₀_η : (1 + 2 * δ₀) * A₀ ≤ η / 4 := by
    have := min_le_right (1 / (4 * (1 + 2 * δ₀))) (η / (4 * (1 + 2 * δ₀)))
    have hpos : (0 : ℝ) < 4 * (1 + 2 * δ₀) := by positivity
    have h2 := (le_div_iff₀ hpos).mp (show A₀ ≤ η / (4 * (1 + 2 * δ₀)) from this)
    linarith only [h2]
  let β : ℝ := min (1 / 8 : ℝ) (min (η / 4) (Δ * A₀ / 2))
  have hβ_pos : 0 < β := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hβ_hi : β ≤ 1 / 2 := (min_le_left _ _).trans (by norm_num)
  let b_top : ℝ := β + (1 + 2 * δ₀) * A₀
  have hb_top_le : b_top ≤ 3 / 8 := by
    have hβ8 : β ≤ 1 / 8 := min_le_left _ _
    dsimp only [b_top]; linarith only [hβ8, hA₀_1]
  let γ₀ : ℝ := (1 - δ₀) * A₀ - κ * b_top
  have hγ₀_pos : 0 < γ₀ := by
    have hβΔ : β ≤ Δ * A₀ / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hrew : γ₀ = Δ * A₀ - κ * β := by dsimp only [γ₀, Δ, b_top]; ring
    rw [hrew]; nlinarith only [hβΔ, hΔ_pos, hA₀_pos, hκ0, hκ1, hβ_pos]
  let γ : ℝ := γ₀ / 2
  have hγ_pos : 0 < γ := by dsimp only [γ]; linarith only [hγ₀_pos]
  obtain ⟨k₁, _instF, _instAlg, _instFD, a₀, ha₀_pos, hOneStep_k₁⟩ :=
    hOneStep δ₀ β hδ₀_pos hδ₀_hi hβ_pos hβ_hi
  let ν : ℕ := max 1 (Nat.ceil (A₀ / min a₀ (η / 8)))
  have hν1 : 1 ≤ ν := le_max_left _ _
  let a : ℝ := A₀ / (ν : ℝ)
  have ha_pos : 0 < a := div_pos hA₀_pos (by positivity)
  have ha_le_min : a ≤ min a₀ (η / 8) := by
    have hmin_pos : 0 < min a₀ (η / 8) := lt_min ha₀_pos (by positivity)
    have hceil : A₀ / min a₀ (η / 8) ≤ (ν : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    rw [div_le_iff₀ hmin_pos] at hceil
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < (ν : ℝ))).mpr (by linarith only [hceil])
  have ha_le_a₀ : a ≤ a₀ := ha_le_min.trans (min_le_left _ _)
  have ha_eta : (1 + δ₀) * a + κ * b_top ≤ 3 * η / 4 := by
    have ha_η8 : a ≤ η / 8 := ha_le_min.trans (min_le_right _ _)
    have hβ_η4 : β ≤ η / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have hκb : κ * b_top ≤ η / 2 := by
      have hb_le : b_top ≤ η / 2 := by dsimp only [b_top]; linarith only [hβ_η4, hA₀_η]
      have hb_pos : 0 < b_top := by dsimp only [b_top]; positivity
      nlinarith only [hb_le, hb_pos, hκ0, hκ1]
    nlinarith only [ha_η8, hκb, hδ₀_hi, ha_pos]
  obtain ⟨C_a, C_seat, n₀, hCa, hCseat, hn₀, hStep⟩ := hOneStep_k₁ a ha_pos ha_le_a₀
  have hLookup_k₁ : ∀ (nExt u : ℕ) (T : TensorNet k₁ nExt),
      (∀ v : Fin T.numVerts, T.deg v ≤ u) →
      (netVol k₁ (tensorPowFun (2 ^ u) T.eval) : ℝ) ≤
        C_lk * (2 ^ u : ℝ) * (T.size : ℝ) * ((1 + (u : ℝ)) ^ κ) :=
    hLookupAll k₁ (algebraMap (ZMod p) k₁)
  obtain ⟨N_in, _, hInner⟩ :=
    inner_nu_steps_and_batch k₁ κ C_lk δ₀ β A₀ η b_top γ₀ γ a ν C_seat n₀ C_a
      hκ0 hκ1 hClk hδ₀_pos hδ₀_hi hβ_pos hA₀_pos hη0 rfl hb_top_le rfl hγ₀_pos rfl
      hν1 rfl ha_eta hCa hCseat hn₀ hLookup_k₁ hStep
  let J : ℕ := Nat.floor (2 * ((A : ℝ) - 1) / (ξ * γ)) + 1
  have hJ_bound : (A : ℝ) - (J : ℝ) * (ξ * γ / 2) ≤ 1 := by
    have hlt : 2 * ((A : ℝ) - 1) / (ξ * γ) < (J : ℝ) := by
      dsimp only [J]; push_cast; exact Nat.lt_floor_add_one _
    have hpos : 0 < ξ * γ := mul_pos hξ0 hγ_pos
    have hmul : 2 * ((A : ℝ) - 1) < (J : ℝ) * (ξ * γ) := (div_lt_iff₀ hpos).mp hlt
    linarith only [hmul]
  let D₁ : ℕ := Module.finrank (ZMod p) k₁
  obtain ⟨H_D, _, hHD⟩ := log2_sq_le_linear ((ν : ℝ) * C_a) 1 (by positivity) (by norm_num)
  obtain ⟨L₁, _, hL₁⟩ := exists_nat_le_rpow ((max N_in (2 ^ H_D) : ℕ) : ℝ) (ξ / 2) (by linarith)
  obtain ⟨L₂, _, hL₂⟩ := exists_nat_le_rpow (2 : ℝ) (ξ * γ / 2) (by positivity)
  obtain ⟨L₃, _, hL₃⟩ := exists_nat_le_rpow ((2 ^ (J + 2) : ℕ) : ℝ) (ξ / 2) (by linarith)
  obtain ⟨L₄, _, hL₄⟩ := exists_nat_le_rpow ((2 ^ (J + 2) : ℕ) : ℝ) (1 - ξ / 2) (by linarith)
  obtain ⟨L₅, _, hL₅⟩ := exists_nat_le_rpow (20000 * (D₁ : ℝ) ^ 2) (ε / 2) (by linarith)
  let B_exp : ℕ := Nat.ceil (2 * ((A + 1 : ℕ) : ℝ) / ξ) + 2
  obtain ⟨X₆, _, hX₆⟩ := pow_le_two_pow_linear B_exp (1 / 20 : ℝ) (by norm_num)
  obtain ⟨L₆, _, hL₆⟩ := exists_nat_le_rpow (max X₆ 10) (ξ / 2) (by linarith)
  let ℓ₀ : ℕ := max 4 (max L₁ (max L₂ (max L₃ (max L₄ (max L₅ L₆)))))
  refine ⟨ℓ₀, by omega, fun ℓ hℓ U hUvol => ?_⟩
  have hℓ4 : 4 ≤ ℓ := le_trans (le_max_left _ _) hℓ
  have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (show 1 ≤ ℓ by omega)
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  let M : ℕ := Nat.ceil ((ℓ : ℝ) ^ (ξ / 2))
  have hM_ge : (ℓ : ℝ) ^ (ξ / 2) ≤ (M : ℝ) := Nat.le_ceil _
  have hM_lt : (M : ℝ) < (ℓ : ℝ) ^ (ξ / 2) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hM_ge_HD : H_D ≤ M := by
    have h1 := hL₁ ℓ (by omega)
    have h2 : (H_D : ℝ) ≤ ((max N_in (2 ^ H_D) : ℕ) : ℝ) := by
      have : H_D ≤ 2 ^ H_D := le_of_lt Nat.lt_two_pow_self
      exact_mod_cast le_trans this (le_max_right _ _)
    have h3 : (H_D : ℝ) ≤ (M : ℝ) := by linarith only [h1, h2, hM_ge]
    exact_mod_cast h3
  have h2M_ge_Nin : N_in ≤ 2 ^ M := by
    have h1 := hL₁ ℓ (by omega)
    have h2 : (N_in : ℝ) ≤ (M : ℝ) := by
      have h3 : (N_in : ℝ) ≤ ((max N_in (2 ^ H_D) : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
      linarith only [h1, h3, hM_ge]
    have h3 : N_in ≤ M := by exact_mod_cast h2
    exact le_trans h3 (le_of_lt Nat.lt_two_pow_self)
  have hM2_le : ((M : ℝ) + 2) ≤ 4 * (ℓ : ℝ) ^ (ξ / 2) := by
    have h1 : (1 : ℝ) ≤ (ℓ : ℝ) ^ (ξ / 2) := Real.one_le_rpow hℓ1 (by linarith)
    linarith only [hM_lt, h1]
  have h2J_le_ℓ : ((2 ^ J * (M + 2) : ℕ) : ℝ) ≤ (ℓ : ℝ) := by
    have h1 := hL₄ ℓ (by omega)
    have h2J : ((2 ^ J * (M + 2) : ℕ) : ℝ) = (2 ^ J : ℝ) * ((M : ℝ) + 2) := by push_cast; ring
    rw [h2J]
    calc (2 ^ J : ℝ) * ((M : ℝ) + 2)
        ≤ (2 ^ J : ℝ) * (4 * (ℓ : ℝ) ^ (ξ / 2)) := mul_le_mul_of_nonneg_left hM2_le (by positivity)
      _ = ((2 ^ (J + 2) : ℕ) : ℝ) * (ℓ : ℝ) ^ (ξ / 2) := by push_cast; ring
      _ ≤ (ℓ : ℝ) ^ (1 - ξ / 2) * (ℓ : ℝ) ^ (ξ / 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (ℓ : ℝ) := by rw [← Real.rpow_add hℓ_pos]; norm_num
  have h2J_le_ℓξ : ((2 ^ J * (M + 2) : ℕ) : ℝ) ≤ (ℓ : ℝ) ^ ξ := by
    have h1 := hL₃ ℓ (by omega)
    have h2J : ((2 ^ J * (M + 2) : ℕ) : ℝ) = (2 ^ J : ℝ) * ((M : ℝ) + 2) := by push_cast; ring
    rw [h2J]
    calc (2 ^ J : ℝ) * ((M : ℝ) + 2)
        ≤ (2 ^ J : ℝ) * (4 * (ℓ : ℝ) ^ (ξ / 2)) := mul_le_mul_of_nonneg_left hM2_le (by positivity)
      _ = ((2 ^ (J + 2) : ℕ) : ℝ) * (ℓ : ℝ) ^ (ξ / 2) := by push_cast; ring
      _ ≤ (ℓ : ℝ) ^ (ξ / 2) * (ℓ : ℝ) ^ (ξ / 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (ℓ : ℝ) ^ ξ := by rw [← Real.rpow_add hℓ_pos]; congr 1; ring
  have h3ℓA_le : 3 * (ℓ : ℝ) ^ (A + 1) ≤ ((2 ^ M : ℕ) : ℝ) ^ ((1 / 20 : ℝ)) := by
    set x : ℝ := (ℓ : ℝ) ^ (ξ / 2)
    have hx_ge : max X₆ 10 ≤ x := hL₆ ℓ (by omega)
    have hx_X₆ : X₆ ≤ x := le_trans (le_max_left _ _) hx_ge
    have hx_10 : 10 ≤ x := le_trans (le_max_right _ _) hx_ge
    have hℓ_eq : (ℓ : ℝ) = x ^ (2 / ξ) := by
      dsimp only [x]; rw [← Real.rpow_mul (le_of_lt hℓ_pos)]
      have : ξ / 2 * (2 / ξ) = 1 := by field_simp
      rw [this, Real.rpow_one]
    have h3ℓA : 3 * (ℓ : ℝ) ^ (A + 1) ≤ x ^ B_exp := by
      have h1 : (ℓ : ℝ) ^ (A + 1) = x ^ (2 * ((A + 1 : ℕ) : ℝ) / ξ) := by
        rw [hℓ_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1; ring
      have h2 : x ^ (2 * ((A + 1 : ℕ) : ℝ) / ξ) ≤ x ^ (Nat.ceil (2 * ((A + 1 : ℕ) : ℝ) / ξ) : ℕ) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hx_10]) (Nat.le_ceil _)
      have h3 : (3 : ℝ) ≤ x ^ 2 := by nlinarith only [hx_10]
      calc 3 * (ℓ : ℝ) ^ (A + 1) = 3 * x ^ (2 * ((A + 1 : ℕ) : ℝ) / ξ) := by rw [h1]
        _ ≤ x ^ 2 * x ^ (Nat.ceil (2 * ((A + 1 : ℕ) : ℝ) / ξ)) := mul_le_mul h3 h2 (by positivity) (by positivity)
        _ = x ^ B_exp := by dsimp only [B_exp]; rw [pow_add]; ring
    have hpow := hX₆ x hx_X₆
    have hx_le_M : (2 : ℝ) ^ ((1 / 20 : ℝ) * x) ≤ ((2 ^ M : ℕ) : ℝ) ^ ((1 / 20 : ℝ)) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hM_ge])
    exact h3ℓA.trans (hpow.trans hx_le_M)
  have hℓ_le_2M : ℓ ≤ 2 ^ M := by
    have h1 : (ℓ : ℝ) ≤ 3 * (ℓ : ℝ) ^ (A + 1) := by
      have hpow : (ℓ : ℝ) ≤ (ℓ : ℝ) ^ (A + 1) := by
        calc (ℓ : ℝ) = (ℓ : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (ℓ : ℝ) ^ (A + 1) := pow_le_pow_right₀ hℓ1 (by omega)
      linarith only [hpow, hℓ1]
    have h2 : ((2 ^ M : ℕ) : ℝ) ^ ((1 / 20 : ℝ)) ≤ ((2 ^ M : ℕ) : ℝ) := by
      calc ((2 ^ M : ℕ) : ℝ) ^ ((1 / 20 : ℝ)) ≤ ((2 ^ M : ℕ) : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_two_pow) (by norm_num)
        _ = ((2 ^ M : ℕ) : ℝ) := Real.rpow_one _
    exact_mod_cast h1.trans (h3ℓA_le.trans h2)
  let U_lift : (Fin ℓ → Bool) → k₁ := fun x => algebraMap (ZMod p) k₁ (U x)
  have hUlift_vol : netVol k₁ U_lift ≤ ℓ ^ A :=
    (netVol_mapHom_le (algebraMap (ZMod p) k₁) U).trans hUvol
  obtain ⟨jJ, hjJ1, _, hjJ_clog, hjJ_vol⟩ :=
    outer_round_ind k₁ A ν N_in J M ℓ ξ ε γ C_a hA hξ0 hε0 hε1 hγ_pos hℓ4 hM_ge h2M_ge_Nin
      h2J_le_ℓ h3ℓA_le hℓ_le_2M (fun h hh => by simpa using hHD h (le_trans hM_ge_HD hh))
      (hL₂ ℓ (by omega)) hInner U_lift hUlift_vol J le_rfl
  have hjJ_le : (jJ : ℝ) ≤ (2 : ℝ) ^ ((ℓ : ℝ) ^ ξ) := by
    have h1 : jJ ≤ 2 ^ (Nat.clog 2 (jJ * ℓ)) :=
      le_trans (Nat.le_mul_of_pos_right jJ (by omega)) (Nat.le_pow_clog (by omega) _)
    have h2 : jJ ≤ 2 ^ (2 ^ J * (M + 2)) :=
      h1.trans (Nat.pow_le_pow_right (by omega) hjJ_clog)
    have h2R : (jJ : ℝ) ≤ (2 : ℝ) ^ ((2 ^ J * (M + 2) : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast h2
    exact h2R.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) h2J_le_ℓξ)
  have hvol_k1 : (netVol k₁ (tensorPowFun jJ U_lift) : ℝ) ≤
      (jJ : ℝ) * (3 * (ℓ : ℝ) ^ (1 + ε / 2)) := by
    have h1 : (ℓ : ℝ) ^ ((A : ℝ) - (J : ℝ) * (ξ * γ / 2)) ≤ (ℓ : ℝ) ^ (1 + ε / 2) :=
      Real.rpow_le_rpow_of_exponent_le hℓ1 (by linarith only [hJ_bound, hε0])
    exact hjJ_vol.trans (mul_le_mul_of_nonneg_left (by linarith only [h1]) (by positivity))
  have hdesc := field_descent (ZMod p) k₁ (jJ * ℓ) (tensorPowFun jJ U)
  have hlift_pow : (fun x => algebraMap (ZMod p) k₁ (tensorPowFun jJ U x)) =
      tensorPowFun jJ U_lift := by
    funext x; unfold tensorPowFun; rw [map_prod]
  rw [hlift_pow] at hdesc
  have hdescR : (netVol (ZMod p) (tensorPowFun jJ U) : ℝ) ≤
      4000 * (D₁ : ℝ) ^ 2 *
        ((netVol k₁ (tensorPowFun jJ U_lift) : ℝ) + ((jJ * ℓ : ℕ) : ℝ) + 1) := by
    exact_mod_cast hdesc
  have hℓ_le_rpow : (ℓ : ℝ) ≤ (ℓ : ℝ) ^ (1 + ε / 2) := by
    calc (ℓ : ℝ) = (ℓ : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (ℓ : ℝ) ^ (1 + ε / 2) := Real.rpow_le_rpow_of_exponent_le hℓ1 (by linarith only [hε0])
  have h1_le_jℓ : (1 : ℝ) ≤ (jJ : ℝ) * (ℓ : ℝ) ^ (1 + ε / 2) := by
    have hj1R : (1 : ℝ) ≤ (jJ : ℝ) := by exact_mod_cast hjJ1
    nlinarith only [hj1R, hℓ1, hℓ_le_rpow]
  have hconst_le : 20000 * (D₁ : ℝ) ^ 2 ≤ (ℓ : ℝ) ^ (ε / 2) := hL₅ ℓ (by omega)
  refine ⟨jJ, hjJ1, hjJ_le, ?_⟩
  have hjℓ_le : (jJ : ℝ) * (ℓ : ℝ) ≤ (jJ : ℝ) * (ℓ : ℝ) ^ (1 + ε / 2) :=
    mul_le_mul_of_nonneg_left hℓ_le_rpow (by positivity)
  have hcast : ((jJ * ℓ : ℕ) : ℝ) = (jJ : ℝ) * (ℓ : ℝ) := Nat.cast_mul _ _
  rw [hcast] at hdescR
  calc (netVol (ZMod p) (tensorPowFun jJ U) : ℝ)
      ≤ 4000 * (D₁ : ℝ) ^ 2 *
          ((jJ : ℝ) * (3 * (ℓ : ℝ) ^ (1 + ε / 2)) + (jJ : ℝ) * (ℓ : ℝ) + 1) :=
        hdescR.trans (mul_le_mul_of_nonneg_left (by linarith only [hvol_k1]) (by positivity))
    _ ≤ 4000 * (D₁ : ℝ) ^ 2 * (5 * (jJ : ℝ) * (ℓ : ℝ) ^ (1 + ε / 2)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hjℓ_le, h1_le_jℓ]) (by positivity)
    _ = (jJ : ℝ) * ((20000 * (D₁ : ℝ) ^ 2) * (ℓ : ℝ) ^ (1 + ε / 2)) := by ring
    _ ≤ (jJ : ℝ) * ((ℓ : ℝ) ^ (ε / 2) * (ℓ : ℝ) ^ (1 + ε / 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hconst_le (by positivity)) (by positivity)
    _ = (jJ : ℝ) * (ℓ : ℝ) ^ (1 + ε) := by
        rw [← Real.rpow_add hℓ_pos]; congr 2; ring

end SimpleOmega94.CompressionOuter

/-! ## Section 6: Final solution matching `SimpleOmega94.compression_outer` -/

open SimpleOmega94 in
theorem solution
    (p : ℕ) [Fact (Nat.Prime p)] :
    (∃ C_desc : ℕ, 1 ≤ C_desc ∧
      ∀ (k₁ : Type) [Field k₁] [Algebra (ZMod p) k₁] [FiniteDimensional (ZMod p) k₁]
        (nExt : ℕ) (U : (Fin nExt → Bool) → ZMod p),
        let D₁ : ℕ := Module.finrank (ZMod p) k₁
        netVol (ZMod p) U ≤
          C_desc * D₁ ^ 2 * (netVol k₁ (fun x => algebraMap (ZMod p) k₁ (U x)) + nExt + 1)) ∧
    ((∀ ζ : ℝ, 0 < ζ →
        ∃ (a : ℕ) (C : ℝ), 2 ≤ a ∧ 0 < C ∧
          ∀ h w : ℕ, 1 ≤ h → h ^ a ≤ w →
            (netVol (ZMod p) (tagFun (ZMod p) h w) : ℝ) ≤
              C * (2 ^ h : ℝ) * (w : ℝ) * (h : ℝ) ^ ζ) →
      (∀ (δ₀ β : ℝ), 0 < δ₀ → δ₀ ≤ 1 / 10 → 0 < β → β ≤ 1 / 2 →
        ∃ (k₁ : Type) (_instF : Field k₁) (_instAlg : Algebra (ZMod p) k₁)
          (_instFD : FiniteDimensional (ZMod p) k₁) (a₀ : ℝ),
          0 < a₀ ∧
          ∀ (a : ℝ), 0 < a → a ≤ a₀ →
            ∃ (C_a : ℝ) (C_seat n₀ : ℕ), 0 < C_a ∧ 1 ≤ C_seat ∧ 2 ≤ n₀ ∧
              ∀ (n : ℕ), n₀ ≤ n →
                let h : ℕ := Nat.clog 2 n
                ∀ (b : ℝ), β ≤ b → b ≤ 1 / 2 →
                  ∀ (e m : ℕ), 1 ≤ e → n ≤ m → (m : ℝ) ≤ (n : ℝ) ^ ((11 : ℝ) / 10) →
                    (e : ℝ) ≤ (m : ℝ) * (h : ℝ) ^ (-(2 * a)) →
                    ∀ (N : TensorNet k₁ e),
                      N.size ≤ m →
                      (∀ v : Fin N.numVerts, (N.deg v : ℝ) ≤ (h : ℝ) ^ b) →
                      (∃ (K_in : ℕ) (u_in : Fin K_in → ℕ)
                          (W_in : ∀ r : Fin K_in, (Fin (u_in r) → Bool) → k₁),
                        K_in ≤ C_seat * (Nat.log2 h + 1) ∧
                        (∀ r : Fin K_in,
                          ∃ hu : 1 ≤ u_in r,
                            (u_in r : ℝ) ≤ (h : ℝ) ^ b ∧
                            ∀ y : Fin (u_in r) → Bool,
                              y ⟨0, hu⟩ = false → W_in r y = 1) ∧
                        (∀ v : Fin N.numVerts,
                          N.deg v ≤ 3 ∨
                          ∃ (r : Fin K_in) (hdeg : N.deg v = u_in r),
                            ∀ y : Fin (N.deg v) → Bool,
                              N.table v y = W_in r (fun q => y (Fin.cast hdeg.symm q)))) →
                      ∃ (d : ℕ) (N' : TensorNet k₁ (d * e)),
                        1 ≤ d ∧
                        (d : ℝ) ≤ (2 : ℝ) ^ (C_a * ((Nat.log2 h + 1 : ℕ) : ℝ) ^ 2) ∧
                        N'.eval = tensorPowFun d N.eval ∧
                        (N'.size : ℝ) ≤ (m : ℝ) * (d : ℝ) * (h : ℝ) ^ (-(1 - δ₀) * a) ∧
                        ∃ (K_out : ℕ) (u_out : Fin K_out → ℕ)
                          (W_out : ∀ r : Fin K_out, (Fin (u_out r) → Bool) → k₁),
                          K_out ≤ C_seat * (Nat.log2 h + 1) ∧
                          (∀ r : Fin K_out,
                            ∃ hu : 1 ≤ u_out r,
                              (u_out r : ℝ) ≤ 2 * (h : ℝ) ^ (b + (1 + δ₀) * a) ∧
                              ∀ y : Fin (u_out r) → Bool,
                                y ⟨0, hu⟩ = false → W_out r y = 1) ∧
                          (∀ v : Fin N'.numVerts,
                            N'.deg v ≤ 3 ∨
                            ∃ (r : Fin K_out) (hdeg : N'.deg v = u_out r),
                              ∀ y : Fin (N'.deg v) → Bool,
                                N'.table v y = W_out r (fun q => y (Fin.cast hdeg.symm q)))) →
      ∀ (A : ℕ) (ξ ε : ℝ), 1 ≤ A → 0 < ξ → ξ < 1 → 0 < ε → ε < 1 →
        ∃ ℓ₀ : ℕ, 1 ≤ ℓ₀ ∧
          ∀ (ℓ : ℕ), ℓ₀ ≤ ℓ →
            ∀ (U : (Fin ℓ → Bool) → ZMod p),
              netVol (ZMod p) U ≤ ℓ ^ A →
              ∃ j : ℕ, 1 ≤ j ∧ (j : ℝ) ≤ (2 : ℝ) ^ ((ℓ : ℝ) ^ ξ) ∧
                (netVol (ZMod p) (tensorPowFun j U) : ℝ) ≤ (j : ℝ) * (ℓ : ℝ) ^ (1 + ε)) ∧
    ((∀ ζ : ℝ, 0 < ζ →
        ∃ (a : ℕ) (C : ℝ), 2 ≤ a ∧ 0 < C ∧
          ∀ h w : ℕ, 1 ≤ h → h ^ a ≤ w →
            (netVol (ZMod p) (tagFun (ZMod p) h w) : ℝ) ≤
              C * (2 ^ h : ℝ) * (w : ℝ) * (h : ℝ) ^ ζ) →
      ∀ ζ : ℝ, 0 < ζ →
        ∃ (a : ℕ) (C : ℝ), 2 ≤ a ∧ 0 < C ∧
          ∀ (K : Type) [Field K], (ZMod p →+* K) →
            ∀ (h : ℕ), 1 ≤ h →
              (∀ (lkey v : ℕ), h ^ a ≤ lkey + v →
                (netVol K (sortFun K h lkey v) : ℝ) ≤
                  C * (2 ^ h : ℝ) * ((lkey + v : ℕ) : ℝ) * (h : ℝ) ^ ζ) ∧
              (∀ (w : ℕ), h ^ a ≤ w →
                let bijFun : (Fin (2 ^ h * (2 * w)) → Bool) → K := fun input =>
                  let src (i : Fin (2 ^ h)) (b : Fin w) : Bool :=
                    input (finProdFinEquiv (i, ⟨b.1, by omega⟩))
                  let dst (i : Fin (2 ^ h)) (b : Fin w) : Bool :=
                    input (finProdFinEquiv (i, ⟨w + b.1, by omega⟩))
                  @ite _ (∃ π : Fin (2 ^ h) ≃ Fin (2 ^ h), ∀ i, dst i = src (π i))
                    (Classical.propDecidable _) 1 0
                (netVol K bijFun : ℝ) ≤
                  C * (2 ^ h : ℝ) * (w : ℝ) * (h : ℝ) ^ ζ)) := by
  refine ⟨⟨4000, by omega, fun k₁ _ _ _ nExt U =>
      SimpleOmega94.CompressionOuter.field_descent (ZMod p) k₁ nExt U⟩,
    SimpleOmega94.CompressionOuter.prop76_to_thm71 p, ?_⟩
  intro hWide ζ hζ
  obtain ⟨a, C, ha, hC, hK⟩ := SimpleOmega94.CompressionOuter.wide_sort_and_bij p hWide ζ hζ
  refine ⟨a, C, ha, hC, fun K _ ι h hh => ⟨(hK K ι h hh).1, fun w hw => ?_⟩⟩
  have hbij := (hK K ι h hh).2 w hw
  have hfun :
      (fun input : Fin (2 ^ h * (2 * w)) → Bool =>
        let src (i : Fin (2 ^ h)) (b : Fin w) : Bool :=
          input (finProdFinEquiv (i, ⟨b.1, by omega⟩))
        let dst (i : Fin (2 ^ h)) (b : Fin w) : Bool :=
          input (finProdFinEquiv (i, ⟨w + b.1, by omega⟩))
        @ite K (∃ π : Fin (2 ^ h) ≃ Fin (2 ^ h), ∀ i, dst i = src (π i))
          (Classical.propDecidable _) 1 0) =
      SimpleOmega94.CompressionOuter.bijFun K h w := by
    funext input
    dsimp only [SimpleOmega94.CompressionOuter.bijFun]
    split_ifs <;> rfl
  rwa [hfun]

