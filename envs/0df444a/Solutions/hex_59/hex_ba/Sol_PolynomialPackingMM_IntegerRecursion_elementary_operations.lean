-- Prove2me | solution 1 for PolynomialPackingMM.IntegerRecursion.elementary_operations
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:02:26.406763+00:00
-- url     : https://prove2.me/submissions/12c7f089-6e7f-4826-98c0-68175d00bfc4

import Definitions.hex_0d.hex_7e.Def_PolynomialPackingMM_IntegerRecursion_PackingOperations

open PolynomialPackingMM.IntegerRecursion
open scoped BigOperators

namespace P2M_59bac611

/-- Generic index type over a key family. -/
abbrev Idx (K : SelectedProduct → Finset Key) (T : Tasks) :=
  Σ i : Fin T.length, {k // k ∈ K (T.get i)}

/-- Index map induced by a map of task indices with key inclusion. -/
def emb (K : SelectedProduct → Finset Key) {T T' : Tasks} (f : Fin T.length → Fin T'.length)
    (hf : ∀ i, K (T.get i) ⊆ K (T'.get (f i))) : Idx K T → Idx K T' :=
  fun x => ⟨f x.1, ⟨x.2.val, hf x.1 x.2.2⟩⟩

lemma tc_emb {T T' : Tasks} (f : Fin T.length → Fin T'.length) (hfi : Function.Injective f)
    (hO : ∀ i, (T.get i).outputKeys ⊆ (T'.get (f i)).outputKeys)
    (hL : ∀ i, (T.get i).leftKeys ⊆ (T'.get (f i)).leftKeys)
    (hR : ∀ i, (T.get i).rightKeys ⊆ (T'.get (f i)).rightKeys)
    (o : OutputIndex T) (a : LeftIndex T) (b : RightIndex T) :
    targetCoefficient T' (emb _ f hO o) (emb _ f hL a) (emb _ f hR b) =
      targetCoefficient T o a b := by
  simp only [targetCoefficient, emb, hfi.eq_iff]

lemma pushsum {C C' R : Type*} [Fintype C] [Fintype C'] [DecidableEq C'] [CommSemiring R]
    (β : C → C') (u : C → R) (V : C' → R) :
    ∑ c', (∑ c, if β c = c' then u c else 0) * V c' = ∑ c, u c * V (β c) := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

lemma push3 {C X Y C' X' Y' R : Type*} [Fintype C] [Fintype X] [Fintype Y] [Fintype C']
    [Fintype X'] [Fintype Y'] [DecidableEq C'] [DecidableEq X'] [DecidableEq Y']
    [CommSemiring R]
    (βc : C → C') (βx : X → X') (βy : Y → Y') (u : C → R) (v : X → R) (w : Y → R)
    (g : C' → X' → Y' → R) :
    ∑ c', ∑ x', ∑ y', (∑ c, if βc c = c' then u c else 0) * g c' x' y' *
      (∑ x, if βx x = x' then v x else 0) * (∑ y, if βy y = y' then w y else 0) =
    ∑ c, ∑ x, ∑ y, u c * g (βc c) (βx x) (βy y) * v x * w y := by
  have e1 : ∀ c' x' y', (∑ c, if βc c = c' then u c else 0) * g c' x' y' *
      (∑ x, if βx x = x' then v x else 0) * (∑ y, if βy y = y' then w y else 0) =
      (∑ c, if βc c = c' then u c else 0) * ((∑ x, if βx x = x' then v x else 0) *
        ((∑ y, if βy y = y' then w y else 0) * g c' x' y')) := by
    intros; ring
  simp only [e1, ← Finset.mul_sum]
  rw [pushsum]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [pushsum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [pushsum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  ring

lemma rat_sum_ite {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P] (f : ι → Laurent)
    (hf : ∀ i, IsRationalLaurent (f i)) : IsRationalLaurent (∑ i, if P i then f i else 0) := by
  intro k hk
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro i _
  split_ifs
  · exact hf i k hk
  · simp

theorem transport {T S T' S' : Tasks} (mode : Mode) (D : PackingData T S) (hD : D.Valid mode)
    (αL : LeftIndex T' → LeftIndex T) (αR : RightIndex T' → RightIndex T)
    (αO : OutputIndex T' → OutputIndex T)
    (hα : ∀ o a b, targetCoefficient T (αO o) (αL a) (αR b) = targetCoefficient T' o a b)
    (βL : LeftIndex S → LeftIndex S') (βR : RightIndex S → RightIndex S')
    (βO : OutputIndex S → OutputIndex S')
    (hβ : ∀ c x y, targetCoefficient S' (βO c) (βL x) (βR y) = targetCoefficient S c x y) :
    HasPacking mode T' S' := by
  classical
  let D' : PackingData T' S' :=
    { left := fun x' a' => ∑ x, if βL x = x' then D.left x (αL a') else 0
      right := fun y' b' => ∑ y, if βR y = y' then D.right y (αR b') else 0
      decode := fun o' c' => ∑ c, if βO c = c' then D.decode (αO o') c else 0 }
  have hcoef : ∀ o a b, D'.coefficient o a b = D.coefficient (αO o) (αL a) (αR b) := by
    intro o a b
    show (∑ c', ∑ x', ∑ y', (∑ c, if βO c = c' then D.decode (αO o) c else 0) *
      rationalLaurent (targetCoefficient S' c' x' y') *
      (∑ x, if βL x = x' then D.left x (αL a) else 0) *
      (∑ y, if βR y = y' then D.right y (αR b) else 0)) = _
    rw [push3 βO βL βR (fun c => D.decode (αO o) c) (fun x => D.left x (αL a))
      (fun y => D.right y (αR b)) (fun c' x' y' => rationalLaurent (targetCoefficient S' c' x' y'))]
    simp only [hβ]
    rfl
  refine ⟨D', ?_⟩
  cases mode with
  | exact =>
    obtain ⟨hl, hr, hd, hc⟩ := hD
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x' a'; exact rat_sum_ite _ _ (fun x => hl _ _)
    · intro y' b'; exact rat_sum_ite _ _ (fun y => hr _ _)
    · intro o' c'; exact rat_sum_ite _ _ (fun c => hd _ _)
    · intro o a b; rw [hcoef, hc, hα]
  | approximate =>
    intro o a b
    rw [hcoef, ← hα]
    exact hD _ _ _

theorem restrict_target {T T' S : Tasks} (mode : Mode) (h : HasPacking mode T S)
    (f : Fin T'.length → Fin T.length) (hfi : Function.Injective f)
    (hget : ∀ i, T'.get i = T.get (f i)) : HasPacking mode T' S := by
  obtain ⟨D, hD⟩ := h
  have hO : ∀ i, (T'.get i).outputKeys ⊆ (T.get (f i)).outputKeys := fun i => by rw [hget i]
  have hL : ∀ i, (T'.get i).leftKeys ⊆ (T.get (f i)).leftKeys := fun i => by rw [hget i]
  have hR : ∀ i, (T'.get i).rightKeys ⊆ (T.get (f i)).rightKeys := fun i => by rw [hget i]
  exact transport mode D hD (emb _ f hL) (emb _ f hR) (emb _ f hO)
    (fun o a b => tc_emb f hfi hO hL hR o a b) id id id (fun c x y => rfl)

theorem extend_source {T S S' : Tasks} (mode : Mode) (h : HasPacking mode T S)
    (f : Fin S.length → Fin S'.length) (hfi : Function.Injective f)
    (hO : ∀ i, (S.get i).outputKeys ⊆ (S'.get (f i)).outputKeys)
    (hL : ∀ i, (S.get i).leftKeys ⊆ (S'.get (f i)).leftKeys)
    (hR : ∀ i, (S.get i).rightKeys ⊆ (S'.get (f i)).rightKeys) : HasPacking mode T S' := by
  obtain ⟨D, hD⟩ := h
  exact transport mode D hD id id id (fun _ _ _ => rfl) (emb _ f hL) (emb _ f hR) (emb _ f hO)
    (fun c x y => tc_emb f hfi hO hL hR c x y)

lemma sublist_emb {T' T : Tasks} (h : T'.Sublist T) :
    ∃ f : Fin T'.length → Fin T.length, Function.Injective f ∧ ∀ i, T'.get i = T.get (f i) := by
  obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp h
  exact ⟨f, f.injective, hf⟩

lemma coefficientKeys_mono {m : ℕ} (I : Finset (Exponent m)) {p q p' q' : ℕ} (hp : p ≤ p')
    (hq : q ≤ q') : coefficientKeys I p q ⊆ coefficientKeys I p' q' := by
  unfold coefficientKeys
  apply Finset.image_subset_image
  exact Finset.product_subset_product
    (Finset.product_subset_product (subset_refl _) (Finset.range_subset_range.mpr hp))
    (Finset.range_subset_range.mpr hq)

lemma padding_keys {P Q : SelectedProduct} (h : IsSourcePadding P Q) :
    P.leftKeys ⊆ Q.leftKeys ∧ P.rightKeys ⊆ Q.rightKeys ∧ P.outputKeys ⊆ Q.outputKeys := by
  obtain ⟨hs, he⟩ := h
  have hp : P.p ≤ Q.p := by unfold SelectedProduct.p; exact_mod_cast he 1
  have hq : P.q ≤ Q.q := by unfold SelectedProduct.q; exact_mod_cast he 2
  have hr : P.r ≤ Q.r := by unfold SelectedProduct.r; exact_mod_cast he 0
  refine ⟨?_, ?_, ?_⟩
  · unfold SelectedProduct.leftKeys; rw [hs]; exact coefficientKeys_mono _ hp hq
  · unfold SelectedProduct.rightKeys; rw [hs]; exact coefficientKeys_mono _ hq hr
  · unfold SelectedProduct.outputKeys; rw [hs]; exact coefficientKeys_mono _ hp hr

theorem part1 (mode : Mode) (T S S' : Tasks) (h : HasPacking mode T S)
    (hp : SourcePadding S S') : HasPacking mode T S' := by
  obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp hp
  have hk : ∀ i : Fin S.length, IsSourcePadding (S.get i) (S'.get (Fin.cast hlen i)) :=
    fun i => hget i.val i.isLt (hlen ▸ i.isLt)
  exact extend_source mode h (Fin.cast hlen) (Fin.cast_injective hlen)
    (fun i => (padding_keys (hk i)).2.2) (fun i => (padding_keys (hk i)).1)
    (fun i => (padding_keys (hk i)).2.1)

theorem part2 (mode : Mode) (T T' S : Tasks) (h : HasPacking mode T S) (hs : T'.Sublist T) :
    HasPacking mode T' S := by
  obtain ⟨f, hfi, hget⟩ := sublist_emb hs
  exact restrict_target mode h f hfi hget

theorem part3 (mode : Mode) (T S U : Tasks) (h : HasPacking mode T S) :
    HasPacking mode T (S ++ U) := by
  obtain ⟨f, hfi, hget⟩ := sublist_emb (List.sublist_append_left S U)
  exact extend_source mode h f hfi (fun i => by rw [hget i]) (fun i => by rw [hget i])
    (fun i => by rw [hget i])

lemma slt_closed (U : Tasks) (o : OutputIndex U) (κ : Key) (b : RightIndex U) :
    sameLeftTarget U o κ b = if o.1 = b.1 ∧ κ ∈ (U.get o.1).leftKeys then
      localCoefficient o.2.val κ b.2.val else 0 := by
  classical
  unfold sameLeftTarget targetCoefficient
  rw [Fintype.sum_sigma, Finset.sum_eq_single o.1]
  · rw [Finset.sum_coe_sort (U.get o.1).leftKeys (fun k => if k = κ then
      (if o.1 = o.1 ∧ o.1 = b.1 then localCoefficient o.2.val k b.2.val else 0) else 0)]
    rw [Finset.sum_ite_eq']
    by_cases h1 : κ ∈ (U.get o.1).leftKeys <;> by_cases h2 : o.1 = b.1 <;> simp only [h1, h2] <;>
      simp
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro k _
    simp [Ne.symm hi]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem part5 (mode : Mode) (T T' S : Tasks) (h : HasSLPacking mode T S) (hs : T'.Sublist T) :
    HasSLPacking mode T' S := by
  obtain ⟨f, hfi, hget⟩ := sublist_emb hs
  obtain ⟨D, hsame, hD⟩ := h
  have hO : ∀ i, (T'.get i).outputKeys ⊆ (T.get (f i)).outputKeys := fun i => by rw [hget i]
  have hR : ∀ i, (T'.get i).rightKeys ⊆ (T.get (f i)).rightKeys := fun i => by rw [hget i]
  let D' : SLPackingData T' S :=
    { right := fun y b' => D.right y (emb _ f hR b')
      decode := fun o' c => D.decode (emb _ f hO o') c }
  have hcoef : ∀ o κ b, D'.coefficient o κ b = D.coefficient (emb _ f hO o) κ (emb _ f hR b) :=
    fun _ _ _ => rfl
  have hslt : ∀ o κ b, sameLeftTarget T (emb _ f hO o) κ (emb _ f hR b) =
      sameLeftTarget T' o κ b := by
    intro o κ b
    rw [slt_closed, slt_closed]
    simp only [emb, hfi.eq_iff, ← hget]
  have hsame' : SameLeftSpaces T' S := by
    have hsub : ∀ P ∈ T' ++ S, P ∈ T ++ S := by
      intro P hP
      rcases List.mem_append.mp hP with h | h
      · exact List.mem_append_left _ (hs.subset h)
      · exact List.mem_append_right _ h
    intro P hP Q hQ
    exact hsame P (hsub P hP) Q (hsub Q hQ)
  refine ⟨D', hsame', ?_⟩
  cases mode with
  | exact =>
    obtain ⟨hr, hd, hc⟩ := hD
    exact ⟨fun y b => hr _ _, fun o c => hd _ _, fun o κ b => by rw [hcoef, hc, hslt]⟩
  | approximate =>
    intro o κ b
    rw [hcoef, ← hslt]
    exact hD _ _ _

section DirectSum
variable (K : SelectedProduct → Finset Key)

lemma get_cast_castAdd (l₁ l₂ : Tasks) (i : Fin l₁.length) :
    (l₁ ++ l₂).get (Fin.cast List.length_append.symm (Fin.castAdd l₂.length i)) = l₁.get i := by
  simp

lemma get_cast_natAdd (l₁ l₂ : Tasks) (i : Fin l₂.length) :
    (l₁ ++ l₂).get (Fin.cast List.length_append.symm (Fin.natAdd l₁.length i)) = l₂.get i := by
  simp

def inL (l₁ l₂ : Tasks) (x : Idx K l₁) : Idx K (l₁ ++ l₂) :=
  ⟨Fin.cast List.length_append.symm (Fin.castAdd l₂.length x.1),
    ⟨x.2.val, by rw [get_cast_castAdd]; exact x.2.2⟩⟩

def inR (l₁ l₂ : Tasks) (x : Idx K l₂) : Idx K (l₁ ++ l₂) :=
  ⟨Fin.cast List.length_append.symm (Fin.natAdd l₁.length x.1),
    ⟨x.2.val, by rw [get_cast_natAdd]; exact x.2.2⟩⟩

lemma inL_fst_val (l₁ l₂ : Tasks) (x : Idx K l₁) : (inL K l₁ l₂ x).1.val = x.1.val := rfl
lemma inR_fst_val (l₁ l₂ : Tasks) (x : Idx K l₂) :
    (inR K l₁ l₂ x).1.val = l₁.length + x.1.val := rfl
lemma inL_snd_val (l₁ l₂ : Tasks) (x : Idx K l₁) : (inL K l₁ l₂ x).2.val = x.2.val := rfl
lemma inR_snd_val (l₁ l₂ : Tasks) (x : Idx K l₂) : (inR K l₁ l₂ x).2.val = x.2.val := rfl

def appEquiv (l₁ l₂ : Tasks) : Idx K l₁ ⊕ Idx K l₂ ≃ Idx K (l₁ ++ l₂) where
  toFun := Sum.elim (inL K l₁ l₂) (inR K l₁ l₂)
  invFun y := if h : y.1.val < l₁.length then
      Sum.inl ⟨⟨y.1.val, h⟩, ⟨y.2.val, by
        have e : (l₁ ++ l₂).get y.1 = l₁.get ⟨y.1.val, h⟩ := by
          simp [List.getElem_append_left h]
        rw [← e]; exact y.2.2⟩⟩
    else
      Sum.inr ⟨⟨y.1.val - l₁.length, by
          have := y.1.isLt; simp only [List.length_append] at this; omega⟩, ⟨y.2.val, by
        have e : (l₁ ++ l₂).get y.1 = l₂.get ⟨y.1.val - l₁.length, by
            have := y.1.isLt; simp only [List.length_append] at this; omega⟩ := by
          simp [List.getElem_append_right (not_lt.mp h)]
        rw [← e]; exact y.2.2⟩⟩
  left_inv := by
    rintro (x | x)
    · have h : (inL K l₁ l₂ x).1.val < l₁.length := x.1.isLt
      dsimp only [Sum.elim_inl]
      rw [dif_pos h]
      rfl
    · have h : ¬ (inR K l₁ l₂ x).1.val < l₁.length := by rw [inR_fst_val]; omega
      dsimp only [Sum.elim_inr]
      rw [dif_neg h]
      congr 1
      exact Sigma.subtype_ext (Fin.ext (by simp [inR_fst_val])) rfl
  right_inv := by
    intro y
    by_cases h : y.1.val < l₁.length
    · simp only [dif_pos h, Sum.elim_inl]
      rfl
    · simp only [dif_neg h, Sum.elim_inr]
      exact Sigma.subtype_ext (Fin.ext (by simp [inR_fst_val]; omega)) rfl

@[simp] lemma appEquiv_inl (l₁ l₂ : Tasks) (x : Idx K l₁) :
    appEquiv K l₁ l₂ (Sum.inl x) = inL K l₁ l₂ x := rfl
@[simp] lemma appEquiv_inr (l₁ l₂ : Tasks) (x : Idx K l₂) :
    appEquiv K l₁ l₂ (Sum.inr x) = inR K l₁ l₂ x := rfl

end DirectSum

noncomputable def btc (l₁ l₂ : Tasks) : OutputIndex l₁ ⊕ OutputIndex l₂ → LeftIndex l₁ ⊕ LeftIndex l₂ →
    RightIndex l₁ ⊕ RightIndex l₂ → ℚ
  | .inl o, .inl a, .inl b => targetCoefficient l₁ o a b
  | .inr o, .inr a, .inr b => targetCoefficient l₂ o a b
  | _, _, _ => 0

lemma tc_app (l₁ l₂ : Tasks) (o : OutputIndex l₁ ⊕ OutputIndex l₂)
    (a : LeftIndex l₁ ⊕ LeftIndex l₂) (b : RightIndex l₁ ⊕ RightIndex l₂) :
    targetCoefficient (l₁ ++ l₂) (appEquiv _ l₁ l₂ o) (appEquiv _ l₁ l₂ a)
      (appEquiv _ l₁ l₂ b) = btc l₁ l₂ o a b := by
  rcases o with o | o <;> rcases a with a | a <;> rcases b with b | b <;>
    simp [btc, targetCoefficient, inL, inR, Fin.ext_iff]
  all_goals
    intro h1 h2
    have := o.1.isLt
    have := a.1.isLt
    have := b.1.isLt
    omega


def bf {X₁ X₂ A₁ A₂ R : Type*} [Zero R] (f₁ : X₁ → A₁ → R) (f₂ : X₂ → A₂ → R) :
    X₁ ⊕ X₂ → A₁ ⊕ A₂ → R
  | .inl x, .inl a => f₁ x a
  | .inr x, .inr a => f₂ x a
  | _, _ => 0

section bfsimp
variable {X₁ X₂ A₁ A₂ R : Type*} [Zero R] (f₁ : X₁ → A₁ → R) (f₂ : X₂ → A₂ → R)
@[simp] lemma bf_ll (x : X₁) (a : A₁) : bf f₁ f₂ (.inl x) (.inl a) = f₁ x a := rfl
@[simp] lemma bf_rr (x : X₂) (a : A₂) : bf f₁ f₂ (.inr x) (.inr a) = f₂ x a := rfl
@[simp] lemma bf_lr (x : X₁) (a : A₂) : bf f₁ f₂ (.inl x) (.inr a) = 0 := rfl
@[simp] lemma bf_rl (x : X₂) (a : A₁) : bf f₁ f₂ (.inr x) (.inl a) = 0 := rfl
end bfsimp

section btcsimp
variable (l₁ l₂ : Tasks)
@[simp] lemma btc_lll (o : OutputIndex l₁) (a : LeftIndex l₁) (b : RightIndex l₁) :
    btc l₁ l₂ (.inl o) (.inl a) (.inl b) = targetCoefficient l₁ o a b := rfl
@[simp] lemma btc_rrr (o : OutputIndex l₂) (a : LeftIndex l₂) (b : RightIndex l₂) :
    btc l₁ l₂ (.inr o) (.inr a) (.inr b) = targetCoefficient l₂ o a b := rfl
@[simp] lemma btc_llr (o : OutputIndex l₁) (a : LeftIndex l₁) (b : RightIndex l₂) :
    btc l₁ l₂ (.inl o) (.inl a) (.inr b) = 0 := rfl
@[simp] lemma btc_lrl (o : OutputIndex l₁) (a : LeftIndex l₂) (b : RightIndex l₁) :
    btc l₁ l₂ (.inl o) (.inr a) (.inl b) = 0 := rfl
@[simp] lemma btc_lrr (o : OutputIndex l₁) (a : LeftIndex l₂) (b : RightIndex l₂) :
    btc l₁ l₂ (.inl o) (.inr a) (.inr b) = 0 := rfl
@[simp] lemma btc_rll (o : OutputIndex l₂) (a : LeftIndex l₁) (b : RightIndex l₁) :
    btc l₁ l₂ (.inr o) (.inl a) (.inl b) = 0 := rfl
@[simp] lemma btc_rlr (o : OutputIndex l₂) (a : LeftIndex l₁) (b : RightIndex l₂) :
    btc l₁ l₂ (.inr o) (.inl a) (.inr b) = 0 := rfl
@[simp] lemma btc_rrl (o : OutputIndex l₂) (a : LeftIndex l₂) (b : RightIndex l₁) :
    btc l₁ l₂ (.inr o) (.inr a) (.inl b) = 0 := rfl
end btcsimp

lemma rl_zero : rationalLaurent 0 = 0 := by
  unfold rationalLaurent; exact AddMonoidAlgebra.single_zero _

lemma pe_zero : PositiveError 0 := by
  intro k _; simp

lemma rat_zero : IsRationalLaurent 0 := by
  intro k _; simp

noncomputable def bcoef {T₁ S₁ T₂ S₂ : Tasks} (D₁ : PackingData T₁ S₁) (D₂ : PackingData T₂ S₂) :
    OutputIndex T₁ ⊕ OutputIndex T₂ → LeftIndex T₁ ⊕ LeftIndex T₂ →
      RightIndex T₁ ⊕ RightIndex T₂ → Laurent
  | .inl o, .inl a, .inl b => D₁.coefficient o a b
  | .inr o, .inr a, .inr b => D₂.coefficient o a b
  | _, _, _ => 0

noncomputable def dsData {T₁ S₁ T₂ S₂ : Tasks} (D₁ : PackingData T₁ S₁)
    (D₂ : PackingData T₂ S₂) : PackingData (T₁ ++ T₂) (S₁ ++ S₂) where
  left x a := bf D₁.left D₂.left ((appEquiv SelectedProduct.leftKeys S₁ S₂).symm x)
    ((appEquiv SelectedProduct.leftKeys T₁ T₂).symm a)
  right y b := bf D₁.right D₂.right ((appEquiv SelectedProduct.rightKeys S₁ S₂).symm y)
    ((appEquiv SelectedProduct.rightKeys T₁ T₂).symm b)
  decode o c := bf D₁.decode D₂.decode ((appEquiv SelectedProduct.outputKeys T₁ T₂).symm o)
    ((appEquiv SelectedProduct.outputKeys S₁ S₂).symm c)

lemma dsData_coef {T₁ S₁ T₂ S₂ : Tasks} (D₁ : PackingData T₁ S₁) (D₂ : PackingData T₂ S₂)
    (oo : OutputIndex T₁ ⊕ OutputIndex T₂) (aa : LeftIndex T₁ ⊕ LeftIndex T₂)
    (bb : RightIndex T₁ ⊕ RightIndex T₂) :
    (dsData D₁ D₂).coefficient (appEquiv SelectedProduct.outputKeys T₁ T₂ oo)
      (appEquiv SelectedProduct.leftKeys T₁ T₂ aa) (appEquiv SelectedProduct.rightKeys T₁ T₂ bb) =
      ∑ cc, ∑ xx, ∑ yy, bf D₁.decode D₂.decode oo cc * rationalLaurent (btc S₁ S₂ cc xx yy) *
        bf D₁.left D₂.left xx aa * bf D₁.right D₂.right yy bb := by
  unfold PackingData.coefficient
  rw [← (appEquiv SelectedProduct.outputKeys S₁ S₂).sum_comp]
  refine Finset.sum_congr rfl (fun cc _ => ?_)
  rw [← (appEquiv SelectedProduct.leftKeys S₁ S₂).sum_comp]
  refine Finset.sum_congr rfl (fun xx _ => ?_)
  rw [← (appEquiv SelectedProduct.rightKeys S₁ S₂).sum_comp]
  refine Finset.sum_congr rfl (fun yy _ => ?_)
  simp only [dsData, Equiv.symm_apply_apply, tc_app]

lemma dsData_split {T₁ S₁ T₂ S₂ : Tasks} (D₁ : PackingData T₁ S₁) (D₂ : PackingData T₂ S₂)
    (oo : OutputIndex T₁ ⊕ OutputIndex T₂) (aa : LeftIndex T₁ ⊕ LeftIndex T₂)
    (bb : RightIndex T₁ ⊕ RightIndex T₂) :
    (∑ cc, ∑ xx, ∑ yy, bf D₁.decode D₂.decode oo cc * rationalLaurent (btc S₁ S₂ cc xx yy) *
        bf D₁.left D₂.left xx aa * bf D₁.right D₂.right yy bb) = bcoef D₁ D₂ oo aa bb := by
  rcases oo with o | o <;> rcases aa with a | a <;> rcases bb with b | b <;>
    simp only [Fintype.sum_sum_type, bf_ll, bf_lr, bf_rl, bf_rr, btc_lll, btc_rrr, btc_llr,
      btc_lrl, btc_lrr, btc_rll, btc_rlr, btc_rrl, rl_zero, zero_mul, mul_zero,
      Finset.sum_const_zero, add_zero, zero_add, bcoef] <;> rfl

theorem direct_sum (mode : Mode) {T₁ S₁ T₂ S₂ : Tasks} (h₁ : HasPacking mode T₁ S₁)
    (h₂ : HasPacking mode T₂ S₂) : HasPacking mode (T₁ ++ T₂) (S₁ ++ S₂) := by
  obtain ⟨D₁, hD₁⟩ := h₁
  obtain ⟨D₂, hD₂⟩ := h₂
  have hfinal : ∀ oo aa bb, (dsData D₁ D₂).coefficient
      (appEquiv SelectedProduct.outputKeys T₁ T₂ oo)
      (appEquiv SelectedProduct.leftKeys T₁ T₂ aa)
      (appEquiv SelectedProduct.rightKeys T₁ T₂ bb) = bcoef D₁ D₂ oo aa bb :=
    fun oo aa bb => (dsData_coef D₁ D₂ oo aa bb).trans (dsData_split D₁ D₂ oo aa bb)
  refine ⟨dsData D₁ D₂, ?_⟩
  cases mode with
  | exact =>
    obtain ⟨hl₁, hr₁, hd₁, hc₁⟩ := hD₁
    obtain ⟨hl₂, hr₂, hd₂, hc₂⟩ := hD₂
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x a
      show IsRationalLaurent (bf D₁.left D₂.left ((appEquiv SelectedProduct.leftKeys S₁ S₂).symm x)
        ((appEquiv SelectedProduct.leftKeys T₁ T₂).symm a))
      rcases (appEquiv SelectedProduct.leftKeys S₁ S₂).symm x with x | x <;>
        rcases (appEquiv SelectedProduct.leftKeys T₁ T₂).symm a with a | a
      · exact hl₁ x a
      · exact rat_zero
      · exact rat_zero
      · exact hl₂ x a
    · intro y b
      show IsRationalLaurent (bf D₁.right D₂.right
        ((appEquiv SelectedProduct.rightKeys S₁ S₂).symm y)
        ((appEquiv SelectedProduct.rightKeys T₁ T₂).symm b))
      rcases (appEquiv SelectedProduct.rightKeys S₁ S₂).symm y with y | y <;>
        rcases (appEquiv SelectedProduct.rightKeys T₁ T₂).symm b with b | b
      · exact hr₁ y b
      · exact rat_zero
      · exact rat_zero
      · exact hr₂ y b
    · intro o c
      show IsRationalLaurent (bf D₁.decode D₂.decode
        ((appEquiv SelectedProduct.outputKeys T₁ T₂).symm o)
        ((appEquiv SelectedProduct.outputKeys S₁ S₂).symm c))
      rcases (appEquiv SelectedProduct.outputKeys T₁ T₂).symm o with o | o <;>
        rcases (appEquiv SelectedProduct.outputKeys S₁ S₂).symm c with c | c
      · exact hd₁ o c
      · exact rat_zero
      · exact rat_zero
      · exact hd₂ o c
    · intro o a b
      obtain ⟨oo, rfl⟩ := (appEquiv SelectedProduct.outputKeys T₁ T₂).surjective o
      obtain ⟨aa, rfl⟩ := (appEquiv SelectedProduct.leftKeys T₁ T₂).surjective a
      obtain ⟨bb, rfl⟩ := (appEquiv SelectedProduct.rightKeys T₁ T₂).surjective b
      rw [hfinal, tc_app]
      rcases oo with o | o <;> rcases aa with a | a <;> rcases bb with b | b <;>
        simp only [bcoef, btc_lll, btc_rrr, btc_llr, btc_lrl, btc_lrr, btc_rll, btc_rlr,
          btc_rrl, rl_zero]
      · exact hc₁ o a b
      · exact hc₂ o a b
  | approximate =>
    intro o a b
    obtain ⟨oo, rfl⟩ := (appEquiv SelectedProduct.outputKeys T₁ T₂).surjective o
    obtain ⟨aa, rfl⟩ := (appEquiv SelectedProduct.leftKeys T₁ T₂).surjective a
    obtain ⟨bb, rfl⟩ := (appEquiv SelectedProduct.rightKeys T₁ T₂).surjective b
    rw [hfinal, tc_app]
    rcases oo with o | o <;> rcases aa with a | a <;> rcases bb with b | b <;>
      simp only [bcoef, btc_lll, btc_rrr, btc_llr, btc_lrl, btc_lrr, btc_rll, btc_rlr, btc_rrl,
        rl_zero, sub_zero]
    · exact hD₁ o a b
    all_goals first | exact pe_zero | exact hD₂ o a b


theorem empty_packing (mode : Mode) : HasPacking mode [] [] := by
  refine ⟨⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0⟩, ?_⟩
  cases mode with
  | exact =>
    exact ⟨fun _ _ => rat_zero, fun _ _ => rat_zero, fun _ _ => rat_zero,
      fun o => (Nat.not_lt_zero _ o.1.isLt).elim⟩
  | approximate => intro o; exact (Nat.not_lt_zero _ o.1.isLt).elim

theorem repeat_packing (mode : Mode) (T S : Tasks) (h : HasPacking mode T S) :
    ∀ k : ℕ, HasPacking mode (repeatTasks k T) (repeatTasks k S)
  | 0 => empty_packing mode
  | k + 1 => direct_sum mode h (repeat_packing mode T S h k)

lemma repeat_length (k : ℕ) (T : Tasks) : (repeatTasks k T).length = k * T.length := by
  induction k with
  | zero => simp [repeatTasks]
  | succ k ih =>
    show (T ++ repeatTasks k T).length = (k + 1) * T.length
    rw [List.length_append, ih]; ring

lemma totalEffort_append (T U : Tasks) :
    totalEffort (T ++ U) = totalEffort T + totalEffort U := by
  simp [totalEffort, List.map_append, List.sum_append]

lemma repeat_effort (k : ℕ) (T : Tasks) : totalEffort (repeatTasks k T) = k * totalEffort T := by
  induction k with
  | zero => simp [repeatTasks, totalEffort]
  | succ k ih =>
    show totalEffort (T ++ repeatTasks k T) = (k + 1) * totalEffort T
    rw [totalEffort_append, ih]; ring

theorem part4 (mode : Mode) (T S : Tasks) (k : ℕ+) (h : HasPacking mode T S) :
    HasPacking mode (repeatTasks k T) (repeatTasks k S) ∧
    (repeatTasks k T).length = (k : ℕ) * T.length ∧
    (repeatTasks k S).length = (k : ℕ) * S.length ∧
    (0 < totalEffort S → compression (repeatTasks k T) (repeatTasks k S) = compression T S) := by
  refine ⟨repeat_packing mode T S h k, repeat_length k T, repeat_length k S, fun _ => ?_⟩
  unfold compression
  rw [repeat_effort, repeat_effort]
  push_cast
  have hk : ((k : ℕ) : ℚ) ≠ 0 := by exact_mod_cast k.ne_zero
  rw [mul_div_mul_left _ _ hk]

end P2M_59bac611

open P2M_59bac611

theorem solution :
  (∀ (mode : Mode) (T S S' : Tasks), HasPacking mode T S →
    SourcePadding S S' → HasPacking mode T S') ∧
  (∀ (mode : Mode) (T T' S : Tasks), HasPacking mode T S → T'.Sublist T →
    HasPacking mode T' S) ∧
  (∀ (mode : Mode) (T S U : Tasks), HasPacking mode T S → HasPacking mode T (S ++ U)) ∧
  (∀ (mode : Mode) (T S : Tasks) (k : ℕ+), HasPacking mode T S →
    HasPacking mode (repeatTasks k T) (repeatTasks k S) ∧
    (repeatTasks k T).length = (k : ℕ) * T.length ∧
    (repeatTasks k S).length = (k : ℕ) * S.length ∧
    (0 < totalEffort S → compression (repeatTasks k T) (repeatTasks k S) = compression T S)) ∧
  (∀ (mode : Mode) (T T' S : Tasks), HasSLPacking mode T S → T'.Sublist T →
    HasSLPacking mode T' S) :=
  ⟨part1, part2, part3, part4, part5⟩
