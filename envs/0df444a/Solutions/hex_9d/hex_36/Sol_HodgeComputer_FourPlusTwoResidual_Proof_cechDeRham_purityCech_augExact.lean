-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_purityCech_augExact
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:09:34.044801+00:00
-- url     : https://prove2.me/submissions/a9e8f220-5dad-4952-ae05-6e5f4a24eed6

import Definitions.hex_bf.hex_f3.Def_HodgeComputerFormal_CechDeRham_PurityCech_AugCech

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace HodgeComputer.CechDeRham

universe u

section AlgAugCechProof

variable {A : Type u} [CommRing A]

private lemma locSubMap_ordFace_congr {c q : ℕ} (t : Fin c → A) (f : algAugCechObj t q)
    {α β : Fin q ↪o Fin c} (h : α = β) {T : Finset (Fin c)}
    (h1 : ordFinset α ⊆ T) (h2 : ordFinset β ⊆ T) :
    locSubMap t h1 (f α) = locSubMap t h2 (f β) := by
  subst h; rfl

def locDropEquiv {c q : ℕ} (t : Fin (c + 1) → A) (β : Fin q ↪o Fin c) :
    LocSub A t (ordFinset (embDrop β)) ≃ₐ[A] LocSub A (t ∘ Fin.castSucc) (ordFinset β) := by
  have hprod : prodSub t (ordFinset (embDrop β)) = prodSub (t ∘ Fin.castSucc) (ordFinset β) := by
    rw [prodSub_eq, prodSub_eq, ordFinset, ordFinset,
        Finset.prod_image (fun _ _ _ _ h => (embDrop β).injective h),
        Finset.prod_image (fun _ _ _ _ h => β.injective h)]
    rfl
  haveI : IsLocalization.Away (prodSub t (ordFinset (embDrop β))) (LocSub A (t ∘ Fin.castSucc) (ordFinset β)) := by
    rw [hprod]; infer_instance
  exact IsLocalization.algEquiv (Submonoid.powers (prodSub t (ordFinset (embDrop β))))
    (LocSub A t (ordFinset (embDrop β))) (LocSub A (t ∘ Fin.castSucc) (ordFinset β))

/-- Equivalence `LocSub A t (ordFinset (embSnoc γ)) ≃ₐ[A] LocSub (Localization.Away (t (Fin.last c))) (algebraMap ∘ t ∘ castSucc) (ordFinset γ)`. -/
def locSnocEquiv {c r : ℕ} (t : Fin (c + 1) → A) (γ : Fin r ↪o Fin c) :
    LocSub A t (ordFinset (embSnoc γ)) ≃ₐ[A]
      LocSub (Localization.Away (t (Fin.last c)))
        (algebraMap A (Localization.Away (t (Fin.last c))) ∘ (t ∘ Fin.castSucc)) (ordFinset γ) := by
  let x : A := t (Fin.last c)
  let B := Localization.Away x
  let t' : Fin c → A := t ∘ Fin.castSucc
  have hprod : prodSub t (ordFinset (embSnoc γ)) = x * prodSub t' (ordFinset γ) := by
    rw [prodSub_eq, prodSub_eq, ordFinset, ordFinset,
        Finset.prod_image (fun _ _ _ _ h => (embSnoc γ).injective h),
        Finset.prod_image (fun _ _ _ _ h => γ.injective h),
        Fin.prod_univ_castSucc, mul_comm]
    simp [x, t']
  have hprodB : prodSub (algebraMap A B ∘ t') (ordFinset γ) =
      algebraMap A B (prodSub t' (ordFinset γ)) := by
    rw [prodSub_eq, prodSub_eq, map_prod]; rfl
  haveI : IsLocalization.Away (algebraMap A B (prodSub t' (ordFinset γ)))
      (LocSub B (algebraMap A B ∘ t') (ordFinset γ)) := by
    rw [← hprodB]; infer_instance
  haveI : IsLocalization.Away (x * prodSub t' (ordFinset γ))
      (LocSub B (algebraMap A B ∘ t') (ordFinset γ)) :=
    IsLocalization.Away.mul' B (LocSub B (algebraMap A B ∘ t') (ordFinset γ)) x (prodSub t' (ordFinset γ))
  haveI : IsLocalization.Away (prodSub t (ordFinset (embSnoc γ)))
      (LocSub B (algebraMap A B ∘ t') (ordFinset γ)) := by
    rw [hprod]; infer_instance
  exact IsLocalization.algEquiv (Submonoid.powers (prodSub t (ordFinset (embSnoc γ))))
    (LocSub A t (ordFinset (embSnoc γ))) (LocSub B (algebraMap A B ∘ t') (ordFinset γ))

lemma locDropEquiv_algebraMap {c q : ℕ} (t : Fin (c + 1) → A) (β : Fin q ↪o Fin c) (a : A) :
    locDropEquiv t β (algebraMap A _ a) = algebraMap A _ a :=
  AlgEquiv.commutes (locDropEquiv t β) a

lemma locSnocEquiv_algebraMap {c r : ℕ} (t : Fin (c + 1) → A) (γ : Fin r ↪o Fin c) (a : A) :
    locSnocEquiv t γ (algebraMap A _ a) =
      algebraMap (Localization.Away (t (Fin.last c))) _ (algebraMap A _ a) := by
  rw [AlgEquiv.commutes (locSnocEquiv t γ) a]
  exact IsScalarTower.algebraMap_apply A (Localization.Away (t (Fin.last c))) _ a

/-- Naturality of `locDropEquiv` with `locSubMap`. -/
lemma locDropEquiv_locSubMap {c q : ℕ} (t : Fin (c + 1) → A) (k : Fin (q + 1)) (β : Fin (q + 1) ↪o Fin c)
    (u : LocSub A t (ordFinset (embDrop (ordFace k β)))) :
    locDropEquiv t β (locSubMap t (ordFace_embDrop k β ▸ ordFinset_ordFace_subset k (embDrop β)) u) =
      locSubMap (t ∘ Fin.castSucc) (ordFinset_ordFace_subset k β) (locDropEquiv t (ordFace k β) u) := by
  have hhom :
      ((locDropEquiv t β).toAlgHom.toRingHom.comp
        (locSubMap t (ordFace_embDrop k β ▸ ordFinset_ordFace_subset k (embDrop β))).toRingHom) =
      ((locSubMap (t ∘ Fin.castSucc) (ordFinset_ordFace_subset k β)).toRingHom.comp
        (locDropEquiv t (ordFace k β)).toAlgHom.toRingHom) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (prodSub t (ordFinset (embDrop (ordFace k β)))))
    ext a
    change locDropEquiv t β (locSubMap t _ (algebraMap A _ a)) =
      locSubMap (t ∘ Fin.castSucc) (ordFinset_ordFace_subset k β) (locDropEquiv t (ordFace k β) (algebraMap A _ a))
    rw [locSubMap_algebraMap, locDropEquiv_algebraMap, locDropEquiv_algebraMap, locSubMap_algebraMap]
  exact congrArg (fun f : _ →+* _ => f u) hhom

/-- Naturality of `locSnocEquiv` with `locSubMap` on `castSucc` faces. -/
lemma locSnocEquiv_locSubMap_castSucc {c r : ℕ} (t : Fin (c + 1) → A) (j : Fin (r + 1))
    (γ : Fin (r + 1) ↪o Fin c) (u : LocSub A t (ordFinset (embSnoc (ordFace j γ)))) :
    locSnocEquiv t γ (locSubMap t (ordFace_embSnoc_castSucc j γ ▸ ordFinset_ordFace_subset j.castSucc (embSnoc γ)) u) =
      locSubMap (algebraMap A (Localization.Away (t (Fin.last c))) ∘ (t ∘ Fin.castSucc))
        (ordFinset_ordFace_subset j γ) (locSnocEquiv t (ordFace j γ) u) := by
  have hhom :
      ((locSnocEquiv t γ).toAlgHom.toRingHom.comp
        (locSubMap t (ordFace_embSnoc_castSucc j γ ▸ ordFinset_ordFace_subset j.castSucc (embSnoc γ))).toRingHom) =
      ((locSubMap (algebraMap A (Localization.Away (t (Fin.last c))) ∘ (t ∘ Fin.castSucc))
          (ordFinset_ordFace_subset j γ)).toRingHom.comp
        (locSnocEquiv t (ordFace j γ)).toAlgHom.toRingHom) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (prodSub t (ordFinset (embSnoc (ordFace j γ)))))
    ext a
    change locSnocEquiv t γ (locSubMap t _ (algebraMap A _ a)) =
      locSubMap _ (ordFinset_ordFace_subset j γ) (locSnocEquiv t (ordFace j γ) (algebraMap A _ a))
    rw [locSubMap_algebraMap, locSnocEquiv_algebraMap, locSnocEquiv_algebraMap, locSubMap_algebraMap]
  exact congrArg (fun f : _ →+* _ => f u) hhom

/-- Naturality of `locSnocEquiv` with `locSubMap` on the `last` face (yields `locSubBaseChange`!). -/
lemma locSnocEquiv_locSubMap_last {c r : ℕ} (t : Fin (c + 1) → A) (γ : Fin r ↪o Fin c)
    (u : LocSub A t (ordFinset (embDrop γ))) :
    locSnocEquiv t γ (locSubMap t (ordFace_embSnoc_last γ ▸ ordFinset_ordFace_subset (Fin.last r) (embSnoc γ)) u) =
      locSubBaseChange (t ∘ Fin.castSucc) (Localization.Away (t (Fin.last c))) (ordFinset γ)
        (locDropEquiv t γ u) := by
  have hhom :
      ((locSnocEquiv t γ).toAlgHom.toRingHom.comp
        (locSubMap t (ordFace_embSnoc_last γ ▸ ordFinset_ordFace_subset (Fin.last r) (embSnoc γ))).toRingHom) =
      ((locSubBaseChange (t ∘ Fin.castSucc) (Localization.Away (t (Fin.last c))) (ordFinset γ)).toRingHom.comp
        (locDropEquiv t γ).toAlgHom.toRingHom) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (prodSub t (ordFinset (embDrop γ))))
    ext a
    change locSnocEquiv t γ (locSubMap t _ (algebraMap A _ a)) =
      locSubBaseChange _ _ _ (locDropEquiv t γ (algebraMap A _ a))
    rw [locSubMap_algebraMap, locSnocEquiv_algebraMap, locDropEquiv_algebraMap, locSubBaseChange_algebraMap]
  exact congrArg (fun f : _ →+* _ => f u) hhom

/-- Split `f : algAugCechObj t q` into its `drop` component (`algAugCechObj (t ∘ castSucc) q`). -/
def splitDrop {c q : ℕ} (t : Fin (c + 1) → A) :
    algAugCechObj t q →ₗ[A] algAugCechObj (t ∘ Fin.castSucc) q where
  toFun f β := locDropEquiv t β (f (embDrop β))
  map_add' f g := by funext β; exact map_add _ _ _
  map_smul' a f := by
    funext β
    exact map_smul (locDropEquiv t β) a (f (embDrop β))

/-- Split `f : algAugCechObj t (r + 1)` into its `snoc` component (`algAugCechObj (algebraMap ∘ t ∘ castSucc) r`). -/
def splitSnoc {c r : ℕ} (t : Fin (c + 1) → A) :
    algAugCechObj t (r + 1) →ₗ[A]
      algAugCechObj (algebraMap A (Localization.Away (t (Fin.last c))) ∘ (t ∘ Fin.castSucc)) r where
  toFun f γ := locSnocEquiv t γ (f (embSnoc γ))
  map_add' f g := by funext γ; exact map_add _ _ _
  map_smul' a f := by
    funext γ
    exact map_smul (locSnocEquiv t γ) a (f (embSnoc γ))

/-- Assemble `(f₀, f₁)` back into `algAugCechObj t (r + 1)`! -/
def mergeSplit {c r : ℕ} (t : Fin (c + 1) → A)
    (f₀ : algAugCechObj (t ∘ Fin.castSucc) (r + 1))
    (f₁ : algAugCechObj (algebraMap A (Localization.Away (t (Fin.last c))) ∘ (t ∘ Fin.castSucc)) r) :
    algAugCechObj t (r + 1) := fun α => by
  classical
  exact
    if h : ∃ β : Fin (r + 1) ↪o Fin c, α = embDrop β then
      h.choose_spec.symm ▸ (locDropEquiv t h.choose).symm (f₀ h.choose)
    else
      have h' : ∃ γ : Fin r ↪o Fin c, α = embSnoc γ := (embDrop_or_embSnoc α).resolve_left h
      h'.choose_spec.symm ▸ (locSnocEquiv t h'.choose).symm (f₁ h'.choose)

lemma splitDrop_mergeSplit {c r : ℕ} (t : Fin (c + 1) → A)
    (f₀ : algAugCechObj (t ∘ Fin.castSucc) (r + 1))
    (f₁ : algAugCechObj (algebraMap A (Localization.Away (t (Fin.last c))) ∘ (t ∘ Fin.castSucc)) r) :
    splitDrop t (mergeSplit t f₀ f₁) = f₀ := by
  classical
  funext β
  change locDropEquiv t β (mergeSplit t f₀ f₁ (embDrop β)) = f₀ β
  dsimp only [mergeSplit]
  have hex : ∃ β' : Fin (r + 1) ↪o Fin c, embDrop β = embDrop β' := ⟨β, rfl⟩
  rw [dif_pos hex]
  have hβ : hex.choose = β := embDrop_injective hex.choose_spec.symm
  generalize_proofs hp
  revert hp
  rw [hβ]
  intro hp
  simp

lemma splitSnoc_mergeSplit {c r : ℕ} (t : Fin (c + 1) → A)
    (f₀ : algAugCechObj (t ∘ Fin.castSucc) (r + 1))
    (f₁ : algAugCechObj (algebraMap A (Localization.Away (t (Fin.last c))) ∘ (t ∘ Fin.castSucc)) r) :
    splitSnoc t (mergeSplit t f₀ f₁) = f₁ := by
  classical
  funext γ
  change locSnocEquiv t γ (mergeSplit t f₀ f₁ (embSnoc γ)) = f₁ γ
  dsimp only [mergeSplit]
  have hnot : ¬ ∃ β : Fin (r + 1) ↪o Fin c, embSnoc γ = embDrop β := by
    rintro ⟨β, h⟩; exact embDrop_ne_embSnoc β γ h.symm
  rw [dif_neg hnot]
  have haux : ∀ (γ' : Fin r ↪o Fin c) (heq : embSnoc γ = embSnoc γ'),
      locSnocEquiv t γ (heq.symm ▸ (locSnocEquiv t γ').symm (f₁ γ')) = f₁ γ := by
    intro γ' heq
    cases embSnoc_injective heq
    exact (locSnocEquiv t γ).apply_symm_apply _
  exact haux _ ((embDrop_or_embSnoc (embSnoc γ)).resolve_left hnot).choose_spec

/-- Assemble `f₀` in degree `0` into `algAugCechObj t 0`. -/
def mergeSplitZero {c : ℕ} (t : Fin (c + 1) → A)
    (f₀ : algAugCechObj (t ∘ Fin.castSucc) 0) : algAugCechObj t 0 := fun α =>
  (ordEmpty_unique α).symm ▸ (locDropEquiv t (ordEmpty c)).symm (f₀ (ordEmpty c))

lemma splitDrop_mergeSplitZero {c : ℕ} (t : Fin (c + 1) → A)
    (f₀ : algAugCechObj (t ∘ Fin.castSucc) 0) :
    splitDrop t (mergeSplitZero t f₀) = f₀ := by
  funext β
  have hβ := ordEmpty_unique β
  subst hβ
  change locDropEquiv t (ordEmpty c) (mergeSplitZero t f₀ (embDrop (ordEmpty c))) = f₀ (ordEmpty c)
  have heq : embDrop (ordEmpty c) = ordEmpty (c + 1) := ordEmpty_unique _
  dsimp only [mergeSplitZero]
  generalize_proofs hp
  revert hp
  rw [heq]
  intro hp
  exact (locDropEquiv t (ordEmpty c)).apply_symm_apply _

lemma algAugCechObj_ext_split {c r : ℕ} (t : Fin (c + 1) → A)
    {f g : algAugCechObj t (r + 1)}
    (hd : splitDrop t f = splitDrop t g) (hs : splitSnoc t f = splitSnoc t g) :
    f = g := by
  funext α
  rcases embDrop_or_embSnoc α with ⟨β, rfl⟩ | ⟨γ, rfl⟩
  · exact (locDropEquiv t β).injective (congrFun hd β)
  · exact (locSnocEquiv t γ).injective (congrFun hs γ)

lemma splitDrop_d {c q : ℕ} (t : Fin (c + 1) → A) (f : algAugCechObj t q) :
    splitDrop t (algAugCechD t q f) = algAugCechD (t ∘ Fin.castSucc) q (splitDrop t f) := by
  funext β
  change locDropEquiv t β (∑ k : Fin (q + 1), (-1 : ℤ) ^ k.1 •
      locSubMap t (ordFinset_ordFace_subset k (embDrop β)) (f (ordFace k (embDrop β)))) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul]
  congr 1
  have hrew : locSubMap t (ordFinset_ordFace_subset k (embDrop β)) (f (ordFace k (embDrop β))) =
      locSubMap t (ordFace_embDrop k β ▸ ordFinset_ordFace_subset k (embDrop β)) (f (embDrop (ordFace k β))) := by
    generalize_proofs h1 h2
    revert h1 h2
    rw [ordFace_embDrop k β]
    intro h1 h2; rfl
  rw [hrew, locDropEquiv_locSubMap]
  rfl

lemma splitSnoc_d_zero {c : ℕ} (t : Fin (c + 1) → A) (f : algAugCechObj t 0) :
    splitSnoc t (algAugCechD t 0 f) =
      algAugCechBaseChange (t ∘ Fin.castSucc) (Localization.Away (t (Fin.last c))) 0 (splitDrop t f) := by
  funext γ
  change locSnocEquiv t γ (∑ k : Fin 1, _) = _
  simp only [Fin.sum_univ_one, pow_zero, one_zsmul]
  have hrew : locSubMap t (ordFinset_ordFace_subset (Fin.last 0) (embSnoc γ)) (f (ordFace (Fin.last 0) (embSnoc γ))) =
      locSubMap t (ordFace_embSnoc_last γ ▸ ordFinset_ordFace_subset (Fin.last 0) (embSnoc γ)) (f (embDrop γ)) :=
    locSubMap_ordFace_congr t f (ordFace_embSnoc_last γ) _ _
  change locSnocEquiv t γ (locSubMap t (ordFinset_ordFace_subset (Fin.last 0) (embSnoc γ))
      (f (ordFace (Fin.last 0) (embSnoc γ)))) = _
  rw [hrew, locSnocEquiv_locSubMap_last]
  rfl

lemma splitSnoc_d_succ {c r : ℕ} (t : Fin (c + 1) → A) (f : algAugCechObj t (r + 1)) :
    splitSnoc t (algAugCechD t (r + 1) f) =
      algAugCechD (algebraMap A (Localization.Away (t (Fin.last c))) ∘ (t ∘ Fin.castSucc)) r (splitSnoc t f) +
      (-1 : ℤ) ^ (r + 1) •
        algAugCechBaseChange (t ∘ Fin.castSucc) (Localization.Away (t (Fin.last c))) (r + 1) (splitDrop t f) := by
  funext γ
  change locSnocEquiv t γ (∑ k : Fin (r + 2), (-1 : ℤ) ^ k.1 •
      locSubMap t (ordFinset_ordFace_subset k (embSnoc γ)) (f (ordFace k (embSnoc γ)))) = _
  rw [Fin.sum_univ_castSucc, map_add, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul]
    congr 1
    have hrew : locSubMap t (ordFinset_ordFace_subset j.castSucc (embSnoc γ)) (f (ordFace j.castSucc (embSnoc γ))) =
        locSubMap t (ordFace_embSnoc_castSucc j γ ▸ ordFinset_ordFace_subset j.castSucc (embSnoc γ))
          (f (embSnoc (ordFace j γ))) := by
      generalize_proofs h1 h2
      revert h1 h2
      rw [ordFace_embSnoc_castSucc j γ]
      intro h1 h2; rfl
    rw [hrew, locSnocEquiv_locSubMap_castSucc]
    rfl
  · rw [map_zsmul, Fin.val_last]
    congr 1
    have hrew : locSubMap t (ordFinset_ordFace_subset (Fin.last (r + 1)) (embSnoc γ))
          (f (ordFace (Fin.last (r + 1)) (embSnoc γ))) =
        locSubMap t (ordFace_embSnoc_last γ ▸ ordFinset_ordFace_subset (Fin.last (r + 1)) (embSnoc γ))
          (f (embDrop γ)) := by
      generalize_proofs h1 h2
      revert h1 h2
      rw [ordFace_embSnoc_last γ]
      intro h1 h2; rfl
    rw [hrew, locSnocEquiv_locSubMap_last]
    rfl

/-- **Main Algebraic Čech Acyclicity Theorem:**
For any permutably regular sequence `t : Fin c → A`, `algAugCech A t` is exact in all degrees `< c`! -/
theorem algAugCech_exact :
    ∀ (c : ℕ) {A : Type u} [CommRing A] {t : Fin c → A}, IsPermRegular A t →
      (0 < c → ∀ f : algAugCechObj t 0, algAugCechD t 0 f = 0 → f = 0) ∧
      (∀ (q : ℕ), q + 1 < c → ∀ f : algAugCechObj t (q + 1),
        algAugCechD t (q + 1) f = 0 → ∃ g : algAugCechObj t q, algAugCechD t q g = f) := by
  intro c
  induction c with
  | zero =>
    intro A _ t _
    exact ⟨fun h0 => absurd h0 (by omega), fun _ hq => absurd hq (by omega)⟩
  | succ c ih =>
    intro A _ t hreg
    let t' : Fin c → A := t ∘ Fin.castSucc
    let x : A := t (Fin.last c)
    let B := Localization.Away x
    let t'B : Fin c → B := algebraMap A B ∘ t'
    have hreg' : IsPermRegular A t' := hreg.comp_emb Fin.castSuccEmb
    have hregB : IsPermRegular B t'B := hreg'.localization_away x B
    obtain ⟨ihA0, ihAs⟩ := ih hreg'
    obtain ⟨ihB0, ihBs⟩ := ih hregB
    constructor
    · -- Degree `0` injectivity:
      intro _ f hf
      have hdrop : algAugCechD t' 0 (splitDrop t f) = 0 := by
        rw [← splitDrop_d, hf, map_zero]
      have hsnoc : algAugCechBaseChange t' B 0 (splitDrop t f) = 0 := by
        rw [← splitSnoc_d_zero, hf, map_zero]
      have h0 : splitDrop t f = 0 := by
        cases c with
        | zero =>
          funext α
          have hα := ordEmpty_unique α
          subst hα
          have hpt := congrFun hsnoc (ordEmpty 0)
          change locSubBaseChange t' B (ordFinset (ordEmpty 0)) (splitDrop t f (ordEmpty 0)) = 0 at hpt
          -- Pull `splitDrop t f (ordEmpty 0)` back to `A` via `locEmptyEquiv`:
          let u : LocSub A t' ∅ := ordFinset_ordEmpty 0 ▸ splitDrop t f (ordEmpty 0)
          obtain ⟨a, ha⟩ := (locEmptyEquiv t').surjective u
          have haB : algebraMap A B a = 0 := by
            have h1 : locSubBaseChange t' B ∅ u = 0 := by
              dsimp only [u]; generalize ordFinset_ordEmpty 0 = h at *; cases h; exact hpt
            rw [← ha] at h1
            change locSubBaseChange t' B ∅ (algebraMap A (LocSub A t' ∅) a) = 0 at h1
            rw [locSubBaseChange_algebraMap] at h1
            exact (locEmptyEquiv t'B).injective (by
              change algebraMap B (LocSub B t'B ∅) (algebraMap A B a) = algebraMap B (LocSub B t'B ∅) 0
              rw [h1, map_zero])
          obtain ⟨k, hk⟩ := IsLocalization.Away.exists_of_eq x (haB.trans (map_zero _).symm)
          rw [mul_zero] at hk
          have ha0 : a = 0 := by
            have hmem : x ^ k * a ∈ powIdeal t ∅ (fun _ => 1) := by
              rw [hk]; exact Ideal.zero_mem _
            have hmem' := hreg.pow_mul_mem_powIdeal ∅ (Fin.last 0) (Finset.notMem_empty _) (fun _ => 1) k a hmem
            simpa [powIdeal] using hmem'
          have hu0 : u = 0 := by rw [← ha, ha0, map_zero]
          dsimp only [u] at hu0
          generalize ordFinset_ordEmpty 0 = h at hu0
          cases h; exact hu0
        | succ c' => exact ihA0 (Nat.succ_pos c') _ hdrop
      funext α
      have hα := ordEmpty_unique α
      subst hα
      have heq : ordEmpty (c + 1) = embDrop (ordEmpty c) := (ordEmpty_unique (embDrop (ordEmpty c))).symm
      rw [heq]
      exact (locDropEquiv t (ordEmpty c)).injective (by
        rw [Pi.zero_apply, map_zero]; exact congrFun h0 (ordEmpty c))
    · -- Degree `q + 1 < c + 1` (i.e. `q < c`) exactness:
      intro q hq f hf
      have hdrop_d : algAugCechD t' (q + 1) (splitDrop t f) = 0 := by
        rw [← splitDrop_d, hf, map_zero]
      have hsnoc_d : algAugCechD t'B q (splitSnoc t f) +
          (-1 : ℤ) ^ (q + 1) • algAugCechBaseChange t' B (q + 1) (splitDrop t f) = 0 := by
        rw [← splitSnoc_d_succ, hf, map_zero]
      have hex_g0 : ∃ g₀ : algAugCechObj t' q, algAugCechD t' q g₀ = splitDrop t f := by
        by_cases hlt : q + 1 < c
        · exact ihAs q hlt (splitDrop t f) hdrop_d
        · have hqc : q + 1 = c := by omega
          subst hqc
          have hB_im : algAugCechD t'B q ((-1 : ℤ) ^ q • splitSnoc t f) =
              algAugCechBaseChange t' B (q + 1) (splitDrop t f) := by
            funext γ
            have hpt := congrFun hsnoc_d γ
            change algAugCechD t'B q (splitSnoc t f) γ +
              (-1 : ℤ) ^ (q + 1) • algAugCechBaseChange t' B (q + 1) (splitDrop t f) γ = 0 at hpt
            have hstep : ∀ (G : Type u) [AddCommGroup G] (u v : G),
                u + (-1 : ℤ) ^ (q + 1) • v = 0 → (-1 : ℤ) ^ q • u = v := by
              intro G _ u v huv
              have h1 := eq_neg_of_add_eq_zero_left huv
              have h2 := congrArg (((-1 : ℤ) ^ q) • ·) h1
              rw [smul_neg, ← mul_zsmul, ← pow_add, show q + (q + 1) = 2 * q + 1 by omega,
                  pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_smul, one_smul, neg_neg] at h2
              exact h2
            rw [map_zsmul]
            exact hstep _ _ _ hpt
          have hB_mem : algAugCechTopEval t'B (algAugCechBaseChange t' B (q + 1) (splitDrop t f)) ∈
              localCohomSub B t'B :=
            (algAugCechTopEval_mem_localCohomSub_iff t'B _).mpr ⟨(-1 : ℤ) ^ q • splitSnoc t f, hB_im⟩
          have hmap0 : localCohomModMap t' B (Submodule.Quotient.mk (algAugCechTopEval t' (splitDrop t f))) = 0 := by
            change Submodule.Quotient.mk (locSubBaseChange t' B Finset.univ (algAugCechTopEval t' (splitDrop t f))) = 0
            rw [algAugCechTopEval_baseChange, Submodule.Quotient.mk_eq_zero]
            exact hB_mem
          have hA0 : (Submodule.Quotient.mk (algAugCechTopEval t' (splitDrop t f)) : localCohomMod A t') = 0 :=
            localCohomModMap_injective hreg (hmap0.trans (map_zero _).symm)
          rw [Submodule.Quotient.mk_eq_zero] at hA0
          exact (algAugCechTopEval_mem_localCohomSub_iff t' (splitDrop t f)).mp hA0
      obtain ⟨g₀, hg₀⟩ := hex_g0
      cases q with
      | zero =>
        refine ⟨mergeSplitZero t g₀, algAugCechObj_ext_split t ?_ ?_⟩
        · rw [splitDrop_d, splitDrop_mergeSplitZero, hg₀]
        · rw [splitSnoc_d_zero, splitDrop_mergeSplitZero]
          have hdiff0 : algAugCechD t'B 0 (splitSnoc t f - algAugCechBaseChange t' B 0 g₀) = 0 := by
            rw [map_sub, ← algAugCechBaseChange_comm_d, hg₀]
            simpa only [zero_add, pow_one, neg_smul, one_smul, ← sub_eq_add_neg] using hsnoc_d
          have hdiff : splitSnoc t f - algAugCechBaseChange t' B 0 g₀ = 0 :=
            ihB0 (by omega) _ hdiff0
          exact (sub_eq_zero.mp hdiff).symm
      | succ r =>
        let f₁' : algAugCechObj t'B (r + 1) :=
          splitSnoc t f - (-1 : ℤ) ^ (r + 1) • algAugCechBaseChange t' B (r + 1) g₀
        have hf₁' : algAugCechD t'B (r + 1) f₁' = 0 := by
          dsimp only [f₁']
          rw [map_sub, map_zsmul, ← algAugCechBaseChange_comm_d, hg₀]
          have hsign : (-1 : ℤ) ^ (r + 2) = - (-1 : ℤ) ^ (r + 1) := by rw [pow_succ, mul_neg_one]
          rw [hsign, neg_smul, ← sub_eq_add_neg] at hsnoc_d
          exact hsnoc_d
        obtain ⟨g₁, hg₁⟩ := ihBs r (by omega) f₁' hf₁'
        refine ⟨mergeSplit t g₀ g₁, algAugCechObj_ext_split t ?_ ?_⟩
        · rw [splitDrop_d, splitDrop_mergeSplit, hg₀]
        · rw [splitSnoc_d_succ, splitDrop_mergeSplit, splitSnoc_mergeSplit, hg₁]
          dsimp only [f₁']; abel

theorem algAugCech_H_subsingleton {c : ℕ} {t : Fin c → A} (hreg : IsPermRegular A t)
    (q : ℕ) (hq : q < c) :
    Subsingleton ((algAugCech A t).H (Int.ofNat q)) := by
  rw [KComplex.H_subsingleton_iff]
  intro f hf
  change algAugCechD t q f = 0 at hf
  cases q with
  | zero =>
    rw [(algAugCech_exact c hreg).1 hq f hf]
    exact Submodule.zero_mem _
  | succ r =>
    obtain ⟨g, hg⟩ := (algAugCech_exact c hreg).2 r hq f hf
    exact (KComplex.mem_boundaries_succ_iff (algAugCech A t) (Int.ofNat r) f).mpr ⟨g, hg⟩

end AlgAugCechProof

end HodgeComputer.CechDeRham

end

open HodgeComputer.CechDeRham

universe u

theorem solution (c : ℕ) {A : Type u} [CommRing A] {t : Fin c → A}
    (hreg : IsPermRegular A t) :
    (0 < c → ∀ f : algAugCechObj t 0, algAugCechD t 0 f = 0 → f = 0) ∧
    (∀ r : ℕ, r + 1 < c → ∀ f : algAugCechObj t (r + 1), algAugCechD t (r + 1) f = 0 →
      ∃ g : algAugCechObj t r, algAugCechD t r g = f) :=
  HodgeComputer.CechDeRham.algAugCech_exact c hreg
