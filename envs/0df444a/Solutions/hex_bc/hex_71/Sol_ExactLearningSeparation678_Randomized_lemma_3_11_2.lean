-- Prove2me | solution 2 for ExactLearningSeparation678.Randomized.lemma_3_11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T20:28:57.857457+00:00
-- url     : https://prove2.me/submissions/402e6354-3150-4bdc-ba36-44c1749a224d

import Definitions.hex_50.hex_ba.Def_ExactLearningSeparation678_Randomized_Experiments

open Classical
set_option autoImplicit false

namespace ExactLearningSeparation678.Randomized.L311

open QAlgorithms ExactLearningSeparation678.Randomized

/-! ### Decision-tree traces -/

theorem length_queryTrace {X O : Type} (A : DecisionTree X Bool O) (f : X → Bool) :
    (queryTrace A f).1.length = A.queries f := by
  induction A with
  | leaf o => rfl
  | node x next ih =>
    simp only [queryTrace, DecisionTree.queries, List.length_cons, ih]
    omega

theorem queryTrace_congr {X O : Type} (A : DecisionTree X Bool O) (f f' : X → Bool)
    (h : ∀ q ∈ (queryTrace A f).1, f' q.1 = f q.1) : queryTrace A f' = queryTrace A f := by
  induction A with
  | leaf o => rfl
  | node x next ih =>
    have hx : f' x = f x := h (x, f x) (by simp [queryTrace])
    have ht : ∀ q ∈ (queryTrace (next (f x)) f).1, f' q.1 = f q.1 :=
      fun q hq => h q (by simp [queryTrace, hq])
    simp only [queryTrace, hx, ih (f x) ht]

theorem mem_trace_record {X O : Type} (D : ℕ) (A : DecisionTree X Bool O)
    (hA : A.MakesAtMost D) (f : X → Bool) (q : X × Bool) (hq : q ∈ (queryTrace A f).1) :
    ∃ i : Fin D, (record D A f).1 i = some q := by
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hq
  have hlen : (queryTrace A f).1.length ≤ D := by
    rw [length_queryTrace]; exact hA f
  have hn' : n < (queryTrace A f).1.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hn
    simp at hn
  exact ⟨⟨n, by omega⟩, by simp [record, hn]⟩

/-! ### Finite PMF arithmetic -/

lemma map_uniform_toReal {α Y : Type} [Fintype α] [Nonempty α] [DecidableEq Y] (f : α → Y) (y : Y) :
    ((PMF.uniformOfFintype α).map f y).toReal =
      (∑ x, if f x = y then (1:ℝ) else 0) / Fintype.card α := by
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : f x = y
    · simp [h, PMF.uniformOfFintype_apply, ENNReal.toReal_inv]
    · have h' : ¬ y = f x := fun e => h e.symm
      simp [h, h']
  · intro x _
    split_ifs <;> simp [PMF.uniformOfFintype_apply]

lemma probability_map_uniform {α Y : Type} [Fintype α] [Nonempty α] [Fintype Y] (f : α → Y)
    (E : Y → Prop) :
    probability ((PMF.uniformOfFintype α).map f) E =
      (∑ x, if E (f x) then (1:ℝ) else 0) / Fintype.card α := by
  unfold probability
  simp_rw [map_uniform_toReal]
  have : ∀ y, (if E y then (∑ x, if f x = y then (1:ℝ) else 0) / Fintype.card α else 0) =
      (∑ x, if (f x = y ∧ E y) then (1:ℝ) else 0) / Fintype.card α := by
    intro y
    by_cases hE : E y
    · simp [hE]
    · simp [hE]
  simp_rw [this]
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (f x)]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

lemma pmf_sum_toReal {Y : Type} [Fintype Y] (p : PMF Y) : ∑ y, (p y).toReal = 1 := by
  have h := p.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum (fun y _ => p.apply_ne_top y), h]
  simp

lemma prob_le_tv {Y : Type} [Fintype Y] (p q : PMF Y) (E : Y → Prop) :
    probability p E ≤ probability q E + tv p q := by
  unfold probability tv PureDPQR.tvDist
  have hp := pmf_sum_toReal p
  have hq := pmf_sum_toReal q
  have key : ∀ y, 2 * ((if E y then (p y).toReal else 0) - (if E y then (q y).toReal else 0)) ≤
      |(p y).toReal - (q y).toReal| + ((p y).toReal - (q y).toReal) := by
    intro y
    split_ifs
    · have := le_abs_self ((p y).toReal - (q y).toReal); linarith
    · have := neg_abs_le ((p y).toReal - (q y).toReal); linarith
  have hs := Finset.sum_le_sum (fun y (_ : y ∈ Finset.univ) => key y)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, hp, hq] at hs
  linarith

/-! ### Restriction to an injective set of points is uniform -/

lemma sum_pred_comp {α β Z : Type} [Fintype α] [Fintype β] [Fintype Z] [Nonempty α]
    [DecidableEq α] [DecidableEq β]
    (ψ : α → β) (S : Finset α) (hinj : Set.InjOn ψ (S : Set α)) (Pred : (α → Z) → Prop) [DecidablePred Pred]
    (hP : ∀ u u' : α → Z, (∀ a ∈ S, u a = u' a) → (Pred u ↔ Pred u')) :
    (∑ g : β → Z, if Pred (g ∘ ψ) then (1:ℝ) else 0) * (Fintype.card (α → Z) : ℝ) =
      (∑ u : α → Z, if Pred u then (1:ℝ) else 0) * (Fintype.card (β → Z) : ℝ) := by
  set κ : β → α := Function.invFunOn ψ (S : Set α) with hκ
  have hκS : ∀ y ∈ S.image ψ, κ y ∈ S := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
    exact Function.invFunOn_mem ⟨a, ha, rfl⟩
  have hψκ : ∀ y ∈ S.image ψ, ψ (κ y) = y := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
    exact Function.invFunOn_eq ⟨a, ha, rfl⟩
  have hκψ : ∀ a ∈ S, κ (ψ a) = a := fun a ha => hinj.leftInvOn_invFunOn ha
  have hψS : ∀ a ∈ S, ψ a ∈ S.image ψ := fun a ha => Finset.mem_image_of_mem ψ ha
  let E : (α → Z) × (β → Z) ≃ (β → Z) × (α → Z) :=
    { toFun := fun x => (fun y => if y ∈ S.image ψ then x.1 (κ y) else x.2 y,
        fun a => if a ∈ S then x.2 (ψ a) else x.1 a)
      invFun := fun x => (fun a => if a ∈ S then x.1 (ψ a) else x.2 a,
        fun y => if y ∈ S.image ψ then x.2 (κ y) else x.1 y)
      left_inv := by
        rintro ⟨u, g⟩
        ext a
        · by_cases ha : a ∈ S
          · simp [ha, hψS a ha, hκψ a ha]
          · simp [ha]
        · by_cases hy : a ∈ S.image ψ
          · simp [hy, hκS a hy, hψκ a hy]
          · simp [hy]
      right_inv := by
        rintro ⟨g, u⟩
        ext a
        · by_cases hy : a ∈ S.image ψ
          · simp [hy, hκS a hy, hψκ a hy]
          · simp [hy]
        · by_cases ha : a ∈ S
          · simp [ha, hψS a ha, hκψ a ha]
          · simp [ha] }
  have h1 : (∑ x : (α → Z) × (β → Z), if Pred x.1 then (1:ℝ) else 0) =
      ∑ x : (β → Z) × (α → Z), if Pred (x.1 ∘ ψ) then (1:ℝ) else 0 := by
    refine Fintype.sum_equiv E _ _ (fun x => ?_)
    have : Pred x.1 ↔ Pred ((E x).1 ∘ ψ) := by
      apply hP
      intro a ha
      show x.1 a = (if ψ a ∈ S.image ψ then x.1 (κ (ψ a)) else x.2 (ψ a))
      rw [if_pos (hψS a ha), hκψ a ha]
    by_cases h : Pred x.1
    · simp [h, this.1 h]
    · have h' : ¬ Pred ((E x).1 ∘ ψ) := fun h' => h (this.2 h')
      simp only [h, h', if_false]
  have eL : (∑ x : (α → Z) × (β → Z), if Pred x.1 then (1:ℝ) else 0) =
      (∑ u : α → Z, if Pred u then (1:ℝ) else 0) * (Fintype.card (β → Z) : ℝ) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases h : Pred u <;> simp [h]
  have eR : (∑ x : (β → Z) × (α → Z), if Pred (x.1 ∘ ψ) then (1:ℝ) else 0) =
      (∑ g : β → Z, if Pred (g ∘ ψ) then (1:ℝ) else 0) * (Fintype.card (α → Z) : ℝ) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases h : Pred (u ∘ ψ) <;> simp [h]
  linarith

/-! ### Mission-specific objects -/

/-- The blocks `(x, c)` queried in a transcript. -/
noncomputable def blocks {m : Size} {D : ℕ} (τ : LearningTranscript m D) :
    Finset (F m × F m) :=
  Finset.univ.filter fun p =>
    ∃ (i : Fin D) (z : Label m) (b : Bool), τ.1 i = some (Sum.inl (p.1, p.2, z), b)

/-- The hidden input of block `(x, c)` under slope `s`. -/
noncomputable def phi (m : Size) (s : F m) (p : F m × F m) : F m := p.2 + p.1 * s

lemma card_F (m : Size) : Fintype.card (F m) = (t m) ^ 6 := by
  rw [Fintype.card_eq_nat_card, GaloisField.card 2 (6 * m.val) (by have := m.property; omega)]
  simp only [t]; rw [← pow_mul]; ring_nf

lemma oracleH2_eq (m : Size) (s : F m) (g : F m → Label m) :
    oracleH2 m s g = oracleH3 m (g ∘ phi m s) := by
  funext q
  rcases q with ⟨x, c, z⟩ | ⟨u, j, b⟩
  · simp only [oracleH2, oracleH3, phi, Function.comp]
    by_cases h : g (c + x * s) = z <;> simp [h]
  · simp [oracleH2, oracleH3]

lemma rec3_congr (m : Size) (D : ℕ) (A : Learner m) (hA : A.MakesAtMost D)
    (u u' : F m × F m → Label m) (τ : LearningTranscript m D)
    (hτ : record D A (oracleH3 m u) = τ) (hu : ∀ p ∈ blocks τ, u p = u' p) :
    record D A (oracleH3 m u') = τ := by
  have htr : queryTrace A (oracleH3 m u') = queryTrace A (oracleH3 m u) := by
    apply queryTrace_congr
    intro q hq
    obtain ⟨i, hi⟩ := mem_trace_record D A hA _ q hq
    rw [hτ] at hi
    rcases q with ⟨⟨x, c, z⟩ | ⟨v, j, b⟩, ans⟩
    · have hmem : (x, c) ∈ blocks τ := by
        simp only [blocks, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨i, z, ans, hi⟩
      have := hu _ hmem
      simp [oracleH3, this]
    · simp [oracleH3]
  rw [← hτ]
  simp only [record, htr]

lemma card_blocks (m : Size) (D : ℕ) (τ : LearningTranscript m D) : (blocks τ).card ≤ D := by
  let h : Fin D → F m × F m := fun i =>
    match τ.1 i with
    | some (Sum.inl (x, c, _), _) => (x, c)
    | _ => (0, 0)
  have hsub : blocks τ ⊆ Finset.univ.image h := by
    intro p hp
    simp only [blocks, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨i, z, b, hi⟩ := hp
    refine Finset.mem_image.2 ⟨i, Finset.mem_univ _, ?_⟩
    simp only [h, hi]
  calc (blocks τ).card ≤ (Finset.univ.image h).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin D)).card := Finset.card_image_le
    _ = D := by simp

/-- The bad event: two distinct queried blocks share a hidden input. -/
def bad (m : Size) (D : ℕ) (w : F m × LearningTranscript m D) : Prop :=
  ¬ Set.InjOn (phi m w.1) (blocks w.2 : Set (F m × F m))

lemma count_bad (m : Size) (D : ℕ) (τ : LearningTranscript m D) :
    (Finset.univ.filter (fun s : F m => bad m D (s, τ))).card ≤ D.choose 2 := by
  set B := blocks τ
  have hsub : Finset.univ.filter (fun s : F m => bad m D (s, τ)) ⊆
      (B.powersetCard 2).biUnion
        (fun P => Finset.univ.filter (fun s => ∀ a ∈ P, ∀ b ∈ P, phi m s a = phi m s b)) := by
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, bad, Set.InjOn, not_forall] at hs
    obtain ⟨a, ha, b, hb, hab, hne⟩ := hs
    refine Finset.mem_biUnion.2 ⟨{a, b}, ?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      refine ⟨?_, Finset.card_pair hne⟩
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ha
      · exact hb
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      rintro x (rfl | rfl) y (rfl | rfl)
      · rfl
      · exact hab
      · exact hab.symm
      · rfl
  have hone : ∀ P ∈ B.powersetCard 2,
      (Finset.univ.filter (fun s : F m => ∀ a ∈ P, ∀ b ∈ P, phi m s a = phi m s b)).card ≤ 1 := by
    intro P hP
    rw [Finset.mem_powersetCard] at hP
    obtain ⟨a, b, hne, rfl⟩ := Finset.card_eq_two.1 hP.2
    rw [Finset.card_le_one]
    intro s hs s' hs'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs hs'
    have h1 := hs a (by simp) b (by simp)
    have h2 := hs' a (by simp) b (by simp)
    simp only [phi] at h1 h2
    have hm : (a.1 - b.1) * (s - s') = 0 := by linear_combination h1 - h2
    rcases mul_eq_zero.1 hm with h | h
    · exfalso
      have e1 : a.1 = b.1 := sub_eq_zero.1 h
      have e2 : a.2 = b.2 := by rw [e1] at h1; linear_combination h1
      exact hne (Prod.ext e1 e2)
    · exact sub_eq_zero.1 h
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ P ∈ B.powersetCard 2, (Finset.univ.filter
          (fun s : F m => ∀ a ∈ P, ∀ b ∈ P, phi m s a = phi m s b)).card := Finset.card_biUnion_le
    _ ≤ ∑ P ∈ B.powersetCard 2, 1 := Finset.sum_le_sum hone
    _ = B.card.choose 2 := by simp [Finset.card_powersetCard]
    _ ≤ D.choose 2 := Nat.choose_le_choose 2 (card_blocks m D τ)

lemma sum_pair_eq {S G Y : Type} [Fintype S] [Fintype G] [DecidableEq S] [DecidableEq Y] (r : S → G → Y) (s : S) (τ : Y) :
    (∑ x : S × G, if (x.1, r x.1 x.2) = (s, τ) then (1:ℝ) else 0) =
      ∑ g, if r s g = τ then (1:ℝ) else 0 := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
  · refine Finset.sum_congr rfl fun g _ => ?_
    simp
  · intro s' _ hs'
    refine Finset.sum_eq_zero fun g _ => ?_
    simp [hs']
  · simp

lemma good_eq (m : Size) (D : ℕ) (A : Learner m) (hA : A.MakesAtMost D)
    (w : F m × LearningTranscript m D) (hw : ¬ bad m D w) :
    (lawH2 m D A w).toReal = (lawH3 m D A w).toReal := by
  obtain ⟨s, τ⟩ := w
  unfold lawH2 lawH3
  rw [map_uniform_toReal, map_uniform_toReal]
  rw [sum_pair_eq (fun s g => record D A (oracleH2 m s g)) s τ,
    sum_pair_eq (fun _ u => record D A (oracleH3 m u)) s τ]
  simp only [oracleH2_eq]
  have hinj : Set.InjOn (phi m s) (blocks τ : Set (F m × F m)) := by
    simpa [bad] using hw
  have key := sum_pred_comp (Z := Label m) (phi m s) (blocks τ) hinj
    (fun u => record D A (oracleH3 m u) = τ)
    (fun u u' huu => ⟨fun h => rec3_congr m D A hA u u' τ h huu,
      fun h => rec3_congr m D A hA u' u τ h (fun p hp => (huu p hp).symm)⟩)
  simp only [Fintype.card_prod]
  have hF : (0:ℝ) < Fintype.card (F m) := by exact_mod_cast Fintype.card_pos
  have h2 : (0:ℝ) < Fintype.card (F m → Label m) := by exact_mod_cast Fintype.card_pos
  have h3 : (0:ℝ) < Fintype.card (F m × F m → Label m) := by exact_mod_cast Fintype.card_pos
  push_cast
  rw [div_eq_div_iff (by positivity) (by positivity)]
  have key' := congrArg (fun r => (Fintype.card (F m) : ℝ) * r) key
  rw [mul_left_comm, mul_left_comm _ (Fintype.card (F m) : ℝ)]
  convert key' using 3 <;>
    first
    | simp only [Fintype.card_eq_nat_card]
    | exact Finset.sum_congr rfl (fun x _ => by congr)

lemma prob_bad (m : Size) (D : ℕ) (A : Learner m) :
    probability (lawH3 m D A) (bad m D) ≤ collisionError m D := by
  unfold lawH3
  rw [probability_map_uniform, Fintype.sum_prod_type, Finset.sum_comm]
  have hcount : ∀ u : F m × F m → Label m,
      (∑ s : F m, if bad m D (s, record D A (oracleH3 m u)) then (1:ℝ) else 0) ≤ D.choose 2 := by
    intro u
    rw [Finset.sum_boole]
    exact_mod_cast count_bad m D (record D A (oracleH3 m u))
  have hs := Finset.sum_le_sum (fun u (_ : u ∈ Finset.univ) => hcount u)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  have h3 : (0:ℝ) < Fintype.card (F m × F m → Label m) := by exact_mod_cast Fintype.card_pos
  have ht : (0:ℝ) < (t m : ℝ) ^ 6 := by
    have : 0 < t m := by simp [t]
    positivity
  unfold collisionError
  rw [Fintype.card_prod, card_F]
  push_cast
  rw [div_le_div_iff₀ (by positivity) ht]
  nlinarith

lemma tv_bound (m : Size) (D : ℕ) (A : Learner m) (hA : A.MakesAtMost D) :
    tv (lawH2 m D A) (lawH3 m D A) ≤ collisionError m D := by
  refine le_trans ?_ (prob_bad m D A)
  unfold tv PureDPQR.tvDist probability
  set p2 := fun w => (lawH2 m D A w).toReal
  set p3 := fun w => (lawH3 m D A w).toReal
  have hp2 : ∑ w, p2 w = 1 := pmf_sum_toReal _
  have hp3 : ∑ w, p3 w = 1 := pmf_sum_toReal _
  have hpt : ∀ w, |p2 w - p3 w| ≤ (if bad m D w then p2 w else 0) + (if bad m D w then p3 w else 0) := by
    intro w
    by_cases hb : bad m D w
    · simp only [hb, if_true]
      have h1 : 0 ≤ p2 w := ENNReal.toReal_nonneg
      have h2 : 0 ≤ p3 w := ENNReal.toReal_nonneg
      rw [abs_le]; constructor <;> linarith
    · simp only [hb, if_false]
      have e : p2 w = p3 w := good_eq m D A hA w hb
      rw [e]; simp
  have hsplit : ∀ (p : F m × LearningTranscript m D → ℝ), ∑ w, p w =
      (∑ w, if bad m D w then p w else 0) + ∑ w, if bad m D w then 0 else p w := by
    intro p
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> simp
  have hgood : (∑ w, if bad m D w then 0 else p2 w) = ∑ w, if bad m D w then 0 else p3 w := by
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hb : bad m D w
    · simp [hb]
    · simp only [hb, if_false]; exact good_eq m D A hA w hb
  have e2 := hsplit p2
  have e3 := hsplit p3
  have hs := Finset.sum_le_sum (fun w (_ : w ∈ Finset.univ) => hpt w)
  rw [Finset.sum_add_distrib] at hs
  linarith

end ExactLearningSeparation678.Randomized.L311

open ExactLearningSeparation678.Randomized in
theorem solution (m : Size) (D : ℕ) (A : Learner m) (hA : A.MakesAtMost D) :
    tv (lawH2 m D A) (lawH3 m D A) ≤ collisionError m D ∧
    probability (lawH2 m D A) (eventA m D) ≤
      probability (lawH3 m D A) (eventA m D) + collisionError m D := by
  have htv := ExactLearningSeparation678.Randomized.L311.tv_bound m D A hA
  exact ⟨htv, le_trans (ExactLearningSeparation678.Randomized.L311.prob_le_tv _ _ _) (by linarith)⟩
