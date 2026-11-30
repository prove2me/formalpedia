-- Prove2me | solution 1 for TarskiBootstrap.Dimensional.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:55:15.106419+00:00
-- url     : https://prove2.me/submissions/e515558f-ff56-4a03-842d-ceb53d9c7236

import Definitions.hex_da.hex_83.Def_TarskiBootstrap_Dimensional_ImageAdversary
open scoped Matrix

open TarskiBootstrap.Dimensional

open scoped Classical

namespace TBA

lemma fixedPoint_spec {X : Type*} [Nonempty X] (f : X → X) (h : ∃ x, f x = x) :
    f (fixedPoint f) = fixedPoint f := by
  unfold fixedPoint
  rw [dif_pos h]
  exact h.choose_spec

variable {n k t : ℕ+}

lemma fnf_le (f : Fin (t : ℕ) → (Grid n k → Grid n k)) (x : Blocks n k t) :
    firstNonfixed f x ≤ t := by
  unfold firstNonfixed
  simp only
  split_ifs with h
  · exact ((Finset.univ.filter _).min' h).isLt.le
  · exact le_refl _

lemma fixed_of_lt (f : Fin (t : ℕ) → (Grid n k → Grid n k)) (x : Blocks n k t)
    (i : Fin (t : ℕ)) (h : i.val < firstNonfixed f x) : f i (x i) = x i := by
  unfold firstNonfixed at h
  simp only at h
  split_ifs at h with hne
  · by_contra hc
    have hmem : i ∈ Finset.univ.filter (fun i => f i (x i) ≠ x i) := by simp [hc]
    have := Finset.min'_le _ i hmem
    rw [Fin.le_def] at this
    omega
  · by_contra hc
    exact hne ⟨i, by simp [hc]⟩

lemma nonfixed_at (f : Fin (t : ℕ) → (Grid n k → Grid n k)) (x : Blocks n k t)
    (i : Fin (t : ℕ)) (hi : i.val = firstNonfixed f x) : f i (x i) ≠ x i := by
  unfold firstNonfixed at hi
  simp only at hi
  split_ifs at hi with hne
  · have hm := Finset.min'_mem _ hne
    rw [Finset.mem_filter] at hm
    have : i = (Finset.univ.filter (fun i => f i (x i) ≠ x i)).min' hne := Fin.ext hi
    rw [this]
    exact hm.2
  · exact absurd hi (ne_of_lt i.isLt)

lemma fnf_eq_of (f : Fin (t : ℕ) → (Grid n k → Grid n k)) (x : Blocks n k t)
    (i : Fin (t : ℕ)) (h1 : ∀ j : Fin (t : ℕ), j.val < i.val → f j (x j) = x j)
    (h2 : f i (x i) ≠ x i) : firstNonfixed f x = i.val := by
  have hle : firstNonfixed f x ≤ i.val := by
    by_contra hc
    push Not at hc
    exact h2 (fixed_of_lt f x i hc)
  have hlt : firstNonfixed f x < t := lt_of_le_of_lt hle i.isLt
  by_contra hne
  have hl : firstNonfixed f x < i.val := lt_of_le_of_ne hle hne
  exact nonfixed_at f x ⟨_, hlt⟩ rfl (h1 ⟨_, hlt⟩ hl)

lemma lt_fnf_of (f : Fin (t : ℕ) → (Grid n k → Grid n k)) (x : Blocks n k t)
    (i : Fin (t : ℕ)) (h1 : ∀ j : Fin (t : ℕ), j.val ≤ i.val → f j (x j) = x j) :
    i.val < firstNonfixed f x := by
  by_contra hc
  push Not at hc
  have hlt : firstNonfixed f x < t := lt_of_le_of_lt hc i.isLt
  exact nonfixed_at f x ⟨_, hlt⟩ rfl (h1 ⟨_, hlt⟩ hc)

lemma fnf_eq_t (f : Fin (t : ℕ) → (Grid n k → Grid n k)) (x : Blocks n k t)
    (h1 : ∀ j : Fin (t : ℕ), f j (x j) = x j) : firstNonfixed f x = t := by
  by_contra hc
  have hlt : firstNonfixed f x < t := lt_of_le_of_ne (fnf_le f x) hc
  exact nonfixed_at f x ⟨_, hlt⟩ rfl (h1 _)

lemma chain_lt (A : Set (Grid n k)) (f : Fin (t : ℕ) → (Grid n k → Grid n k))
    (x : Blocks n k t) (i : Fin (t : ℕ)) (h : i.val < firstNonfixed f x) :
    chain A f x i = x i := by
  unfold chain
  simp only
  rw [if_pos h]

lemma chain_eq (A : Set (Grid n k)) (f : Fin (t : ℕ) → (Grid n k → Grid n k))
    (x : Blocks n k t) (i : Fin (t : ℕ)) (h : i.val = firstNonfixed f x) :
    chain A f x i = f i (x i) := by
  unfold chain
  simp only
  rw [if_neg (by omega), if_pos h]

lemma chain_gt (A : Set (Grid n k)) (f : Fin (t : ℕ) → (Grid n k → Grid n k))
    (x : Blocks n k t) (i : Fin (t : ℕ)) (h : firstNonfixed f x < i.val) :
    chain A f x i = padding A (x ⟨firstNonfixed f x, lt_trans h i.isLt⟩) := by
  have := i.isLt
  unfold chain
  simp only
  rw [if_neg (by omega), if_neg (by omega), dif_pos (by omega)]

/-- If all earlier blocks are fixed, the chain returns `f i (x i)` at block `i`. -/
lemma chain_at_of_prefix (A : Set (Grid n k)) (f : Fin (t : ℕ) → (Grid n k → Grid n k))
    (x : Blocks n k t) (i : Fin (t : ℕ))
    (h1 : ∀ j : Fin (t : ℕ), j.val < i.val → f j (x j) = x j) :
    chain A f x i = f i (x i) := by
  by_cases hi : f i (x i) = x i
  · rw [chain_lt A f x i (lt_fnf_of f x i (fun j hj => by
      rcases lt_or_eq_of_le hj with h | h
      · exact h1 j h
      · rw [show j = i from Fin.ext h]; exact hi)), hi]
  · exact chain_eq A f x i (fnf_eq_of f x i h1 hi).symm

lemma padding_bot (A : Set (Grid n k)) (y : Grid n k) (h : y ∈ downwardClosure A) :
    padding A y = ⊥ := by
  unfold padding; rw [if_pos h]

lemma padding_top (A : Set (Grid n k)) (y : Grid n k) (h : y ∉ downwardClosure A) :
    padding A y = ⊤ := by
  unfold padding; rw [if_neg h]

lemma padding_mono (A : Set (Grid n k)) {x y : Grid n k} (hxy : x ≤ y) :
    padding A x ≤ padding A y := by
  by_cases hy : y ∈ downwardClosure A
  · obtain ⟨a, ha, hya⟩ := hy
    rw [padding_bot A x ⟨a, ha, hxy.trans hya⟩, padding_bot A y ⟨a, ha, hya⟩]
  · rw [padding_top A y hy]; exact le_top

theorem lemma33 (t : ℕ+)
    (F : Set (Grid n k → Grid n k)) (A : Set (Grid n k))
    (hF : ∀ f : F, Monotone f.val ∧ ∃! x, f.val x = x)
    (hA : IsAntichain (· ≤ ·) A)
    (hcontains : possibleAnswers F ⊆ A) :
    Function.Injective (chainOnFamily t A F) ∧
    (∀ f, Monotone (chainOnFamily t A F f)) ∧
    (∀ f, ∀ x, chainOnFamily t A F f x = x ↔
      x = fun i => fixedPoint (f i).val) := by
  have hp : ∀ g : F, g.val (fixedPoint g.val) = fixedPoint g.val :=
    fun g => fixedPoint_spec _ (hF g).2.exists
  have huniq : ∀ g : F, ∀ y, g.val y = y → y = fixedPoint g.val :=
    fun g y hy => (hF g).2.unique hy (hp g)
  have hmemA : ∀ g : F, fixedPoint g.val ∈ A := fun g => hcontains ⟨g, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · -- injectivity
    intro f₁ f₂ heq
    by_contra hne
    have hex : (Finset.univ.filter (fun i => f₁ i ≠ f₂ i)).Nonempty := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
      exact ⟨i, by simp [hi]⟩
    set i := (Finset.univ.filter (fun i => f₁ i ≠ f₂ i)).min' hex with hi_def
    have hi : f₁ i ≠ f₂ i := by
      have := Finset.min'_mem _ hex
      rw [Finset.mem_filter] at this
      exact this.2
    have hbefore : ∀ j : Fin (t : ℕ), j.val < i.val → f₁ j = f₂ j := by
      intro j hj
      by_contra hc
      have hmem : j ∈ Finset.univ.filter (fun i => f₁ i ≠ f₂ i) := by simp [hc]
      have := Finset.min'_le _ j hmem
      rw [← hi_def, Fin.le_def] at this
      omega
    have hval : (f₁ i).val ≠ (f₂ i).val := fun h => hi (Subtype.ext h)
    obtain ⟨z, hz⟩ := Function.ne_iff.mp hval
    let x : Blocks n k t := fun j =>
      if j.val < i.val then fixedPoint (f₁ j).val else if j = i then z else ⊥
    have hxi : x i = z := by simp [x]
    have hpre1 : ∀ j : Fin (t : ℕ), j.val < i.val → (f₁ j).val (x j) = x j := by
      intro j hj
      simp only [x, if_pos hj]
      exact hp _
    have hpre2 : ∀ j : Fin (t : ℕ), j.val < i.val → (f₂ j).val (x j) = x j := by
      intro j hj
      rw [← hbefore j hj]
      exact hpre1 j hj
    have e1 := chain_at_of_prefix A (fun i => (f₁ i).val) x i hpre1
    have e2 := chain_at_of_prefix A (fun i => (f₂ i).val) x i hpre2
    have := congrFun heq x
    have h3 := congrFun this i
    unfold chainOnFamily at h3
    rw [e1, e2] at h3
    simp only [hxi] at h3
    exact hz h3
  · -- monotonicity
    intro f x y hxy i
    unfold chainOnFamily
    set g : Fin (t : ℕ) → (Grid n k → Grid n k) := fun i => (f i).val with hg
    have hmono : ∀ j, Monotone (g j) := fun j => (hF (f j)).1
    set sx := firstNonfixed g x with hsx
    set sy := firstNonfixed g y with hsy
    have hsxt : sx ≤ t := fnf_le g x
    have hsyt : sy ≤ t := fnf_le g y
    rcases lt_trichotomy sx sy with hlt | heq | hgt
    · -- x stops first
      have hm : sx < t := lt_of_lt_of_le hlt hsyt
      set m : Fin (t : ℕ) := ⟨sx, hm⟩
      have hym : g m (y m) = y m := fixed_of_lt g y m hlt
      have hyA : y m ∈ A := by rw [huniq (f m) _ hym]; exact hmemA (f m)
      have hxD : x m ∈ downwardClosure A := ⟨y m, hyA, hxy m⟩
      rcases lt_trichotomy i.val sx with h1 | h1 | h1
      · rw [chain_lt A g x i h1, chain_lt A g y i (lt_trans h1 hlt)]; exact hxy i
      · rw [chain_eq A g x i h1, chain_lt A g y i (h1 ▸ hlt)]
        rw [← fixed_of_lt g y i (h1 ▸ hlt)]
        exact hmono i (hxy i)
      · rw [chain_gt A g x i h1, padding_bot A _ hxD]; exact bot_le
    · rcases lt_trichotomy i.val sx with h1 | h1 | h1
      · rw [chain_lt A g x i h1, chain_lt A g y i (by omega)]; exact hxy i
      · rw [chain_eq A g x i h1, chain_eq A g y i (by omega)]; exact hmono i (hxy i)
      · rw [chain_gt A g x i h1, chain_gt A g y i (by omega)]
        have hfin : (⟨sy, lt_trans (show sy < i.val by omega) i.isLt⟩ : Fin (t : ℕ)) =
            ⟨sx, lt_trans h1 i.isLt⟩ := Fin.ext heq.symm
        rw [hfin]
        exact padding_mono A (hxy _)
    · -- y stops first
      have hm : sy < t := lt_of_lt_of_le hgt hsxt
      set m : Fin (t : ℕ) := ⟨sy, hm⟩
      have hxm : g m (x m) = x m := fixed_of_lt g x m hgt
      have hynm : g m (y m) ≠ y m := nonfixed_at g y m rfl
      have hxA : x m ∈ A := by rw [huniq (f m) _ hxm]; exact hmemA (f m)
      have hxy' : x m < y m := by
        refine lt_of_le_of_ne (hxy m) ?_
        intro h; rw [← h] at hynm; exact hynm hxm
      have hyD : y m ∉ downwardClosure A := by
        rintro ⟨z, hz, hyz⟩
        have hxz : x m ≤ z := hxy'.le.trans hyz
        have hne : x m ≠ z := by
          rintro rfl
          exact lt_irrefl _ (lt_of_lt_of_le hxy' hyz)
        exact hA hxA hz hne hxz
      rcases lt_trichotomy i.val sy with h1 | h1 | h1
      · rw [chain_lt A g x i (lt_trans h1 hgt), chain_lt A g y i h1]; exact hxy i
      · rw [chain_lt A g x i (h1 ▸ hgt), chain_eq A g y i h1]
        rw [← fixed_of_lt g x i (h1 ▸ hgt)]
        exact hmono i (hxy i)
      · rw [chain_gt A g y i h1, padding_top A _ hyD]; exact le_top
  · -- unique fixed point
    intro f x
    unfold chainOnFamily
    set g : Fin (t : ℕ) → (Grid n k → Grid n k) := fun i => (f i).val with hg
    constructor
    · intro hx
      have hst : firstNonfixed g x = t := by
        by_contra hc
        have hlt : firstNonfixed g x < t := lt_of_le_of_ne (fnf_le g x) hc
        have h1 := chain_eq A g x ⟨_, hlt⟩ rfl
        rw [congrFun hx] at h1
        exact nonfixed_at g x ⟨_, hlt⟩ rfl h1.symm
      funext i
      exact huniq (f i) _ (fixed_of_lt g x i (by rw [hst]; exact i.isLt))
    · intro hx
      have hfix : ∀ j, g j (x j) = x j := by
        intro j; rw [hx]; exact hp (f j)
      have hst := fnf_eq_t g x hfix
      funext i
      exact chain_lt A g x i (by rw [hst]; exact i.isLt)

end TBA

namespace TBA

lemma tensorAdversary_apply {S : Type*} [Fintype S] (t : ℕ+) (Γ₀ : Matrix S S ℝ) (v : S → ℝ)
    (f g : Fin (t : ℕ) → S) :
    tensorAdversary t Γ₀ v f g = ∑ i : Fin (t : ℕ), tensorTerm t Γ₀ v i f g := by
  unfold tensorAdversary
  rw [Matrix.sum_apply]

lemma tensorTerm_symm {S : Type*} [Fintype S] (t : ℕ+) (Γ₀ : Matrix S S ℝ) (v : S → ℝ)
    (hs : Γ₀.IsSymm) (i : Fin (t : ℕ)) (f g : Fin (t : ℕ) → S) :
    tensorTerm t Γ₀ v i f g = tensorTerm t Γ₀ v i g f := by
  unfold tensorTerm perronProjection
  refine Finset.prod_congr rfl (fun j _ => ?_)
  by_cases hj1 : j < i
  · by_cases h : f j = g j
    · simp [hj1, h]
    · simp [hj1, h, Ne.symm h]
  · by_cases hj2 : j = i
    · subst hj2
      simp only [hj1, if_false, if_true]
      exact (hs.apply _ _).symm
    · simp only [hj1, hj2, if_false]
      exact mul_comm _ _

lemma tensorTerm_nonneg {S : Type*} [Fintype S] (t : ℕ+) (Γ₀ : Matrix S S ℝ) (v : S → ℝ)
    (hn : ∀ a b, 0 ≤ Γ₀ a b) (hv : ∀ a, 0 ≤ v a) (i : Fin (t : ℕ)) (f g : Fin (t : ℕ) → S) :
    0 ≤ tensorTerm t Γ₀ v i f g := by
  unfold tensorTerm perronProjection
  refine Finset.prod_nonneg (fun j _ => ?_)
  split_ifs
  · exact zero_le_one
  · exact le_refl 0
  · exact hn _ _
  · exact mul_nonneg (hv _) (hv _)

lemma tensorTerm_zero {S : Type*} [Fintype S] (t : ℕ+) (Γ₀ : Matrix S S ℝ) (v : S → ℝ)
    (i : Fin (t : ℕ)) (f g : Fin (t : ℕ) → S) (h : Γ₀ (f i) (g i) = 0) :
    tensorTerm t Γ₀ v i f g = 0 := by
  unfold tensorTerm
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp only [lt_irrefl, if_false, if_true]
  exact h

end TBA

theorem solution {n k : ℕ+} (t : ℕ+) (F : Set (Grid n k → Grid n k))
    (hF : ∀ f : F, Monotone f.val ∧ ∃! x, f.val x = x)
    (hA : IsAntichain (· ≤ ·) (possibleAnswers F))
    (Γ₀ : Matrix F F ℝ) (lam δ : ℝ) (hδ : 0 < δ)
    (hΓ₀ : NonnegativeAdversary (fun f : F => fixedPoint f.val) Γ₀)
    (hw : SpectralWitness (fun f : F => f.val) Γ₀ lam δ)
    (v : EuclideanSpace ℝ F) (hvnonneg : ∀ f, 0 ≤ v f) (hvunit : ‖v‖ = 1)
    (hveigen : Matrix.toEuclideanCLM (𝕜 := ℝ) Γ₀ v = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ₀‖ • v) :
    (∀ f g : Fin (t : ℕ) → F,
      tensorAdversary t Γ₀ v f g = tensorAdversary t Γ₀ v g f ∧
      0 ≤ tensorAdversary t Γ₀ v f g) ∧
    (∀ f g : Fin (t : ℕ) → F,
      (fun i => fixedPoint (f i).val) = (fun i => fixedPoint (g i).val) →
      tensorAdversary t Γ₀ v f g = 0) ∧
    NonnegativeAdversary
      (fun g : chainFamily t (possibleAnswers F) F => fixedPoint g.val)
      (imageAdversary t (possibleAnswers F) F Γ₀ v) := by
  obtain ⟨hn, hs, hz⟩ := hΓ₀
  have P1 : ∀ f g : Fin (t : ℕ) → F,
      tensorAdversary t Γ₀ v f g = tensorAdversary t Γ₀ v g f ∧
      0 ≤ tensorAdversary t Γ₀ v f g := by
    intro f g
    rw [TBA.tensorAdversary_apply, TBA.tensorAdversary_apply]
    exact ⟨Finset.sum_congr rfl (fun i _ => TBA.tensorTerm_symm t Γ₀ v hs i f g),
      Finset.sum_nonneg (fun i _ => TBA.tensorTerm_nonneg t Γ₀ v hn hvnonneg i f g)⟩
  have P2 : ∀ f g : Fin (t : ℕ) → F,
      (fun i => fixedPoint (f i).val) = (fun i => fixedPoint (g i).val) →
      tensorAdversary t Γ₀ v f g = 0 := by
    intro f g h
    rw [TBA.tensorAdversary_apply]
    exact Finset.sum_eq_zero (fun i _ => TBA.tensorTerm_zero t Γ₀ v i f g (hz _ _ (congrFun h i)))
  refine ⟨P1, P2, ?_⟩
  obtain ⟨_, _, hfix⟩ := TBA.lemma33 t F (possibleAnswers F) hF hA subset_rfl
  have hpre : ∀ g : chainFamily t (possibleAnswers F) F,
      chainOnFamily t (possibleAnswers F) F (chainPreimage t (possibleAnswers F) F g) = g.val :=
    fun g => Classical.choose_spec g.property
  have hfixC : ∀ f : Fin (t : ℕ) → F,
      fixedPoint (chainOnFamily t (possibleAnswers F) F f) = fun i => fixedPoint (f i).val := by
    intro f
    have hu : ∃! x, chainOnFamily t (possibleAnswers F) F f x = x :=
      ⟨fun i => fixedPoint (f i).val, (hfix f _).2 rfl, fun y hy => (hfix f y).1 hy⟩
    exact hu.unique (TBA.fixedPoint_spec _ hu.exists) ((hfix f _).2 rfl)
  refine ⟨fun f g => (P1 _ _).2, Matrix.IsSymm.ext (fun f g => (P1 _ _).1.symm), ?_⟩
  intro f g hfg
  show tensorAdversary t Γ₀ v _ _ = 0
  apply P2
  have e1 := hfixC (chainPreimage t (possibleAnswers F) F f)
  have e2 := hfixC (chainPreimage t (possibleAnswers F) F g)
  rw [hpre] at e1 e2
  rw [← e1, ← e2]
  exact hfg
