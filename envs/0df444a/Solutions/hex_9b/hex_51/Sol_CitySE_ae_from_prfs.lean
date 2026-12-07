-- Prove2me | solution 1 for CitySE.ae_from_prfs
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T17:07:12.259154+00:00
-- url     : https://prove2.me/submissions/a9150d6c-c207-4132-b1cd-0401b91e01e4

import Mathlib
import Definitions.hex_dc.hex_5e.Def_CitySE
import Theorems.hex_36.hex_4b.Thm_CityEtM_etm_cca

namespace CityEtM

open Finset

lemma prob_eq_card {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    prob E = ((univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold prob; congr 3; ext; simp

lemma prob_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (E : Ω' → Prop) :
    prob (fun w => E (e w)) = prob E := by
  classical
  rw [prob_eq_card, prob_eq_card, Fintype.card_congr e]
  congr 2
  exact Finset.card_equiv e (fun w => by simp)

lemma prob_nonneg {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : 0 ≤ prob E := by
  unfold prob; positivity

lemma prob_mono {Ω : Type*} [Fintype Ω] (E F : Ω → Prop) (h : ∀ w, E w → F w) :
    prob E ≤ prob F := by
  classical
  rw [prob_eq_card, prob_eq_card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (fun w => by simpa using h w)

lemma prob_or_le {Ω : Type*} [Fintype Ω] (E F : Ω → Prop) :
    prob (fun w => E w ∨ F w) ≤ prob E + prob F := by
  classical
  rw [prob_eq_card, prob_eq_card, prob_eq_card, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Finset.filter_or]
  exact_mod_cast Finset.card_union_le _ _

/-- identical until bad. -/
lemma prob_sub_le {Ω : Type*} [Fintype Ω] (E F B : Ω → Prop) (h : ∀ w, E w → F w ∨ B w) :
    prob E - prob F ≤ prob B := by
  have := (prob_mono _ _ h).trans (prob_or_le F B)
  linarith

lemma abs_prob_sub_le {Ω : Type*} [Fintype Ω] (E F B : Ω → Prop)
    (h1 : ∀ w, E w → F w ∨ B w) (h2 : ∀ w, F w → E w ∨ B w) :
    |prob E - prob F| ≤ prob B := by
  rw [abs_le]
  constructor
  · have := prob_sub_le F E B h2; linarith
  · exact prob_sub_le E F B h1

/-- averaging over a uniform bit. -/
lemma prob_bool {X : Type*} [Fintype X] (E : Bool → X → Prop) :
    prob (fun w : Bool × X => E w.1 w.2) = (prob (E false) + prob (E true)) / 2 := by
  classical
  rw [prob_eq_card, prob_eq_card, prob_eq_card]
  have hc : (univ.filter (fun w : Bool × X => E w.1 w.2)).card =
      (univ.filter (E false)).card + (univ.filter (E true)).card := by
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Fintype.sum_prod_type,
      Fintype.sum_bool]
    ring
  rw [hc, Fintype.card_prod, Fintype.card_bool]
  push_cast
  rcases Nat.eq_zero_or_pos (Fintype.card X) with h | h
  · simp [h]
  · field_simp

/-- union bound over a guessed index, through an equivalence. -/
lemma prob_guess {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] (q : ℕ)
    (e : Ω₁ × Fin q ≃ Ω₂) (E : Ω₁ → Prop) (F : Ω₂ → Prop)
    (h : ∀ w, E w → ∃ j, F (e (w, j))) : prob E ≤ q * prob F := by
  classical
  rw [← prob_equiv e F]
  rw [prob_eq_card, prob_eq_card, Fintype.card_prod, Fintype.card_fin]
  set G := univ.filter (fun p : Ω₁ × Fin q => F (e p))
  have hle : (univ.filter E).card ≤ G.card := by
    calc (univ.filter E).card ≤ (G.image Prod.fst).card := by
          apply Finset.card_le_card
          intro w hw
          simp only [mem_filter, mem_univ, true_and] at hw
          obtain ⟨j, hj⟩ := h w hw
          exact Finset.mem_image.2 ⟨(w, j), by simp [G, hj], rfl⟩
      _ ≤ G.card := Finset.card_image_le
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq
    have : (univ.filter E) = ∅ := by
      ext w; simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hw; obtain ⟨j, _⟩ := h w hw; exact j.elim0
    simp [this]
  · rcases Nat.eq_zero_or_pos (Fintype.card Ω₁) with h0 | h0
    · simp [h0]
    · have hq' : (0:ℝ) < q := by exact_mod_cast hq
      have h0' : (0:ℝ) < Fintype.card Ω₁ := by exact_mod_cast h0
      rw [show (q:ℝ) * ((G.card : ℝ) / ((Fintype.card Ω₁ : ℕ) * (q : ℕ) : ℕ)) =
          (G.card : ℝ) / (Fintype.card Ω₁ : ℝ) by push_cast; field_simp]
      apply div_le_div_of_nonneg_right _ h0'.le
      exact_mod_cast hle

end CityEtM

namespace CitySE

open CityEtM

section
variable (Sc : SE) {X : Type} (Mac : MAC X) (e : X × Mac.T ≃ Sc.M) (qE : ℕ)

lemma run_mte (ke : Sc.K) (kt : Mac.Kt) (r : Fin qE → Sc.ρ) (b : Bool) :
    ∀ (c : OComp (X × X) (Option Sc.C) Bool) (i : ℕ),
      c.run (cpaO (MtE Sc Mac e) qE (ke, kt) r b) i =
        (translate (fun mm : X × X => (e (mm.1, Mac.tag kt mm.1), e (mm.2, Mac.tag kt mm.2))) id c).run
          (cpaO Sc qE ke r b) i
  | .ret a, i => rfl
  | .query mm k, i => by
    simp only [translate, OComp.run, id]
    by_cases h : i < qE
    · have e1 : cpaO (MtE Sc Mac e) qE (ke, kt) r b i mm =
          (some (Sc.enc ke (e ((if b then mm.2 else mm.1), Mac.tag kt (if b then mm.2 else mm.1)))
            (r ⟨i, h⟩)), i + 1) := by
        simp [cpaO, h]
      have e2 : cpaO Sc qE ke r b i
          (e (mm.1, Mac.tag kt mm.1), e (mm.2, Mac.tag kt mm.2)) =
          (some (Sc.enc ke (e ((if b then mm.2 else mm.1), Mac.tag kt (if b then mm.2 else mm.1)))
            (r ⟨i, h⟩)), i + 1) := by
        cases b <;> simp [cpaO, h]
      rw [e1, e2]
      exact run_mte ke kt r b _ _
    · have e1 : cpaO (MtE Sc Mac e) qE (ke, kt) r b i mm = (none, i) := by simp [cpaO, h]
      have e2 : cpaO Sc qE ke r b i
          (e (mm.1, Mac.tag kt mm.1), e (mm.2, Mac.tag kt mm.2)) = (none, i) := by
        simp [cpaO, h]
      rw [e1, e2]
      exact run_mte ke kt r b _ _

theorem mte_cpa' (A : OAdv (X × X) (Option Sc.C) Bool) :
    advCPA (MtE Sc Mac e) qE A = advCPA Sc qE (mteCpaRed Sc Mac e A) := by
  let eq : A.Ω × (Sc.K × Mac.Kt) × (Fin qE → Sc.ρ) ≃ (A.Ω × Mac.Kt) × Sc.K × (Fin qE → Sc.ρ) :=
    { toFun := fun w => ((w.1, w.2.1.2), w.2.1.1, w.2.2)
      invFun := fun w => (w.1.1, (w.2.1, w.1.2), w.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have key : ∀ b, prob (fun w => cpaOut (MtE Sc Mac e) qE A b w = true) =
      prob (fun w => cpaOut Sc qE (mteCpaRed Sc Mac e A) b w = true) := by
    intro b
    refine Eq.trans ?_ (prob_equiv eq (fun w => cpaOut Sc qE (mteCpaRed Sc Mac e A) b w = true))
    unfold prob
    congr 4
    funext w
    obtain ⟨ω, ⟨ke, kt⟩, r⟩ := w
    exact congrArg (fun x => x.1 = true) (run_mte Sc Mac e qE ke kt r b (A.comp ω) 0)
  unfold advCPA
  rw [key, key]

end

end CitySE

namespace CitySE

open CityEtM

lemma prob_true {Ω : Type*} [Fintype Ω] [Nonempty Ω] : prob (fun _ : Ω => True) = 1 := by
  classical
  rw [prob_eq_card]; simp [Finset.filter_true_of_mem]

lemma prob_false {Ω : Type*} [Fintype Ω] : prob (fun _ : Ω => False) = 0 := by
  classical
  rw [prob_eq_card]; simp

section
variable (Sc : SE) (qE : ℕ)

lemma run_pad (k : Sc.K) (r : Fin qE → Sc.ρ) (b : Bool) :
    ∀ (c : OComp ((padBit Sc).M × (padBit Sc).M) (Option (padBit Sc).C) Bool) (i : ℕ),
      c.run (cpaO (padBit Sc) qE k r b) i =
        (translate id (fun oc : Option Sc.C => oc.map (fun c => (c, false))) c).run
          (cpaO Sc qE k r b) i
  | .ret a, i => rfl
  | .query mm k', i => by
    simp only [translate, OComp.run, id]
    by_cases h : i < qE
    · have e1 : cpaO (padBit Sc) qE k r b i mm =
          (some (Sc.enc k (if b then mm.2 else mm.1) (r ⟨i, h⟩), false), i + 1) := by
        simp [cpaO, h]
      have e2 : cpaO Sc qE k r b i mm =
          (some (Sc.enc k (if b then mm.2 else mm.1) (r ⟨i, h⟩)), i + 1) := by
        simp [cpaO, h]
      rw [e1, e2]
      exact run_pad k r b _ _
    · have e1 : cpaO (padBit Sc) qE k r b i mm = (none, i) := by simp [cpaO, h]
      have e2 : cpaO Sc qE k r b i mm = (none, i) := by simp [cpaO, h]
      rw [e1, e2]
      exact run_pad k r b _ _

theorem pad_cpa (A : OAdv ((padBit Sc).M × (padBit Sc).M) (Option (padBit Sc).C) Bool) :
    advCPA (padBit Sc) qE A = advCPA Sc qE (padRed Sc A) := by
  have key : ∀ b, prob (fun w => cpaOut (padBit Sc) qE A b w = true) =
      prob (fun w => cpaOut Sc qE (padRed Sc A) b w = true) := by
    intro b
    unfold prob
    congr 4
    funext w
    obtain ⟨ω, k, r⟩ := w
    exact congrArg (fun x => x.1 = true) (run_pad Sc qE k r b (A.comp ω) 0)
  unfold advCPA
  rw [key, key]

end

theorem mte_not_cca' (Sc : SE) {X : Type} [DecidableEq X] (Mac : MAC X)
    (e : X × Mac.T ≃ Sc.M) [Nonempty Sc.K] [Nonempty Sc.ρ] [Nonempty Mac.Kt]
    (hSE : ∀ k m r, Sc.dec k (Sc.enc k m r) = some m)
    (hMAC : ∀ kt m, Mac.vrfy kt m (Mac.tag kt m) = true)
    (m₀ m₁ : X) (hne : m₀ ≠ m₁) (qE qD : ℕ) (hE : 1 ≤ qE) (hD : 1 ≤ qD) :
    (∀ k m r, (padBit Sc).dec k ((padBit Sc).enc k m r) = some m) ∧
    (∀ A, advCPA (padBit Sc) qE A = advCPA Sc qE (padRed Sc A)) ∧
    advCCA (MtE (padBit Sc) Mac e) qE qD (mteAtk Sc Mac e m₀ m₁) = 1 := by
  refine ⟨fun k m r => hSE k m r, fun A => pad_cpa Sc qE A, ?_⟩
  have h0 : 0 < qE := hE
  have hD0 : 0 < qD := hD
  have key : ∀ b w, ccaOut (MtE (padBit Sc) Mac e) qE qD (mteAtk Sc Mac e m₀ m₁) b w = b := by
    intro b w
    obtain ⟨u, ⟨ke, kt⟩, r⟩ := w
    cases b <;>
    simp [ccaOut, mteAtk, OComp.run, ccaO, h0, hD0, hSE, hMAC, hne]
  unfold advCCA
  simp only [key]
  simp only [Bool.false_eq_true]
  rw [prob_false]
  haveI : Nonempty (mteAtk Sc Mac e m₀ m₁).Ω := ⟨()⟩
  rw [prob_true]; norm_num

end CitySE

namespace CitySE

open CityEtM

lemma prob_fst {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y] (E : X → Prop) :
    prob (fun w : X × Y => E w.1) = prob E := by
  classical
  rw [prob_eq_card, prob_eq_card]
  have : (Finset.univ.filter (fun w : X × Y => E w.1)) =
      (Finset.univ.filter E) ×ˢ (Finset.univ : Finset Y) := by
    ext w; simp
  rw [this, Finset.card_product, Fintype.card_prod, Finset.card_univ]
  have hY : (0:ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  push_cast
  rw [mul_div_mul_right _ _ hY.ne']

lemma prob_not {X : Type*} [Fintype X] [Nonempty X] (E : X → Prop) :
    prob (fun w => ¬ E w) = 1 - prob E := by
  classical
  rw [prob_eq_card, prob_eq_card, Finset.filter_not, Finset.card_sdiff_of_subset
    (Finset.filter_subset _ _)]
  have hX : (0:ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  rw [Finset.card_univ]
  rw [Nat.cast_sub (Finset.card_le_univ _)]
  field_simp

theorem eam_not_cpa' (Sc : SE) [DecidableEq Sc.M] (Mac : MAC Sc.M) [Nonempty Sc.K]
    [Nonempty Sc.ρ] [Nonempty Mac.Kt] (hMAC : ∀ kt m, Mac.vrfy kt m (Mac.tag kt m) = true)
    (m₀ m₁ : Sc.M) (hne : m₀ ≠ m₁) (qE : ℕ) (hq : 2 ≤ qE) :
    1 - advSUF Mac (colForger Mac m₀ m₁) ≤ advCPA (EaM Sc Mac) qE (eamAtk Sc Mac m₀ m₁) := by
  have h0 : 0 < qE := by omega
  have h1 : 1 < qE := by omega
  have k0 : ∀ w, cpaOut (EaM Sc Mac) qE (eamAtk Sc Mac m₀ m₁) false w = false := by
    intro w
    obtain ⟨u, ⟨ke, kt⟩, r⟩ := w
    simp [cpaOut, eamAtk, OComp.run, cpaO, h0, h1]
  have k1 : ∀ w, cpaOut (EaM Sc Mac) qE (eamAtk Sc Mac m₀ m₁) true w =
      decide (Mac.tag w.2.1.2 m₀ ≠ Mac.tag w.2.1.2 m₁) := by
    intro w
    obtain ⟨u, ⟨ke, kt⟩, r⟩ := w
    simp [cpaOut, eamAtk, OComp.run, cpaO, h0, h1]
  have hsuf : prob (fun kt : Mac.Kt => Mac.tag kt m₀ = Mac.tag kt m₁) ≤
      advSUF Mac (colForger Mac m₀ m₁) := by
    unfold advSUF
    rw [← prob_fst (X := Mac.Kt) (Y := Unit)]
    let eq : Mac.Kt × Unit ≃ (colForger Mac m₀ m₁).Ω × Mac.Kt :=
      { toFun := fun w => (w.2, w.1), invFun := fun w => (w.2, w.1),
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [← prob_equiv eq]
    apply prob_mono
    rintro ⟨kt, u⟩ h
    show sufWins Mac (colForger Mac m₀ m₁) ((), kt)
    simp only [sufWins, colForger, OComp.run, sufO]
    refine ⟨?_, ?_⟩
    · rw [h]; exact hMAC kt m₁
    · simp [Ne.symm hne]
  have hp1 : prob (fun w : (eamAtk Sc Mac m₀ m₁).Ω × (EaM Sc Mac).K × (Fin qE → (EaM Sc Mac).ρ) =>
      cpaOut (EaM Sc Mac) qE (eamAtk Sc Mac m₀ m₁) true w = true) =
      1 - prob (fun kt : Mac.Kt => Mac.tag kt m₀ = Mac.tag kt m₁) := by
    rw [← prob_not]
    simp only [k1, decide_eq_true_eq]
    haveI : Nonempty (eamAtk Sc Mac m₀ m₁).Ω := ⟨()⟩
    let eq : Mac.Kt × ((eamAtk Sc Mac m₀ m₁).Ω × Sc.K × (Fin qE → Sc.ρ)) ≃
        (eamAtk Sc Mac m₀ m₁).Ω × (EaM Sc Mac).K × (Fin qE → (EaM Sc Mac).ρ) :=
      { toFun := fun w => (w.2.1, (w.2.2.1, w.1), w.2.2.2),
        invFun := fun w => (w.2.1.2, w.1, w.2.1.1, w.2.2),
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [← prob_equiv eq]
    exact prob_fst (fun kt : Mac.Kt => ¬ Mac.tag kt m₀ = Mac.tag kt m₁)
  unfold advCPA
  simp only [k0, Bool.false_eq_true, prob_false, zero_sub, abs_neg]
  rw [hp1]
  have := prob_nonneg (fun kt : Mac.Kt => Mac.tag kt m₀ = Mac.tag kt m₁)
  rw [abs_of_nonneg (by linarith [prob_nonneg (fun kt : Mac.Kt => ¬ Mac.tag kt m₀ = Mac.tag kt m₁), prob_not (fun kt : Mac.Kt => Mac.tag kt m₀ = Mac.tag kt m₁)])]
  linarith

end CitySE

namespace CitySE

open CityEtM

lemma run_bindC {Q R α β S : Type} (O : S → Q → R × S) :
    ∀ (c : OComp Q R α) (f : α → OComp Q R β) (s : S),
      (bindC c f).run O s = (f (c.run O s).1).run O (c.run O s).2
  | .ret a, f, s => rfl
  | .query q k, f, s => by
    simp only [bindC, OComp.run]
    exact run_bindC O (k (O s q).1) f (O s q).2

/-- the logging oracle for a function `f`. -/
def logO {D R : Type} (f : D → R) : List (D × R) → D → R × List (D × R) :=
  fun L x => (f x, L ++ [(x, f x)])

lemma run_logRun {D R α : Type} (f : D → R) :
    ∀ (c : OComp D R α) (L : List (D × R)),
      (logRun c L).run (fun (_ : Unit) x => (f x, ())) () = (c.run (logO f) L, ())
  | .ret a, L => rfl
  | .query q k, L => by
    simp only [logRun, OComp.run, logO]
    exact run_logRun f (k (f q)) (L ++ [(q, f q)])

lemma run_logO_prefix {D R α : Type} (f : D → R) :
    ∀ (c : OComp D R α) (L : List (D × R)), L <+: (c.run (logO f) L).2
  | .ret a, L => List.prefix_refl L
  | .query q k, L => by
    simp only [OComp.run, logO]
    exact (List.prefix_append L _).trans (run_logO_prefix f (k (f q)) _)

lemma run_logO_update {D R α : Type} [DecidableEq D] (f : D → R) (x : D) (v : R) :
    ∀ (c : OComp D R α) (L : List (D × R)),
      (∀ p ∈ (c.run (logO f) L).2, p.1 ≠ x) →
        c.run (logO (Function.update f x v)) L = c.run (logO f) L
  | .ret a, L, _ => rfl
  | .query q k, L, h => by
    simp only [OComp.run, logO] at h ⊢
    have hq : q ≠ x := by
      have hmem : (q, f q) ∈ (OComp.run (logO f) (k (f q)) (L ++ [(q, f q)])).2 :=
        (run_logO_prefix f (k (f q)) _).subset (by simp)
      exact h _ hmem
    rw [Function.update_of_ne hq]
    exact run_logO_update f x v (k (f q)) _ h

lemma prob_prod_le {X Y : Type*} [Fintype X] [Fintype Y] (E : X → Y → Prop) (c : ℝ)
    (hc : 0 ≤ c) (h : ∀ x, prob (E x) ≤ c) : prob (fun w : X × Y => E w.1 w.2) ≤ c := by
  classical
  rcases isEmpty_or_nonempty (X × Y) with hXY | hXY
  · have h0 : prob (fun w : X × Y => E w.1 w.2) = 0 := by
      rw [prob_eq_card]; simp
    rw [h0]; exact hc
  · obtain ⟨⟨x0, y0⟩⟩ := hXY
    rw [prob_eq_card]
    have hY : (0:ℝ) < Fintype.card Y := by
      have : Nonempty Y := ⟨y0⟩; exact_mod_cast Fintype.card_pos
    have hX : (0:ℝ) < Fintype.card X := by
      have : Nonempty X := ⟨x0⟩; exact_mod_cast Fintype.card_pos
    rw [Fintype.card_prod, div_le_iff₀ (by push_cast; positivity)]
    have hx : ∀ x, ((Finset.univ.filter (E x)).card : ℝ) ≤ c * Fintype.card Y := by
      intro x
      have := h x
      rw [prob_eq_card, div_le_iff₀ hY] at this
      linarith
    have hcard : (Finset.univ.filter (fun w : X × Y => E w.1 w.2)).card =
        ∑ x : X, (Finset.univ.filter (E x)).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.card_filter]
    rw [hcard]; push_cast
    calc (∑ x : X, ((Finset.univ.filter (E x)).card : ℝ)) ≤ ∑ _x : X, c * Fintype.card Y :=
          Finset.sum_le_sum (fun x _ => hx x)
      _ = c * (Fintype.card X * Fintype.card Y) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

section
variable {D R : Type} [DecidableEq D] [DecidableEq R]

/-- win predicate of a forger run against the logging oracle of `f`. -/
def winF (f : D → R) (c : OComp D R (Option (D × R))) : Prop :=
  match c.run (logO f) [] with
  | (none, _) => False
  | (some mt, L) => mt ∉ L ∧ f mt.1 = mt.2

lemma macRed_run (A : OAdv D R (Option (D × R))) (ω : A.Ω) (f : D → R) :
    (((macRed A).comp ω).run (fun (_ : Unit) x => (f x, ())) ()).1 = true ↔ winF f (A.comp ω) := by
  simp only [macRed, winF]
  rw [run_bindC, run_logRun]
  rcases hr : (A.comp ω).run (logO f) [] with ⟨_ | ⟨m, t⟩, L⟩
  · simp [OComp.run]
  · by_cases hm : (m, t) ∈ L
    · simp [OComp.run, hm]
    · simp [OComp.run, hm]

lemma run_logO_mem {α : Type} (f : D → R) :
    ∀ (c : OComp D R α) (L : List (D × R)) (p : D × R), p ∈ (c.run (logO f) L).2 →
      p ∈ L ∨ p.2 = f p.1
  | .ret a, L, p, hp => Or.inl hp
  | .query q k, L, p, hp => by
    simp only [OComp.run, logO] at hp
    rcases run_logO_mem f (k (f q)) _ p hp with h | h
    · rcases List.mem_append.1 h with h | h
      · exact Or.inl h
      · simp at h; subst h; exact Or.inr rfl
    · exact Or.inr h

open Classical in
lemma winF_card [Fintype D] [Fintype R] (c : OComp D R (Option (D × R))) :
    Fintype.card {f : D → R // winF f c} * Fintype.card R ≤ Fintype.card (D → R) := by
  classical
  -- the forgery point and target tag of a winning run
  have hdata : ∀ f : {f : D → R // winF f c}, ∃ mt : D × R, ∃ L,
      f.1 = f.1 ∧ c.run (logO f.1) [] = (some mt, L) ∧ mt ∉ L ∧ f.1 mt.1 = mt.2 := by
    rintro ⟨f, hf⟩
    simp only [winF] at hf
    rcases hr : c.run (logO f) [] with ⟨_ | mt, L⟩
    · rw [hr] at hf; exact hf.elim
    · rw [hr] at hf; exact ⟨mt, L, rfl, rfl, hf⟩
  choose mt L _ hrun hnot hval using hdata
  let Φ : {f : D → R // winF f c} × R → (D → R) := fun p =>
    Function.update p.1.1 (mt p.1).1 p.2
  have hfresh : ∀ f : {f : D → R // winF f c}, ∀ p ∈ (c.run (logO f.1) []).2, p.1 ≠ (mt f).1 := by
    intro f p hp hpe
    rw [hrun f] at hp
    have hp' : p ∈ L f := hp
    apply hnot f
    have : p = (p.1, f.1 p.1) := by
      have := run_logO_mem f.1 c [] p (by rw [hrun f]; exact hp')
      rcases this with h | h
      · simp at h
      · exact Prod.ext rfl h
    rw [this, hpe, hval f] at hp'
    exact hp'
  have hΦrun : ∀ p, c.run (logO (Φ p)) [] = c.run (logO p.1.1) [] := fun p =>
    run_logO_update p.1.1 (mt p.1).1 p.2 c [] (hfresh p.1)
  have hinj : Function.Injective Φ := by
    rintro ⟨f, v⟩ ⟨g, w⟩ hfg
    have h1 : c.run (logO f.1) [] = c.run (logO g.1) [] := by
      rw [← hΦrun (f, v), ← hΦrun (g, w)]; exact congrArg (fun h => c.run (logO h) []) hfg
    have hmt : mt f = mt g := by
      have := (hrun f).symm.trans (h1.trans (hrun g)); simp at this; exact this.1
    have hv : v = w := by
      have := congrFun hfg (mt f).1
      simp only [Φ, Function.update_self] at this
      rw [hmt] at this; simpa [hmt] using this
    subst hv
    have hf : f.1 = g.1 := by
      funext x
      by_cases hx : x = (mt f).1
      · subst hx; rw [hval f, hmt, ← hval g]
      · have := congrFun hfg x
        simp only [Φ] at this
        rwa [Function.update_of_ne hx, Function.update_of_ne (by rw [← hmt]; exact hx)] at this
    rw [Prod.mk.injEq]; exact ⟨Subtype.ext hf, rfl⟩
  have := Fintype.card_le_of_injective Φ hinj
  rwa [Fintype.card_prod] at this

end


section
variable {D R : Type} [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]

lemma winF_prob (c : OComp D R (Option (D × R))) :
    prob (fun f : D → R => winF f c) ≤ 1 / (Fintype.card R : ℝ) := by
  classical
  rcases isEmpty_or_nonempty R with hR | hR
  · have : ∀ f : D → R, ¬ winF f c := by
      intro f hf
      simp only [winF] at hf
      rcases hr : c.run (logO f) [] with ⟨_ | mt, L⟩
      · rw [hr] at hf; exact hf
      · exact hR.elim mt.2
    have h0 : prob (fun f : D → R => winF f c) = 0 := by
      rw [prob_eq_card]; simp [this]
    rw [h0]; positivity
  · have hc := winF_card c
    rw [prob_eq_card]
    have hRpos : (0:ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
    have hDR : (0:ℝ) < Fintype.card (D → R) := by exact_mod_cast Fintype.card_pos
    rw [div_le_div_iff₀ hDR hRpos, one_mul]
    rw [← Fintype.card_subtype]
    exact_mod_cast hc

theorem prf_mac' (F : PRF D R) (A : OAdv D R (Option (D × R))) :
    advSUF (prfMac F) A ≤ advPRF F (macRed A) + 1 / (Fintype.card R : ℝ) := by
  have hreal : advSUF (prfMac F) A = prob (fun w => prfOut F (macRed A) w = true) := by
    unfold advSUF
    congr 1
    funext w
    obtain ⟨ω, k⟩ := w
    apply propext
    change _ ↔ (((macRed A).comp ω).run (fun (_ : Unit) x => (F.eval k x, ())) ()).1 = true
    rw [macRed_run]
    have hO : sufO (prfMac F) k = logO (F.eval k) := rfl
    simp only [sufWins, winF, hO]
    rcases OComp.run (logO (F.eval k)) (A.comp ω) [] with ⟨_ | ct, L⟩
    · simp
    · simp [and_comm]
  have hideal : prob (fun w => prfOut (randFn D R) (macRed A) w = true) ≤
      1 / (Fintype.card R : ℝ) := by
    have : (fun w : (macRed A).Ω × (randFn D R).K => prfOut (randFn D R) (macRed A) w = true) =
        fun w => winF w.2 (A.comp w.1) := by
      funext w; apply propext; exact macRed_run A w.1 w.2
    rw [this]
    exact prob_prod_le (fun ω f => winF f (A.comp ω)) _ (by positivity)
      (fun ω => winF_prob (A.comp ω))
  rw [hreal]
  unfold advPRF
  have := le_abs_self (prob (fun w => prfOut F (macRed A) w = true) -
    prob (fun w => prfOut (randFn D R) (macRed A) w = true))
  linarith

end

end CitySE

namespace CitySE

open CityEtM

/-- generic oracle: the `i`-th answered query (i < n) uses pad `p i`. -/
def genO {Q A V : Type} (n : ℕ) (ans : Fin n → Q → V → A) (ovf : A) (p : Fin n → V) :
    ℕ → Q → A × ℕ :=
  fun i q => if h : i < n then (ans ⟨i, h⟩ q (p ⟨i, h⟩), i + 1) else (ovf, i)

lemma genO_indep {Q A V β : Type} (n : ℕ) (ans : Fin n → Q → V → A) (ovf : A) :
    ∀ (c : OComp Q A β) (s : ℕ) (p p' : Fin n → V), (∀ t : Fin n, s ≤ t.val → p t = p' t) →
      (c.run (genO n ans ovf p) s).1 = (c.run (genO n ans ovf p') s).1
  | .ret a, s, p, p', _ => rfl
  | .query q k, s, p, p', h => by
    simp only [OComp.run, genO]
    by_cases hs : s < n
    · simp only [hs, dite_true]
      rw [h ⟨s, hs⟩ le_rfl]
      exact genO_indep n ans ovf (k _) (s + 1) p p'
        (fun t ht => h t (by omega))
    · simp only [hs, dite_false]
      exact genO_indep n ans ovf (k _) s p p' h

lemma genO_bij {Q A V β : Type} [DecidableEq V] (n : ℕ) (ans : Fin n → Q → V → A) (ovf : A)
    (τ : Fin n → Q → V ≃ V) :
    ∀ (c : OComp Q A β) (s : ℕ), ∃ Ψ : (Fin n → V) → (Fin n → V), Function.Injective Ψ ∧
      (∀ p (t : Fin n), t.val < s → Ψ p t = p t) ∧
      ∀ p, (c.run (genO n (fun i q v => ans i q (τ i q v)) ovf p) s).1 =
        (c.run (genO n ans ovf (Ψ p)) s).1
  | .ret a, s => ⟨id, Function.injective_id, fun _ _ _ => rfl, fun _ => rfl⟩
  | .query q k, s => by
    by_cases hs : s < n
    · set sF : Fin n := ⟨s, hs⟩
      have ih := fun a => genO_bij n ans ovf τ (k a) (s + 1)
      choose Ψa hinj hfix hrun using ih
      let a : (Fin n → V) → A := fun p => ans sF q (τ sF q (p sF))
      let Ψ : (Fin n → V) → (Fin n → V) := fun p =>
        Function.update (Ψa (a p) p) sF (τ sF q (p sF))
      refine ⟨Ψ, ?_, ?_, ?_⟩
      · intro p p' hpp
        have hs1 : τ sF q (p sF) = τ sF q (p' sF) := by
          have := congrFun hpp sF; simpa [Ψ] using this
        have hs2 : p sF = p' sF := (τ sF q).injective hs1
        have ha : a p = a p' := by simp only [a]; rw [hs2]
        apply hinj (a p)
        funext t
        by_cases ht : t = sF
        · subst ht
          rw [hfix _ p sF (by simp [sF]), hfix _ p' sF (by simp [sF]), hs2]
        · have := congrFun hpp t
          simp only [Ψ, Function.update_of_ne ht] at this
          rw [this, ← ha]
      · intro p t ht
        have hne : t ≠ sF := by intro h; subst h; simp [sF] at ht
        simp only [Ψ, Function.update_of_ne hne]
        exact hfix _ p t (by omega)
      · intro p
        simp only [OComp.run, genO, hs, dite_true]
        have hΨs : Ψ p sF = τ sF q (p sF) := by simp [Ψ]
        rw [hΨs]
        change (OComp.run (genO n (fun i q v => ans i q (τ i q v)) ovf p) (k (a p)) (s + 1)).1 =
          (OComp.run (genO n ans ovf (Ψ p)) (k (a p)) (s + 1)).1
        rw [hrun (a p) p]
        apply genO_indep
        intro t ht
        have hne : t ≠ sF := by intro h; subst h; simp [sF] at ht
        simp [Ψ, Function.update_of_ne hne]
    · obtain ⟨Ψ, h1, h2, h3⟩ := genO_bij n ans ovf τ (k ovf) s
      refine ⟨Ψ, h1, h2, fun p => ?_⟩
      simp only [OComp.run, genO, hs, dite_false]
      exact h3 p

lemma genO_card {Q A V : Type} [DecidableEq V] [Fintype V] (n : ℕ) (ans : Fin n → Q → V → A)
    (ovf : A) (τ : Fin n → Q → V ≃ V) (c : OComp Q A Bool) :
    (Finset.univ.filter (fun p : Fin n → V =>
        (c.run (genO n (fun i q v => ans i q (τ i q v)) ovf p) 0).1 = true)).card =
      (Finset.univ.filter (fun p : Fin n → V => (c.run (genO n ans ovf p) 0).1 = true)).card := by
  obtain ⟨Ψ, hinj, -, hrun⟩ := genO_bij n ans ovf τ c 0
  have hbij : Function.Bijective Ψ := (Finite.injective_iff_bijective).1 hinj
  let e := Equiv.ofBijective Ψ hbij
  simp only [hrun]
  exact Finset.card_equiv e (fun p => by simp [e])

end CitySE

namespace CitySE

open CityEtM

/-- stateless oracle of a function. -/
def fO {D R : Type} (f : D → R) : Unit → D → R × Unit := fun _ x => (f x, ())

lemma run_queryAll {D R : Type} (f : D → R) :
    ∀ (n : ℕ) (xs : Fin n → D), (queryAll n xs).run (fO f) () = (fun j => f (xs j), ())
  | 0, xs => by simp only [queryAll, OComp.run]; congr 1; funext j; exact j.elim0
  | n + 1, xs => by
    simp only [queryAll, OComp.run, fO]
    rw [run_bindC]
    simp only [show (queryAll n (Fin.tail xs)).run (fO f) () = (fun j => f (Fin.tail xs j), ())
      from run_queryAll f n (Fin.tail xs), OComp.run]
    congr 1
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp [Fin.tail]

section
variable (N ℓ qE : ℕ) [NeZero N] {R : Type} [AddCommGroup R] [DecidableEq R]

lemma run_ctrSim (F : PRF (ZMod N) R) (k : F.K) (r : Fin qE → ZMod N) (b : Bool) :
    ∀ (c : OComp ((Fin ℓ → R) × (Fin ℓ → R)) (Option (ZMod N × (Fin ℓ → R))) Bool) (i : ℕ),
      (c.run (cpaO (ctr N ℓ F) qE k r b) i).1 = ((ctrSim N ℓ qE r b c i).run (fO (F.eval k)) ()).1
  | .ret a, i => rfl
  | .query mm k', i => by
    simp only [ctrSim, OComp.run]
    by_cases h : i < qE
    · simp only [h, dite_true]
      rw [run_bindC, run_queryAll]
      have e1 : cpaO (ctr N ℓ F) qE k r b i mm =
          (some (r ⟨i, h⟩, fun j => (if b then mm.2 else mm.1) j +
            F.eval k (r ⟨i, h⟩ + ((j : ℕ) : ZMod N))), i + 1) := by
        simp [cpaO, h]
      rw [e1]
      exact run_ctrSim F k r b _ _
    · simp only [h, dite_false]
      have e1 : cpaO (ctr N ℓ F) qE k r b i mm = (none, i) := by simp [cpaO, h]
      rw [e1]
      exact run_ctrSim F k r b _ _

/-- the CPA success probability equals the PRF-distinguisher output probability. -/
lemma ctr_prob_eq [Fintype R] (F : PRF (ZMod N) R)
    (A : OAdv ((Fin ℓ → R) × (Fin ℓ → R)) (Option (ZMod N × (Fin ℓ → R))) Bool) (b : Bool) :
    prob (fun w => cpaOut (ctr N ℓ F) qE A b w = true) =
      prob (fun w => prfOut F (ctrRed N ℓ qE A b) w = true) := by
  let eq : A.Ω × F.K × (Fin qE → ZMod N) ≃ (A.Ω × (Fin qE → ZMod N)) × F.K :=
    { toFun := fun w => ((w.1, w.2.2), w.2.1)
      invFun := fun w => (w.1.1, w.2, w.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine Eq.trans ?_ (prob_equiv eq (fun w => prfOut F (ctrRed N ℓ qE A b) w = true))
  unfold prob
  congr 4
  funext w
  obtain ⟨ω, k, r⟩ := w
  exact congrArg (fun x => x = true) (run_ctrSim N ℓ qE F k r b (A.comp ω) 0)

end

end CitySE

namespace CitySE

open CityEtM

lemma prob_split {Ω : Type*} [Fintype Ω] (E G : Ω → Prop) :
    prob E = prob (fun w => E w ∧ G w) + prob (fun w => E w ∧ ¬ G w) := by
  classical
  rw [prob_eq_card, prob_eq_card, prob_eq_card, ← add_div]
  congr 1
  rw [← Finset.filter_filter, ← Finset.filter_filter]
  exact_mod_cast (Finset.card_filter_add_card_filter_not (p := G)).symm

section
variable (N ℓ qE : ℕ) [NeZero N] {R : Type} [AddCommGroup R] [Fintype R] [DecidableEq R]

/-- the pads read off a function at the counter intervals. -/
def padsHom (r : Fin qE → ZMod N) : (ZMod N → R) →+ (Fin qE → Fin ℓ → R) where
  toFun f i j := f (r i + ((j : ℕ) : ZMod N))
  map_zero' := rfl
  map_add' _ _ := rfl

/-- no two counter intervals overlap. -/
def goodR (r : Fin qE → ZMod N) : Prop :=
  ∀ i i' : Fin qE, ∀ a b : Fin ℓ, r i + ((a : ℕ) : ZMod N) = r i' + ((b : ℕ) : ZMod N) → i = i'

variable {N ℓ qE}

lemma padsHom_surj (hℓ : ℓ ≤ N) (r : Fin qE → ZMod N) (hr : goodR N ℓ qE r) :
    Function.Surjective (padsHom N ℓ qE (R := R) r) := by
  classical
  let ι : Fin qE × Fin ℓ → ZMod N := fun ij => r ij.1 + ((ij.2 : ℕ) : ZMod N)
  have hι : Function.Injective ι := by
    rintro ⟨i, a⟩ ⟨i', b⟩ h
    have hi : i = i' := hr i i' a b h
    subst hi
    simp only [ι, add_right_inj] at h
    have : (a : ℕ) = b := by
      have h' := (ZMod.natCast_eq_natCast_iff' (a : ℕ) b N).1 h
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'
    simp [Fin.ext this]
  intro p
  refine ⟨Function.extend ι (fun ij => p ij.1 ij.2) 0, ?_⟩
  funext i j
  exact hι.extend_apply (fun ij => p ij.1 ij.2) 0 (i, j)

lemma card_comp_surj {A B : Type*} [AddGroup A] [Fintype A] [AddGroup B] [Fintype B]
    [DecidableEq B] (π : A →+ B) (hπ : Function.Surjective π) (P : B → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun a => P (π a))).card =
      (Finset.univ.filter P).card * (Finset.univ.filter (fun a => π a = 0)).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := π) (t := Finset.univ.filter P)
    (fun a ha => by simp at ha ⊢; exact ha)]
  rw [Finset.card_eq_sum_ones (Finset.univ.filter P), Finset.sum_mul, one_mul]
  refine Finset.sum_congr rfl (fun b hb => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
  rw [Finset.filter_filter]
  have : (Finset.univ.filter (fun a => P (π a) ∧ π a = b)) = Finset.univ.filter (fun a => π a = b) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hb, h⟩⟩
  rw [this]
  exact AddMonoidHom.card_fiber_eq_of_mem_range π (hπ b) (hπ 0)

/-- raw-pad answer function. -/
def ansRaw (r : Fin qE → ZMod N) :
    Fin qE → ((Fin ℓ → R) × (Fin ℓ → R)) → (Fin ℓ → R) → Option (ZMod N × (Fin ℓ → R)) :=
  fun i _ v => some (r i, v)

/-- message shift. -/
def shiftE (b : Bool) : Fin qE → ((Fin ℓ → R) × (Fin ℓ → R)) → (Fin ℓ → R) ≃ (Fin ℓ → R) :=
  fun _ mm => Equiv.addLeft (if b then mm.2 else mm.1)

lemma cpaO_rand_eq (r : Fin qE → ZMod N) (b : Bool) (f : ZMod N → R) :
    cpaO (ctr N ℓ (randFn (ZMod N) R)) qE f r b =
      genO qE (fun i q v => ansRaw (N := N) r i q (shiftE b i q v)) none
        (padsHom N ℓ qE (R := R) r f) := by
  funext i mm
  simp only [cpaO, genO]
  by_cases h : i < qE
  · simp only [h, dite_true]; cases b <;> rfl
  · simp [h]

lemma ideal_card_eq (hℓ : ℓ ≤ N)
    (c : OComp ((Fin ℓ → R) × (Fin ℓ → R)) (Option (ZMod N × (Fin ℓ → R))) Bool)
    (r : Fin qE → ZMod N) (hr : goodR N ℓ qE r) (b : Bool) :
    (Finset.univ.filter (fun f : ZMod N → R =>
        (c.run (cpaO (ctr N ℓ (randFn (ZMod N) R)) qE f r b) 0).1 = true)).card =
      (Finset.univ.filter (fun p : Fin qE → Fin ℓ → R =>
        (c.run (genO qE (ansRaw (N := N) r) none p) 0).1 = true)).card *
      (Finset.univ.filter (fun f : ZMod N → R => padsHom N ℓ qE (R := R) r f = 0)).card := by
  classical
  simp only [cpaO_rand_eq]
  rw [card_comp_surj (padsHom N ℓ qE r) (padsHom_surj hℓ r hr)
    (fun p => (c.run (genO qE (fun i q v => ansRaw (N := N) r i q (shiftE b i q v)) none p) 0).1 = true)]
  rw [genO_card]

end

end CitySE

namespace CitySE

open CityEtM

lemma prob_union_finset {Ω ι : Type*} [Fintype Ω] (s : Finset ι) (E : ι → Ω → Prop) :
    prob (fun w => ∃ x ∈ s, E x w) ≤ ∑ x ∈ s, prob (E x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [prob_eq_card]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    calc prob (fun w => ∃ x ∈ insert a s, E x w) ≤ prob (fun w => E a w ∨ ∃ x ∈ s, E x w) :=
          prob_mono _ _ (fun w h => by
            obtain ⟨x, hx, hE⟩ := h
            rcases Finset.mem_insert.1 hx with rfl | hx
            · exact Or.inl hE
            · exact Or.inr ⟨x, hx, hE⟩)
      _ ≤ prob (E a) + prob (fun w => ∃ x ∈ s, E x w) := prob_or_le _ _
      _ ≤ prob (E a) + ∑ x ∈ s, prob (E x) := by linarith

lemma card_lt_pairs (n : ℕ) :
    2 * (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).card = n * (n - 1) := by
  classical
  have hsw : (Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1)).card =
      (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).card := by
    apply Finset.card_equiv (Equiv.prodComm _ _)
    intro p; simp
  have hunion : (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)) ∪
      (Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1)) =
      (Finset.univ : Finset (Fin n)).offDiag := by
    ext ⟨a, b⟩; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_offDiag, ne_eq]
    constructor
    · rintro (h | h) <;> exact fun e => by subst e; exact lt_irrefl _ h
    · intro h; rcases lt_or_gt_of_ne h with h | h
      · exact Or.inl h
      · exact Or.inr h
  have hdisj : Disjoint (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2))
      (Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1)) := by
    rw [Finset.disjoint_filter]; intro p _ h1 h2; exact lt_asymm h1 h2
  have := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, hsw] at this
  rw [Nat.mul_sub, mul_one]; omega

section
variable {N : ℕ} [NeZero N]

/-- the set of possible differences `b - a` with `a, b < ℓ`. -/
noncomputable def diffSet (N ℓ : ℕ) : Finset (ZMod N) :=
  (Finset.Ioo (-(ℓ : ℤ)) ℓ).image (fun d : ℤ => (d : ZMod N))

lemma diffSet_card (ℓ : ℕ) : (diffSet N ℓ).card ≤ 2 * ℓ - 1 := by
  unfold diffSet
  refine (Finset.card_image_le).trans ?_
  rw [Int.card_Ioo]; omega

lemma prob_diff_le {n : ℕ} (i i' : Fin n) (hii : i ≠ i') (S : Finset (ZMod N)) :
    prob (fun r : Fin n → ZMod N => r i - r i' ∈ S) ≤ (S.card : ℝ) / N := by
  classical
  let e := (Equiv.piSplitAt i (fun _ : Fin n => ZMod N)).trans (Equiv.prodComm _ _)
  have h1 : (fun r : Fin n → ZMod N => r i - r i' ∈ S) =
      fun r => (fun w : ({t // t ≠ i} → ZMod N) × ZMod N => w.2 - w.1 ⟨i', hii.symm⟩ ∈ S) (e r) := by
    funext r; simp [e, Equiv.piSplitAt]
  rw [h1, prob_equiv e (fun w : ({t // t ≠ i} → ZMod N) × ZMod N => w.2 - w.1 ⟨i', hii.symm⟩ ∈ S)]
  refine prob_prod_le (X := {t // t ≠ i} → ZMod N) (Y := ZMod N)
    (fun y x => x - y ⟨i', hii.symm⟩ ∈ S) _ (by positivity) ?_
  intro y
  rw [prob_eq_card]
  have : (Finset.univ.filter (fun x : ZMod N => x - y ⟨i', hii.symm⟩ ∈ S)).card = S.card := by
    apply Finset.card_bij (fun x _ => x - y ⟨i', hii.symm⟩)
    · intro x hx; simpa using hx
    · intro a _ b _ h; simpa using h
    · intro d hd; exact ⟨d + y ⟨i', hii.symm⟩, by simpa using hd, by simp⟩
  rw [this, ZMod.card]

lemma prob_bad_le (ℓ qE : ℕ) :
    prob (fun r : Fin qE → ZMod N => ¬ goodR N ℓ qE r) ≤
      ((qE * (qE - 1) * (2 * ℓ - 1) : ℕ) : ℝ) / (2 * N) := by
  classical
  let P := Finset.univ.filter (fun p : Fin qE × Fin qE => p.1 < p.2)
  have hsub : ∀ r : Fin qE → ZMod N, ¬ goodR N ℓ qE r →
      ∃ p ∈ P, r p.1 - r p.2 ∈ diffSet N ℓ := by
    intro r hr
    simp only [goodR, not_forall] at hr
    obtain ⟨i, i', a, b, hab, hne⟩ := hr
    have key : ∀ j j' : Fin qE, ∀ a b : Fin ℓ,
        r j + ((a : ℕ) : ZMod N) = r j' + ((b : ℕ) : ZMod N) → r j - r j' ∈ diffSet N ℓ := by
      intro j j' a b h
      refine Finset.mem_image.2 ⟨(b : ℤ) - a, ?_, ?_⟩
      · simp only [Finset.mem_Ioo]; constructor <;> omega
      · push_cast; rw [eq_sub_iff_add_eq]; linear_combination (-1 : ZMod N) * h
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨(i, i'), by simp [P, h], key i i' a b hab⟩
    · exact ⟨(i', i), by simp [P, h], key i' i b a hab.symm⟩
  calc prob (fun r : Fin qE → ZMod N => ¬ goodR N ℓ qE r)
      ≤ prob (fun r : Fin qE → ZMod N => ∃ p ∈ P, r p.1 - r p.2 ∈ diffSet N ℓ) :=
        prob_mono _ _ hsub
    _ ≤ ∑ p ∈ P, prob (fun r : Fin qE → ZMod N => r p.1 - r p.2 ∈ diffSet N ℓ) :=
        prob_union_finset P _
    _ ≤ ∑ _p ∈ P, ((2 * ℓ - 1 : ℕ) : ℝ) / N := by
        refine Finset.sum_le_sum (fun p hp => ?_)
        have hp' : p.1 ≠ p.2 := by
          simp only [P, Finset.mem_filter] at hp; exact ne_of_lt hp.2
        refine (prob_diff_le p.1 p.2 hp' _).trans ?_
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast diffSet_card ℓ
    _ = ((qE * (qE - 1) * (2 * ℓ - 1) : ℕ) : ℝ) / (2 * N) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have h2 := card_lt_pairs qE
        have hN : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
        have : ((qE * (qE - 1) * (2 * ℓ - 1) : ℕ) : ℝ) =
            2 * (P.card : ℝ) * ((2 * ℓ - 1 : ℕ) : ℝ) := by
          rw [← h2]; push_cast; ring
        rw [this]; field_simp

end

end CitySE

namespace CitySE

open CityEtM

lemma prob_fiber_eq {X Y : Type*} [Fintype X] [Fintype Y] (E E' : X → Y → Prop)
    [∀ x, DecidablePred (E x)] [∀ x, DecidablePred (E' x)]
    (h : ∀ x, (Finset.univ.filter (E x)).card = (Finset.univ.filter (E' x)).card) :
    prob (fun w : X × Y => E w.1 w.2) = prob (fun w : X × Y => E' w.1 w.2) := by
  classical
  rw [prob_eq_card, prob_eq_card]
  congr 2
  have hc : ∀ F : X → Y → Prop, ∀ [∀ x, DecidablePred (F x)],
      (Finset.univ.filter (fun w : X × Y => F w.1 w.2)).card =
        ∑ x : X, (Finset.univ.filter (F x)).card := by
    intro F _
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.card_filter]
  rw [hc E, hc E']
  exact_mod_cast Finset.sum_congr rfl (fun x _ => h x)

section
variable (N ℓ qE : ℕ) [NeZero N] {R : Type} [AddCommGroup R] [Fintype R] [DecidableEq R]

lemma ideal_gap (hℓ : ℓ ≤ N)
    (A : OAdv ((Fin ℓ → R) × (Fin ℓ → R)) (Option (ZMod N × (Fin ℓ → R))) Bool) :
    |prob (fun w => cpaOut (ctr N ℓ (randFn (ZMod N) R)) qE A false w = true) -
      prob (fun w => cpaOut (ctr N ℓ (randFn (ZMod N) R)) qE A true w = true)| ≤
      ((qE * (qE - 1) * (2 * ℓ - 1) : ℕ) : ℝ) / (2 * N) := by
  classical
  set bnd := ((qE * (qE - 1) * (2 * ℓ - 1) : ℕ) : ℝ) / (2 * N)
  let out : Bool → A.Ω × (ZMod N → R) × (Fin qE → ZMod N) → Prop := fun b w =>
    cpaOut (ctr N ℓ (randFn (ZMod N) R)) qE A b w = true
  let G : A.Ω × (ZMod N → R) × (Fin qE → ZMod N) → Prop := fun w => goodR N ℓ qE w.2.2
  have hbad : prob (fun w => ¬ G w) ≤ bnd := by
    have hb0 : 0 ≤ bnd := by positivity
    refine prob_prod_le (X := A.Ω) (Y := (ZMod N → R) × (Fin qE → ZMod N))
      (fun _ y => ¬ goodR N ℓ qE y.2) bnd hb0 (fun ω => ?_)
    exact prob_prod_le (X := ZMod N → R) (Y := Fin qE → ZMod N)
      (fun _ r => ¬ goodR N ℓ qE r) bnd hb0 (fun _ => prob_bad_le ℓ qE)
  let eq : (A.Ω × (Fin qE → ZMod N)) × (ZMod N → R) ≃ A.Ω × (ZMod N → R) × (Fin qE → ZMod N) :=
    { toFun := fun v => (v.1.1, v.2, v.1.2)
      invFun := fun w => ((w.1, w.2.2), w.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hX : prob (fun w => out false w ∧ G w) = prob (fun w => out true w ∧ G w) := by
    rw [← prob_equiv eq (fun w => out false w ∧ G w), ← prob_equiv eq (fun w => out true w ∧ G w)]
    refine prob_fiber_eq (fun x y => out false (eq (x, y)) ∧ G (eq (x, y)))
      (fun x y => out true (eq (x, y)) ∧ G (eq (x, y))) (fun x => ?_)
    obtain ⟨ω, r⟩ := x
    by_cases hr : goodR N ℓ qE r
    · have e : ∀ b, (Finset.univ.filter (fun y => out b (eq ((ω, r), y)) ∧ G (eq ((ω, r), y)))) =
          Finset.univ.filter (fun f : ZMod N → R =>
            ((A.comp ω).run (cpaO (ctr N ℓ (randFn (ZMod N) R)) qE f r b) 0).1 = true) := by
        intro b; ext f; simp [out, G, eq, hr, cpaOut]
      rw [e false, e true, ideal_card_eq hℓ _ r hr false, ideal_card_eq hℓ _ r hr true]
    · have e : ∀ b, (Finset.univ.filter (fun y => out b (eq ((ω, r), y)) ∧ G (eq ((ω, r), y)))) = ∅ := by
        intro b; ext f; simp [G, eq, hr]
      rw [e false, e true]
  have hY : ∀ b, 0 ≤ prob (fun w => out b w ∧ ¬ G w) ∧ prob (fun w => out b w ∧ ¬ G w) ≤ bnd :=
    fun b => ⟨prob_nonneg _, (prob_mono _ _ (fun w h => h.2)).trans hbad⟩
  have h0 := prob_split (out false) G
  have h1 := prob_split (out true) G
  change |prob (out false) - prob (out true)| ≤ bnd
  rw [h0, h1, hX, abs_le]
  obtain ⟨a0, a1⟩ := hY false
  obtain ⟨b0, b1⟩ := hY true
  constructor <;> linarith

theorem ctr_cpa' (hℓ : ℓ ≤ N) (F : PRF (ZMod N) R)
    (A : OAdv ((Fin ℓ → R) × (Fin ℓ → R)) (Option (ZMod N × (Fin ℓ → R))) Bool) :
    advCPA (ctr N ℓ F) qE A ≤
      advPRF F (ctrRed N ℓ qE A false) + advPRF F (ctrRed N ℓ qE A true) +
        ((qE * (qE - 1) * (2 * ℓ - 1) : ℕ) : ℝ) / (2 * N) := by
  have hg := ideal_gap N ℓ qE hℓ A
  have e0 : advPRF F (ctrRed N ℓ qE A false) =
      |prob (fun w => cpaOut (ctr N ℓ F) qE A false w = true) -
        prob (fun w => cpaOut (ctr N ℓ (randFn (ZMod N) R)) qE A false w = true)| := by
    unfold advPRF; rw [ctr_prob_eq, ctr_prob_eq]
  have e1 : advPRF F (ctrRed N ℓ qE A true) =
      |prob (fun w => cpaOut (ctr N ℓ F) qE A true w = true) -
        prob (fun w => cpaOut (ctr N ℓ (randFn (ZMod N) R)) qE A true w = true)| := by
    unfold advPRF; rw [ctr_prob_eq, ctr_prob_eq]
  unfold advCPA
  rw [e0, e1]
  set a := prob (fun w => cpaOut (ctr N ℓ F) qE A false w = true)
  set b := prob (fun w => cpaOut (ctr N ℓ F) qE A true w = true)
  set c := prob (fun w => cpaOut (ctr N ℓ (randFn (ZMod N) R)) qE A false w = true)
  set d := prob (fun w => cpaOut (ctr N ℓ (randFn (ZMod N) R)) qE A true w = true)
  rw [abs_le]
  constructor <;> linarith [le_abs_self (a - c), neg_abs_le (a - c), le_abs_self (b - d),
    neg_abs_le (b - d), le_abs_self (c - d), neg_abs_le (c - d)]

end

end CitySE

namespace CitySE

open CityEtM

theorem ae_from_prfs' (N ℓ qE qD : ℕ) [NeZero N] {R T : Type} [AddCommGroup R] [Fintype R]
    [DecidableEq R] [Fintype T] [DecidableEq T] (hℓ : ℓ ≤ N)
    (F : PRF (ZMod N) R) (G : PRF (ZMod N × (Fin ℓ → R)) T)
    (A : OAdv (((Fin ℓ → R) × (Fin ℓ → R)) ⊕ ((ZMod N × (Fin ℓ → R)) × T))
      (Option ((ZMod N × (Fin ℓ → R)) × T) ⊕ Option (Fin ℓ → R)) Bool) :
    advCCA (EtM (ctr N ℓ F) (prfMac G)) qE qD A ≤
      advPRF F (ctrRed N ℓ qE (cpaRed (ctr N ℓ F) (prfMac G)
          (cpaOfCca (EtM (ctr N ℓ F) (prfMac G)) A)) false) +
        advPRF F (ctrRed N ℓ qE (cpaRed (ctr N ℓ F) (prfMac G)
          (cpaOfCca (EtM (ctr N ℓ F) (prfMac G)) A)) true) +
        ((qE * (qE - 1) * (2 * ℓ - 1) : ℕ) : ℝ) / (2 * N) +
        2 * qD * (advPRF G (macRed (intRed (ctr N ℓ F) (prfMac G) qE qD
          (intOfCca (EtM (ctr N ℓ F) (prfMac G)) A))) + 1 / (Fintype.card T : ℝ)) := by
  have hSE : ∀ k m r, (ctr N ℓ F).dec k ((ctr N ℓ F).enc k m r) = some m := by
    intro k m r; simp
  have hMAC : ∀ kt c, (prfMac G).vrfy kt c ((prfMac G).tag kt c) = true := by
    intro kt c; simp
  have h1 := etm_cca (ctr N ℓ F) (prfMac G) qE qD hSE hMAC A
  have h2 := ctr_cpa' N ℓ qE hℓ F (cpaRed (ctr N ℓ F) (prfMac G)
    (cpaOfCca (EtM (ctr N ℓ F) (prfMac G)) A))
  have h3 := prf_mac' G (intRed (ctr N ℓ F) (prfMac G) qE qD
    (intOfCca (EtM (ctr N ℓ F) (prfMac G)) A))
  have hq : (0:ℝ) ≤ 2 * qD := by positivity
  have h4 := mul_le_mul_of_nonneg_left h3 hq
  linarith

end CitySE


open CitySE CityEtM in
theorem solution (N ℓ qE qD : ℕ) [NeZero N] {R T : Type} [AddCommGroup R] [Fintype R]
    [DecidableEq R] [Fintype T] [DecidableEq T] (hℓ : ℓ ≤ N)
    (F : PRF (ZMod N) R) (G : PRF (ZMod N × (Fin ℓ → R)) T)
    (A : OAdv (((Fin ℓ → R) × (Fin ℓ → R)) ⊕ ((ZMod N × (Fin ℓ → R)) × T))
      (Option ((ZMod N × (Fin ℓ → R)) × T) ⊕ Option (Fin ℓ → R)) Bool) :
    advCCA (EtM (ctr N ℓ F) (prfMac G)) qE qD A ≤
      advPRF F (ctrRed N ℓ qE (cpaRed (ctr N ℓ F) (prfMac G)
          (cpaOfCca (EtM (ctr N ℓ F) (prfMac G)) A)) false) +
        advPRF F (ctrRed N ℓ qE (cpaRed (ctr N ℓ F) (prfMac G)
          (cpaOfCca (EtM (ctr N ℓ F) (prfMac G)) A)) true) +
        ((qE * (qE - 1) * (2 * ℓ - 1) : ℕ) : ℝ) / (2 * N) +
        2 * qD * (advPRF G (macRed (intRed (ctr N ℓ F) (prfMac G) qE qD
          (intOfCca (EtM (ctr N ℓ F) (prfMac G)) A))) + 1 / (Fintype.card T : ℝ)) :=
  CitySE.ae_from_prfs' N ℓ qE qD hℓ F G A
