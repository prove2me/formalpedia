-- Prove2me | solution 1 for CityPSS.pss_tight
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:19:58.219503+00:00
-- url     : https://prove2.me/submissions/41f36a51-50b4-4136-9576-c362a4eaeb94

import Mathlib
import Definitions.hex_49.hex_03.Def_CityPSS

/-! ### from TightGen -/

namespace CityPSS
namespace PT

/-! Generic lazy-sampling layer: computations looking up a random (dependent) function. -/

inductive RC (P : Type) (V : P → Type) (α : Type) : Type
  | ret : α → RC P V α
  | look : (p : P) → (V p → RC P V α) → RC P V α

variable {P : Type} {V : P → Type}

def RC.bind {α β : Type} : RC P V α → (α → RC P V β) → RC P V β
  | .ret a, f => f a
  | .look p k, f => .look p (fun v => (k v).bind f)

def RC.eval {α : Type} (F : ∀ p, V p) : RC P V α → α
  | .ret a => a
  | .look p k => (k (F p)).eval F

abbrev Tab (P : Type) (V : P → Type) := ∀ p, Option (V p)

section
variable [DecidableEq P] [∀ p, Fintype (V p)]

noncomputable def RC.lz {α : Type} (φ : α → Tab P V → ℝ) : RC P V α → Tab P V → ℝ
  | .ret a, T => φ a T
  | .look p k, T =>
    match T p with
    | some v => (k v).lz φ T
    | none => (∑ v, (k v).lz φ (Function.update T p (some v))) / Fintype.card (V p)

omit [DecidableEq P] [∀ p, Fintype (V p)] in
@[simp] lemma eval_ret {α : Type} (F : ∀ p, V p) (a : α) : (RC.ret a : RC P V α).eval F = a := rfl

omit [DecidableEq P] [∀ p, Fintype (V p)] in
@[simp] lemma eval_look {α : Type} (F : ∀ p, V p) (p : P) (k : V p → RC P V α) :
    (RC.look p k).eval F = (k (F p)).eval F := rfl

omit [DecidableEq P] [∀ p, Fintype (V p)] in
lemma eval_bind {α β : Type} (F : ∀ p, V p) (c : RC P V α) (f : α → RC P V β) :
    (c.bind f).eval F = (f (c.eval F)).eval F := by
  induction c with
  | ret a => rfl
  | look p k ih => exact ih (F p)

@[simp] lemma lz_ret {α : Type} (φ : α → Tab P V → ℝ) (a : α) (T : Tab P V) :
    (RC.ret a : RC P V α).lz φ T = φ a T := rfl

lemma lz_some {α : Type} (φ : α → Tab P V → ℝ) (p : P) (k : V p → RC P V α) (T : Tab P V)
    (v : V p) (h : T p = some v) : (RC.look p k).lz φ T = (k v).lz φ T := by
  simp only [RC.lz, h]

lemma lz_none {α : Type} (φ : α → Tab P V → ℝ) (p : P) (k : V p → RC P V α) (T : Tab P V)
    (h : T p = none) : (RC.look p k).lz φ T =
      (∑ v, (k v).lz φ (Function.update T p (some v))) / Fintype.card (V p) := by
  simp only [RC.lz, h]

lemma lz_bind {α β : Type} (c : RC P V α) (f : α → RC P V β) (φ : β → Tab P V → ℝ) :
    ∀ T, (c.bind f).lz φ T = c.lz (fun a T' => (f a).lz φ T') T := by
  induction c with
  | ret a => intro T; rfl
  | look p k ih =>
    intro T
    cases h : T p with
    | some v => rw [lz_some _ _ _ _ v h]; exact (lz_some _ _ _ _ v h).trans (ih v T)
    | none =>
      rw [lz_none _ _ _ _ h]
      exact (lz_none _ _ _ _ h).trans (by simp only [ih])

lemma avg_mem01 {ι : Type} [Fintype ι] (X : ι → ℝ) (h : ∀ i, 0 ≤ X i ∧ X i ≤ 1) :
    0 ≤ (∑ i, X i) / Fintype.card ι ∧ (∑ i, X i) / Fintype.card ι ≤ 1 := by
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun i _ => (h i).1) (Nat.cast_nonneg _)
  · rcases (Fintype.card ι).eq_zero_or_pos with h0 | h0
    · simp [h0]
    · rw [div_le_one (by exact_mod_cast h0)]
      calc (∑ i, X i) ≤ ∑ _i : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ => (h i).2
        _ = Fintype.card ι := by simp

lemma lz_mem01 {α : Type} (φ : α → Tab P V → ℝ) (hφ : ∀ a T, 0 ≤ φ a T ∧ φ a T ≤ 1)
    (c : RC P V α) : ∀ T, 0 ≤ c.lz φ T ∧ c.lz φ T ≤ 1 := by
  induction c with
  | ret a => intro T; exact hφ a T
  | look p k ih =>
    intro T
    cases h : T p with
    | some v => rw [lz_some _ _ _ _ v h]; exact ih v T
    | none => rw [lz_none _ _ _ _ h]; exact avg_mem01 _ (fun v => ih v _)

/-- Coins consistent with a table. -/
def consS [∀ p, DecidableEq (V p)] (T : Tab P V) (p : P) : Finset (V p) :=
  match T p with
  | some v => {v}
  | none => Finset.univ

variable [Fintype P]

lemma eager_lazy_aux [∀ p, DecidableEq (V p)] {α : Type} (φ : α → ℝ) (c : RC P V α) :
    ∀ T : Tab P V, ∑ F ∈ Fintype.piFinset (consS T), φ (c.eval F) =
      ((Fintype.piFinset (consS T)).card : ℝ) * c.lz (fun a _ => φ a) T := by
  classical
  induction c with
  | ret a => intro T; simp [Finset.sum_const, nsmul_eq_mul]
  | look p k ih =>
    intro T
    cases h : T p with
    | some v =>
      rw [lz_some _ _ _ _ v h, ← ih v T]
      apply Finset.sum_congr rfl
      intro F hF
      rw [Fintype.mem_piFinset] at hF
      have := hF p
      simp only [consS, h, Finset.mem_singleton] at this
      simp [this]
    | none =>
      rw [lz_none _ _ _ _ h]
      simp only [eval_look]
      rw [← Finset.sum_fiberwise (Fintype.piFinset (consS T)) (fun F => F p)]
      have key : ∀ v : V p, (Fintype.piFinset (consS T)).filter (fun F => F p = v) =
          Fintype.piFinset (consS (Function.update T p (some v))) := by
        intro v
        ext F
        simp only [Finset.mem_filter, Fintype.mem_piFinset]
        constructor
        · rintro ⟨_, hv⟩ q
          by_cases hq : q = p
          · subst hq; simp [consS, hv]
          · simp only [consS, Function.update_of_ne hq]
            have := ‹∀ a, F a ∈ consS T a› q
            simpa [consS] using this
        · intro hF
          refine ⟨fun q => ?_, ?_⟩
          · by_cases hq : q = p
            · subst hq; simp [consS, h]
            · have := hF q
              simpa [consS, Function.update_of_ne hq] using this
          · have := hF p
            simpa [consS] using this
      have hcard : ∀ v : V p, ((Fintype.piFinset (consS T)).card : ℝ) =
          Fintype.card (V p) * (Fintype.piFinset (consS (Function.update T p (some v)))).card := by
        intro v
        simp only [Fintype.card_piFinset]
        push_cast
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p),
          ← Finset.mul_prod_erase Finset.univ (fun q => ((consS (Function.update T p (some v)) q).card : ℝ))
            (Finset.mem_univ p)]
        have h1 : (consS T p).card = Fintype.card (V p) := by simp [consS, h]
        have h2 : (consS (Function.update T p (some v)) p).card = 1 := by simp [consS]
        rw [h1, h2, Nat.cast_one, one_mul]
        congr 1
        apply Finset.prod_congr rfl
        intro q hq
        have hq' : q ≠ p := Finset.ne_of_mem_erase hq
        simp [consS, Function.update_of_ne hq']
      have hsum : ∀ v : V p, ∑ F ∈ (Fintype.piFinset (consS T)).filter (fun F => F p = v),
          φ ((k (F p)).eval F) = ∑ F ∈ Fintype.piFinset (consS (Function.update T p (some v))),
          φ ((k v).eval F) := by
        intro v
        rw [key v]
        apply Finset.sum_congr rfl
        intro F hF
        rw [Fintype.mem_piFinset] at hF
        have := hF p
        simp [consS] at this
        rw [this]
      simp only [hsum, ih]
      rcases (Fintype.card (V p)).eq_zero_or_pos with h0 | h0
      · have : IsEmpty (V p) := Fintype.card_eq_zero_iff.mp h0
        simp
      · have h0' : (Fintype.card (V p) : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
        rw [Finset.sum_div, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v _
        rw [hcard v]
        field_simp

/-- Eager sampling of a uniform function equals lazy sampling. -/
lemma eager_lazy {α : Type} (φ : α → ℝ) (c : RC P V α) :
    ∑ F : (∀ p, V p), φ (c.eval F) =
      (Fintype.card (∀ p, V p) : ℝ) * c.lz (fun a _ => φ a) (fun _ => none) := by
  classical
  have h := eager_lazy_aux (P := P) (V := V) φ c (fun _ => none)
  have hS : Fintype.piFinset (consS (fun _ => none : Tab P V)) = Finset.univ := by
    ext F; simp [consS]
  rw [hS, Finset.card_univ] at h
  exact h

end

/-! Running an oracle computation against an oracle implemented by lookups. -/

def runRC {Q R S α : Type} (O : S → Q → RC P V (R × S)) : OComp Q R α → S → RC P V (α × S)
  | .ret a, s => .ret (a, s)
  | .query q k, s => (O s q).bind (fun rs => runRC O (k rs.1) rs.2)

lemma eval_runRC {Q R S α : Type} (O : S → Q → RC P V (R × S)) (F : ∀ p, V p)
    (c : OComp Q R α) : ∀ s, (runRC O c s).eval F = c.run (fun s q => (O s q).eval F) s := by
  induction c with
  | ret a => intro s; rfl
  | query q k ih =>
    intro s
    simp only [runRC, eval_bind, OComp.run]
    exact ih _ _

lemma lz_runRC_query [DecidableEq P] [∀ p, Fintype (V p)] {Q R S α : Type}
    (O : S → Q → RC P V (R × S)) (φ : α × S → Tab P V → ℝ) (q : Q) (k : R → OComp Q R α)
    (s : S) (T : Tab P V) :
    (runRC O (.query q k) s).lz φ T =
      (O s q).lz (fun rs T' => (runRC O (k rs.1) rs.2).lz φ T') T := by
  simp only [runRC]
  exact lz_bind _ _ _ T

end PT
end CityPSS

/-! ### from TightDefs -/

namespace CityPSS
namespace PT

set_option linter.unusedSectionVars false

abbrev PR (M Rs W : Type) (qS : ℕ) := (M × Rs) ⊕ W ⊕ Fin qS

abbrev VR (M Rs W Γ : Type) (qS : ℕ) : PR M Rs W qS → Type
  | .inl _ => W
  | .inr (.inl _) => Rs × Γ
  | .inr (.inr _) => Rs

instance instVR {M Rs W Γ : Type} [Fintype Rs] [Fintype W] [Fintype Γ] {qS : ℕ} :
    ∀ p, Fintype (VR M Rs W Γ qS p)
  | .inl _ => inferInstanceAs (Fintype W)
  | .inr (.inl _) => inferInstanceAs (Fintype (Rs × Γ))
  | .inr (.inr _) => inferInstanceAs (Fintype Rs)

abbrev PS (M Rs W : Type) (qS : ℕ) := (M × Rs) ⊕ Fin qS ⊕ W ⊕ Fin qS

abbrev VS (G M Rs W Γ : Type) (qS : ℕ) : PS M Rs W qS → Type
  | .inl _ => G
  | .inr (.inl _) => G
  | .inr (.inr (.inl _)) => Rs × Γ
  | .inr (.inr (.inr _)) => Rs

instance instVS {G M Rs W Γ : Type} [Fintype G] [Fintype Rs] [Fintype W] [Fintype Γ] {qS : ℕ} :
    ∀ p, Fintype (VS G M Rs W Γ qS p)
  | .inl _ => inferInstanceAs (Fintype G)
  | .inr (.inl _) => inferInstanceAs (Fintype G)
  | .inr (.inr (.inl _)) => inferInstanceAs (Fintype (Rs × Γ))
  | .inr (.inr (.inr _)) => inferInstanceAs (Fintype Rs)

def ind (b : Bool) : ℝ := if b then 1 else 0

lemma ind_mem01 (b : Bool) : 0 ≤ ind b ∧ ind b ≤ 1 := by
  cases b <;> simp [ind]

section
variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {M Rs W Γ : Type}
  [Fintype M] [DecidableEq M] [Fintype Rs] [DecidableEq Rs] [AddCommGroup Rs] [Fintype W]
  [DecidableEq W] [Fintype Γ] [DecidableEq Γ] [Nonempty Γ]

/-! ### Real game as a lookup computation -/

def OR (f : G ≃* G) (enc : G ≃ W × Rs × Γ) (qH qS : ℕ) :
    List M × ℕ → PSSQ M Rs W →
      RC (PR M Rs W qS) (VR M Rs W Γ qS) (PSSR G Rs W Γ × (List M × ℕ))
  | (L, n), .inl p =>
    if n < qH then
      .look (.inl p) (fun (w : W) =>
        .look (.inr (.inl w)) (fun _ => .ret (some (.inl w), (L, n + 1))))
    else .ret (none, (L, n))
  | (L, n), .inr (.inl w) =>
    if n < qH then
      .look (.inr (.inl w)) (fun (a : Rs × Γ) => .ret (some (.inr (.inl a)), (L, n + 1)))
    else .ret (none, (L, n))
  | (L, n), .inr (.inr m) =>
    if hL : L.length < qS then
      .look (.inr (.inr ⟨L.length, hL⟩)) (fun (r : Rs) =>
        .look (.inl (m, r)) (fun (w : W) =>
          .look (.inr (.inl w)) (fun (a : Rs × Γ) =>
            .ret (some (.inr (.inr (f.symm (enc.symm (w, a.1 + r, a.2))))), (L ++ [m], n)))))
    else .ret (none, (L, n))

def ofR {qS : ℕ} (h : M × Rs → W) (g : W → Rs × Γ) (ρ : Fin qS → Rs) :
    ∀ p, VR M Rs W Γ qS p
  | .inl p => h p
  | .inr (.inl w) => g w
  | .inr (.inr j) => ρ j

def eR (M Rs W Γ : Type) (qS : ℕ) :
    (∀ p, VR M Rs W Γ qS p) ≃ (M × Rs → W) × (W → Rs × Γ) × (Fin qS → Rs) where
  toFun F := (fun p => F (.inl p), fun w => F (.inr (.inl w)), fun j => F (.inr (.inr j)))
  invFun t := ofR t.1 t.2.1 t.2.2
  left_inv F := by funext p; rcases p with p | w | j <;> rfl
  right_inv t := rfl

lemma eval_OR (f : G ≃* G) (enc : G ≃ W × Rs × Γ) (qH qS : ℕ) (h : M × Rs → W)
    (g : W → Rs × Γ) (ρ : Fin qS → Rs) (s : List M × ℕ) (q : PSSQ M Rs W) :
    (OR f enc qH qS s q).eval (ofR h g ρ) = pssO f enc qH qS h g ρ s q := by
  obtain ⟨L, n⟩ := s
  rcases q with p | w | m
  · simp only [OR, pssO]; split_ifs <;> rfl
  · simp only [OR, pssO]; split_ifs <;> rfl
  · simp only [OR, pssO]; split_ifs <;> rfl

def finR (f : G ≃* G) (enc : G ≃ W × Rs × Γ) {qS : ℕ} :
    (M × G) × (List M × ℕ) → RC (PR M Rs W qS) (VR M Rs W Γ qS) Bool
  | ((m, σ), (L, _)) =>
    .look (.inr (.inl (enc (f σ)).1)) (fun (a : Rs × Γ) =>
      .look (.inl (m, (enc (f σ)).2.1 - a.1)) (fun (w' : W) =>
        .ret (decide (w' = (enc (f σ)).1 ∧ a.2 = (enc (f σ)).2.2 ∧ m ∉ L))))

def gameR (f : G ≃* G) (enc : G ≃ W × Rs × Γ) (qH qS : ℕ)
    (A : OAdv (PSSQ M Rs W) (PSSR G Rs W Γ) (M × G)) (ω : A.Ω) :
    RC (PR M Rs W qS) (VR M Rs W Γ qS) Bool :=
  (runRC (OR f enc qH qS) (A.comp ω) ([], 0)).bind (finR f enc)

lemma eval_gameR (f : G ≃* G) (enc : G ≃ W × Rs × Γ) (qH qS : ℕ)
    (A : OAdv (PSSQ M Rs W) (PSSR G Rs W Γ) (M × G)) (ω : A.Ω) (h : M × Rs → W)
    (g : W → Rs × Γ) (ρ : Fin qS → Rs) :
    (gameR f enc qH qS A ω).eval (ofR h g ρ) = true ↔ pssWins f enc qH qS A (ω, h, g, ρ) := by
  unfold gameR
  rw [eval_bind, eval_runRC]
  have hO : (fun s q => (OR f enc qH qS s q).eval (ofR h g ρ)) = pssO f enc qH qS h g ρ := by
    funext s q; exact eval_OR f enc qH qS h g ρ s q
  rw [hO]
  unfold pssWins pssVerify
  generalize (A.comp ω).run (pssO f enc qH qS h g ρ) ([], 0) = out
  obtain ⟨⟨m, σ⟩, L, n⟩ := out
  show decide (h (m, (enc (f σ)).2.1 - (g (enc (f σ)).1).1) = (enc (f σ)).1 ∧
    (g (enc (f σ)).1).2 = (enc (f σ)).2.2 ∧ m ∉ L) = true ↔
      (h (m, (enc (f σ)).2.1 - (g (enc (f σ)).1).1) = (enc (f σ)).1 ∧
        (g (enc (f σ)).1).2 = (enc (f σ)).2.2) ∧ m ∉ L
  rw [decide_eq_true_iff, and_assoc]

/-! ### Simulated game as a lookup computation -/

def OS (f : G ≃* G) (enc : G ≃ W × Rs × Γ) (qH qS : ℕ) (y : G) :
    PSSSt M Rs W Γ G → PSSQ M Rs W →
      RC (PS M Rs W qS) (VS G M Rs W Γ qS) (PSSR G Rs W Γ × PSSSt M Rs W Γ G)
  | st, .inl p =>
    if st.2.2.2 < qH then
      .look (.inl p) (fun (x : G) =>
        .ret (some (.inl (pssSimH f enc y (fun _ => x) st p).1),
          ((pssSimH f enc y (fun _ => x) st p).2.1, (pssSimH f enc y (fun _ => x) st p).2.2.1,
            (pssSimH f enc y (fun _ => x) st p).2.2.2.1,
            (pssSimH f enc y (fun _ => x) st p).2.2.2.2 + 1)))
    else .ret (none, st)
  | st, .inr (.inl w) =>
    if st.2.2.2 < qH then
      .look (.inr (.inr (.inl w))) (fun (a : Rs × Γ) =>
        .ret (some (.inr (.inl (pssSimG (fun _ => a) st w).1)),
          ((pssSimG (fun _ => a) st w).2.1, (pssSimG (fun _ => a) st w).2.2.1,
            (pssSimG (fun _ => a) st w).2.2.2.1, (pssSimG (fun _ => a) st w).2.2.2.2 + 1)))
    else .ret (none, st)
  | st, .inr (.inr m) =>
    if hL : st.2.2.1.length < qS then
      .look (.inr (.inr (.inr ⟨st.2.2.1.length, hL⟩))) (fun (r : Rs) =>
        .look (.inr (.inl ⟨st.2.2.1.length, hL⟩)) (fun (x : G) =>
          .ret (some (.inr (.inr (pssSimSign f enc x st m r).1)), (pssSimSign f enc x st m r).2)))
    else .ret (none, st)

def ofS {qS : ℕ} (u : M × Rs → G) (v : Fin qS → G) (g0 : W → Rs × Γ) (ρ : Fin qS → Rs) :
    ∀ p, VS G M Rs W Γ qS p
  | .inl p => u p
  | .inr (.inl j) => v j
  | .inr (.inr (.inl w)) => g0 w
  | .inr (.inr (.inr j)) => ρ j

def eS (G M Rs W Γ : Type) (qS : ℕ) :
    (∀ p, VS G M Rs W Γ qS p) ≃ (M × Rs → G) × (Fin qS → G) × (W → Rs × Γ) × (Fin qS → Rs) where
  toFun F := (fun p => F (.inl p), fun j => F (.inr (.inl j)), fun w => F (.inr (.inr (.inl w))),
    fun j => F (.inr (.inr (.inr j))))
  invFun t := ofS t.1 t.2.1 t.2.2.1 t.2.2.2
  left_inv F := by funext p; rcases p with p | j | w | j <;> rfl
  right_inv t := rfl

lemma eval_OS (f : G ≃* G) (enc : G ≃ W × Rs × Γ) (qH qS : ℕ) (y : G) (u : M × Rs → G)
    (v : Fin qS → G) (g0 : W → Rs × Γ) (ρ : Fin qS → Rs) (st : PSSSt M Rs W Γ G)
    (q : PSSQ M Rs W) :
    (OS f enc qH qS y st q).eval (ofS u v g0 ρ) = pssSimO f enc qH qS y u v g0 ρ st q := by
  rcases q with p | w | m
  · simp only [OS, pssSimO]; split_ifs <;> rfl
  · simp only [OS, pssSimO]; split_ifs <;> rfl
  · simp only [OS, pssSimO]; split_ifs <;> rfl

def simOut (f : G ≃* G) (enc : G ≃ W × Rs × Γ) (y : G) (u : M × Rs → G) (g0 : W → Rs × Γ)
    (o : M × G) (st : PSSSt M Rs W Γ G) : G :=
  let z := enc (f o.2)
  let gr := pssSimG g0 st z.1
  let r := z.2.1 - gr.1.1
  let hr := pssSimH f enc y u gr.2 (o.1, r)
  match lk hr.2.1 (o.1, r) with
  | some v => o.2 * v.2.1⁻¹
  | none => 1

def finS (f : G ≃* G) (enc : G ≃ W × Rs × Γ) {qS : ℕ} (y x0 : G) :
    (M × G) × PSSSt M Rs W Γ G → RC (PS M Rs W qS) (VS G M Rs W Γ qS) Bool
  | (o, st) =>
    .look (.inr (.inr (.inl (enc (f o.2)).1))) (fun (a : Rs × Γ) =>
      .look (.inl (o.1, (enc (f o.2)).2.1 - (pssSimG (fun _ => a) st (enc (f o.2)).1).1.1))
        (fun (x : G) => .ret (decide (simOut f enc y (fun _ => x) (fun _ => a) o st = x0))))

def gameS (f : G ≃* G) (enc : G ≃ W × Rs × Γ) (qH qS : ℕ)
    (A : OAdv (PSSQ M Rs W) (PSSR G Rs W Γ) (M × G)) (ω : A.Ω) (x0 : G) :
    RC (PS M Rs W qS) (VS G M Rs W Γ qS) Bool :=
  (runRC (OS f enc qH qS (f x0)) (A.comp ω) ([], [], [], 0)).bind (finS f enc (f x0) x0)

lemma eval_gameS (f : G ≃* G) (enc : G ≃ W × Rs × Γ) (qH qS : ℕ)
    (A : OAdv (PSSQ M Rs W) (PSSR G Rs W Γ) (M × G)) (ω : A.Ω) (x0 : G) (u : M × Rs → G)
    (v : Fin qS → G) (g0 : W → Rs × Γ) (ρ : Fin qS → Rs) :
    (gameS f enc qH qS A ω x0).eval (ofS u v g0 ρ) =
      decide ((pssRed f enc qH qS A).run (ω, u, v, g0, ρ) (f x0) = x0) := by
  unfold gameS
  rw [eval_bind, eval_runRC]
  have hO : (fun s q => (OS f enc qH qS (f x0) s q).eval (ofS u v g0 ρ)) =
      pssSimO f enc qH qS (f x0) u v g0 ρ := by
    funext s q; exact eval_OS f enc qH qS (f x0) u v g0 ρ s q
  rw [hO]
  rfl

end

end PT
end CityPSS

/-! ### from TightAux -/

namespace CityPSS
namespace PT

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! ### Association lists -/

section lk
variable {K V : Type} [DecidableEq K]

@[simp] lemma lk_nil (k : K) : lk ([] : List (K × V)) k = none := rfl

lemma lk_cons (a : K × V) (T : List (K × V)) (k : K) :
    lk (a :: T) k = if a.1 = k then some a.2 else lk T k := by
  unfold lk
  by_cases h : a.1 = k <;> simp [List.find?_cons, h]

lemma lk_append_some {T : List (K × V)} {k : K} {v : V} (T' : List (K × V))
    (h : lk T k = some v) : lk (T ++ T') k = some v := by
  induction T with
  | nil => simp at h
  | cons a T ih =>
    rw [List.cons_append, lk_cons]
    rw [lk_cons] at h
    split_ifs at h ⊢ with h1
    · exact h
    · exact ih h

lemma lk_snoc_self {T : List (K × V)} {k : K} (v : V) (h : lk T k = none) :
    lk (T ++ [(k, v)]) k = some v := by
  induction T with
  | nil => simp [lk_cons]
  | cons a T ih =>
    rw [List.cons_append, lk_cons]
    rw [lk_cons] at h
    split_ifs at h ⊢ with h1
    · exact ih h

lemma lk_snoc_ne {T : List (K × V)} {k k' : K} (v : V) (h : k' ≠ k) :
    lk (T ++ [(k, v)]) k' = lk T k' := by
  induction T with
  | nil => simp [lk_cons, Ne.symm h]
  | cons a T ih =>
    rw [List.cons_append, lk_cons, lk_cons, ih]

lemma lk_snoc_of_ne_none {T : List (K × V)} {k k' : K} (v : V) (h : lk T k' ≠ none) :
    lk (T ++ [(k, v)]) k' = lk T k' := by
  obtain ⟨v', hv'⟩ := Option.ne_none_iff_exists'.mp h
  rw [hv', lk_append_some _ hv']

lemma lk_mem {T : List (K × V)} {k : K} (h : lk T k ≠ none) : k ∈ T.map Prod.fst := by
  induction T with
  | nil => simp at h
  | cons a T ih =>
    rw [lk_cons] at h
    split_ifs at h with h1
    · simp [h1]
    · simp only [List.map_cons, List.mem_cons]; exact Or.inr (ih h)

lemma card_lk_le [Fintype K] (T : List (K × V)) :
    (Finset.univ.filter (fun k => lk T k ≠ none)).card ≤ T.length := by
  calc (Finset.univ.filter (fun k => lk T k ≠ none)).card
      ≤ (T.map Prod.fst).toFinset.card := by
        apply Finset.card_le_card
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact List.mem_toFinset.mpr (lk_mem hk)
    _ ≤ (T.map Prod.fst).length := List.toFinset_card_le _
    _ = T.length := List.length_map _

lemma card_lk2_le {A B : Type} [DecidableEq A] [DecidableEq B] [Fintype B] (T : List ((A × B) × V))
    (a : A) : (Finset.univ.filter (fun b => lk T (a, b) ≠ none)).card ≤ T.length := by
  calc (Finset.univ.filter (fun b => lk T (a, b) ≠ none)).card
      ≤ (T.map (fun e => e.1.2)).toFinset.card := by
        apply Finset.card_le_card
        intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        have := lk_mem hb
        simp only [List.mem_map] at this
        obtain ⟨e, he, he'⟩ := this
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, he, by rw [he']⟩)
    _ ≤ (T.map (fun e => e.1.2)).length := List.toFinset_card_le _
    _ = T.length := List.length_map _

end lk

/-! ### Averages -/

lemma avg_le_avg {ι : Type} [Fintype ι] [Nonempty ι] (X Y : ι → ℝ) (c : ℝ)
    (h : ∀ i, X i ≤ Y i + c) :
    (∑ i, X i) / Fintype.card ι ≤ (∑ i, Y i) / Fintype.card ι + c := by
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [div_add' _ _ _ hc.ne', div_le_div_iff_of_pos_right hc]
  calc (∑ i, X i) ≤ ∑ i, (Y i + c) := Finset.sum_le_sum fun i _ => h i
    _ = _ := by rw [Finset.sum_add_distrib]; simp [mul_comm]

lemma le_avg {ι : Type} [Fintype ι] [Nonempty ι] (X : ι → ℝ) (a : ℝ) (h : ∀ i, a ≤ X i) :
    a ≤ (∑ i, X i) / Fintype.card ι := by
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [le_div_iff₀ hc]
  calc a * Fintype.card ι = ∑ _i : ι, a := by simp [mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun i _ => h i

lemma avg_bad_le {ι : Type} [Fintype ι] [Nonempty ι] (B : Finset ι) (X Y : ι → ℝ) (c β d : ℝ)
    (hB : ∀ i ∈ B, X i ≤ 1) (hY : ∀ i, 0 ≤ Y i) (hX : ∀ i ∉ B, X i ≤ Y i + c)
    (hc : 0 ≤ c) (hβ : (B.card : ℝ) ≤ β) (hd : β / Fintype.card ι + c ≤ d) :
    (∑ i, X i) / Fintype.card ι ≤ (∑ i, Y i) / Fintype.card ι + d := by
  classical
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h1 : ∀ i, X i ≤ Y i + c + (if i ∈ B then 1 else 0) := by
    intro i
    by_cases hi : i ∈ B
    · simp only [hi, if_true]; linarith [hB i hi, hY i]
    · simp only [hi, if_false]; linarith [hX i hi]
  have h2 : (∑ i, X i) ≤ (∑ i, Y i) + Fintype.card ι * c + B.card := by
    calc (∑ i, X i) ≤ ∑ i, (Y i + c + (if i ∈ B then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum fun i _ => h1 i
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_mem]
        simp [mul_comm]
  have h3 : (∑ i, X i) / Fintype.card ι ≤
      (∑ i, Y i) / Fintype.card ι + c + B.card / Fintype.card ι := by
    rw [div_le_iff₀ hcard]
    have : ((∑ i, Y i) / Fintype.card ι + c + B.card / Fintype.card ι) * Fintype.card ι =
        (∑ i, Y i) + Fintype.card ι * c + B.card := by field_simp
    rw [this]; exact h2
  have h4 : (B.card : ℝ) / Fintype.card ι ≤ β / Fintype.card ι :=
    div_le_div_of_nonneg_right hβ hcard.le
  linarith

lemma avg_equiv_prod {X A B : Type} [Fintype X] [Fintype A] [Fintype B] (e : X ≃ A × B)
    (S : X → ℝ) :
    (∑ x, S x) / Fintype.card X =
      (∑ a, (∑ b, S (e.symm (a, b))) / Fintype.card B) / Fintype.card A := by
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Fintype.card_congr e, Fintype.card_prod,
    ← Finset.sum_div, div_div, Nat.cast_mul, mul_comm]

/-! ### Specialised lazy-lookup lemmas -/

section
variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {M Rs W Γ : Type}
  [Fintype M] [DecidableEq M] [Fintype Rs] [DecidableEq Rs] [AddCommGroup Rs] [Fintype W]
  [DecidableEq W] [Fintype Γ] [DecidableEq Γ] [Nonempty Γ] {qS : ℕ}

abbrev TR (M Rs W Γ : Type) (qS : ℕ) := Tab (PR M Rs W qS) (VR M Rs W Γ qS)
abbrev TS (G M Rs W Γ : Type) (qS : ℕ) := Tab (PS M Rs W qS) (VS G M Rs W Γ qS)

lemma lzR_h_some {α : Type} (φ : α → TR M Rs W Γ qS → ℝ) (p : M × Rs)
    (k : W → RC (PR M Rs W qS) (VR M Rs W Γ qS) α) (T : TR M Rs W Γ qS) (w : W)
    (h : T (.inl p) = some w) : (RC.look (.inl p) k).lz φ T = (k w).lz φ T :=
  lz_some φ (.inl p) k T w h

lemma lzR_h_none {α : Type} (φ : α → TR M Rs W Γ qS → ℝ) (p : M × Rs)
    (k : W → RC (PR M Rs W qS) (VR M Rs W Γ qS) α) (T : TR M Rs W Γ qS)
    (h : T (.inl p) = none) : (RC.look (.inl p) k).lz φ T =
      (∑ w : W, (k w).lz φ (Function.update T (.inl p) (some w))) / Fintype.card W :=
  lz_none φ (.inl p) k T h

lemma lzR_g_some {α : Type} (φ : α → TR M Rs W Γ qS → ℝ) (w : W)
    (k : Rs × Γ → RC (PR M Rs W qS) (VR M Rs W Γ qS) α) (T : TR M Rs W Γ qS) (a : Rs × Γ)
    (h : T (.inr (.inl w)) = some a) : (RC.look (.inr (.inl w)) k).lz φ T = (k a).lz φ T :=
  lz_some φ (.inr (.inl w)) k T a h

lemma lzR_g_none {α : Type} (φ : α → TR M Rs W Γ qS → ℝ) (w : W)
    (k : Rs × Γ → RC (PR M Rs W qS) (VR M Rs W Γ qS) α) (T : TR M Rs W Γ qS)
    (h : T (.inr (.inl w)) = none) : (RC.look (.inr (.inl w)) k).lz φ T =
      (∑ a : Rs × Γ, (k a).lz φ (Function.update T (.inr (.inl w)) (some a))) /
        Fintype.card (Rs × Γ) :=
  lz_none φ (.inr (.inl w)) k T h

lemma lzR_r_none {α : Type} (φ : α → TR M Rs W Γ qS → ℝ) (j : Fin qS)
    (k : Rs → RC (PR M Rs W qS) (VR M Rs W Γ qS) α) (T : TR M Rs W Γ qS)
    (h : T (.inr (.inr j)) = none) : (RC.look (.inr (.inr j)) k).lz φ T =
      (∑ r : Rs, (k r).lz φ (Function.update T (.inr (.inr j)) (some r))) / Fintype.card Rs :=
  lz_none φ (.inr (.inr j)) k T h

lemma lzS_u_none {α : Type} (φ : α → TS G M Rs W Γ qS → ℝ) (p : M × Rs)
    (k : G → RC (PS M Rs W qS) (VS G M Rs W Γ qS) α) (T : TS G M Rs W Γ qS)
    (h : T (.inl p) = none) : (RC.look (.inl p) k).lz φ T =
      (∑ x : G, (k x).lz φ (Function.update T (.inl p) (some x))) / Fintype.card G :=
  lz_none φ (.inl p) k T h

lemma lzS_v_none {α : Type} (φ : α → TS G M Rs W Γ qS → ℝ) (j : Fin qS)
    (k : G → RC (PS M Rs W qS) (VS G M Rs W Γ qS) α) (T : TS G M Rs W Γ qS)
    (h : T (.inr (.inl j)) = none) : (RC.look (.inr (.inl j)) k).lz φ T =
      (∑ x : G, (k x).lz φ (Function.update T (.inr (.inl j)) (some x))) / Fintype.card G :=
  lz_none φ (.inr (.inl j)) k T h

lemma lzS_g_none {α : Type} (φ : α → TS G M Rs W Γ qS → ℝ) (w : W)
    (k : Rs × Γ → RC (PS M Rs W qS) (VS G M Rs W Γ qS) α) (T : TS G M Rs W Γ qS)
    (h : T (.inr (.inr (.inl w))) = none) : (RC.look (.inr (.inr (.inl w))) k).lz φ T =
      (∑ a : Rs × Γ, (k a).lz φ (Function.update T (.inr (.inr (.inl w))) (some a))) /
        Fintype.card (Rs × Γ) :=
  lz_none φ (.inr (.inr (.inl w))) k T h

lemma lzS_r_none {α : Type} (φ : α → TS G M Rs W Γ qS → ℝ) (j : Fin qS)
    (k : Rs → RC (PS M Rs W qS) (VS G M Rs W Γ qS) α) (T : TS G M Rs W Γ qS)
    (h : T (.inr (.inr (.inr j))) = none) : (RC.look (.inr (.inr (.inr j))) k).lz φ T =
      (∑ r : Rs, (k r).lz φ (Function.update T (.inr (.inr (.inr j))) (some r))) /
        Fintype.card Rs :=
  lz_none φ (.inr (.inr (.inr j))) k T h

lemma le_lzS_u {α : Type} (φ : α → TS G M Rs W Γ qS → ℝ) (p : M × Rs)
    (k : G → RC (PS M Rs W qS) (VS G M Rs W Γ qS) α) (T : TS G M Rs W Γ qS) (a c : ℝ)
    (h1 : ∀ x : G, T (.inl p) = some x → a ≤ (k x).lz φ T + c)
    (h2 : T (.inl p) = none → ∀ x : G, a ≤ (k x).lz φ (Function.update T (.inl p) (some x)) + c) :
    a ≤ (RC.look (.inl p) k).lz φ T + c := by
  cases h : T (.inl p) with
  | some x => rw [lz_some φ (.inl p) k T x h]; exact h1 x h
  | none =>
    rw [lzS_u_none φ p k T h]
    have := le_avg (fun x : G => (k x).lz φ (Function.update T (.inl p) (some x))) (a - c)
      (fun x => by linarith [h2 h x])
    linarith

lemma le_lzS_g {α : Type} (φ : α → TS G M Rs W Γ qS → ℝ) (w : W)
    (k : Rs × Γ → RC (PS M Rs W qS) (VS G M Rs W Γ qS) α) (T : TS G M Rs W Γ qS) (a c : ℝ)
    (h1 : ∀ x : Rs × Γ, T (.inr (.inr (.inl w))) = some x → a ≤ (k x).lz φ T + c)
    (h2 : T (.inr (.inr (.inl w))) = none → ∀ x : Rs × Γ,
      a ≤ (k x).lz φ (Function.update T (.inr (.inr (.inl w))) (some x)) + c) :
    a ≤ (RC.look (.inr (.inr (.inl w))) k).lz φ T + c := by
  cases h : T (.inr (.inr (.inl w))) with
  | some x => rw [lz_some φ (.inr (.inr (.inl w))) k T x h]; exact h1 x h
  | none =>
    rw [lzS_g_none φ w k T h]
    have := le_avg (fun x : Rs × Γ => (k x).lz φ (Function.update T (.inr (.inr (.inl w)))
      (some x))) (a - c) (fun x => by linarith [h2 h x])
    linarith

/-! ### The programming bijection -/

def hEq (f : G ≃* G) (enc : G ≃ W × Rs × Γ) (y : G) (r : Rs) : G ≃ W × (Rs × Γ) where
  toFun x := ((enc (y * f x)).1, ((enc (y * f x)).2.1 - r, (enc (y * f x)).2.2))
  invFun z := f.symm (y⁻¹ * enc.symm (z.1, z.2.1 + r, z.2.2))
  left_inv x := by simp
  right_inv z := by simp

lemma hEq_spec (f : G ≃* G) (enc : G ≃ W × Rs × Γ) (y : G) (r : Rs) (w : W) (a : Rs × Γ) :
    enc (y * f ((hEq f enc y r).symm (w, a))) = (w, a.1 + r, a.2) := by
  simp [hEq]

/-! ### Simulator steps -/

lemma pssSimH_old (f : G ≃* G) (enc : G ≃ W × Rs × Γ) (y : G) (u : M × Rs → G)
    (st : PSSSt M Rs W Γ G) (p : M × Rs) (e : W × G × Bool) (h : lk st.1 p = some e) :
    pssSimH f enc y u st p = (e.1, st) := by
  simp [pssSimH, h]

lemma pssSimH_new (f : G ≃* G) (enc : G ≃ W × Rs × Γ) (y : G) (x : G) (H : List ((M × Rs) × (W × G × Bool)))
    (Gt : List (W × (Rs × Γ))) (L : List M) (n : ℕ) (p : M × Rs) (w : W) (a : Rs × Γ)
    (hp : lk H p = none) (hx : enc (y * f x) = (w, a.1 + p.2, a.2)) (hw : lk Gt w = none) :
    pssSimH f enc y (fun _ => x) (H, Gt, L, n) p =
      (w, (H ++ [(p, (w, x, true))], Gt ++ [(w, a)], L, n)) := by
  simp [pssSimH, hp, hx, hw]

lemma pssSimG_old (g0 : W → Rs × Γ) (st : PSSSt M Rs W Γ G) (w : W) (a : Rs × Γ)
    (h : lk st.2.1 w = some a) : pssSimG g0 st w = (a, st) := by
  simp [pssSimG, h]

lemma pssSimG_new (a : Rs × Γ) (H : List ((M × Rs) × (W × G × Bool)))
    (Gt : List (W × (Rs × Γ))) (L : List M) (n : ℕ) (w : W) (h : lk Gt w = none) :
    pssSimG (fun _ => a) (H, Gt, L, n) w = (a, (H, Gt ++ [(w, a)], L, n)) := by
  simp [pssSimG, h]

lemma pssSimSign_new (f : G ≃* G) (enc : G ≃ W × Rs × Γ) (x : G)
    (H : List ((M × Rs) × (W × G × Bool))) (Gt : List (W × (Rs × Γ))) (L : List M) (n : ℕ)
    (m : M) (r : Rs) (w : W) (a : Rs × Γ)
    (hp : lk H (m, r) = none) (hx : enc (f x) = (w, a.1 + r, a.2)) (hw : lk Gt w = none) :
    pssSimSign f enc x (H, Gt, L, n) m r =
      (x, (H ++ [((m, r), (w, x, false))], Gt ++ [(w, a)], L ++ [m], n)) := by
  simp [pssSimSign, hp, hx, hw]

end

end PT
end CityPSS

/-! ### from TightMain -/

namespace CityPSS
namespace PT

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

section
variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {M Rs W Γ : Type}
  [Fintype M] [DecidableEq M] [Fintype Rs] [DecidableEq Rs] [AddCommGroup Rs] [Fintype W]
  [DecidableEq W] [Fintype Γ] [DecidableEq Γ] [Nonempty Γ]

/-- Invariant relating the real lazy table to the simulator's state and coin table. -/
structure Inv (f : G ≃* G) (enc : G ≃ W × Rs × Γ) (qH qS : ℕ) (y : G) (L : List M) (n : ℕ)
    (Tr : TR M Rs W Γ qS) (H : List ((M × Rs) × (W × G × Bool))) (Gt : List (W × (Rs × Γ)))
    (Ts : TS G M Rs W Γ qS) : Prop where
  nle : n ≤ qH
  lle : L.length ≤ qS
  hlen : H.length ≤ n + L.length
  glen : Gt.length ≤ n + L.length
  trh : ∀ p, Tr (.inl p) = (lk H p).map Prod.fst
  trg : ∀ w, Tr (.inr (.inl w)) = lk Gt w
  trr : ∀ j : Fin qS, Tr (.inr (.inr j)) ≠ none → j.val < L.length
  etrue : ∀ p e, lk H p = some e → e.2.2 = true →
    (enc (y * f e.2.1)).1 = e.1 ∧
      lk Gt e.1 = some ((enc (y * f e.2.1)).2.1 - p.2, (enc (y * f e.2.1)).2.2)
  efalse : ∀ p e, lk H p = some e → e.2.2 = false → p.1 ∈ L ∧ lk Gt e.1 ≠ none
  tsu : ∀ p, Ts (.inl p) ≠ none → lk H p ≠ none
  tsv : ∀ j : Fin qS, Ts (.inr (.inl j)) ≠ none → j.val < L.length
  tsg : ∀ w, Ts (.inr (.inr (.inl w))) ≠ none → lk Gt w ≠ none
  tsr : ∀ j : Fin qS, Ts (.inr (.inr (.inr j))) ≠ none → j.val < L.length

variable {f : G ≃* G} {enc : G ≃ W × Rs × Γ} {qH qS : ℕ} {y : G} {L : List M} {n : ℕ}
  {Tr : TR M Rs W Γ qS} {H : List ((M × Rs) × (W × G × Bool))} {Gt : List (W × (Rs × Γ))}
  {Ts : TS G M Rs W Γ qS}

lemma Inv.g_of_h (hI : Inv f enc qH qS y L n Tr H Gt Ts) {p : M × Rs} {e : W × G × Bool}
    (h : lk H p = some e) : lk Gt e.1 ≠ none := by
  cases hb : e.2.2
  · exact (hI.efalse p e h hb).2
  · rw [(hI.etrue p e h hb).2]; simp

lemma inv_cnt (hn : n < qH) (hI : Inv f enc qH qS y L n Tr H Gt Ts) :
    Inv f enc qH qS y L (n + 1) Tr H Gt Ts where
  nle := hn
  lle := hI.lle
  hlen := by have := hI.hlen; omega
  glen := by have := hI.glen; omega
  trh := hI.trh
  trg := hI.trg
  trr := hI.trr
  etrue := hI.etrue
  efalse := hI.efalse
  tsu := hI.tsu
  tsv := hI.tsv
  tsg := hI.tsg
  tsr := hI.tsr

lemma inv_tsu (p : M × Rs) (x : G) (hp : lk H p ≠ none) (hI : Inv f enc qH qS y L n Tr H Gt Ts) :
    Inv f enc qH qS y L n Tr H Gt (Function.update Ts (.inl p) (some x)) where
  nle := hI.nle
  lle := hI.lle
  hlen := hI.hlen
  glen := hI.glen
  trh := hI.trh
  trg := hI.trg
  trr := hI.trr
  etrue := hI.etrue
  efalse := hI.efalse
  tsu := by
    intro p' h
    by_cases hp' : p' = p
    · subst hp'; exact hp
    · simp [hp'] at h; exact hI.tsu p' h
  tsv := by intro j h; simp at h; exact hI.tsv j h
  tsg := by intro w h; simp at h; exact hI.tsg w h
  tsr := by intro j h; simp at h; exact hI.tsr j h

lemma inv_tsg (w : W) (a : Rs × Γ) (hw : lk Gt w ≠ none) (hI : Inv f enc qH qS y L n Tr H Gt Ts) :
    Inv f enc qH qS y L n Tr H Gt (Function.update Ts (.inr (.inr (.inl w))) (some a)) where
  nle := hI.nle
  lle := hI.lle
  hlen := hI.hlen
  glen := hI.glen
  trh := hI.trh
  trg := hI.trg
  trr := hI.trr
  etrue := hI.etrue
  efalse := hI.efalse
  tsu := by intro p h; simp at h; exact hI.tsu p h
  tsv := by intro j h; simp at h; exact hI.tsv j h
  tsg := by
    intro w' h
    by_cases hw' : w' = w
    · subst hw'; exact hw
    · simp [hw'] at h; exact hI.tsg w' h
  tsr := by intro j h; simp at h; exact hI.tsr j h

lemma inv_hnew (p : M × Rs) (w : W) (x : G) (a : Rs × Γ) (hn : n < qH) (hp : lk H p = none)
    (hw : lk Gt w = none) (hx : enc (y * f x) = (w, a.1 + p.2, a.2))
    (hI : Inv f enc qH qS y L n Tr H Gt Ts) :
    Inv f enc qH qS y L (n + 1)
      (Function.update (Function.update Tr (.inl p) (some w)) (.inr (.inl w)) (some a))
      (H ++ [(p, (w, x, true))]) (Gt ++ [(w, a)]) (Function.update Ts (.inl p) (some x)) where
  nle := hn
  lle := hI.lle
  hlen := by have := hI.hlen; simp; omega
  glen := by have := hI.glen; simp; omega
  trh := by
    intro p'
    by_cases hp' : p' = p
    · subst hp'; simp [lk_snoc_self _ hp]
    · simp [hp', lk_snoc_ne _ hp', hI.trh]
  trg := by
    intro w'
    by_cases hw' : w' = w
    · subst hw'; simp [lk_snoc_self _ hw]
    · simp [hw', lk_snoc_ne _ hw', hI.trg]
  trr := by intro j h; simp at h; exact hI.trr j h
  etrue := by
    intro p' e he hb
    by_cases hp' : p' = p
    · subst hp'
      rw [lk_snoc_self _ hp] at he
      cases he
      simp [hx, lk_snoc_self _ hw]
    · rw [lk_snoc_ne _ hp'] at he
      obtain ⟨h1, h2⟩ := hI.etrue p' e he hb
      exact ⟨h1, lk_append_some _ h2⟩
  efalse := by
    intro p' e he hb
    by_cases hp' : p' = p
    · subst hp'
      rw [lk_snoc_self _ hp] at he
      cases he
      simp at hb
    · rw [lk_snoc_ne _ hp'] at he
      obtain ⟨h1, h2⟩ := hI.efalse p' e he hb
      exact ⟨h1, by rw [lk_snoc_of_ne_none _ h2]; exact h2⟩
  tsu := by
    intro p' h
    by_cases hp' : p' = p
    · subst hp'; rw [lk_snoc_self _ hp]; simp
    · simp [hp'] at h; rw [lk_snoc_ne _ hp']; exact hI.tsu p' h
  tsv := by intro j h; simp at h; exact hI.tsv j h
  tsg := by
    intro w' h; simp at h
    have := hI.tsg w' h
    rw [lk_snoc_of_ne_none _ this]; exact this
  tsr := by intro j h; simp at h; exact hI.tsr j h

lemma inv_gnew (w : W) (a : Rs × Γ) (hn : n < qH) (hw : lk Gt w = none)
    (hI : Inv f enc qH qS y L n Tr H Gt Ts) :
    Inv f enc qH qS y L (n + 1) (Function.update Tr (.inr (.inl w)) (some a)) H (Gt ++ [(w, a)])
      (Function.update Ts (.inr (.inr (.inl w))) (some a)) where
  nle := hn
  lle := hI.lle
  hlen := by have := hI.hlen; omega
  glen := by have := hI.glen; simp; omega
  trh := by intro p; simp [hI.trh]
  trg := by
    intro w'
    by_cases hw' : w' = w
    · subst hw'; simp [lk_snoc_self _ hw]
    · simp [hw', lk_snoc_ne _ hw', hI.trg]
  trr := by intro j h; simp at h; exact hI.trr j h
  etrue := by
    intro p e he hb
    obtain ⟨h1, h2⟩ := hI.etrue p e he hb
    exact ⟨h1, lk_append_some _ h2⟩
  efalse := by
    intro p e he hb
    obtain ⟨h1, h2⟩ := hI.efalse p e he hb
    exact ⟨h1, by rw [lk_snoc_of_ne_none _ h2]; exact h2⟩
  tsu := by intro p h; simp at h; exact hI.tsu p h
  tsv := by intro j h; simp at h; exact hI.tsv j h
  tsg := by
    intro w' h
    by_cases hw' : w' = w
    · subst hw'; rw [lk_snoc_self _ hw]; simp
    · simp [hw'] at h
      have := hI.tsg w' h
      rw [lk_snoc_of_ne_none _ this]; exact this
  tsr := by intro j h; simp at h; exact hI.tsr j h

lemma inv_snew (m : M) (r : Rs) (w : W) (x : G) (a : Rs × Γ) (hL : L.length < qS)
    (hp : lk H (m, r) = none) (hw : lk Gt w = none) (hI : Inv f enc qH qS y L n Tr H Gt Ts) :
    Inv f enc qH qS y (L ++ [m]) n
      (Function.update (Function.update (Function.update Tr (.inr (.inr ⟨L.length, hL⟩)) (some r))
        (.inl (m, r)) (some w)) (.inr (.inl w)) (some a))
      (H ++ [((m, r), (w, x, false))]) (Gt ++ [(w, a)])
      (Function.update (Function.update Ts (.inr (.inr (.inr ⟨L.length, hL⟩))) (some r))
        (.inr (.inl ⟨L.length, hL⟩)) (some x)) where
  nle := hI.nle
  lle := by simp; omega
  hlen := by have := hI.hlen; simp; omega
  glen := by have := hI.glen; simp; omega
  trh := by
    intro p'
    by_cases hp' : p' = (m, r)
    · subst hp'; simp [lk_snoc_self _ hp]
    · simp [hp', lk_snoc_ne _ hp', hI.trh]
  trg := by
    intro w'
    by_cases hw' : w' = w
    · subst hw'; simp [lk_snoc_self _ hw]
    · simp [hw', lk_snoc_ne _ hw', hI.trg]
  trr := by
    intro j h
    simp only [List.length_append, List.length_cons, List.length_nil]
    by_cases hj : j = ⟨L.length, hL⟩
    · subst hj; simp
    · simp [hj] at h; have := hI.trr j h; omega
  etrue := by
    intro p' e he hb
    by_cases hp' : p' = (m, r)
    · subst hp'
      rw [lk_snoc_self _ hp] at he
      cases he
      simp at hb
    · rw [lk_snoc_ne _ hp'] at he
      obtain ⟨h1, h2⟩ := hI.etrue p' e he hb
      exact ⟨h1, lk_append_some _ h2⟩
  efalse := by
    intro p' e he hb
    by_cases hp' : p' = (m, r)
    · subst hp'
      rw [lk_snoc_self _ hp] at he
      cases he
      simp [lk_snoc_self _ hw]
    · rw [lk_snoc_ne _ hp'] at he
      obtain ⟨h1, h2⟩ := hI.efalse p' e he hb
      exact ⟨List.mem_append_left _ h1, by rw [lk_snoc_of_ne_none _ h2]; exact h2⟩
  tsu := by
    intro p' h; simp at h
    have := hI.tsu p' h
    by_cases hp' : p' = (m, r)
    · subst hp'; exact absurd hp this
    · rw [lk_snoc_ne _ hp']; exact this
  tsv := by
    intro j h
    simp only [List.length_append, List.length_cons, List.length_nil]
    by_cases hj : j = ⟨L.length, hL⟩
    · subst hj; simp
    · simp [hj] at h; have := hI.tsv j h; omega
  tsg := by
    intro w' h; simp at h
    have := hI.tsg w' h
    rw [lk_snoc_of_ne_none _ this]; exact this
  tsr := by
    intro j h
    simp only [List.length_append, List.length_cons, List.length_nil]
    by_cases hj : j = ⟨L.length, hL⟩
    · subst hj; simp
    · simp [hj] at h; have := hI.tsr j h; omega

end

end PT
end CityPSS

/-! ### from TightSteps -/

namespace CityPSS
namespace PT

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

section
variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {M Rs W Γ : Type}
  [Fintype M] [DecidableEq M] [Fintype Rs] [DecidableEq Rs] [AddCommGroup Rs] [Fintype W]
  [DecidableEq W] [Fintype Γ] [DecidableEq Γ] [Nonempty Γ]

noncomputable def Vr (f : G ≃* G) (enc : G ≃ W × Rs × Γ) (qH qS : ℕ)
    (c : OComp (PSSQ M Rs W) (PSSR G Rs W Γ) (M × G)) (s : List M × ℕ)
    (T : TR M Rs W Γ qS) : ℝ :=
  (runRC (OR f enc qH qS) c s).lz (fun o T' => (finR f enc o).lz (fun b _ => ind b) T') T

noncomputable def Vs (f : G ≃* G) (enc : G ≃ W × Rs × Γ) (qH qS : ℕ) (y x0 : G)
    (c : OComp (PSSQ M Rs W) (PSSR G Rs W Γ) (M × G)) (st : PSSSt M Rs W Γ G)
    (T : TS G M Rs W Γ qS) : ℝ :=
  (runRC (OS f enc qH qS y) c st).lz (fun o T' => (finS f enc y x0 o).lz (fun b _ => ind b) T') T

lemma Vr_query (f : G ≃* G) (enc : G ≃ W × Rs × Γ) (qH qS : ℕ) (q : PSSQ M Rs W)
    (k : PSSR G Rs W Γ → OComp (PSSQ M Rs W) (PSSR G Rs W Γ) (M × G)) (s : List M × ℕ)
    (T : TR M Rs W Γ qS) :
    Vr f enc qH qS (.query q k) s T =
      (OR f enc qH qS s q).lz (fun rs T' => Vr f enc qH qS (k rs.1) rs.2 T') T :=
  lz_runRC_query _ _ _ _ _ _

lemma Vs_query (f : G ≃* G) (enc : G ≃ W × Rs × Γ) (qH qS : ℕ) (y x0 : G) (q : PSSQ M Rs W)
    (k : PSSR G Rs W Γ → OComp (PSSQ M Rs W) (PSSR G Rs W Γ) (M × G)) (st : PSSSt M Rs W Γ G)
    (T : TS G M Rs W Γ qS) :
    Vs f enc qH qS y x0 (.query q k) st T =
      (OS f enc qH qS y st q).lz (fun rs T' => Vs f enc qH qS y x0 (k rs.1) rs.2 T') T :=
  lz_runRC_query _ _ _ _ _ _

lemma Vr_mem01 (f : G ≃* G) (enc : G ≃ W × Rs × Γ) (qH qS : ℕ)
    (c : OComp (PSSQ M Rs W) (PSSR G Rs W Γ) (M × G)) (s : List M × ℕ) (T : TR M Rs W Γ qS) :
    0 ≤ Vr f enc qH qS c s T ∧ Vr f enc qH qS c s T ≤ 1 :=
  lz_mem01 _ (fun _ _ => lz_mem01 _ (fun b _ => ind_mem01 b) _ _) _ _

lemma Vs_mem01 (f : G ≃* G) (enc : G ≃ W × Rs × Γ) (qH qS : ℕ) (y x0 : G)
    (c : OComp (PSSQ M Rs W) (PSSR G Rs W Γ) (M × G)) (st : PSSSt M Rs W Γ G)
    (T : TS G M Rs W Γ qS) :
    0 ≤ Vs f enc qH qS y x0 c st T ∧ Vs f enc qH qS y x0 c st T ≤ 1 :=
  lz_mem01 _ (fun _ _ => lz_mem01 _ (fun b _ => ind_mem01 b) _ _) _ _

lemma lzR_mem01 {α : Type} {qS : ℕ} (φ : α → TR M Rs W Γ qS → ℝ) (hφ : ∀ a T, 0 ≤ φ a T ∧ φ a T ≤ 1)
    (c : RC (PR M Rs W qS) (VR M Rs W Γ qS) α) (T : TR M Rs W Γ qS) :
    0 ≤ c.lz φ T ∧ c.lz φ T ≤ 1 := lz_mem01 φ hφ c T

lemma lzS_mem01 {α : Type} {qS : ℕ} (φ : α → TS G M Rs W Γ qS → ℝ)
    (hφ : ∀ a T, 0 ≤ φ a T ∧ φ a T ≤ 1)
    (c : RC (PS M Rs W qS) (VS G M Rs W Γ qS) α) (T : TS G M Rs W Γ qS) :
    0 ≤ c.lz φ T ∧ c.lz φ T ≤ 1 := lz_mem01 φ hφ c T

/-! ### The potential -/

noncomputable def Kc (Rs W : Type) [Fintype Rs] [Fintype W] (qH qS : ℕ) : ℝ :=
  ((qS : ℝ) + qH + 1) * (1 / Fintype.card Rs + 1 / Fintype.card W)

noncomputable def bnd (Rs W : Type) [Fintype Rs] [Fintype W] (qH qS : ℕ) (L : List M) (n : ℕ) :
    ℝ :=
  ((qH : ℝ) + qS + 1 - n - L.length) * Kc Rs W qH qS

lemma Kc_nonneg (qH qS : ℕ) : 0 ≤ Kc Rs W qH qS := by unfold Kc; positivity

lemma bnd_n (qH qS : ℕ) (L : List M) (n : ℕ) :
    bnd Rs W qH qS L n = bnd Rs W qH qS L (n + 1) + Kc Rs W qH qS := by
  unfold bnd; push_cast; ring

lemma bnd_L (qH qS : ℕ) (L : List M) (n : ℕ) (m : M) :
    bnd Rs W qH qS L n = bnd Rs W qH qS (L ++ [m]) n + Kc Rs W qH qS := by
  unfold bnd; simp only [List.length_append, List.length_cons, List.length_nil]; push_cast; ring

lemma bnd_nonneg (qH qS : ℕ) (L : List M) (n : ℕ) (hn : n ≤ qH) (hL : L.length ≤ qS) :
    0 ≤ bnd Rs W qH qS L n := by
  unfold bnd
  apply mul_nonneg _ (Kc_nonneg qH qS)
  have : (n : ℝ) ≤ qH := by exact_mod_cast hn
  have : (L.length : ℝ) ≤ qS := by exact_mod_cast hL
  linarith

lemma bnd_ge (qH qS : ℕ) (L : List M) (n : ℕ) (hn : n ≤ qH) (hL : L.length ≤ qS) :
    1 / (Fintype.card W : ℝ) ≤ bnd Rs W qH qS L n := by
  unfold bnd Kc
  have h1 : (n : ℝ) ≤ qH := by exact_mod_cast hn
  have h2 : (L.length : ℝ) ≤ qS := by exact_mod_cast hL
  have hR : (0 : ℝ) ≤ 1 / Fintype.card Rs := by positivity
  have hW : (0 : ℝ) ≤ 1 / Fintype.card W := by positivity
  have hq : (1 : ℝ) ≤ qS + qH + 1 := by
    have : (0 : ℝ) ≤ qS + qH := by positivity
    linarith
  have ha : (1 : ℝ) ≤ qH + qS + 1 - n - L.length := by linarith
  calc 1 / (Fintype.card W : ℝ) ≤ 1 * (1 * (1 / Fintype.card Rs + 1 / Fintype.card W)) := by
        linarith
    _ ≤ _ := by
        apply mul_le_mul ha (mul_le_mul_of_nonneg_right hq (by positivity)) (by positivity)
          (by linarith)

lemma Kc_ge (qH qS : ℕ) (b1 b2 : ℕ) (h1 : b1 ≤ qH + qS) (h2 : b2 ≤ qH + qS) :
    (b1 : ℝ) / Fintype.card Rs + (b2 : ℝ) / Fintype.card W ≤ Kc Rs W qH qS := by
  unfold Kc
  have e1 : (b1 : ℝ) ≤ qS + qH + 1 := by
    have : (b1 : ℝ) ≤ qH + qS := by exact_mod_cast h1
    linarith
  have e2 : (b2 : ℝ) ≤ qS + qH + 1 := by
    have : (b2 : ℝ) ≤ qH + qS := by exact_mod_cast h2
    linarith
  rw [mul_add, mul_one_div, mul_one_div]
  apply add_le_add
  · exact div_le_div_of_nonneg_right e1 (Nat.cast_nonneg _)
  · exact div_le_div_of_nonneg_right e2 (Nat.cast_nonneg _)

/-! ### Induction hypothesis shape -/

def IHt (f : G ≃* G) (enc : G ≃ W × Rs × Γ) (qH qS : ℕ) (y x0 : G)
    (c : OComp (PSSQ M Rs W) (PSSR G Rs W Γ) (M × G)) : Prop :=
  ∀ (L : List M) (n : ℕ) (Tr : TR M Rs W Γ qS) (H : List ((M × Rs) × (W × G × Bool)))
    (Gt : List (W × (Rs × Γ))) (Ts : TS G M Rs W Γ qS),
    Inv f enc qH qS y L n Tr H Gt Ts →
      Vr f enc qH qS c (L, n) Tr ≤ Vs f enc qH qS y x0 c (H, Gt, L, n) Ts + bnd Rs W qH qS L n

lemma step_h (f : G ≃* G) (enc : G ≃ W × Rs × Γ) (qH qS : ℕ) (y x0 : G) (p : M × Rs)
    (k : PSSR G Rs W Γ → OComp (PSSQ M Rs W) (PSSR G Rs W Γ) (M × G))
    (ih : ∀ r, IHt f enc qH qS y x0 (k r)) : IHt f enc qH qS y x0 (.query (.inl p) k) := by
  intro L n Tr H Gt Ts hI
  haveI : Nonempty W := ⟨(enc 1).1⟩
  rw [Vr_query, Vs_query]
  by_cases hn : n < qH
  swap
  · simp only [OR, OS, hn, if_false, lz_ret]
    exact ih none L n Tr H Gt Ts hI
  simp only [OR, OS, hn, if_true]
  cases hp : lk H p with
  | some e =>
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (hI.g_of_h hp)
    rw [lzR_h_some _ p _ Tr e.1 (by rw [hI.trh, hp]; rfl)]
    rw [lzR_g_some _ e.1 _ Tr a (by rw [hI.trg]; exact ha)]
    simp only [lz_ret]
    have hb := bnd_n (Rs := Rs) (W := W) qH qS L n
    have hK := Kc_nonneg (Rs := Rs) (W := W) qH qS
    apply le_lzS_u
    · intro x _
      simp only [lz_ret, pssSimH_old f enc y _ (H, Gt, L, n) p e hp]
      have := ih (some (.inl e.1)) L (n + 1) Tr H Gt Ts (inv_cnt hn hI)
      linarith
    · intro _ x
      simp only [lz_ret, pssSimH_old f enc y _ (H, Gt, L, n) p e hp]
      have := ih (some (.inl e.1)) L (n + 1) Tr H Gt _
        (inv_cnt hn (inv_tsu p x (by rw [hp]; simp) hI))
      linarith
  | none =>
    have hTr : Tr (.inl p) = none := by rw [hI.trh, hp]; rfl
    have hTs : Ts (.inl p) = none := by
      by_contra h; exact hI.tsu p h hp
    rw [lzR_h_none _ p _ Tr hTr, lzS_u_none _ p _ Ts hTs, avg_equiv_prod (hEq f enc y p.2)]
    apply avg_bad_le (Finset.univ.filter (fun w => lk Gt w ≠ none)) _ _
      (bnd Rs W qH qS L (n + 1)) ((n : ℝ) + L.length)
    · intro w _
      exact (lzR_mem01 _ (fun _ _ => Vr_mem01 _ _ _ _ _ _ _) _ _).2
    · intro w
      apply div_nonneg _ (Nat.cast_nonneg _)
      exact Finset.sum_nonneg fun a _ => (lzS_mem01 _ (fun _ _ => Vs_mem01 _ _ _ _ _ _ _ _ _) _ _).1
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hw
      have hT1 : (Function.update Tr (.inl p) (some w)) (.inr (.inl w)) = none := by
        simp [hI.trg, hw]
      rw [lzR_g_none _ w _ _ hT1]
      apply avg_le_avg
      intro a
      have hx := hEq_spec f enc y p.2 w a
      simp only [lz_ret, pssSimH_new f enc y _ H Gt L n p w a hp hx hw]
      exact ih _ L (n + 1) _ _ _ _ (inv_hnew p w _ a hn hp hw hx hI)
    · exact bnd_nonneg qH qS L (n + 1) hn hI.lle
    · have := card_lk_le Gt
      have h2 := hI.glen
      have : ((Finset.univ.filter (fun w => lk Gt w ≠ none)).card : ℝ) ≤ (n + L.length : ℕ) := by
        exact_mod_cast this.trans h2
      push_cast at this; exact this
    · have := Kc_ge (Rs := Rs) (W := W) qH qS 0 (n + L.length) (by omega)
        (by have := hI.nle; have := hI.lle; omega)
      rw [bnd_n qH qS L n]
      push_cast at this
      simp only [CharP.cast_eq_zero, zero_div, zero_add] at this
      linarith

lemma step_g (f : G ≃* G) (enc : G ≃ W × Rs × Γ) (qH qS : ℕ) (y x0 : G) (w : W)
    (k : PSSR G Rs W Γ → OComp (PSSQ M Rs W) (PSSR G Rs W Γ) (M × G))
    (ih : ∀ r, IHt f enc qH qS y x0 (k r)) : IHt f enc qH qS y x0 (.query (.inr (.inl w)) k) := by
  intro L n Tr H Gt Ts hI
  have : Nonempty Rs := ⟨0⟩
  rw [Vr_query, Vs_query]
  by_cases hn : n < qH
  swap
  · simp only [OR, OS, hn, if_false, lz_ret]
    exact ih none L n Tr H Gt Ts hI
  simp only [OR, OS, hn, if_true]
  have hb := bnd_n (Rs := Rs) (W := W) qH qS L n
  have hK := Kc_nonneg (Rs := Rs) (W := W) qH qS
  cases hw : lk Gt w with
  | some a =>
    rw [lzR_g_some _ w _ Tr a (by rw [hI.trg]; exact hw)]
    simp only [lz_ret]
    apply le_lzS_g
    · intro a0 _
      simp only [lz_ret, pssSimG_old _ (H, Gt, L, n) w a hw]
      have := ih (some (.inr (.inl a))) L (n + 1) Tr H Gt Ts (inv_cnt hn hI)
      linarith
    · intro _ a0
      simp only [lz_ret, pssSimG_old _ (H, Gt, L, n) w a hw]
      have := ih (some (.inr (.inl a))) L (n + 1) Tr H Gt _
        (inv_cnt hn (inv_tsg w a0 (by rw [hw]; simp) hI))
      linarith
  | none =>
    have hTr : Tr (.inr (.inl w)) = none := by rw [hI.trg, hw]
    have hTs : Ts (.inr (.inr (.inl w))) = none := by
      by_contra h; exact hI.tsg w h hw
    rw [lzR_g_none _ w _ Tr hTr, lzS_g_none _ w _ Ts hTs]
    apply avg_le_avg
    intro a
    simp only [lz_ret, pssSimG_new a H Gt L n w hw]
    have := ih (some (.inr (.inl a))) L (n + 1) _ H (Gt ++ [(w, a)]) _ (inv_gnew w a hn hw hI)
    linarith

lemma step_s (f : G ≃* G) (enc : G ≃ W × Rs × Γ) (qH qS : ℕ) (y x0 : G) (m : M)
    (k : PSSR G Rs W Γ → OComp (PSSQ M Rs W) (PSSR G Rs W Γ) (M × G))
    (ih : ∀ r, IHt f enc qH qS y x0 (k r)) : IHt f enc qH qS y x0 (.query (.inr (.inr m)) k) := by
  intro L n Tr H Gt Ts hI
  have : Nonempty W := ⟨(enc 1).1⟩
  have : Nonempty Rs := ⟨0⟩
  rw [Vr_query, Vs_query]
  by_cases hL : L.length < qS
  swap
  · simp only [OR, OS, hL, ↓reduceDIte, lz_ret]
    exact ih none L n Tr H Gt Ts hI
  simp only [OR, OS, hL, ↓reduceDIte]
  have hTr : Tr (.inr (.inr ⟨L.length, hL⟩)) = none := by
    by_contra h; have := hI.trr _ h; simp at this
  have hTs : Ts (.inr (.inr (.inr ⟨L.length, hL⟩))) = none := by
    by_contra h; have := hI.tsr _ h; simp at this
  rw [lzR_r_none _ _ _ Tr hTr, lzS_r_none _ _ _ Ts hTs]
  have hb := bnd_L (Rs := Rs) (W := W) qH qS L n m
  have hK := Kc_nonneg (Rs := Rs) (W := W) qH qS
  have hc0 : 0 ≤ bnd Rs W qH qS (L ++ [m]) n :=
    bnd_nonneg qH qS (L ++ [m]) n hI.nle (by simp; omega)
  have hGc : ((Finset.univ.filter (fun w => lk Gt w ≠ none)).card : ℝ) ≤ (n : ℝ) + L.length := by
    have : ((Finset.univ.filter (fun w => lk Gt w ≠ none)).card : ℝ) ≤ (n + L.length : ℕ) := by
      exact_mod_cast (card_lk_le Gt).trans hI.glen
    push_cast at this; exact this
  have hWn : (0 : ℝ) ≤ ((n : ℝ) + L.length) / Fintype.card W := by positivity
  apply avg_bad_le (Finset.univ.filter (fun r => lk H (m, r) ≠ none)) _ _
    (((n : ℝ) + L.length) / Fintype.card W + bnd Rs W qH qS (L ++ [m]) n) ((n : ℝ) + L.length)
  · intro r _
    exact (lzR_mem01 _ (fun _ _ => Vr_mem01 _ _ _ _ _ _ _) _ _).2
  · intro r
    exact (lzS_mem01 _ (fun _ _ => Vs_mem01 _ _ _ _ _ _ _ _ _) _ _).1
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hr
    have hT1 : (Function.update Tr (.inr (.inr ⟨L.length, hL⟩)) (some r)) (.inl (m, r)) = none := by
      simp [hI.trh, hr]
    have hT1' : (Function.update Ts (.inr (.inr (.inr ⟨L.length, hL⟩))) (some r))
        (.inr (.inl ⟨L.length, hL⟩)) = none := by
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, Function.update_of_ne, Sum.inr.injEq]
      by_contra h; have := hI.tsv _ h; simp at this
    rw [lzR_h_none _ _ _ _ hT1, lzS_v_none _ _ _ _ hT1', avg_equiv_prod (hEq f enc 1 r)]
    apply avg_bad_le (Finset.univ.filter (fun w => lk Gt w ≠ none)) _ _
      (bnd Rs W qH qS (L ++ [m]) n) ((n : ℝ) + L.length)
    · intro w _
      exact (lzR_mem01 _ (fun _ _ => Vr_mem01 _ _ _ _ _ _ _) _ _).2
    · intro w
      apply div_nonneg _ (Nat.cast_nonneg _)
      exact Finset.sum_nonneg fun a _ =>
        (lzS_mem01 _ (fun _ _ => Vs_mem01 _ _ _ _ _ _ _ _ _) _ _).1
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hw
      have hT2 : (Function.update (Function.update Tr (.inr (.inr ⟨L.length, hL⟩)) (some r))
          (.inl (m, r)) (some w)) (.inr (.inl w)) = none := by
        simp [hI.trg, hw]
      rw [lzR_g_none _ w _ _ hT2]
      apply avg_le_avg
      intro a
      have hx := hEq_spec f enc 1 r w a
      rw [one_mul] at hx
      have hxv : (hEq f enc 1 r).symm (w, a) = f.symm (enc.symm (w, a.1 + r, a.2)) := by
        rw [← hx]; simp
      simp only [lz_ret, pssSimSign_new f enc _ H Gt L n m r w a hr hx hw]
      rw [hxv]
      exact ih _ (L ++ [m]) n _ _ _ _ (inv_snew m r w _ a hL hr hw hI)
    · exact hc0
    · exact hGc
    · exact le_refl _
  · positivity
  · have : ((Finset.univ.filter (fun r => lk H (m, r) ≠ none)).card : ℝ) ≤ (n + L.length : ℕ) := by
      exact_mod_cast (card_lk2_le H m).trans hI.hlen
    push_cast at this; exact this
  · have := Kc_ge (Rs := Rs) (W := W) qH qS (n + L.length) (n + L.length)
      (by have := hI.nle; have := hI.lle; omega) (by have := hI.nle; have := hI.lle; omega)
    push_cast at this
    linarith

lemma ind_false : ind false = 0 := rfl

lemma lzS_u_pt {α : Type} {qS : ℕ} (φ : α → TS G M Rs W Γ qS → ℝ) {p : M × Rs} (p' : M × Rs)
    (h : p = p') (k : G → RC (PS M Rs W qS) (VS G M Rs W Γ qS) α) (T : TS G M Rs W Γ qS) :
    (RC.look (.inl p) k).lz φ T = (RC.look (.inl p') k).lz φ T := by
  subst h; rfl

lemma fin_h (f : G ≃* G) (enc : G ≃ W × Rs × Γ) {qS : ℕ} (y x0 : G) (hy : y = f x0)
    (m : M) (σ : G) (L : List M) (n : ℕ) (H : List ((M × Rs) × (W × G × Bool)))
    (Gt' : List (W × (Rs × Γ))) (a a0 : Rs × Γ) (st : PSSSt M Rs W Γ G)
    (Tr' : TR M Rs W Γ qS) (Ts' : TS G M Rs W Γ qS) (c : ℝ)
    (hG : pssSimG (fun _ => a0) st (enc (f σ)).1 = (a, (H, Gt', L, n)))
    (hga : lk Gt' (enc (f σ)).1 = some a)
    (htr : ∀ p, Tr' (.inl p) = (lk H p).map Prod.fst)
    (het : ∀ p e, lk H p = some e → e.2.2 = true →
      (enc (y * f e.2.1)).1 = e.1 ∧
        lk Gt' e.1 = some ((enc (y * f e.2.1)).2.1 - p.2, (enc (y * f e.2.1)).2.2))
    (hef : ∀ p e, lk H p = some e → e.2.2 = false → p.1 ∈ L)
    (hc0 : 0 ≤ c) (hc1 : 1 / (Fintype.card W : ℝ) ≤ c) :
    (RC.look (.inl (m, (enc (f σ)).2.1 - a.1)) (fun (w' : W) =>
        RC.ret (decide (w' = (enc (f σ)).1 ∧ a.2 = (enc (f σ)).2.2 ∧ m ∉ L)))).lz
        (fun b _ => ind b) Tr' ≤
      (RC.look (.inl ((m, σ).1, (enc (f (m, σ).2)).2.1 -
          (pssSimG (fun _ => a0) st (enc (f (m, σ).2)).1).1.1))
        (fun (x : G) => RC.ret (decide (simOut f enc y (fun _ => x) (fun _ => a0) (m, σ) st = x0)))).lz
        (fun b _ => ind b) Ts' + c := by
  have hS : ∀ x, simOut f enc y (fun _ => x) (fun _ => a0) (m, σ) st =
      (match lk (pssSimH f enc y (fun _ => x) (H, Gt', L, n) (m, (enc (f σ)).2.1 - a.1)).2.1
          (m, (enc (f σ)).2.1 - a.1) with
        | some v => σ * v.2.1⁻¹
        | none => 1) := by
    intro x
    (simp only [simOut, hG]) <;> rfl
  simp only [hS]
  rw [lzS_u_pt _ (m, (enc (f σ)).2.1 - a.1) (by simp [hG])]
  have hsim0 : 0 ≤ (RC.look (.inl (m, (enc (f σ)).2.1 - a.1)) (fun (x : G) => RC.ret (decide
      ((match lk (pssSimH f enc y (fun _ => x) (H, Gt', L, n) (m, (enc (f σ)).2.1 - a.1)).2.1
          (m, (enc (f σ)).2.1 - a.1) with
        | some v => σ * v.2.1⁻¹
        | none => 1) = x0)))).lz (fun b _ => ind b) Ts' :=
    (lzS_mem01 _ (fun b _ => ind_mem01 b) _ _).1
  cases he : lk H (m, (enc (f σ)).2.1 - a.1) with
  | some e =>
    rw [lzR_h_some _ _ _ _ e.1 (by rw [htr, he]; rfl)]
    simp only [lz_ret]
    by_cases hwin : e.1 = (enc (f σ)).1 ∧ a.2 = (enc (f σ)).2.2 ∧ m ∉ L
    · have hb : e.2.2 = true := by
        cases hb : e.2.2
        · exact absurd (hef _ e he hb) hwin.2.2
        · rfl
      obtain ⟨h1, h2⟩ := het _ e he hb
      rw [hwin.1, hga] at h2
      have h2' := Option.some.inj h2
      rw [Prod.ext_iff] at h2'
      obtain ⟨ha1, ha2⟩ := h2'
      simp only at ha1 ha2
      have hB : (enc (y * f e.2.1)).2.1 = (enc (f σ)).2.1 := by
        have := eq_add_of_sub_eq ha1.symm
        rw [this]; abel
      have hE : enc (y * f e.2.1) = enc (f σ) :=
        Prod.ext (h1.trans hwin.1) (Prod.ext hB (ha2.symm.trans hwin.2.1))
      have h3 : y * f e.2.1 = f σ := enc.injective hE
      rw [hy, ← map_mul] at h3
      have h4 : x0 * e.2.1 = σ := f.injective h3
      have hout : σ * e.2.1⁻¹ = x0 := by rw [← h4]; simp
      have hwin' : decide (e.1 = (enc (f σ)).1 ∧ a.2 = (enc (f σ)).2.2 ∧ m ∉ L) = true :=
        decide_eq_true hwin
      rw [hwin']
      apply le_lzS_u
      · intro x _
        simp only [lz_ret, pssSimH_old f enc y _ (H, Gt', L, n) _ e he, he, hout, decide_true, ind]
        linarith
      · intro _ x
        simp only [lz_ret, pssSimH_old f enc y _ (H, Gt', L, n) _ e he, he, hout, decide_true, ind]
        linarith
    · have : decide (e.1 = (enc (f σ)).1 ∧ a.2 = (enc (f σ)).2.2 ∧ m ∉ L) = false :=
        decide_eq_false hwin
      rw [this, ind_false]
      linarith
  | none =>
    rw [lzR_h_none _ _ _ _ (by rw [htr, he]; rfl)]
    simp only [lz_ret]
    have hsum : (∑ w' : W, ind (decide (w' = (enc (f σ)).1 ∧ a.2 = (enc (f σ)).2.2 ∧ m ∉ L))) ≤
        ∑ w' : W, (if w' = (enc (f σ)).1 then (1 : ℝ) else 0) := by
      apply Finset.sum_le_sum
      intro w' _
      by_cases h : w' = (enc (f σ)).1
      · simp only [h, if_true]; exact (ind_mem01 _).2
      · simp [h, ind]
    rw [Finset.sum_ite_eq' Finset.univ (enc (f σ)).1 (fun _ => (1 : ℝ))] at hsum
    simp only [Finset.mem_univ, if_true] at hsum
    have : (∑ w' : W, ind (decide (w' = (enc (f σ)).1 ∧ a.2 = (enc (f σ)).2.2 ∧ m ∉ L))) /
        Fintype.card W ≤ 1 / Fintype.card W :=
      div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)
    linarith

lemma step_fin (f : G ≃* G) (enc : G ≃ W × Rs × Γ) (qH qS : ℕ) (y x0 : G) (hy : y = f x0)
    (o : M × G) : IHt f enc qH qS y x0 (.ret o) := by
  intro L n Tr H Gt Ts hI
  obtain ⟨m, σ⟩ := o
  have : Nonempty Rs := ⟨0⟩
  show (finR f enc ((m, σ), (L, n))).lz (fun b _ => ind b) Tr ≤
    (finS f enc y x0 ((m, σ), (H, Gt, L, n))).lz (fun b _ => ind b) Ts + bnd Rs W qH qS L n
  rw [finR, finS]
  have hc0 := bnd_nonneg (Rs := Rs) (W := W) qH qS L n hI.nle hI.lle
  have hc1 := bnd_ge (Rs := Rs) (W := W) qH qS L n hI.nle hI.lle
  cases hw : lk Gt (enc (f σ)).1 with
  | some a =>
    rw [lzR_g_some _ _ _ Tr a (by rw [hI.trg]; exact hw)]
    apply le_lzS_g
    · intro a0 _
      exact fin_h f enc y x0 hy m σ L n H Gt a a0 (H, Gt, L, n) Tr Ts _
        (pssSimG_old _ (H, Gt, L, n) _ a hw) hw hI.trh hI.etrue
        (fun p e he hb => (hI.efalse p e he hb).1) hc0 hc1
    · intro _ a0
      exact fin_h f enc y x0 hy m σ L n H Gt a a0 (H, Gt, L, n) Tr _ _
        (pssSimG_old _ (H, Gt, L, n) _ a hw) hw hI.trh hI.etrue
        (fun p e he hb => (hI.efalse p e he hb).1) hc0 hc1
  | none =>
    have hTr : Tr (.inr (.inl (enc (f σ)).1)) = none := by rw [hI.trg, hw]
    have hTs : Ts (.inr (.inr (.inl (enc (f σ)).1))) = none := by
      by_contra h; exact hI.tsg _ h hw
    rw [lzR_g_none _ _ _ Tr hTr, lzS_g_none _ _ _ Ts hTs]
    apply avg_le_avg
    intro a
    apply fin_h f enc y x0 hy m σ L n H (Gt ++ [((enc (f σ)).1, a)]) a a (H, Gt, L, n) _ _ _
      (pssSimG_new a H Gt L n _ hw) (lk_snoc_self _ hw)
    · intro p; simp [hI.trh]
    · intro p e he hb
      obtain ⟨h1, h2⟩ := hI.etrue p e he hb
      exact ⟨h1, lk_append_some _ h2⟩
    · exact fun p e he hb => (hI.efalse p e he hb).1
    · exact hc0
    · exact hc1

theorem main_ind (f : G ≃* G) (enc : G ≃ W × Rs × Γ) (qH qS : ℕ) (y x0 : G) (hy : y = f x0)
    (c : OComp (PSSQ M Rs W) (PSSR G Rs W Γ) (M × G)) : IHt f enc qH qS y x0 c := by
  induction c with
  | ret o => exact step_fin f enc qH qS y x0 hy o
  | query q k ih =>
    rcases q with p | w | m
    · exact step_h f enc qH qS y x0 p k ih
    · exact step_g f enc qH qS y x0 w k ih
    · exact step_s f enc qH qS y x0 m k ih

end

end PT
end CityPSS

/-! ### from TightFinal -/

namespace CityPSS
namespace PT

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

lemma prob_sum' {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    prob E = (∑ w, if E w then (1 : ℝ) else 0) / Fintype.card Ω := by
  unfold prob
  rw [Finset.sum_boole]
  congr

section
variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {M Rs W Γ : Type}
  [Fintype M] [DecidableEq M] [Fintype Rs] [DecidableEq Rs] [AddCommGroup Rs] [Fintype W]
  [DecidableEq W] [Fintype Γ] [DecidableEq Γ] [Nonempty Γ]

lemma real_eq (f : G ≃* G) (enc : G ≃ W × Rs × Γ) (qH qS : ℕ)
    (A : OAdv (PSSQ M Rs W) (PSSR G Rs W Γ) (M × G)) :
    advPSS f enc qH qS A =
      (∑ ω, Vr f enc qH qS (A.comp ω) ([], 0) (fun _ => none)) / Fintype.card A.Ω := by
  classical
  have : Nonempty W := ⟨(enc 1).1⟩
  have : Nonempty Rs := ⟨0⟩
  unfold advPSS
  rw [prob_sum', Fintype.sum_prod_type]
  have hω : ∀ ω, (∑ t : (M × Rs → W) × (W → Rs × Γ) × (Fin qS → Rs),
      (if pssWins f enc qH qS A (ω, t) then (1 : ℝ) else 0)) =
      (Fintype.card (∀ p, VR M Rs W Γ qS p) : ℝ) * Vr f enc qH qS (A.comp ω) ([], 0) (fun _ => none) := by
    intro ω
    rw [← Equiv.sum_comp (eR M Rs W Γ qS)]
    have hF : ∀ F : (∀ p, VR M Rs W Γ qS p),
        (if pssWins f enc qH qS A (ω, eR M Rs W Γ qS F) then (1 : ℝ) else 0) =
          ind ((gameR f enc qH qS A ω).eval F) := by
      intro F
      have h := eval_gameR f enc qH qS A ω (eR M Rs W Γ qS F).1 (eR M Rs W Γ qS F).2.1
        (eR M Rs W Γ qS F).2.2
      have hF' : ofR (eR M Rs W Γ qS F).1 (eR M Rs W Γ qS F).2.1 (eR M Rs W Γ qS F).2.2 = F :=
        (eR M Rs W Γ qS).left_inv F
      rw [hF'] at h
      by_cases hw : pssWins f enc qH qS A (ω, eR M Rs W Γ qS F)
      · rw [if_pos hw, h.mpr hw]; rfl
      · rw [if_neg hw]
        cases he : (gameR f enc qH qS A ω).eval F
        · rfl
        · exact absurd (h.mp he) hw
    rw [Finset.sum_congr rfl (fun F _ => hF F), eager_lazy]
    unfold Vr gameR
    rw [lz_bind]
  rw [Finset.sum_congr rfl (fun ω _ => hω ω), ← Finset.mul_sum, Fintype.card_prod,
    ← Fintype.card_congr (eR M Rs W Γ qS)]
  have hpos : (0 : ℝ) < Fintype.card (∀ p, VR M Rs W Γ qS p) := by
    exact_mod_cast Fintype.card_pos_iff.mpr
      ⟨ofR (fun _ => (enc 1).1) (fun _ => (0, Classical.arbitrary Γ)) (fun _ => 0)⟩
  push_cast
  field_simp

lemma sim_eq (f : G ≃* G) (enc : G ≃ W × Rs × Γ) (qH qS : ℕ)
    (A : OAdv (PSSQ M Rs W) (PSSR G Rs W Γ) (M × G)) :
    advOW f (pssRed f enc qH qS A) =
      (∑ ω, ∑ x : G, Vs f enc qH qS (f x) x (A.comp ω) ([], [], [], 0) (fun _ => none)) /
        (Fintype.card A.Ω * Fintype.card G) := by
  have : Nonempty W := ⟨(enc 1).1⟩
  have : Nonempty Rs := ⟨0⟩
  unfold advOW
  rw [prob_sum', Fintype.sum_prod_type]
  change (∑ w : A.Ω × (M × Rs → G) × (Fin qS → G) × (W → Rs × Γ) × (Fin qS → Rs), ∑ x : G,
      (if (pssRed f enc qH qS A).run w (f x) = x then (1 : ℝ) else 0)) /
      (Fintype.card ((A.Ω × (M × Rs → G) × (Fin qS → G) × (W → Rs × Γ) × (Fin qS → Rs)) × G)
        : ℝ) = _
  rw [Fintype.sum_prod_type, Fintype.card_prod]
  have hω : ∀ ω, (∑ t : (M × Rs → G) × (Fin qS → G) × (W → Rs × Γ) × (Fin qS → Rs), ∑ x : G,
      (if (pssRed f enc qH qS A).run (ω, t) (f x) = x then (1 : ℝ) else 0)) =
      (Fintype.card (∀ p, VS G M Rs W Γ qS p) : ℝ) *
        ∑ x : G, Vs f enc qH qS (f x) x (A.comp ω) ([], [], [], 0) (fun _ => none) := by
    intro ω
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Equiv.sum_comp (eS G M Rs W Γ qS)]
    have hF : ∀ F : (∀ p, VS G M Rs W Γ qS p),
        (if (pssRed f enc qH qS A).run (ω, eS G M Rs W Γ qS F) (f x) = x then (1 : ℝ) else 0) =
          ind ((gameS f enc qH qS A ω x).eval F) := by
      intro F
      have h := eval_gameS f enc qH qS A ω x (eS G M Rs W Γ qS F).1 (eS G M Rs W Γ qS F).2.1
        (eS G M Rs W Γ qS F).2.2.1 (eS G M Rs W Γ qS F).2.2.2
      have hF' : ofS (eS G M Rs W Γ qS F).1 (eS G M Rs W Γ qS F).2.1 (eS G M Rs W Γ qS F).2.2.1
          (eS G M Rs W Γ qS F).2.2.2 = F := (eS G M Rs W Γ qS).left_inv F
      rw [hF'] at h
      rw [h]
      by_cases hw : (pssRed f enc qH qS A).run (ω, eS G M Rs W Γ qS F) (f x) = x
      · rw [if_pos hw]; simp [hw, ind]
      · rw [if_neg hw]; simp [hw, ind]
    rw [Finset.sum_congr rfl (fun F _ => hF F), eager_lazy]
    unfold Vs gameS
    rw [lz_bind]
  rw [Finset.sum_congr rfl (fun ω _ => hω ω), ← Finset.mul_sum, Fintype.card_prod,
    ← Fintype.card_congr (eS G M Rs W Γ qS)]
  have hpos : (0 : ℝ) < Fintype.card (∀ p, VS G M Rs W Γ qS p) := by
    exact_mod_cast Fintype.card_pos_iff.mpr
      ⟨ofS (fun _ => 1) (fun _ => 1) (fun _ => (0, Classical.arbitrary Γ)) (fun _ => 0)⟩
  push_cast
  field_simp

lemma inv_init (f : G ≃* G) (enc : G ≃ W × Rs × Γ) (qH qS : ℕ) (y : G) :
    Inv f enc qH qS y ([] : List M) 0 (fun _ => none) [] [] (fun _ => none) where
  nle := Nat.zero_le _
  lle := Nat.zero_le _
  hlen := by simp
  glen := by simp
  trh := by intro p; simp
  trg := by intro w; simp
  trr := by intro j h; simp at h
  etrue := by intro p e h; simp at h
  efalse := by intro p e h; simp at h
  tsu := by intro p h; simp at h
  tsv := by intro j h; simp at h
  tsg := by intro w h; simp at h
  tsr := by intro j h; simp at h

theorem pss_tight_main (f : G ≃* G) (enc : G ≃ W × Rs × Γ) (qH qS : ℕ)
    (A : OAdv (PSSQ M Rs W) (PSSR G Rs W Γ) (M × G)) :
    advPSS f enc qH qS A ≤ advOW f (pssRed f enc qH qS A) +
      3 * ((qS : ℝ) + qH + 1) ^ 2 * (1 / Fintype.card Rs + 1 / Fintype.card W) := by
  rw [real_eq, sim_eq]
  set B := bnd Rs W qH qS ([] : List M) 0 with hB
  have hstep : ∀ ω x, Vr f enc qH qS (A.comp ω) ([], 0) (fun _ => none) ≤
      Vs f enc qH qS (f x) x (A.comp ω) ([], [], [], 0) (fun _ => none) + B := by
    intro ω x
    exact main_ind f enc qH qS (f x) x rfl (A.comp ω) [] 0 _ [] [] _ (inv_init f enc qH qS (f x))
  have hBle : B ≤ 3 * ((qS : ℝ) + qH + 1) ^ 2 * (1 / Fintype.card Rs + 1 / Fintype.card W) := by
    rw [hB]; unfold bnd Kc
    simp only [CharP.cast_eq_zero, List.length_nil, sub_zero]
    have h0 : (0 : ℝ) ≤ (1 / Fintype.card Rs + 1 / Fintype.card W) := by positivity
    have h1 : (0 : ℝ) ≤ ((qS : ℝ) + qH + 1) ^ 2 := by positivity
    nlinarith
  have hΩ : (0 : ℝ) < Fintype.card A.Ω := by exact_mod_cast Fintype.card_pos
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have key : (∑ ω, Vr f enc qH qS (A.comp ω) ([], 0) (fun _ => none)) / Fintype.card A.Ω ≤
      (∑ ω, ∑ x : G, Vs f enc qH qS (f x) x (A.comp ω) ([], [], [], 0) (fun _ => none)) /
        (Fintype.card A.Ω * Fintype.card G) + B := by
    rw [div_add' _ _ _ (by positivity), div_le_div_iff₀ hΩ (by positivity)]
    have : (∑ ω, Vr f enc qH qS (A.comp ω) ([], 0) (fun _ => none)) * Fintype.card G ≤
        ∑ ω, ∑ x : G, (Vs f enc qH qS (f x) x (A.comp ω) ([], [], [], 0) (fun _ => none) + B) := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro ω _
      calc Vr f enc qH qS (A.comp ω) ([], 0) (fun _ => none) * Fintype.card G
          = ∑ _x : G, Vr f enc qH qS (A.comp ω) ([], 0) (fun _ => none) := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun x _ => hstep ω x
    have e : (∑ ω, ∑ x : G, (Vs f enc qH qS (f x) x (A.comp ω) ([], [], [], 0) (fun _ => none) + B))
        = (∑ ω, ∑ x : G, Vs f enc qH qS (f x) x (A.comp ω) ([], [], [], 0) (fun _ => none)) +
          Fintype.card A.Ω * Fintype.card G * B := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    rw [e] at this
    nlinarith
  linarith

end

end PT
end CityPSS


open CityPSS CityPSS.PT in
theorem solution {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {M Rs W Γ : Type}
    [Fintype M] [DecidableEq M] [Fintype Rs] [DecidableEq Rs] [AddCommGroup Rs] [Fintype W]
    [DecidableEq W] [Fintype Γ] [DecidableEq Γ] [Nonempty Γ]
    (f : G ≃* G) (enc : G ≃ W × Rs × Γ) (qH qS : ℕ)
    (A : OAdv (PSSQ M Rs W) (PSSR G Rs W Γ) (M × G)) :
    advPSS f enc qH qS A ≤ advOW f (pssRed f enc qH qS A) +
      3 * ((qS : ℝ) + qH + 1) ^ 2 * (1 / Fintype.card Rs + 1 / Fintype.card W) :=
  pss_tight_main f enc qH qS A
