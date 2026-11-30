-- Prove2me | solution 1 for IOM.switching_lemma
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-27T21:06:50.816231+00:00
-- url     : https://prove2.me/submissions/f18a5a73-6167-40fe-b2dc-87014810b30a

import Definitions.hex_98.hex_24.Def_IOM_GCM
import Theorems.hex_8a.hex_67.Thm_IOM_fundamental_lemma
import Mathlib.Tactic

/-! Generic lazy-sampling machinery for `OracleAdv`. -/

namespace IOM.SW

open OracleAdv

theorem bind_congr' {α β : Type} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [(PMF.apply_eq_zero_iff p a).2 ha, zero_mul, zero_mul]

theorem map_congr' {α β : Type} (p : PMF α) (f g : α → β)
    (h : ∀ a ∈ p.support, f a = g a) : p.map f = p.map g :=
  bind_congr' p _ _ fun a ha => by rw [Function.comp_apply, Function.comp_apply, h a ha]

/-- Simulation of one stateful oracle by another through a state map. -/
theorem sim {Q R S1 S2 : Type} (f : S1 → S2) (Inv : S1 → Prop)
    (O1 : S1 → Q → PMF (R × S1)) (O2 : S2 → Q → PMF (R × S2))
    (hmap : ∀ s x, Inv s → (O1 s x).map (fun rs => (rs.1, f rs.2)) = O2 (f s) x)
    (hinv : ∀ s x rs, Inv s → rs ∈ (O1 s x).support → Inv rs.2) (A : OracleAdv Q R) :
    ∀ s, Inv s → (A.runState O1 s).map (fun z => (z.1, f z.2)) = A.runState O2 (f s) := by
  induction A with
  | ret b => intro s _; simp [runState, PMF.pure_map]
  | query x k ih =>
    intro s hs
    simp only [runState]
    rw [PMF.map_bind, bind_congr' _ _ (fun rs => runState O2 (k rs.1) (f rs.2))
      (fun rs hrs => ih rs.1 rs.2 (hinv s x rs hs hrs)), ← hmap s x hs, PMF.bind_map]
    rfl
  | sample p k ih =>
    intro s hs
    simp only [runState]
    rw [PMF.map_bind]
    congr 1; funext i; exact ih i s hs

/-- Running against a fixed deterministic oracle. -/
noncomputable def evalDet {Q R : Type} (f : Q → R) : OracleAdv Q R → PMF Bool
  | ret b => PMF.pure b
  | query x k => evalDet f (k (f x))
  | sample p k => p.bind fun i => evalDet f (k i)

theorem run_pure_eq {Q R : Type} (f : Q → R) (A : OracleAdv Q R) :
    A.run (fun x => PMF.pure (f x)) = evalDet f A := by
  unfold OracleAdv.run
  induction A with
  | ret b => simp [runState, evalDet, PMF.pure_map]
  | query x k ih =>
    simp only [runState, evalDet, PMF.pure_map, PMF.pure_bind] at ih ⊢; exact ih _
  | sample p k ih =>
    simp only [runState, evalDet, PMF.map_bind] at ih ⊢; congr 1; funext i; exact ih i

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] [Inhabited Ω]

/-- Uniform distribution on a finset (junk `pure default` when empty). -/
noncomputable def unif (C : Finset Ω) : PMF Ω :=
  if h : C.Nonempty then PMF.uniformOfFinset C h else PMF.pure default

theorem unif_of_nonempty (C : Finset Ω) (h : C.Nonempty) : unif C = PMF.uniformOfFinset C h :=
  dif_pos h

theorem mem_support_unif {C : Finset Ω} (h : C.Nonempty) {σ : Ω} (hσ : σ ∈ (unif C).support) :
    σ ∈ C := by
  rw [unif_of_nonempty C h, PMF.mem_support_uniformOfFinset_iff] at hσ; exact hσ

/-- The lazy-sampling oracle on a set of candidate oracles. -/
noncomputable def lazy {Q R : Type} [DecidableEq R] (ev : Ω → Q → R) (C : Finset Ω) (x : Q) :
    PMF (R × Finset Ω) :=
  (unif C).map fun σ => (ev σ x, C.filter fun τ => ev τ x = ev σ x)

theorem decomp {β : Type} [DecidableEq β] (C : Finset Ω) (hC : C.Nonempty) (g : Ω → β) :
    (unif C).bind (fun σ => unif (C.filter fun τ => g τ = g σ)) = unif C := by
  ext τ
  rw [PMF.bind_apply, tsum_fintype, unif_of_nonempty C hC]
  have key : ∀ σ, PMF.uniformOfFinset C hC σ * unif (C.filter fun τ => g τ = g σ) τ =
      if σ ∈ C.filter (fun σ => g σ = g τ) ∧ τ ∈ C then
        (C.card : ENNReal)⁻¹ * ((C.filter fun τ' => g τ' = g τ).card : ENNReal)⁻¹ else 0 := by
    intro σ
    by_cases hσ : σ ∈ C
    · have hne : (C.filter fun τ => g τ = g σ).Nonempty := ⟨σ, by simp [hσ]⟩
      rw [unif_of_nonempty _ hne, PMF.uniformOfFinset_apply_of_mem (ha := hσ), PMF.uniformOfFinset_apply]
      by_cases h2 : g σ = g τ
      · by_cases h3 : τ ∈ C
        · simp [hσ, h2, h3]
        · simp [h3]
      · have : τ ∉ C.filter fun τ => g τ = g σ := by simp [Ne.symm h2]
        simp [this, h2]
    · rw [PMF.uniformOfFinset_apply_of_notMem (ha := hσ), zero_mul]; simp [hσ]
  simp only [key]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  by_cases hτ : τ ∈ C
  · rw [PMF.uniformOfFinset_apply_of_mem (ha := hτ)]
    have hset : (Finset.univ.filter fun σ => σ ∈ C.filter (fun σ => g σ = g τ) ∧ τ ∈ C) =
        C.filter (fun σ => g σ = g τ) := by
      ext σ; simp [hτ]
    rw [hset]
    have hc : ((C.filter fun τ' => g τ' = g τ).card : ENNReal) ≠ 0 := by
      have : τ ∈ C.filter fun τ' => g τ' = g τ := by simp [hτ]
      exact_mod_cast (Finset.card_pos.2 ⟨τ, this⟩).ne'
    rw [mul_comm ((C.card : ENNReal)⁻¹), ← mul_assoc, ENNReal.mul_inv_cancel hc
      (ENNReal.natCast_ne_top _), one_mul]
  · rw [PMF.uniformOfFinset_apply_of_notMem (ha := hτ)]
    have hset : (Finset.univ.filter fun σ => σ ∈ C.filter (fun σ => g σ = g τ) ∧ τ ∈ C) = ∅ := by
      ext σ; simp [hτ]
    rw [hset]; simp

theorem lazy_eq {Q R : Type} [DecidableEq R] (ev : Ω → Q → R) (A : OracleAdv Q R) :
    ∀ C : Finset Ω, C.Nonempty →
      (unif C).bind (fun σ => evalDet (ev σ) A) = (A.runState (lazy ev) C).map Prod.fst := by
  induction A with
  | ret b => intro C _; simp [evalDet, runState, PMF.bind_const, PMF.pure_map]
  | query x k ih =>
    intro C hC
    simp only [evalDet, runState, lazy, PMF.bind_map, PMF.map_bind]
    calc ((unif C).bind fun σ => evalDet (ev σ) (k (ev σ x)))
        = (unif C).bind (fun σ => (unif (C.filter fun τ => ev τ x = ev σ x)).bind
            fun τ => evalDet (ev τ) (k (ev τ x))) := by
          rw [← PMF.bind_bind, decomp C hC (fun τ => ev τ x)]
      _ = _ := by
          refine bind_congr' _ _ _ fun σ hσ => ?_
          have hσC := mem_support_unif hC hσ
          have hne : (C.filter fun τ => ev τ x = ev σ x).Nonempty := ⟨σ, by simp [hσC]⟩
          simp only [Function.comp_apply]
          rw [← ih _ _ hne]
          refine bind_congr' _ _ _ fun τ hτ => ?_
          have := mem_support_unif hne hτ
          simp only [Finset.mem_filter] at this
          rw [this.2]
  | sample p k ih =>
    intro C hC
    simp only [evalDet, runState, PMF.map_bind]
    rw [PMF.bind_comm]
    congr 1; funext i; exact ih i C hC

theorem map_unif_eq {β : Type} [DecidableEq β] (C : Finset Ω) (hC : C.Nonempty) (g : Ω → β)
    (Y : Finset β) (hY : Y.Nonempty) (hmaps : ∀ σ ∈ C, g σ ∈ Y)
    (hfib : ∀ y ∈ Y, ∀ y' ∈ Y,
      (C.filter fun σ => g σ = y).card ≤ (C.filter fun σ => g σ = y').card) :
    (unif C).map g = PMF.uniformOfFinset Y hY := by
  obtain ⟨y0, hy0⟩ := id hY
  set c := (C.filter fun σ => g σ = y0).card
  have hall : ∀ y ∈ Y, (C.filter fun σ => g σ = y).card = c := fun y hy =>
    le_antisymm (hfib y hy y0 hy0) (hfib y0 hy0 y hy)
  have hcard : C.card = Y.card * c := by
    rw [Finset.card_eq_sum_card_fiberwise (f := g) (t := Y) (fun σ hσ => hmaps σ hσ),
      Finset.sum_congr rfl hall, Finset.sum_const, smul_eq_mul]
  have hc0 : c ≠ 0 := by
    intro h; rw [h, mul_zero] at hcard; exact (Finset.card_pos.2 hC).ne' hcard
  have hY0 : Y.card ≠ 0 := Finset.card_ne_zero.2 ⟨y0, hy0⟩
  ext y
  rw [PMF.map_apply, tsum_fintype, unif_of_nonempty C hC, PMF.uniformOfFinset_apply]
  have key : ∀ σ, (if y = g σ then PMF.uniformOfFinset C hC σ else 0) =
      if σ ∈ C.filter (fun σ => g σ = y) then (C.card : ENNReal)⁻¹ else 0 := by
    intro σ
    by_cases hσ : σ ∈ C
    · rw [PMF.uniformOfFinset_apply_of_mem (ha := hσ)]; simp [hσ, eq_comm]
    · rw [PMF.uniformOfFinset_apply_of_notMem (ha := hσ)]; simp [hσ]
  refine (Finset.sum_congr rfl (g := fun σ => if σ ∈ C.filter (fun σ => g σ = y) then
    (C.card : ENNReal)⁻¹ else 0) fun σ _ => by convert key σ).trans ?_
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  by_cases hy : y ∈ Y
  · rw [if_pos hy, hall y hy, hcard, Nat.cast_mul,
      ENNReal.mul_inv (Or.inl (by exact_mod_cast hY0)) (Or.inl (ENNReal.natCast_ne_top _)),
      mul_comm ((Y.card : ENNReal)⁻¹), ← mul_assoc,
      ENNReal.mul_inv_cancel (by exact_mod_cast hc0) (ENNReal.natCast_ne_top _), one_mul]
  · rw [if_neg hy]
    have : (C.filter fun σ => g σ = y) = ∅ := by
      ext σ; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hσ h; exact hy (h ▸ hmaps σ hσ)
    rw [this]; simp

end IOM.SW

/-! Tables, the permutation and function candidate sets, and the games S0, S1. -/

namespace IOM.SW

open OracleAdv

variable {α : Type} [Fintype α] [DecidableEq α] [Inhabited α]

/-- A partial table `x ↦ y`. -/
abbrev Tbl (α : Type) := α → Option α
/-- Game state: a table and the flag `bad`. -/
abbrev St (α : Type) := Tbl α × Bool

def rng (T : Tbl α) : Finset α := Finset.univ.filter fun y => ∃ a, T a = some y
def dom (T : Tbl α) : Finset α := Finset.univ.filter fun a => (T a).isSome

def ext0 (T : Tbl α) : Finset (Equiv.Perm α) :=
  Finset.univ.filter fun σ => ∀ a y, T a = some y → σ a = y
def ext1 (T : Tbl α) : Finset (α → α) :=
  Finset.univ.filter fun ρ => ∀ a y, T a = some y → ρ a = y

theorem mem_ext0 {T : Tbl α} {σ : Equiv.Perm α} : σ ∈ ext0 T ↔ ∀ a y, T a = some y → σ a = y := by
  simp [ext0]
theorem mem_ext1 {T : Tbl α} {ρ : α → α} : ρ ∈ ext1 T ↔ ∀ a y, T a = some y → ρ a = y := by
  simp [ext1]
theorem mem_rng {T : Tbl α} {y : α} : y ∈ rng T ↔ ∃ a, T a = some y := by simp [rng]

theorem ext0_none : ext0 (fun _ : α => (none : Option α)) = Finset.univ := by
  ext σ; simp [ext0]
theorem ext1_none : ext1 (fun _ : α => (none : Option α)) = Finset.univ := by
  ext σ; simp [ext1]

theorem upd_iff {T : Tbl α} {x y : α} (hx : T x = none) (f : α → α) :
    (∀ a b, Function.update T x (some y) a = some b → f a = b) ↔
      (∀ a b, T a = some b → f a = b) ∧ f x = y := by
  constructor
  · intro h
    refine ⟨fun a b hab => ?_, h x y (by simp)⟩
    have ha : a ≠ x := by rintro rfl; rw [hx] at hab; cases hab
    exact h a b (by rw [Function.update_of_ne ha]; exact hab)
  · rintro ⟨h, hσ⟩ a b hab
    by_cases ha : a = x
    · subst ha; simp only [Function.update_self, Option.some.injEq] at hab; rw [← hab]; exact hσ
    · rw [Function.update_of_ne ha] at hab; exact h a b hab

theorem filter_ext0 (T : Tbl α) (x y : α) (hx : T x = none) :
    (ext0 T).filter (fun τ => τ x = y) = ext0 (Function.update T x (some y)) := by
  ext σ
  rw [Finset.mem_filter, mem_ext0, mem_ext0, upd_iff hx]

theorem filter_ext1 (T : Tbl α) (x y : α) (hx : T x = none) :
    (ext1 T).filter (fun τ => τ x = y) = ext1 (Function.update T x (some y)) := by
  ext σ
  rw [Finset.mem_filter, mem_ext1, mem_ext1, upd_iff hx]

theorem eval_notMem_rng {T : Tbl α} {x : α} (hx : T x = none) {σ : Equiv.Perm α}
    (hσ : σ ∈ ext0 T) : σ x ∉ rng T := by
  rw [mem_rng]; rintro ⟨a, ha⟩
  have h1 := (mem_ext0.1 hσ) a _ ha
  have h2 := σ.injective h1
  subst h2; rw [hx] at ha; cases ha

theorem swap_mem {T : Tbl α} {x : α} (hx : T x = none) {σ : Equiv.Perm α} (hσ : σ ∈ ext0 T)
    {y' : α} (hy' : y' ∉ rng T) :
    Equiv.swap (σ x) y' * σ ∈ ext0 T ∧ (Equiv.swap (σ x) y' * σ) x = y' := by
  refine ⟨mem_ext0.2 fun a b hab => ?_, by simp [Equiv.Perm.mul_apply]⟩
  have h1 := mem_ext0.1 hσ a b hab
  have hb : b ≠ y' := fun h => hy' (mem_rng.2 ⟨a, h ▸ hab⟩)
  have hb2 : b ≠ σ x := by
    intro h; rw [← h1] at h; have := σ.injective h; subst this; rw [hx] at hab; cases hab
  rw [Equiv.Perm.mul_apply, h1, Equiv.swap_apply_of_ne_of_ne hb2 hb]

theorem ext0_update_nonempty {T : Tbl α} {x : α} (hx : T x = none) (hs : (ext0 T).Nonempty)
    {y' : α} (hy' : y' ∉ rng T) : (ext0 (Function.update T x (some y'))).Nonempty := by
  obtain ⟨σ, hσ⟩ := hs
  rw [← filter_ext0 T x y' hx]
  exact ⟨_, Finset.mem_filter.2 (swap_mem hx hσ hy')⟩

theorem ext1_nonempty (T : Tbl α) : (ext1 T).Nonempty :=
  ⟨fun a => (T a).getD a, mem_ext1.2 fun a b hab => by simp [hab]⟩

theorem marg0 {T : Tbl α} {x : α} (hx : T x = none) (hne : (ext0 T).Nonempty)
    (hY : (rng T)ᶜ.Nonempty) :
    (unif (ext0 T)).map (fun σ => σ x) = PMF.uniformOfFinset (rng T)ᶜ hY := by
  refine map_unif_eq _ hne _ _ hY (fun σ hσ => Finset.mem_compl.2 (eval_notMem_rng hx hσ)) ?_
  intro y hy y' hy'
  refine Finset.card_le_card_of_injOn (fun σ => Equiv.swap y y' * σ) ?_ ?_
  · intro σ hσ
    have hσ' := Finset.mem_filter.1 (Finset.mem_coe.1 hσ)
    have := swap_mem hx hσ'.1 (Finset.mem_compl.1 hy')
    rw [hσ'.2] at this
    exact Finset.mem_coe.2 (Finset.mem_filter.2 this)
  · intro σ _ τ _ h
    exact mul_left_cancel h

theorem marg1 {T : Tbl α} {x : α} (hx : T x = none) :
    (unif (ext1 T)).map (fun ρ => ρ x) = PMF.uniformOfFintype α := by
  refine map_unif_eq _ (ext1_nonempty T) _ _ Finset.univ_nonempty (fun _ _ => Finset.mem_univ _) ?_
  intro y _ y' _
  refine Finset.card_le_card_of_injOn (fun ρ => Function.update ρ x y') ?_ ?_
  · intro ρ hρ
    have hρ' := Finset.mem_filter.1 (Finset.mem_coe.1 hρ)
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨mem_ext1.2 fun a b hab => ?_, by simp⟩)
    have ha : a ≠ x := by rintro rfl; rw [hx] at hab; cases hab
    show Function.update ρ x y' a = b
    rw [Function.update_of_ne ha]; exact mem_ext1.1 hρ'.1 a b hab
  · intro ρ hρ τ hτ h
    have hρ' := (Finset.mem_filter.1 (Finset.mem_coe.1 hρ)).2
    have hτ' := (Finset.mem_filter.1 (Finset.mem_coe.1 hτ)).2
    funext a
    by_cases ha : a = x
    · subst ha; rw [hρ', hτ']
    · have := congrFun h a
      simp only [Function.update_of_ne ha] at this
      exact this

/-- Game S1 (random function, lazily sampled; `bad` on a range collision). -/
noncomputable def O1 (s : St α) (x : α) : PMF (α × St α) :=
  match s.1 x with
  | some y => PMF.pure (y, s)
  | none => (PMF.uniformOfFintype α).bind fun y =>
      PMF.pure (y, (Function.update s.1 x (some y), s.2 || decide (y ∈ rng s.1)))

/-- Game S0 (random permutation, lazily sampled; on a range collision set `bad` and resample). -/
noncomputable def O0 (s : St α) (x : α) : PMF (α × St α) :=
  match s.1 x with
  | some y => PMF.pure (y, s)
  | none => (PMF.uniformOfFintype α).bind fun y =>
      if y ∈ rng s.1 then
        (unif (rng s.1)ᶜ).map fun y' => (y', (Function.update s.1 x (some y'), true))
      else PMF.pure (y, (Function.update s.1 x (some y), s.2))

theorem resample (R : Finset α) (hR : Rᶜ.Nonempty) :
    (PMF.uniformOfFintype α).bind (fun y => if y ∈ R then unif Rᶜ else PMF.pure y) = unif Rᶜ := by
  rw [unif_of_nonempty _ hR]
  ext y'
  rw [PMF.bind_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply]
  by_cases hy' : y' ∈ R
  · have hn : y' ∉ Rᶜ := by simpa using hy'
    rw [PMF.uniformOfFinset_apply_of_notMem (ha := hn)]
    refine Finset.sum_eq_zero fun y _ => ?_
    split_ifs with h
    · rw [PMF.uniformOfFinset_apply_of_notMem (ha := hn), mul_zero]
    · rw [PMF.pure_apply, if_neg (by rintro rfl; exact h hy'), mul_zero]
  · have hy'c : y' ∈ Rᶜ := Finset.mem_compl.2 hy'
    rw [PMF.uniformOfFinset_apply_of_mem (ha := hy'c)]
    have key : ∀ y, (Fintype.card α : ENNReal)⁻¹ *
        (if y ∈ R then PMF.uniformOfFinset Rᶜ hR y' else PMF.pure y y') =
        (Fintype.card α : ENNReal)⁻¹ * ((if y ∈ R then (Rᶜ.card : ENNReal)⁻¹ else 0) +
          (if y = y' then 1 else 0)) := by
      intro y; congr 1
      by_cases hy : y ∈ R
      · rw [if_pos hy, if_pos hy, PMF.uniformOfFinset_apply_of_mem (ha := hy'c),
          if_neg (by rintro rfl; exact hy' hy), add_zero]
      · rw [if_neg hy, if_neg hy, zero_add, PMF.pure_apply]
        by_cases e : y = y' <;> simp [e, Ne.symm]
    have e : ∀ y, (if y ∈ R then PMF.uniformOfFinset Rᶜ hR else PMF.pure y) y' =
        if y ∈ R then PMF.uniformOfFinset Rᶜ hR y' else PMF.pure y y' := fun y => by
      split_ifs <;> rfl
    simp only [e]
    rw [Finset.sum_congr rfl fun y _ => key y, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hm : (Rᶜ.card : ENNReal) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 hR).ne'
    have hN : (Fintype.card α : ENNReal) = R.card + Rᶜ.card := by
      exact_mod_cast (Finset.card_add_card_compl R).symm
    have hN0 : (Fintype.card α : ENNReal) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [show (R.card : ENNReal) * (Rᶜ.card : ENNReal)⁻¹ + 1 =
        (R.card + Rᶜ.card) * (Rᶜ.card : ENNReal)⁻¹ by
          rw [add_mul, ENNReal.mul_inv_cancel hm (ENNReal.natCast_ne_top _)],
      ← hN, ← mul_assoc, ENNReal.inv_mul_cancel hN0 (ENNReal.natCast_ne_top _), one_mul]

theorem hmap0 (s : St α) (x : α) (hs : (ext0 s.1).Nonempty) :
    (O0 s x).map (fun rs => (rs.1, ext0 rs.2.1)) =
      lazy (fun (σ : Equiv.Perm α) (x : α) => σ x) (ext0 s.1) x := by
  unfold lazy
  rcases hx : s.1 x with _ | y
  · simp only [O0, hx]
    have hY : (rng s.1)ᶜ.Nonempty := by
      obtain ⟨σ, hσ⟩ := hs; exact ⟨σ x, Finset.mem_compl.2 (eval_notMem_rng hx hσ)⟩
    have e1 : ((unif (ext0 s.1)).map fun σ => (σ x, (ext0 s.1).filter fun τ => τ x = σ x)) =
        ((unif (ext0 s.1)).map fun σ => σ x).map
          (fun y => (y, ext0 (Function.update s.1 x (some y)))) := by
      rw [PMF.map_comp]; congr 1; funext σ; simp [Function.comp, filter_ext0 s.1 x _ hx]
    rw [e1, marg0 hx hs hY, ← unif_of_nonempty _ hY, PMF.map_bind]
    conv_rhs => rw [← resample (rng s.1) hY, PMF.map_bind]
    congr 1; funext y
    split_ifs <;> simp [PMF.map_comp, PMF.pure_map, Function.comp_def]
  · simp only [O0, hx, PMF.pure_map]
    have : ∀ σ ∈ (unif (ext0 s.1)).support,
        (σ x, (ext0 s.1).filter fun τ => τ x = σ x) = (y, ext0 s.1) := by
      intro σ hσ
      have hσ' := mem_support_unif hs hσ
      have e : σ x = y := mem_ext0.1 hσ' x y hx
      rw [e]; congr 1; ext τ
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hτ; exact mem_ext0.1 hτ x y hx
    rw [map_congr' _ _ (fun _ => (y, ext0 s.1)) this]
    exact (PMF.map_const _ _).symm

theorem hinv0 (s : St α) (x : α) (rs : α × St α) (hs : (ext0 s.1).Nonempty)
    (hrs : rs ∈ (O0 s x).support) : (ext0 rs.2.1).Nonempty := by
  rcases hx : s.1 x with _ | y
  · simp only [O0, hx, PMF.mem_support_bind_iff] at hrs
    obtain ⟨y, -, hy⟩ := hrs
    split_ifs at hy with h
    · rw [PMF.mem_support_map_iff] at hy
      obtain ⟨y', hy', rfl⟩ := hy
      have hY : (rng s.1)ᶜ.Nonempty := by
        obtain ⟨σ, hσ⟩ := hs; exact ⟨σ x, Finset.mem_compl.2 (eval_notMem_rng hx hσ)⟩
      exact ext0_update_nonempty hx hs (Finset.mem_compl.1 (mem_support_unif hY hy'))
    · rw [PMF.mem_support_pure_iff] at hy
      subst hy
      exact ext0_update_nonempty hx hs h
  · simp only [O0, hx, PMF.mem_support_pure_iff] at hrs
    subst hrs; exact hs

theorem hmap1 (s : St α) (x : α) :
    (O1 s x).map (fun rs => (rs.1, ext1 rs.2.1)) =
      lazy (fun (ρ : α → α) (x : α) => ρ x) (ext1 s.1) x := by
  unfold lazy
  rcases hx : s.1 x with _ | y
  · simp only [O1, hx]
    have e1 : ((unif (ext1 s.1)).map fun ρ => (ρ x, (ext1 s.1).filter fun τ => τ x = ρ x)) =
        ((unif (ext1 s.1)).map fun ρ => ρ x).map
          (fun y => (y, ext1 (Function.update s.1 x (some y)))) := by
      rw [PMF.map_comp]; congr 1; funext σ; simp [Function.comp, filter_ext1 s.1 x _ hx]
    rw [e1, marg1 hx, PMF.map_bind]
    simp [PMF.pure_map]
    rfl
  · simp only [O1, hx, PMF.pure_map]
    have : ∀ σ ∈ (unif (ext1 s.1)).support,
        (σ x, (ext1 s.1).filter fun τ => τ x = σ x) = (y, ext1 s.1) := by
      intro σ hσ
      have hσ' := mem_support_unif (ext1_nonempty _) hσ
      have e : σ x = y := mem_ext1.1 hσ' x y hx
      rw [e]; congr 1; ext τ
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hτ; exact mem_ext1.1 hτ x y hx
    rw [map_congr' _ _ (fun _ => (y, ext1 s.1)) this]
    exact (PMF.map_const _ _).symm

theorem hO01 (s : St α) (x r : α) (s' : St α) (hs : s.2 = false) (hs' : s'.2 = false) :
    O0 s x (r, s') = O1 s x (r, s') := by
  rcases hx : s.1 x with _ | y
  · simp only [O0, O1, hx, PMF.bind_apply]
    refine tsum_congr fun y => ?_
    congr 1
    by_cases hy : y ∈ rng s.1
    · rw [if_pos hy, PMF.map_apply, PMF.pure_apply]
      have hne : (r, s') ≠ (y, (Function.update s.1 x (some y), s.2 || decide (y ∈ rng s.1))) := by
        intro h; have := congrArg (fun z => z.2.2) h; simp [hy, hs'] at this
      rw [if_neg hne]
      refine ENNReal.tsum_eq_zero.2 fun y' => ?_
      rw [if_neg]; intro h; have := congrArg (fun z => z.2.2) h; simp [hs'] at this
    · rw [if_neg hy]; simp [hy, hs]
  · simp only [O0, O1, hx]

theorem hG0 (s : St α) (x r : α) (s' : St α) (hs : s.2 = true) (h : (r, s') ∈ (O0 s x).support) :
    s'.2 = true := by
  rcases hx : s.1 x with _ | y
  · simp only [O0, hx, PMF.mem_support_bind_iff] at h
    obtain ⟨y, -, hy⟩ := h
    split_ifs at hy
    · rw [PMF.mem_support_map_iff] at hy
      obtain ⟨y', -, e⟩ := hy
      rw [← (Prod.mk.inj e).2]
    · rw [PMF.mem_support_pure_iff] at hy
      rw [(Prod.mk.inj hy).2]; exact hs
  · simp only [O0, hx, PMF.mem_support_pure_iff] at h
    rw [(Prod.mk.inj h).2]; exact hs

theorem hG1 (s : St α) (x r : α) (s' : St α) (hs : s.2 = true) (h : (r, s') ∈ (O1 s x).support) :
    s'.2 = true := by
  rcases hx : s.1 x with _ | y
  · simp only [O1, hx, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
    obtain ⟨y, -, hy⟩ := h
    rw [(Prod.mk.inj hy).2]; simp [hs]
  · simp only [O1, hx, PMF.mem_support_pure_iff] at h
    rw [(Prod.mk.inj h).2]; exact hs

end IOM.SW

/-! The probability that S1 sets `bad`, and the assembly. -/

namespace IOM.SW

open OracleAdv

/-- `∑_{i < m} (k + i) / N`. -/
noncomputable def B (N k m : ℕ) : ENNReal :=
  ∑ i ∈ Finset.range m, ((k + i : ℕ) : ENNReal) * (N : ENNReal)⁻¹

theorem B_mono (N k m : ℕ) : B N k m ≤ B N k (m + 1) := by
  unfold B; rw [Finset.sum_range_succ]; exact le_self_add

theorem B_succ (N k m : ℕ) : B N k (m + 1) = (k : ENNReal) * (N : ENNReal)⁻¹ + B N (k + 1) m := by
  unfold B; rw [Finset.sum_range_succ', add_comm]
  congr 1
  all_goals first
    | (refine Finset.sum_congr rfl fun i _ => ?_; push_cast; ring)
    | simp

theorem len_le {Q R : Type} [Inhabited R] (q : ℕ) (A : OracleAdv Q R) :
    ∀ h, A.AllPaths (fun _ _ => True) (fun h => h.length ≤ q) h → h.length ≤ q := by
  induction A with
  | ret b => intro h hA; exact hA
  | query x k ih =>
    intro h hA
    have := ih default _ (hA default trivial)
    simp only [List.length_append, List.length_singleton] at this
    omega
  | sample p k ih =>
    intro h hA
    obtain ⟨i, hi⟩ := p.support_nonempty
    exact ih i h (hA i hi)

variable {α : Type} [Fintype α] [DecidableEq α] [Inhabited α]

theorem toOuter_le_one {β : Type} (P : PMF β) (s : Set β) : P.toOuterMeasure s ≤ 1 := by
  rw [PMF.toOuterMeasure_apply, ← P.tsum_coe]
  exact ENNReal.tsum_le_tsum fun z => Set.indicator_le_self _ _ z

theorem card_dom_update {T : Tbl α} {x y : α} (hx : T x = none) :
    (dom (Function.update T x (some y))).card = (dom T).card + 1 := by
  have : dom (Function.update T x (some y)) = insert x (dom T) := by
    ext a
    by_cases ha : a = x
    · subst ha; simp [dom]
    · simp [dom, ha, Function.update_of_ne ha]
  rw [this, Finset.card_insert_of_notMem]
  simp [dom, hx]

theorem card_rng_le (T : Tbl α) : (rng T).card ≤ (dom T).card := by
  refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (s := dom T)
    (f := fun a => (T a).getD a))
  intro y hy
  obtain ⟨a, ha⟩ := mem_rng.1 hy
  exact Finset.mem_image.2 ⟨a, by simp [dom, ha], by simp [ha]⟩

theorem bad_bound (q : ℕ) (A : OracleAdv α α) :
    ∀ h, A.AllPaths (fun _ _ => True) (fun h => h.length ≤ q) h → ∀ T : Tbl α,
      (A.runState O1 (T, false)).toOuterMeasure {z | z.2.2 = true} ≤
        B (Fintype.card α) (dom T).card (q - h.length) := by
  induction A with
  | ret b =>
    intro h _ T
    simp only [runState]
    rw [PMF.toOuterMeasure_pure_apply, if_neg (by simp)]
    exact bot_le
  | query x k ih =>
    intro h hA T
    have hlen : h.length + 1 ≤ q := by
      have := len_le q (k default) _ (hA default trivial); simpa using this
    have hm : q - h.length = (q - (h.length + 1)) + 1 := by omega
    have hl : ∀ y : α, (h ++ [(x, y)]).length = h.length + 1 := by simp
    rcases hx : T x with _ | y
    · simp only [runState, O1, hx, PMF.bind_bind, PMF.pure_bind, Bool.false_or]
      rw [PMF.toOuterMeasure_bind_apply, tsum_fintype]
      simp only [PMF.uniformOfFintype_apply]
      set N := Fintype.card α
      set B' := B N ((dom T).card + 1) (q - (h.length + 1))
      have hterm : ∀ y : α, ((k y).runState O1 (Function.update T x (some y),
          decide (y ∈ rng T))).toOuterMeasure {z | z.2.2 = true} ≤
            (if y ∈ rng T then 1 else 0) + B' := by
        intro y
        by_cases hy : y ∈ rng T
        · simp only [hy, decide_true, if_true]; exact le_add_right (toOuter_le_one _ _)
        · simp only [hy, decide_false, if_false, zero_add]
          have := ih y _ (hA y trivial) (Function.update T x (some y))
          rwa [card_dom_update hx, hl] at this
      have hN0 : (N : ENNReal) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      calc ∑ y, (N : ENNReal)⁻¹ * ((k y).runState O1
              (Function.update T x (some y), decide (y ∈ rng T))).toOuterMeasure {z | z.2.2 = true}
          ≤ ∑ y : α, ((N : ENNReal)⁻¹ * (if y ∈ rng T then 1 else 0) + (N : ENNReal)⁻¹ * B') :=
            Finset.sum_le_sum fun y _ => by rw [← mul_add]; gcongr; exact hterm y
        _ = (N : ENNReal)⁻¹ * (rng T).card + B' := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter,
              Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_const,
              Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
              ENNReal.mul_inv_cancel hN0 (ENNReal.natCast_ne_top _), one_mul]
        _ ≤ ((dom T).card : ENNReal) * (N : ENNReal)⁻¹ + B' := by
            rw [mul_comm]
            have : ((rng T).card : ENNReal) ≤ (dom T).card := by exact_mod_cast card_rng_le T
            gcongr
        _ = B N (dom T).card (q - h.length) := by rw [hm, B_succ]
    · simp only [runState, O1, hx, PMF.pure_bind]
      calc _ ≤ B (Fintype.card α) (dom T).card (q - (h ++ [(x, y)]).length) :=
            ih y _ (hA y trivial) T
        _ ≤ _ := by rw [hl, hm]; exact B_mono _ _ _
  | sample p k ih =>
    intro h hA T
    simp only [runState]
    rw [PMF.toOuterMeasure_bind_apply]
    calc ∑' i, p i * ((k i).runState O1 (T, false)).toOuterMeasure {z | z.2.2 = true}
        ≤ ∑' i, p i * B (Fintype.card α) (dom T).card (q - h.length) := by
          refine ENNReal.tsum_le_tsum fun i => ?_
          by_cases hi : i ∈ p.support
          · gcongr; exact ih i h (hA i hi) T
          · rw [(PMF.apply_eq_zero_iff p i).2 hi, zero_mul, zero_mul]
      _ = _ := by rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

theorem prob_perm (A : OracleAdv α α) :
    (PMF.uniformOfFintype (Equiv.Perm α)).bind (fun π => A.run fun x => PMF.pure (π x)) =
      (A.runState O0 ((fun _ => none), false)).map Prod.fst := by
  have hsim := sim (fun s : St α => ext0 s.1) (fun s => (ext0 s.1).Nonempty) O0
    (lazy (fun (σ : Equiv.Perm α) (x : α) => σ x)) hmap0 hinv0 A ((fun _ => none), false)
    (by rw [ext0_none]; exact Finset.univ_nonempty)
  calc (PMF.uniformOfFintype (Equiv.Perm α)).bind (fun π => A.run fun x => PMF.pure (π x))
      = (unif (Finset.univ : Finset (Equiv.Perm α))).bind (fun σ => evalDet (fun x => σ x) A) := by
        rw [unif_of_nonempty _ Finset.univ_nonempty]
        congr 1; funext σ; exact run_pure_eq _ A
    _ = (A.runState (lazy (fun (σ : Equiv.Perm α) (x : α) => σ x)) Finset.univ).map Prod.fst :=
        lazy_eq (fun (σ : Equiv.Perm α) (x : α) => σ x) A Finset.univ Finset.univ_nonempty
    _ = _ := by
        rw [← ext0_none, ← hsim, PMF.map_comp]; rfl

theorem prob_func (A : OracleAdv α α) :
    (PMF.uniformOfFintype (α → α)).bind (fun ρ => A.run fun x => PMF.pure (ρ x)) =
      (A.runState O1 ((fun _ => none), false)).map Prod.fst := by
  have hsim := sim (fun s : St α => ext1 s.1) (fun _ => True) O1
    (lazy (fun (ρ : α → α) (x : α) => ρ x)) (fun s x _ => hmap1 s x) (fun _ _ _ _ _ => trivial)
    A ((fun _ => none), false) trivial
  calc (PMF.uniformOfFintype (α → α)).bind (fun ρ => A.run fun x => PMF.pure (ρ x))
      = (unif (Finset.univ : Finset (α → α))).bind (fun ρ => evalDet (fun x => ρ x) A) := by
        rw [unif_of_nonempty _ Finset.univ_nonempty]
        congr 1; funext σ; exact run_pure_eq _ A
    _ = (A.runState (lazy (fun (ρ : α → α) (x : α) => ρ x)) Finset.univ).map Prod.fst :=
        lazy_eq (fun (ρ : α → α) (x : α) => ρ x) A Finset.univ Finset.univ_nonempty
    _ = _ := by
        rw [← ext1_none, ← hsim, PMF.map_comp]; rfl

theorem main (q : ℕ) (A : OracleAdv α α)
    (hA : A.AllPaths (fun _ _ => True) (fun h => h.length ≤ q) []) :
    |prOne ((PMF.uniformOfFintype (Equiv.Perm α)).bind fun π => A.run fun x => PMF.pure (π x)) -
        prOne ((PMF.uniformOfFintype (α → α)).bind fun ρ => A.run fun x => PMF.pure (ρ x))| ≤
      (B (Fintype.card α) 0 q).toReal := by
  rw [prob_perm, prob_func]
  set s0 : St α := ((fun _ => none), false)
  have fl1 := IOM.fundamental_lemma (fun s : St α => s.2) (PMF.pure s0) (PMF.pure s0) O0 O1
    (fun _ _ => rfl) hO01 hG0 hG1 A
  have fl2 := IOM.fundamental_lemma (fun s : St α => s.2) (PMF.pure s0) (PMF.pure s0) O1 O0
    (fun _ _ => rfl) (fun s x r s' hs hs' => (hO01 s x r s' hs hs').symm) hG1 hG0 A
  simp only [PMF.pure_bind] at fl1 fl2
  have hb := bad_bound q A [] hA (fun _ => none)
  have hdom : (dom (fun _ : α => (none : Option α))).card = 0 := by simp [dom]
  rw [hdom, List.length_nil, Nat.sub_zero] at hb
  have hfin : B (Fintype.card α) 0 q ≠ ⊤ := by
    unfold B; exact ENNReal.sum_ne_top.2 fun i _ =>
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (by simp [Fintype.card_ne_zero])
  have hb1 := ENNReal.toReal_mono hfin hb
  rw [abs_sub_le_iff]
  constructor
  · rw [fl1.2] at fl1; linarith [fl1.1]
  · linarith [fl2.1]

end IOM.SW

open IOM in
theorem solution (n : ℕ) (hn : 1 ≤ n) (q : ℕ)
    (A : OracleAdv (BitVec n) (BitVec n))
    (hA : A.AllPaths (fun _ _ => True) (fun h => h.length ≤ q) []) :
    |prOne ((PMF.uniformOfFintype (Equiv.Perm (BitVec n))).bind fun π => A.run fun x => PMF.pure (π x)) -
        prOne ((PMF.uniformOfFintype (BitVec n → BitVec n)).bind fun ρ => A.run fun x => PMF.pure (ρ x))| ≤
      (q : ℝ) * (q - 1) / 2 ^ (n + 1) := by
  refine (IOM.SW.main q A hA).trans (le_of_eq ?_)
  unfold IOM.SW.B
  have hc : Fintype.card (BitVec n) = 2 ^ n := by
    rw [Fintype.card_congr BitVec.equivFin.toEquiv, Fintype.card_fin]
  try simp only [Nat.zero_add]
  rw [hc]
  rw [← Finset.sum_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ← Nat.cast_sum,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  have h2 := Finset.sum_range_id_mul_two q
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  · have : ((∑ i ∈ Finset.range q, i : ℕ) : ℝ) * 2 = (q : ℝ) * ((q : ℝ) - 1) := by
      rw [← Nat.cast_ofNat, ← Nat.cast_mul, h2, Nat.cast_mul, Nat.cast_sub hq, Nat.cast_one]
    rw [pow_succ]
    push_cast at this ⊢
    field_simp
    linarith
