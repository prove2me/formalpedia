-- Prove2me | solution 1 for ThreeSumFuture.paired_support_positive_potential
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T03:48:34.079586+00:00
-- url     : https://prove2.me/submissions/8a47fe33-1b72-4c02-aadd-f700d6a5bffc

module

public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

public section

open scoped BigOperators

set_option maxHeartbeats 1200000

theorem solution {F V W S P : Type} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    [Fintype S] [Fintype P] (rep : S ↪ P) (f : S → V) (g : S → W)
    (hf : Function.Injective f) (hg : Function.Injective g) (k : ℕ)
    (weight : (Fin k → P) → ℕ)
    (hpos : ∀ e : Fin k → S, LinearIndependent F (f ∘ e) →
      LinearIndependent F (g ∘ e) → 0 < weight (rep ∘ e)) :
    (∏ j ∈ Finset.range k, (Fintype.card S - 2 * Fintype.card F ^ j)) ≤
      ∑ e : Fin k → P, weight e := by
  classical
  let Good (j : ℕ) := {e : Fin j → S // LinearIndependent F (f ∘ e) ∧
    LinearIndependent F (g ∘ e)}
  let forbidden {T : Type} [AddCommGroup T] [Module F T]
      (a : S → T) {j : ℕ} (v : Fin j → T) :=
    Finset.univ.filter fun s : S => a s ∈ Submodule.span F (Set.range v)
  have bound {T : Type} [AddCommGroup T] [Module F T] (a : S → T)
      (ha : Function.Injective a) {j : ℕ} (v : Fin j → T)
      (hv : LinearIndependent F v) : (forbidden a v).card ≤ Fintype.card F ^ j := by
    let toSpan (s : ↥(forbidden a v)) : Submodule.span F (Set.range v) :=
      ⟨a s.val, (Finset.mem_filter.mp s.property).2⟩
    have hinj : Function.Injective toSpan := fun x y h => Subtype.ext (ha (congrArg Subtype.val h))
    let coordinates := (Module.Basis.span hv).equivFun
    have hle := Fintype.card_le_of_injective (coordinates ∘ toSpan)
      (coordinates.injective.comp hinj)
    simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using hle
  have count : ∀ j : ℕ, (∏ i ∈ Finset.range j,
      (Fintype.card S - 2 * Fintype.card F ^ i)) ≤ Fintype.card (Good j) := by
    intro j
    induction j with
    | zero =>
      have : Nonempty (Good 0) := ⟨⟨Fin.elim0, linearIndependent_empty_type, linearIndependent_empty_type⟩⟩
      have hcard := Fintype.card_pos_iff.mpr this
      simpa using (show 1 ≤ Fintype.card (Good 0) by omega)
    | succ j ih =>
      let next (e : Good j) := Finset.univ \ (forbidden f (f ∘ e.val) ∪ forbidden g (g ∘ e.val))
      have hnext (e : Good j) : Fintype.card S - 2 * Fintype.card F ^ j ≤ (next e).card := by
        have hbad := (Finset.card_union_le _ _).trans
          (Nat.add_le_add (bound f hf _ e.property.1) (bound g hg _ e.property.2))
        dsimp [next]
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
        omega
      let extend (x : (e : Good j) × ↥(next e)) : Good (j+1) := by
        refine ⟨Fin.cons x.2.val x.1.val, ?_, ?_⟩
        · have h := (Finset.mem_sdiff.mp x.2.property).2
          rw [Fin.comp_cons]
          exact x.1.property.1.finCons (fun hm => h (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)))
        · have h := (Finset.mem_sdiff.mp x.2.property).2
          rw [Fin.comp_cons]
          exact x.1.property.2.finCons (fun hm => h (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)))
      have hext : Function.Injective extend := by
        rintro ⟨e,x⟩ ⟨e',x'⟩ h
        have hcons := congrArg (fun z : Good (j+1) => z.val) h
        dsimp only [extend] at hcons
        have he : e = e' := Subtype.ext (funext fun i => by simpa using congrFun hcons i.succ)
        subst e'
        have hx : x = x' := Subtype.ext (congrFun hcons 0)
        cases hx
        rfl
      rw [Finset.prod_range_succ]
      calc
        _ ≤ Fintype.card (Good j) * (Fintype.card S - 2 * Fintype.card F ^ j) :=
          Nat.mul_le_mul_right _ ih
        _ = ∑ _e : Good j, (Fintype.card S - 2 * Fintype.card F ^ j) := by simp
        _ ≤ ∑ e : Good j, (next e).card := Finset.sum_le_sum fun e _ => hnext e
        _ = Fintype.card ((e : Good j) × ↥(next e)) := by simp [Fintype.card_sigma]
        _ ≤ _ := Fintype.card_le_of_injective extend hext
  let pos := Finset.univ.filter fun e : Fin k → P => 0 < weight e
  let lift (e : Good k) : ↥pos := ⟨rep ∘ e.val,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos _ e.property.1 e.property.2⟩⟩
  have hinj : Function.Injective lift := by
    intro a b h
    apply Subtype.ext
    funext i
    exact rep.injective (congrFun (congrArg Subtype.val h) i)
  calc
    _ ≤ Fintype.card (Good k) := count k
    _ ≤ Fintype.card ↥pos := Fintype.card_le_of_injective lift hinj
    _ = ∑ _e ∈ pos, 1 := by simp
    _ ≤ ∑ e ∈ pos, weight e := Finset.sum_le_sum fun e he => (Finset.mem_filter.mp he).2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
