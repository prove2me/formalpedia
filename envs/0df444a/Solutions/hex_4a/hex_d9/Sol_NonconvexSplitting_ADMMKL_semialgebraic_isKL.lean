-- Prove2me | solution 1 for NonconvexSplitting.ADMMKL.semialgebraic_isKL
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:07:42.012228+00:00
-- url     : https://prove2.me/submissions/0647ce3c-9b43-4dea-9a19-ed608f15a993

import Mathlib
import Definitions.hex_26.hex_64.Def_NonconvexSplitting_ADMMKL_Semialgebraic
import Theorems.hex_cb.hex_c8.Thm_NonsmoothLojasiewicz_Continuous_tarski_seidenberg_parametric
import Definitions.hex_e4.hex_d9.Def_NonconvexSplitting_Shared_StandingAssumptions
import Definitions.hex_09.hex_98.Def_NonconvexSplitting_Shared_LimitingSubdiff
import Definitions.hex_5e.hex_ae.Def_NonconvexSplitting_ADMMKL_KLProperty
import Definitions.hex_9f.hex_48.Def_NonsmoothLojasiewicz_Continuous_IsSubanalytic
import Definitions.hex_dd.hex_b5.Def_NonsmoothLojasiewicz_Continuous_slope
import Definitions.hex_f9.hex_43.Def_NonsmoothLojasiewicz_Continuous_LojIneqAt
import Theorems.hex_c2.hex_c9.Thm_NonsmoothLojasiewicz_Continuous_lojasiewicz_continuous_subanalytic

section Part0
open MvPolynomial

namespace NonconvexSplitting.ADMMKL.SA

/-- A basic semi-algebraic set. -/
def basic {N : ℕ} (e l : Finset (MvPolynomial (Fin N) ℝ)) : Set (Fin N → ℝ) :=
  {v | (∀ p ∈ e, MvPolynomial.eval v p = 0) ∧ ∀ g ∈ l, MvPolynomial.eval v g < 0}

theorem iff_list {N : ℕ} (S : Set (Fin N → ℝ)) :
    IsSemialgebraicSet S ↔ ∃ L : List (Finset (MvPolynomial (Fin N) ℝ) ×
      Finset (MvPolynomial (Fin N) ℝ)), S = {v | ∃ a ∈ L, v ∈ basic a.1 a.2} := by
  constructor
  · rintro ⟨K, eqs, lts, rfl⟩
    refine ⟨List.ofFn (fun i => (eqs i, lts i)), ?_⟩
    ext v
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, List.mem_ofFn, basic]
    constructor
    · rintro ⟨i, hi⟩; exact ⟨_, ⟨i, rfl⟩, hi⟩
    · rintro ⟨a, ⟨i, rfl⟩, hi⟩; exact ⟨i, hi⟩
  · rintro ⟨L, rfl⟩
    refine ⟨L.length, fun i => (L.get i).1, fun i => (L.get i).2, ?_⟩
    ext v
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, basic]
    constructor
    · rintro ⟨a, ha, hv⟩
      obtain ⟨i, rfl⟩ := List.mem_iff_get.1 ha
      exact ⟨i, hv⟩
    · rintro ⟨i, hv⟩
      exact ⟨L.get i, List.get_mem L i, hv⟩

theorem basic_isSA {N : ℕ} (e l : Finset (MvPolynomial (Fin N) ℝ)) :
    IsSemialgebraicSet (basic e l) := by
  rw [iff_list]
  exact ⟨[(e, l)], by ext v; simp⟩

theorem empty {N : ℕ} : IsSemialgebraicSet (∅ : Set (Fin N → ℝ)) := by
  rw [iff_list]; exact ⟨[], by ext v; simp⟩

theorem univ {N : ℕ} : IsSemialgebraicSet (Set.univ : Set (Fin N → ℝ)) := by
  have := basic_isSA (N := N) ∅ ∅
  convert this using 1
  ext v; simp [basic]

theorem union {N : ℕ} {S T : Set (Fin N → ℝ)} (hS : IsSemialgebraicSet S)
    (hT : IsSemialgebraicSet T) : IsSemialgebraicSet (S ∪ T) := by
  rw [iff_list] at *
  obtain ⟨L1, rfl⟩ := hS
  obtain ⟨L2, rfl⟩ := hT
  refine ⟨L1 ++ L2, ?_⟩
  ext v
  simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_append]
  constructor
  · rintro (⟨a, ha, h⟩ | ⟨a, ha, h⟩)
    · exact ⟨a, Or.inl ha, h⟩
    · exact ⟨a, Or.inr ha, h⟩
  · rintro ⟨a, (ha | ha), h⟩
    · exact Or.inl ⟨a, ha, h⟩
    · exact Or.inr ⟨a, ha, h⟩

theorem basic_inter {N : ℕ} (e l e' l' : Finset (MvPolynomial (Fin N) ℝ)) :
    basic e l ∩ basic e' l' = basic (by classical exact e ∪ e') (by classical exact l ∪ l') := by
  classical
  ext v
  simp only [basic, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_union]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨fun p hp => hp.elim (h1 p) (h3 p), fun g hg => hg.elim (h2 g) (h4 g)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun p hp => h1 p (Or.inl hp), fun g hg => h2 g (Or.inl hg)⟩,
      fun p hp => h1 p (Or.inr hp), fun g hg => h2 g (Or.inr hg)⟩

theorem inter {N : ℕ} {S T : Set (Fin N → ℝ)} (hS : IsSemialgebraicSet S)
    (hT : IsSemialgebraicSet T) : IsSemialgebraicSet (S ∩ T) := by
  classical
  rw [iff_list] at *
  obtain ⟨L1, rfl⟩ := hS
  obtain ⟨L2, rfl⟩ := hT
  refine ⟨L1.flatMap (fun a => L2.map (fun b => (a.1 ∪ b.1, a.2 ∪ b.2))), ?_⟩
  ext v
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨⟨a, ha, h1⟩, b, hb, h2⟩
    refine ⟨(a.1 ∪ b.1, a.2 ∪ b.2), ⟨a, ha, b, hb, rfl⟩, ?_⟩
    have : v ∈ basic a.1 a.2 ∩ basic b.1 b.2 := ⟨h1, h2⟩
    rw [basic_inter] at this
    convert this
  · rintro ⟨c, ⟨a, ha, b, hb, rfl⟩, h⟩
    have : v ∈ basic a.1 a.2 ∩ basic b.1 b.2 := by rw [basic_inter]; convert h
    exact ⟨⟨a, ha, this.1⟩, b, hb, this.2⟩

theorem biUnion_finset {N : ℕ} {ι : Type*} (s : Finset ι) (S : ι → Set (Fin N → ℝ))
    (h : ∀ i ∈ s, IsSemialgebraicSet (S i)) : IsSemialgebraicSet (⋃ i ∈ s, S i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (empty (N := N))
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact union (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem biInter_finset {N : ℕ} {ι : Type*} (s : Finset ι) (S : ι → Set (Fin N → ℝ))
    (h : ∀ i ∈ s, IsSemialgebraicSet (S i)) : IsSemialgebraicSet (⋂ i ∈ s, S i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (univ (N := N))
  | insert a s ha ih =>
    rw [Finset.set_biInter_insert]
    exact inter (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem zero_set {N : ℕ} (p : MvPolynomial (Fin N) ℝ) :
    IsSemialgebraicSet {v : Fin N → ℝ | MvPolynomial.eval v p = 0} := by
  convert basic_isSA {p} ∅ using 1
  ext v; simp [basic]

theorem neg_set {N : ℕ} (p : MvPolynomial (Fin N) ℝ) :
    IsSemialgebraicSet {v : Fin N → ℝ | MvPolynomial.eval v p < 0} := by
  convert basic_isSA ∅ {p} using 1
  ext v; simp [basic]

theorem nonpos_set {N : ℕ} (p : MvPolynomial (Fin N) ℝ) :
    IsSemialgebraicSet {v : Fin N → ℝ | MvPolynomial.eval v p ≤ 0} := by
  convert union (zero_set p) (neg_set p) using 1
  ext v; simp [le_iff_eq_or_lt]

theorem compl_basic {N : ℕ} (e l : Finset (MvPolynomial (Fin N) ℝ)) :
    IsSemialgebraicSet (basic e l)ᶜ := by
  have : (basic e l)ᶜ = (⋃ p ∈ e, ({v | MvPolynomial.eval v p < 0} ∪
      {v | MvPolynomial.eval v (-p) < 0})) ∪
      ⋃ g ∈ l, ({v | MvPolynomial.eval v g = 0} ∪ {v | MvPolynomial.eval v (-g) < 0}) := by
    ext v
    simp only [basic, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion,
      map_neg, neg_neg_iff_pos, exists_prop]
    constructor
    · intro hv
      by_cases h1 : ∀ p ∈ e, MvPolynomial.eval v p = 0
      · right
        push Not at hv
        obtain ⟨g, hg, hg'⟩ := hv h1
        exact ⟨g, hg, (eq_or_lt_of_le hg').imp Eq.symm id⟩
      · left
        push Not at h1
        obtain ⟨p, hp, hp'⟩ := h1
        exact ⟨p, hp, lt_or_gt_of_ne hp'⟩
    · rintro (⟨p, hp, hp'⟩ | ⟨g, hg, hg'⟩) ⟨h1, h2⟩
      · rcases hp' with h | h <;> linarith [h1 p hp]
      · rcases hg' with h | h <;> linarith [h2 g hg]
  rw [this]
  exact union (biUnion_finset _ _ fun p _ => union (neg_set _) (neg_set _))
    (biUnion_finset _ _ fun g _ => union (zero_set _) (neg_set _))

theorem compl {N : ℕ} {S : Set (Fin N → ℝ)} (hS : IsSemialgebraicSet S) :
    IsSemialgebraicSet Sᶜ := by
  obtain ⟨K, eqs, lts, rfl⟩ := hS
  have : (⋃ i, {v : Fin N → ℝ | (∀ p ∈ eqs i, MvPolynomial.eval v p = 0) ∧
      ∀ g ∈ lts i, MvPolynomial.eval v g < 0})ᶜ = ⋂ i ∈ (Finset.univ : Finset (Fin K)),
      (basic (eqs i) (lts i))ᶜ := by
    ext v; simp [basic]
  rw [this]
  exact biInter_finset _ _ fun i _ => compl_basic _ _

theorem eval_bind₁' {N K : ℕ} (q : Fin N → MvPolynomial (Fin K) ℝ) (w : Fin K → ℝ)
    (p : MvPolynomial (Fin N) ℝ) :
    MvPolynomial.eval w (bind₁ q p) = MvPolynomial.eval (fun i => MvPolynomial.eval w (q i)) p :=
  eval₂Hom_bind₁ (RingHom.id ℝ) w q p

/-- Preimage under a polynomial map `ℝᴷ → ℝᴺ`. -/
theorem preimage_poly {N K : ℕ} (q : Fin N → MvPolynomial (Fin K) ℝ) {S : Set (Fin N → ℝ)}
    (hS : IsSemialgebraicSet S) :
    IsSemialgebraicSet ((fun w : Fin K → ℝ => fun i => MvPolynomial.eval w (q i)) ⁻¹' S) := by
  classical
  obtain ⟨K', eqs, lts, rfl⟩ := hS
  refine ⟨K', fun i => (eqs i).image (bind₁ q), fun i => (lts i).image (bind₁ q), ?_⟩
  ext w
  simp [eval_bind₁']


/-- The ring hom `p ↦ (v ↦ p(v))`. -/
noncomputable def evalFun (N : ℕ) : MvPolynomial (Fin N) ℝ →+* ((Fin N → ℝ) → ℝ) :=
  RingHom.pi fun v => MvPolynomial.eval v

/-- The subring of polynomial functions. -/
noncomputable def polyRing (N : ℕ) : Subring ((Fin N → ℝ) → ℝ) := (evalFun N).range

noncomputable def toR (N : ℕ) : MvPolynomial (Fin N) ℝ →+* polyRing N :=
  (evalFun N).rangeRestrict

/-- View a polynomial in `N+1` variables as a polynomial in the last variable with
coefficients polynomial functions of the first `N`. -/
noncomputable def lastPoly (N : ℕ) : MvPolynomial (Fin (N + 1)) ℝ →+* Polynomial (polyRing N) :=
  eval₂Hom ((Polynomial.C).comp ((toR N).comp MvPolynomial.C))
    (fun i => Fin.lastCases Polynomial.X (fun j => Polynomial.C (toR N (X j))) i)

theorem lastPoly_eval {N : ℕ} (p : MvPolynomial (Fin (N + 1)) ℝ) (a : Fin N → ℝ) (t : ℝ) :
    (((lastPoly N p).map ((Pi.evalRingHom (fun _ : Fin N → ℝ => ℝ) a).comp
      (polyRing N).subtype)).eval t) = MvPolynomial.eval (Fin.snoc a t : Fin (N + 1) → ℝ) p := by
  let ψ : Polynomial (polyRing N) →+* ℝ := (Polynomial.evalRingHom t).comp
    (Polynomial.mapRingHom ((Pi.evalRingHom (fun _ : Fin N → ℝ => ℝ) a).comp (polyRing N).subtype))
  have key : ψ.comp (lastPoly N) = MvPolynomial.eval (Fin.snoc a t : Fin (N + 1) → ℝ) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [ψ, lastPoly, toR, evalFun]
    · intro i
      induction i using Fin.lastCases with
      | last => simp [ψ, lastPoly]
      | cast j =>
        simp only [ψ, lastPoly, toR, evalFun, RingHom.coe_comp, Function.comp_apply,
          coe_eval₂Hom, eval₂_X, Fin.lastCases_castSucc, Polynomial.coe_mapRingHom,
          Polynomial.map_C, Polynomial.coe_evalRingHom, Polynomial.eval_C,
          coe_eval₂Hom, RingHom.coe_comp, Subring.coe_subtype, Pi.evalRingHom_apply]
        rw [MvPolynomial.eval_X, Fin.snoc_castSucc]
        show ((RingHom.pi fun v => MvPolynomial.eval v) (X j)) a = a j
        simp
  exact congrArg (fun φ : MvPolynomial (Fin (N + 1)) ℝ →+* ℝ => φ p) key

theorem exists_basic {N : ℕ} (e l : Finset (MvPolynomial (Fin (N + 1)) ℝ)) :
    IsSemialgebraicSet {v : Fin N → ℝ | ∃ t : ℝ, (Fin.snoc v t : Fin (N + 1) → ℝ) ∈ basic e l} := by
  classical
  have TS := NonsmoothLojasiewicz.Continuous.tarski_seidenberg_parametric (polyRing N)
    (e.disjSum l) (fun k => Sum.elim (fun p => lastPoly N p) (fun p => lastPoly N p) k)
    (fun k => Sum.elim (fun _ => (0 : SignType)) (fun _ => (-1 : SignType)) k)
    {S | IsSemialgebraicSet S} ?_ ?_ ?_
  · convert (show IsSemialgebraicSet _ from TS) using 2
    ext a
    simp only [Set.mem_ofPred_eq, basic]
    refine exists_congr fun t => ?_
    constructor
    · rintro ⟨h1, h2⟩ k hk
      cases k with
      | inl p =>
        simp only [Sum.elim_inl, lastPoly_eval, sign_eq_zero_iff]
        exact h1 p (Finset.inl_mem_disjSum.1 hk)
      | inr g =>
        simp only [Sum.elim_inr, lastPoly_eval, sign_eq_neg_one_iff]
        exact h2 g (Finset.inr_mem_disjSum.1 hk)
    · intro h
      refine ⟨fun p hp => ?_, fun g hg => ?_⟩
      · have := h (Sum.inl p) (Finset.inl_mem_disjSum.2 hp)
        simpa only [Sum.elim_inl, lastPoly_eval, sign_eq_zero_iff] using this
      · have := h (Sum.inr g) (Finset.inr_mem_disjSum.2 hg)
        simpa only [Sum.elim_inr, lastPoly_eval, sign_eq_neg_one_iff] using this
  · rintro f ⟨p, rfl⟩
    show IsSemialgebraicSet _
    convert neg_set (-p) using 2
    ext v; simp [evalFun]
  · intro S hS; exact compl hS
  · intro S hS T hT; exact inter hS hT

/-- Tarski–Seidenberg: projection along the last coordinate. -/
theorem exists_last {N : ℕ} {S : Set (Fin (N + 1) → ℝ)} (hS : IsSemialgebraicSet S) :
    IsSemialgebraicSet {v : Fin N → ℝ | ∃ t : ℝ, (Fin.snoc v t : Fin (N + 1) → ℝ) ∈ S} := by
  rw [iff_list] at hS
  obtain ⟨L, rfl⟩ := hS
  have : {v : Fin N → ℝ | ∃ t : ℝ, (Fin.snoc v t : Fin (N + 1) → ℝ) ∈
      {v | ∃ a ∈ L, v ∈ basic a.1 a.2}} = ⋃ a ∈ L.toFinset,
      {v : Fin N → ℝ | ∃ t : ℝ, (Fin.snoc v t : Fin (N + 1) → ℝ) ∈ basic a.1 a.2} := by
    classical
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, List.mem_toFinset, exists_prop]
    constructor
    · rintro ⟨t, a, ha, h⟩; exact ⟨a, ha, t, h⟩
    · rintro ⟨a, ha, t, h⟩; exact ⟨t, a, ha, h⟩
  rw [this]
  exact biUnion_finset _ _ fun a _ => exists_basic _ _


/-- Tarski–Seidenberg: projection along the last `K` coordinates. -/
theorem exists_append {N K : ℕ} {S : Set (Fin (N + K) → ℝ)} (hS : IsSemialgebraicSet S) :
    IsSemialgebraicSet {v : Fin N → ℝ | ∃ w : Fin K → ℝ, Fin.append v w ∈ S} := by
  induction K with
  | zero =>
    have heq : {v : Fin N → ℝ | ∃ w : Fin 0 → ℝ, Fin.append v w ∈ S} =
        (S : Set (Fin N → ℝ)) := by
      ext v
      have happ : ∀ w : Fin 0 → ℝ, Fin.append v w = v := fun w => by
        funext i; exact Fin.append_left v w i
      constructor
      · rintro ⟨w, hw⟩; rwa [happ] at hw
      · intro hv; exact ⟨Fin.elim0, by rwa [happ]⟩
    rw [heq]; exact hS
  | succ K ih =>
    have hT := exists_last (N := N + K) (S := S) hS
    convert ih hT using 2
    ext v
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨Fin.init w, w (Fin.last K), ?_⟩
      rw [← Fin.append_snoc, Fin.snoc_init_self]; exact hw
    · rintro ⟨w, t, hw⟩
      exact ⟨Fin.snoc w t, by rw [Fin.append_snoc]; exact hw⟩

/-- The epigraph `{(u, r) | f u ≤ r}` (last coordinate `r`) of a semi-algebraic function with
values in `(-∞, +∞]` is semi-algebraic. -/
theorem epigraph {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → EReal} (hbot : ∀ u, f u ≠ ⊥)
    (hf : IsSemialgebraicFn f) :
    IsSemialgebraicSet {v : Fin (N + 1) → ℝ |
      f (WithLp.toLp 2 (Fin.init v)) ≤ ((v (Fin.last N) : ℝ) : EReal)} := by
  let σ : Fin (N + 1) → Fin (N + 2) :=
    Fin.lastCases (Fin.last (N + 1)) (fun j => (j.castSucc).castSucc)
  let q : Fin (N + 1) → MvPolynomial (Fin (N + 2)) ℝ := fun i => X (σ i)
  have h1 := preimage_poly q hf
  have h2 := nonpos_set (N := N + 2) (X (Fin.last (N + 1)) - X ((Fin.last N).castSucc))
  have h3 := exists_last (inter h1 h2)
  convert h3 using 2
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff, q, MvPolynomial.eval_X,
    map_sub]
  have hinit : ∀ t : ℝ, Fin.init (fun i => (Fin.snoc v t : Fin (N + 2) → ℝ) (σ i)) =
      Fin.init v := by
    intro t; funext j; simp [σ, Fin.init]
  have hlast : ∀ t : ℝ, (Fin.snoc v t : Fin (N + 2) → ℝ) (σ (Fin.last N)) = t := by
    intro t; simp [σ]
  have hcs : ∀ t : ℝ, (Fin.snoc v t : Fin (N + 2) → ℝ) ((Fin.last N).castSucc) =
      v (Fin.last N) := by
    intro t; simp
  simp only [hinit, hlast, hcs, Fin.snoc_last, sub_nonpos]
  constructor
  · intro hle
    have htop : f (WithLp.toLp 2 (Fin.init v)) ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hle
    refine ⟨(f (WithLp.toLp 2 (Fin.init v))).toReal, (EReal.coe_toReal htop (hbot _)).symm, ?_⟩
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal htop (hbot _)]
    exact hle
  · rintro ⟨t, ht, htle⟩
    rw [ht]; exact EReal.coe_le_coe_iff.2 htle

end NonconvexSplitting.ADMMKL.SA
end Part0

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! SubanalyticLib L0a: the semianalytic sets of BDL Def 2.1(i) form a Boolean algebra.
Everything is phrased through `LocForm V A` (the normal form of `A` on one open `V`). -/

open Filter Topology
section TopOpen
open NonsmoothLojasiewicz.Continuous

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace SubanalyticLib

section LocForm

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- `A` has the semianalytic normal form on `V`. -/
def LocForm (V A : Set X) : Prop :=
  ∃ (p q : ℕ) (F G : Fin p → Fin q → X → ℝ),
    (∀ i j, AnalyticOnNhd ℝ (F i j) V ∧ AnalyticOnNhd ℝ (G i j) V) ∧
    A ∩ V = V ∩ ⋃ i : Fin p, ⋂ j : Fin q, {x | F i j x = 0 ∧ 0 < G i j x}

theorem LocForm.congr {V A A' : Set X} (h : LocForm V A) (hA : A ∩ V = A' ∩ V) :
    LocForm V A' := by
  obtain ⟨p, q, F, G, hFG, hEq⟩ := h
  exact ⟨p, q, F, G, hFG, hA ▸ hEq⟩

theorem LocForm.mono {V V' A : Set X} (h : LocForm V A) (hV : V' ⊆ V) : LocForm V' A := by
  obtain ⟨p, q, F, G, hFG, hEq⟩ := h
  refine ⟨p, q, F, G, fun i j => ⟨(hFG i j).1.mono hV, (hFG i j).2.mono hV⟩, ?_⟩
  have h1 : A ∩ V' = (A ∩ V) ∩ V' := by
    rw [Set.inter_assoc, Set.inter_eq_right.mpr hV]
  rw [h1, hEq]
  ext x
  simp only [Set.mem_inter_iff]
  constructor
  · rintro ⟨⟨_, h⟩, hx⟩; exact ⟨hx, h⟩
  · rintro ⟨hx, h⟩; exact ⟨⟨hV hx, h⟩, hx⟩

/-- Raise the number of conjuncts by padding with the trivial condition `0 = 0 ∧ 0 < 1`. -/
theorem LocForm.pad {V A : Set X} {p q : ℕ} {F G : Fin p → Fin q → X → ℝ}
    (hFG : ∀ i j, AnalyticOnNhd ℝ (F i j) V ∧ AnalyticOnNhd ℝ (G i j) V)
    (hEq : A ∩ V = V ∩ ⋃ i : Fin p, ⋂ j : Fin q, {x | F i j x = 0 ∧ 0 < G i j x})
    (q' : ℕ) (hq : q ≤ q') :
    ∃ F' G' : Fin p → Fin q' → X → ℝ,
      (∀ i j, AnalyticOnNhd ℝ (F' i j) V ∧ AnalyticOnNhd ℝ (G' i j) V) ∧
      A ∩ V = V ∩ ⋃ i : Fin p, ⋂ j : Fin q', {x | F' i j x = 0 ∧ 0 < G' i j x} := by
  refine ⟨fun i j x => if h : (j : ℕ) < q then F i ⟨j, h⟩ x else 0,
    fun i j x => if h : (j : ℕ) < q then G i ⟨j, h⟩ x else 1, ?_, ?_⟩
  · intro i j
    by_cases h : (j : ℕ) < q
    · simp only [h, dite_true]
      exact hFG i ⟨j, h⟩
    · simp only [h, dite_false]
      exact ⟨analyticOnNhd_const, analyticOnNhd_const⟩
  · rw [hEq]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hx, i, hi⟩
      refine ⟨hx, i, fun j => ?_⟩
      by_cases h : (j : ℕ) < q
      · simp only [h, dite_true]; exact hi ⟨j, h⟩
      · simp only [h, dite_false]; norm_num
    · rintro ⟨hx, i, hi⟩
      refine ⟨hx, i, fun j => ?_⟩
      have := hi ⟨j, lt_of_lt_of_le j.2 hq⟩
      simpa only [j.2, dite_true] using this

theorem locForm_empty (V : Set X) : LocForm V (∅ : Set X) :=
  ⟨0, 0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩

theorem locForm_univ (V : Set X) : LocForm V (Set.univ : Set X) :=
  ⟨1, 0, fun _ j => j.elim0, fun _ j => j.elim0, fun _ j => j.elim0, by
    rw [Set.univ_inter]; ext x
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter]
    exact ⟨fun h => ⟨h, 0, fun j => j.elim0⟩, fun h => h.1⟩⟩

theorem locForm_basic {V : Set X} {F G : X → ℝ} (hF : AnalyticOnNhd ℝ F V)
    (hG : AnalyticOnNhd ℝ G V) : LocForm V {x | F x = 0 ∧ 0 < G x} := by
  refine ⟨1, 1, fun _ _ => F, fun _ _ => G, fun _ _ => ⟨hF, hG⟩, ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter, Set.mem_setOf_eq]
  constructor
  · rintro ⟨h, hx⟩; exact ⟨hx, 0, fun _ => h⟩
  · rintro ⟨hx, _, h⟩; exact ⟨h 0, hx⟩

theorem locForm_zero {V : Set X} {F : X → ℝ} (hF : AnalyticOnNhd ℝ F V) :
    LocForm V {x | F x = 0} :=
  (locForm_basic hF (analyticOnNhd_const (v := (1 : ℝ)))).congr (by ext x; simp)

theorem locForm_pos {V : Set X} {G : X → ℝ} (hG : AnalyticOnNhd ℝ G V) :
    LocForm V {x | 0 < G x} :=
  (locForm_basic (analyticOnNhd_const (v := (0 : ℝ))) hG).congr (by ext x; simp)

theorem LocForm.union {V A B : Set X} (hA : LocForm V A) (hB : LocForm V B) :
    LocForm V (A ∪ B) := by
  obtain ⟨p, q, F, G, hFG, hEq⟩ := hA
  obtain ⟨p', q', F', G', hFG', hEq'⟩ := hB
  obtain ⟨F1, G1, hFG1, hEq1⟩ := LocForm.pad hFG hEq (max q q') (le_max_left _ _)
  obtain ⟨F2, G2, hFG2, hEq2⟩ := LocForm.pad hFG' hEq' (max q q') (le_max_right _ _)
  refine ⟨p + p', max q q',
    fun i => Fin.addCases (motive := fun _ => Fin (max q q') → X → ℝ) F1 F2 i,
    fun i => Fin.addCases (motive := fun _ => Fin (max q q') → X → ℝ) G1 G2 i, ?_, ?_⟩
  · intro i j
    induction i using Fin.addCases with
    | left i => simpa only [Fin.addCases_left] using hFG1 i j
    | right i => simpa only [Fin.addCases_right] using hFG2 i j
  · rw [Set.union_inter_distrib_right, hEq1, hEq2]
    ext x
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter,
      Set.mem_setOf_eq]
    constructor
    · rintro (⟨hx, i, hi⟩ | ⟨hx, i, hi⟩)
      · exact ⟨hx, Fin.castAdd p' i, by simpa only [Fin.addCases_left] using hi⟩
      · exact ⟨hx, Fin.natAdd p i, by simpa only [Fin.addCases_right] using hi⟩
    · rintro ⟨hx, i, hi⟩
      induction i using Fin.addCases with
      | left i => exact Or.inl ⟨hx, i, by simpa only [Fin.addCases_left] using hi⟩
      | right i => exact Or.inr ⟨hx, i, by simpa only [Fin.addCases_right] using hi⟩

theorem LocForm.inter {V A B : Set X} (hA : LocForm V A) (hB : LocForm V B) :
    LocForm V (A ∩ B) := by
  obtain ⟨p, q, F, G, hFG, hEq⟩ := hA
  obtain ⟨p', q', F', G', hFG', hEq'⟩ := hB
  let F'' : Fin (p * p') → Fin (q + q') → X → ℝ := fun i j =>
    Fin.addCases (motive := fun _ => X → ℝ) (fun j => F (finProdFinEquiv.symm i).1 j)
      (fun j => F' (finProdFinEquiv.symm i).2 j) j
  let G'' : Fin (p * p') → Fin (q + q') → X → ℝ := fun i j =>
    Fin.addCases (motive := fun _ => X → ℝ) (fun j => G (finProdFinEquiv.symm i).1 j)
      (fun j => G' (finProdFinEquiv.symm i).2 j) j
  have key : ∀ x, (∃ i, ∀ j, F'' i j x = 0 ∧ 0 < G'' i j x) ↔
      (∃ i, ∀ j, F i j x = 0 ∧ 0 < G i j x) ∧ (∃ i, ∀ j, F' i j x = 0 ∧ 0 < G' i j x) := by
    intro x
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨⟨(finProdFinEquiv.symm i).1, fun j => ?_⟩, ⟨(finProdFinEquiv.symm i).2, fun j => ?_⟩⟩
      · have := hi (Fin.castAdd q' j)
        simpa only [F'', G'', Fin.addCases_left] using this
      · have := hi (Fin.natAdd q j)
        simpa only [F'', G'', Fin.addCases_right] using this
    · rintro ⟨⟨i, hi⟩, ⟨i', hi'⟩⟩
      refine ⟨finProdFinEquiv (i, i'), fun j => ?_⟩
      induction j using Fin.addCases with
      | left j =>
        simp only [F'', G'', Fin.addCases_left, Equiv.symm_apply_apply]
        exact hi j
      | right j =>
        simp only [F'', G'', Fin.addCases_right, Equiv.symm_apply_apply]
        exact hi' j
  refine ⟨p * p', q + q', F'', G'', ?_, ?_⟩
  · intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [F'', G'', Fin.addCases_left]
      exact hFG _ _
    | right j =>
      simp only [F'', G'', Fin.addCases_right]
      exact hFG' _ _
  · ext x
    have h := Set.ext_iff.mp hEq x
    have h' := Set.ext_iff.mp hEq' x
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter, Set.mem_setOf_eq] at h h' ⊢
    rw [key x]
    exact ⟨fun ⟨⟨ha, hb⟩, hv⟩ => ⟨hv, (h.1 ⟨ha, hv⟩).2, (h'.1 ⟨hb, hv⟩).2⟩,
      fun ⟨hv, r1, r2⟩ => ⟨⟨(h.2 ⟨hv, r1⟩).1, (h'.2 ⟨hv, r2⟩).1⟩, hv⟩⟩

theorem LocForm.iUnion {V : Set X} : ∀ {k : ℕ} {S : Fin k → Set X},
    (∀ j, LocForm V (S j)) → LocForm V (⋃ j, S j)
  | 0, S, _ => (locForm_empty V).congr (by simp)
  | k + 1, S, h => by
    have e : (⋃ j, S j) = S 0 ∪ ⋃ j : Fin k, S j.succ := by
      ext x; simp only [Set.mem_iUnion, Set.mem_union]
      constructor
      · rintro ⟨j, hj⟩
        induction j using Fin.cases with
        | zero => exact Or.inl hj
        | succ j => exact Or.inr ⟨j, hj⟩
      · rintro (hj | ⟨j, hj⟩)
        · exact ⟨0, hj⟩
        · exact ⟨j.succ, hj⟩
    rw [e]
    exact (h 0).union (LocForm.iUnion fun j => h j.succ)

theorem LocForm.iInter {V : Set X} : ∀ {k : ℕ} {S : Fin k → Set X},
    (∀ j, LocForm V (S j)) → LocForm V (⋂ j, S j)
  | 0, S, _ => (locForm_univ V).congr (by simp)
  | k + 1, S, h => by
    have e : (⋂ j, S j) = S 0 ∩ ⋂ j : Fin k, S j.succ := by
      ext x; simp only [Set.mem_iInter, Set.mem_inter_iff]
      constructor
      · intro hj; exact ⟨hj 0, fun j => hj j.succ⟩
      · rintro ⟨h0, hj⟩ j
        induction j using Fin.cases with
        | zero => exact h0
        | succ j => exact hj j
    rw [e]
    exact (h 0).inter (LocForm.iInter fun j => h j.succ)

/-- The complement of a basic set is a union of four basic sets. -/
theorem locForm_basic_compl {V : Set X} {F G : X → ℝ} (hF : AnalyticOnNhd ℝ F V)
    (hG : AnalyticOnNhd ℝ G V) : LocForm V {x | F x = 0 ∧ 0 < G x}ᶜ := by
  have hnF : AnalyticOnNhd ℝ (fun x => -F x) V := hF.neg
  have hnG : AnalyticOnNhd ℝ (fun x => -G x) V := hG.neg
  have h := (((locForm_pos hF).union (locForm_pos hnF)).union (locForm_zero hG)).union
    (locForm_pos hnG)
  refine h.congr ?_
  ext x
  simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_setOf_eq, Set.mem_compl_iff, not_and,
    not_lt]
  constructor
  · rintro ⟨hx, hV⟩
    refine ⟨fun hF0 => ?_, hV⟩
    rcases hx with ((h1 | h1) | h1) | h1
    · linarith
    · linarith
    · linarith
    · linarith
  · rintro ⟨hx, hV⟩
    refine ⟨?_, hV⟩
    by_cases hF0 : F x = 0
    · have := hx hF0
      rcases this.lt_or_eq with h1 | h1
      · exact Or.inr (by linarith)
      · exact Or.inl (Or.inr h1)
    · rcases lt_or_gt_of_ne hF0 with h1 | h1
      · exact Or.inl (Or.inl (Or.inr (by linarith)))
      · exact Or.inl (Or.inl (Or.inl h1))

theorem LocForm.compl {V A : Set X} (hA : LocForm V A) : LocForm V Aᶜ := by
  obtain ⟨p, q, F, G, hFG, hEq⟩ := hA
  have h : LocForm V (⋂ i : Fin p, ⋃ j : Fin q, {x | F i j x = 0 ∧ 0 < G i j x}ᶜ) :=
    LocForm.iInter fun i => LocForm.iUnion fun j =>
      locForm_basic_compl (hFG i j).1 (hFG i j).2
  refine h.congr ?_
  have e : Aᶜ ∩ V = V \ (A ∩ V) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_diff]; exact ⟨fun ⟨hna, hv⟩ => ⟨hv, fun hav => hna hav.1⟩, fun ⟨hv, hn⟩ => ⟨fun ha => hn ⟨ha, hv⟩, hv⟩⟩
  rw [e, hEq]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion, Set.mem_compl_iff,
    Set.mem_diff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hall, hx⟩
    refine ⟨hx, fun ⟨_, i, hi⟩ => ?_⟩
    obtain ⟨j, hj⟩ := hall i
    exact hj (hi j)
  · rintro ⟨hx, hn⟩
    refine ⟨fun i => ?_, hx⟩
    by_contra hc
    exact hn ⟨hx, i, fun j => by_contra fun hj => hc ⟨j, hj⟩⟩

end LocForm

section Semi

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

theorem semi_empty : IsSemianalytic (∅ : Set X) :=
  fun _ => ⟨Set.univ, isOpen_univ, trivial, locForm_empty _⟩

theorem semi_univ : IsSemianalytic (Set.univ : Set X) :=
  fun _ => ⟨Set.univ, isOpen_univ, trivial, locForm_univ _⟩

theorem semi_union {A B : Set X} (hA : IsSemianalytic A) (hB : IsSemianalytic B) :
    IsSemianalytic (A ∪ B) := by
  intro x₀
  obtain ⟨V, hV, hx, (h : LocForm V A)⟩ := hA x₀
  obtain ⟨V', hV', hx', (h' : LocForm V' B)⟩ := hB x₀
  exact ⟨V ∩ V', hV.inter hV', ⟨hx, hx'⟩,
    (h.mono Set.inter_subset_left).union (h'.mono Set.inter_subset_right)⟩

theorem semi_inter {A B : Set X} (hA : IsSemianalytic A) (hB : IsSemianalytic B) :
    IsSemianalytic (A ∩ B) := by
  intro x₀
  obtain ⟨V, hV, hx, (h : LocForm V A)⟩ := hA x₀
  obtain ⟨V', hV', hx', (h' : LocForm V' B)⟩ := hB x₀
  exact ⟨V ∩ V', hV.inter hV', ⟨hx, hx'⟩,
    (h.mono Set.inter_subset_left).inter (h'.mono Set.inter_subset_right)⟩

theorem semi_compl {A : Set X} (hA : IsSemianalytic A) : IsSemianalytic Aᶜ := by
  intro x₀
  obtain ⟨V, hV, hx, (h : LocForm V A)⟩ := hA x₀
  exact ⟨V, hV, hx, h.compl⟩

theorem semi_iUnion : ∀ {k : ℕ} {S : Fin k → Set X},
    (∀ j, IsSemianalytic (S j)) → IsSemianalytic (⋃ j, S j)
  | 0, S, _ => by simpa using (semi_empty : IsSemianalytic (∅ : Set X))
  | k + 1, S, h => by
    have e : (⋃ j, S j) = S 0 ∪ ⋃ j : Fin k, S j.succ := by
      ext x; simp only [Set.mem_iUnion, Set.mem_union]
      constructor
      · rintro ⟨j, hj⟩
        induction j using Fin.cases with
        | zero => exact Or.inl hj
        | succ j => exact Or.inr ⟨j, hj⟩
      · rintro (hj | ⟨j, hj⟩)
        · exact ⟨0, hj⟩
        · exact ⟨j.succ, hj⟩
    rw [e]
    exact semi_union (h 0) (semi_iUnion fun j => h j.succ)

theorem semi_iInter {k : ℕ} {S : Fin k → Set X} (h : ∀ j, IsSemianalytic (S j)) :
    IsSemianalytic (⋂ j, S j) := by
  have := semi_compl (semi_iUnion (fun j => semi_compl (h j)))
  simpa [Set.compl_iUnion] using this

/-- Sets cut out on all of `X` by one analytic equation or inequality. -/
theorem semi_zero {F : X → ℝ} (hF : AnalyticOnNhd ℝ F Set.univ) :
    IsSemianalytic {x | F x = 0} :=
  fun _ => ⟨Set.univ, isOpen_univ, trivial, locForm_zero hF⟩

theorem semi_pos {G : X → ℝ} (hG : AnalyticOnNhd ℝ G Set.univ) :
    IsSemianalytic {x | 0 < G x} :=
  fun _ => ⟨Set.univ, isOpen_univ, trivial, locForm_pos hG⟩

theorem semi_nonneg {G : X → ℝ} (hG : AnalyticOnNhd ℝ G Set.univ) :
    IsSemianalytic {x | 0 ≤ G x} := by
  have h := semi_compl (semi_pos (G := fun x => -G x) hG.neg)
  refine (congrArg IsSemianalytic ?_).mp h
  ext x; simp

theorem semi_lt {F G : X → ℝ} (hF : AnalyticOnNhd ℝ F Set.univ)
    (hG : AnalyticOnNhd ℝ G Set.univ) : IsSemianalytic {x | F x < G x} := by
  have h := semi_pos (G := fun x => G x - F x) (hG.sub hF)
  refine (congrArg IsSemianalytic ?_).mp h
  ext x; simp

theorem semi_le {F G : X → ℝ} (hF : AnalyticOnNhd ℝ F Set.univ)
    (hG : AnalyticOnNhd ℝ G Set.univ) : IsSemianalytic {x | F x ≤ G x} := by
  have h := semi_nonneg (G := fun x => G x - F x) (hG.sub hF)
  refine (congrArg IsSemianalytic ?_).mp h
  ext x; simp

theorem semi_eq {F G : X → ℝ} (hF : AnalyticOnNhd ℝ F Set.univ)
    (hG : AnalyticOnNhd ℝ G Set.univ) : IsSemianalytic {x | F x = G x} := by
  have h := semi_zero (F := fun x => F x - G x) (hF.sub hG)
  refine (congrArg IsSemianalytic ?_).mp h
  ext x; simp [sub_eq_zero]

end Semi


section General

theorem analytic_normsq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : E) :
    AnalyticAt ℝ (fun x : E => ‖x‖ ^ 2) x := by
  have hd : AnalyticAt ℝ (fun y : E => (y, y)) x := analyticAt_id.prod analyticAt_id
  have hb : AnalyticAt ℝ (fun q : E × E => (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) q.1 q.2)
      ((fun y : E => (y, y)) x) := ContinuousLinearMap.analyticAt_bilinear _ _
  have := AnalyticAt.comp (f := fun y : E => (y, y)) hb hd
  convert this using 1
  funext y
  simp

theorem semi_preimage {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {Φ : X → Y} (hΦ : ∀ x, AnalyticAt ℝ Φ x) {B : Set Y} (hB : IsSemianalytic B) :
    IsSemianalytic (Φ ⁻¹' B) := by
  intro x₀
  obtain ⟨V, hVo, hxV, p, q, F, G, hFG, hEq⟩ := hB (Φ x₀)
  have hc : Continuous Φ := continuous_iff_continuousAt.2 fun x => (hΦ x).continuousAt
  refine ⟨Φ ⁻¹' V, hVo.preimage hc, hxV, p, q, fun i j y => F i j (Φ y),
    fun i j y => G i j (Φ y), ?_, ?_⟩
  · intro i j
    exact ⟨(hFG i j).1.comp (fun y _ => hΦ y) (fun y hy => hy),
      (hFG i j).2.comp (fun y _ => hΦ y) (fun y hy => hy)⟩
  · ext y
    have h := Set.ext_iff.mp hEq (Φ y)
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion, Set.mem_iInter,
      Set.mem_setOf_eq] at h ⊢
    exact h

/-- Re-express a bounded semianalytic witness in `X × Y` (any finite-dimensional `Y`) as one in
`X × ℝ^m` with `m ≥ 1`, with the same projection. -/
theorem wit {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {B : Set (X × Y)} (hB : IsSemianalytic B) (hb : Bornology.IsBounded B) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ B' : Set (X × EuclideanSpace ℝ (Fin m)),
      IsSemianalytic B' ∧ Bornology.IsBounded B' ∧ Prod.fst '' B' = Prod.fst '' B := by
  let e : (Y × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ (Y × ℝ))) := toEuclidean
  have hm : 1 ≤ Module.finrank ℝ (Y × ℝ) := by
    rw [Module.finrank_prod, Module.finrank_self]; omega
  let es : EuclideanSpace ℝ (Fin (Module.finrank ℝ (Y × ℝ))) →L[ℝ] Y × ℝ := e.symm
  let Φ : X × EuclideanSpace ℝ (Fin (Module.finrank ℝ (Y × ℝ))) → X × Y :=
    fun z => (z.1, (es z.2).1)
  let T : X × EuclideanSpace ℝ (Fin (Module.finrank ℝ (Y × ℝ))) → ℝ := fun z => (es z.2).2
  have hΦ : ∀ z, AnalyticAt ℝ Φ z := fun z =>
    analyticAt_fst.prod (((ContinuousLinearMap.fst ℝ Y ℝ).analyticAt _).comp
      ((es.analyticAt _).comp analyticAt_snd))
  have hT : AnalyticOnNhd ℝ T Set.univ := fun z _ =>
    ((ContinuousLinearMap.snd ℝ Y ℝ).analyticAt _).comp ((es.analyticAt _).comp analyticAt_snd)
  refine ⟨_, hm, Φ ⁻¹' B ∩ {z | T z = 0}, semi_inter (semi_preimage hΦ hB) (semi_zero hT),
    ?_, ?_⟩
  · obtain ⟨R, hR⟩ := hb.exists_norm_le
    let eL : Y × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ (Y × ℝ))) := e
    refine isBounded_iff_forall_norm_le.2 ⟨R + ‖eL‖ * R, fun z hz => ?_⟩
    obtain ⟨hzB, hzT⟩ := hz
    have h1 := hR _ hzB
    have hR0 : 0 ≤ R := (norm_nonneg _).trans h1
    have hz1 : ‖z.1‖ ≤ R := (norm_fst_le (Φ z)).trans h1
    have hz2 : ‖(es z.2).1‖ ≤ R := (norm_snd_le (Φ z)).trans h1
    have hT0 : (es z.2).2 = 0 := hzT
    have hz3 : ‖z.2‖ ≤ ‖eL‖ * R := by
      have hze : z.2 = eL (es z.2) := (e.apply_symm_apply _).symm
      rw [hze]
      refine (eL.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      refine norm_prod_le_iff.2 ⟨hz2, ?_⟩
      rw [hT0, norm_zero]; exact hR0
    have hm0 : 0 ≤ ‖eL‖ * R := mul_nonneg (norm_nonneg _) hR0
    exact norm_prod_le_iff.2 ⟨by linarith, by linarith⟩
  · ext x
    constructor
    · rintro ⟨z, ⟨hzB, -⟩, rfl⟩
      exact ⟨Φ z, hzB, rfl⟩
    · rintro ⟨⟨x, y⟩, hB', rfl⟩
      refine ⟨(x, e (y, 0)), ⟨?_, ?_⟩, rfl⟩
      · show (x, (e.symm (e (y, 0))).1) ∈ B
        simpa using hB'
      · show (e.symm (e (y, 0))).2 = 0
        simp

end General

section Sub

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- Bounded open semianalytic neighbourhoods ("Euclidean balls" through `toEuclidean`). -/
def ebox (x₀ : X) (r : ℝ) : Set X := {x | ‖toEuclidean (x - x₀)‖ ^ 2 < r ^ 2}

theorem ebox_semi (x₀ : X) (r : ℝ) : IsSemianalytic (ebox x₀ r) := by
  let T : X →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ X)) :=
    (toEuclidean : X ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ X))).toContinuousLinearMap
  have h : AnalyticOnNhd ℝ (fun x : X => ‖T (x - x₀)‖ ^ 2) Set.univ := fun x _ =>
    (analytic_normsq _).comp ((T.analyticAt _).comp (analyticAt_id.sub analyticAt_const))
  exact semi_lt h analyticOnNhd_const

theorem ebox_open (x₀ : X) (r : ℝ) : IsOpen (ebox x₀ r) := by
  let T : X →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ X)) :=
    (toEuclidean : X ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ X))).toContinuousLinearMap
  have hc : Continuous fun x : X => ‖T (x - x₀)‖ ^ 2 :=
    ((T.continuous.comp (continuous_id.sub continuous_const)).norm).pow 2
  exact isOpen_lt hc continuous_const

theorem ebox_mem (x₀ : X) {r : ℝ} (hr : 0 < r) : x₀ ∈ ebox x₀ r := by
  show ‖toEuclidean (x₀ - x₀)‖ ^ 2 < r ^ 2
  simp only [sub_self, map_zero, norm_zero]
  nlinarith [mul_pos hr hr]

theorem ebox_nhds (x₀ : X) {r : ℝ} (hr : 0 < r) : ebox x₀ r ∈ 𝓝 x₀ :=
  (ebox_open x₀ r).mem_nhds (ebox_mem x₀ hr)

theorem ebox_bdd (x₀ : X) (r : ℝ) : Bornology.IsBounded (ebox x₀ r) := by
  let T : X →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ X)) :=
    (toEuclidean : X ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ X))).toContinuousLinearMap
  let S : EuclideanSpace ℝ (Fin (Module.finrank ℝ X)) →L[ℝ] X :=
    (toEuclidean : X ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ X))).symm.toContinuousLinearMap
  refine isBounded_iff_forall_norm_le.2 ⟨‖x₀‖ + ‖S‖ * |r|, fun x hx => ?_⟩
  have hx' : ‖T (x - x₀)‖ ^ 2 < r ^ 2 := hx
  have h1 : ‖T (x - x₀)‖ < |r| := by
    have := sq_lt_sq.1 hx'
    rwa [abs_of_nonneg (norm_nonneg _)] at this
  have h2 : x - x₀ = S (T (x - x₀)) := (toEuclidean.symm_apply_apply _).symm
  have h3 : ‖x - x₀‖ ≤ ‖S‖ * |r| := by
    rw [h2]
    exact (S.le_opNorm _).trans (mul_le_mul_of_nonneg_left h1.le (norm_nonneg _))
  have h4 : ‖x‖ ≤ ‖x₀‖ + ‖x - x₀‖ := by
    have := norm_add_le x₀ (x - x₀)
    simpa using this
  linarith

theorem ebox_sub (x₀ : X) {U : Set X} (hU : U ∈ 𝓝 x₀) : ∃ r > 0, ebox x₀ r ⊆ U := by
  let T : X →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ X)) :=
    (toEuclidean : X ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ X))).toContinuousLinearMap
  let S : EuclideanSpace ℝ (Fin (Module.finrank ℝ X)) →L[ℝ] X :=
    (toEuclidean : X ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ X))).symm.toContinuousLinearMap
  let g : EuclideanSpace ℝ (Fin (Module.finrank ℝ X)) → X := fun v => x₀ + S v
  have hg : Tendsto g (𝓝 0) (𝓝 x₀) := by
    have : Continuous g := continuous_const.add S.continuous
    simpa [g] using this.tendsto 0
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hg hU)
  refine ⟨ε, hε, fun x hx => ?_⟩
  have hx' : ‖T (x - x₀)‖ ^ 2 < ε ^ 2 := hx
  have h1 : ‖T (x - x₀)‖ < ε := by
    have := sq_lt_sq.1 hx'
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos hε] at this
  have h2 : g (T (x - x₀)) = x := by
    show x₀ + toEuclidean.symm (toEuclidean (x - x₀)) = x
    rw [ContinuousLinearEquiv.symm_apply_apply]; abel
  have h3 : T (x - x₀) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ X))) ε := by
    simpa using h1
  have := hball h3
  rwa [Set.mem_preimage, h2] at this

theorem restr {A V W S : Set X} (hEq : A ∩ V = S) (hW : W ⊆ V) : A ∩ W = S ∩ W := by
  rw [← hEq]
  ext x
  constructor
  · rintro ⟨ha, hw⟩; exact ⟨⟨ha, hW hw⟩, hw⟩
  · rintro ⟨⟨ha, _⟩, hw⟩; exact ⟨ha, hw⟩

theorem sub_of_semi {A : Set X} (hA : IsSemianalytic A) : IsSubanalytic A := by
  intro x₀
  let W := ebox x₀ 1
  let B : Set (X × ℝ) := Prod.fst ⁻¹' (A ∩ W) ∩ {z | z.2 = 0}
  have hBs : IsSemianalytic B :=
    semi_inter (semi_preimage (fun z => analyticAt_fst) (semi_inter hA (ebox_semi x₀ 1)))
      (semi_zero (fun z _ => analyticAt_snd))
  have hBb : Bornology.IsBounded B := by
    obtain ⟨R, hR⟩ := (ebox_bdd x₀ 1).exists_norm_le
    refine isBounded_iff_forall_norm_le.2 ⟨R, fun z hz => ?_⟩
    obtain ⟨⟨_, hzW⟩, hz2⟩ := hz
    have h1 := hR _ hzW
    have h2 : z.2 = 0 := hz2
    refine norm_prod_le_iff.2 ⟨h1, ?_⟩
    rw [h2, norm_zero]; exact (norm_nonneg _).trans h1
  obtain ⟨m, hm, B', h1, h2, h3⟩ := wit hBs hBb
  refine ⟨W, ebox_nhds x₀ one_pos, m, hm, B', h1, h2, ?_⟩
  rw [h3]
  ext x
  constructor
  · intro hx; exact ⟨(x, 0), ⟨hx, rfl⟩, rfl⟩
  · rintro ⟨z, ⟨hz, -⟩, rfl⟩; exact hz

end Sub

end SubanalyticLib

end TopOpen

section M8Body

open Filter Topology
open scoped InnerProductSpace
open NonconvexSplitting.Shared NonconvexSplitting.ADMMKL NonsmoothLojasiewicz.Continuous SubanalyticLib

namespace M8Aux

noncomputable def initE {N : ℕ} (w : EuclideanSpace ℝ (Fin (N + 1))) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (Fin.init (WithLp.ofLp w))

def lastE {N : ℕ} (w : EuclideanSpace ℝ (Fin (N + 1))) : ℝ := WithLp.ofLp w (Fin.last N)

def snocE {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (r : ℝ) : EuclideanSpace ℝ (Fin (N + 1)) :=
  WithLp.toLp 2 (Fin.snoc (WithLp.ofLp x) r : Fin (N + 1) → ℝ)

noncomputable def epiF {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → EReal)
    (w : EuclideanSpace ℝ (Fin (N + 1))) : EReal :=
  if f (initE w) ≤ ((lastE w : ℝ) : EReal) then ((lastE w : ℝ) : EReal) else ⊤

variable {N : ℕ}

@[simp] lemma initE_snocE (x : EuclideanSpace ℝ (Fin N)) (r : ℝ) : initE (snocE x r) = x := by
  simp [initE, snocE]

@[simp] lemma lastE_snocE (x : EuclideanSpace ℝ (Fin N)) (r : ℝ) : lastE (snocE x r) = r := by
  simp [lastE, snocE]

lemma snocE_init_last (w : EuclideanSpace ℝ (Fin (N + 1))) : snocE (initE w) (lastE w) = w := by
  simp [initE, lastE, snocE]

lemma snocE_sub (x x' : EuclideanSpace ℝ (Fin N)) (r r' : ℝ) :
    snocE x r - snocE x' r' = snocE (x - x') (r - r') := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [snocE]

lemma snocE_zero : snocE (0 : EuclideanSpace ℝ (Fin N)) 0 = 0 := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [snocE]

lemma inner_snocE (x y : EuclideanSpace ℝ (Fin N)) (r s : ℝ) :
    ⟪snocE x r, snocE y s⟫_ℝ = ⟪x, y⟫_ℝ + r * s := by
  simp [snocE, PiLp.inner_apply, Fin.sum_univ_castSucc, mul_comm]

lemma norm_sq_snocE (x : EuclideanSpace ℝ (Fin N)) (r : ℝ) :
    ‖snocE x r‖ ^ 2 = ‖x‖ ^ 2 + r ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_snocE]; ring

lemma norm_le_snocE (x : EuclideanSpace ℝ (Fin N)) (r : ℝ) : ‖x‖ ≤ ‖snocE x r‖ := by
  have h := norm_sq_snocE x r
  nlinarith [norm_nonneg x, norm_nonneg (snocE x r), sq_nonneg r]

lemma norm_snocE_le (x : EuclideanSpace ℝ (Fin N)) (r : ℝ) : ‖snocE x r‖ ≤ ‖x‖ + |r| := by
  have h := norm_sq_snocE x r
  have h2 : r ^ 2 = |r| ^ 2 := (sq_abs r).symm
  nlinarith [norm_nonneg x, norm_nonneg (snocE x r), abs_nonneg r]

lemma norm_snocE_zero (x : EuclideanSpace ℝ (Fin N)) : ‖snocE x 0‖ = ‖x‖ := by
  have h := norm_sq_snocE x 0
  simp at h
  nlinarith [norm_nonneg x, norm_nonneg (snocE x 0)]

lemma continuous_snocE : Continuous (fun p : EuclideanSpace ℝ (Fin N) × ℝ => snocE p.1 p.2) := by
  unfold snocE
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]; exact continuous_snd
  · simp only [Fin.snoc_castSucc]
    exact (continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst)

lemma continuous_initE : Continuous (initE (N := N)) := by
  unfold initE
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  exact (continuous_apply _).comp (PiLp.continuous_ofLp 2 _)

lemma continuous_lastE : Continuous (lastE (N := N)) := by
  unfold lastE
  exact (continuous_apply _).comp (PiLp.continuous_ofLp 2 _)

lemma epiF_snocE_of_eq {f : EuclideanSpace ℝ (Fin N) → EReal} {x : EuclideanSpace ℝ (Fin N)}
    {c : ℝ} (h : f x = c) : epiF f (snocE x c) = c := by
  simp [epiF, h]

lemma reg_lift (f : EuclideanSpace ℝ (Fin N) → EReal) (x v : EuclideanSpace ℝ (Fin N)) (a : ℝ)
    (hfx : f x = a) (hv : IsRegularSubgrad f x v) :
    IsRegularSubgrad (epiF f) (snocE x a) (snocE v 0) := by
  have hF : epiF f (snocE x a) = (a : EReal) := epiF_snocE_of_eq hfx
  refine ⟨by rw [hF]; exact EReal.coe_ne_top a, fun ε hε => ?_⟩
  have h1 := hv.2 ε hε
  have hc : Tendsto initE (𝓝 (snocE x a)) (𝓝 x) := by
    have := (continuous_initE (N := N)).tendsto (snocE x a); simpa using this
  filter_upwards [hc.eventually h1] with w hw
  rw [hF]
  have hw' : ((a + (⟪v, initE w - x⟫_ℝ - ε * ‖initE w - x‖) : ℝ) : EReal) ≤ f (initE w) := by
    rw [hfx] at hw; rw [EReal.coe_add]; exact hw
  have key : ⟪snocE v 0, w - snocE x a⟫_ℝ = ⟪v, initE w - x⟫_ℝ := by
    conv_lhs => rw [← snocE_init_last w]
    rw [snocE_sub, inner_snocE]; ring
  have hn : ‖initE w - x‖ ≤ ‖w - snocE x a‖ := by
    conv_rhs => rw [← snocE_init_last w]
    rw [snocE_sub]; exact norm_le_snocE _ _
  have hle : a + (⟪snocE v 0, w - snocE x a⟫_ℝ - ε * ‖w - snocE x a‖) ≤
      a + (⟪v, initE w - x⟫_ℝ - ε * ‖initE w - x‖) := by
    rw [key]; nlinarith
  unfold epiF
  split_ifs with hdom
  · rw [← EReal.coe_add]; exact (EReal.coe_le_coe_iff.2 hle).trans (hw'.trans hdom)
  · exact le_top

lemma lim_lift (f : EuclideanSpace ℝ (Fin N) → EReal) (hbot : ∀ y, f y ≠ ⊥)
    (x v : EuclideanSpace ℝ (Fin N)) (a : ℝ) (hfx : f x = a) (hv : v ∈ LimitingSubdiff f x) :
    snocE v 0 ∈ LimitingSubdiff (epiF f) (snocE x a) := by
  obtain ⟨-, xs, vs, hxs, hfxs, hvs, hreg⟩ := hv
  have hF : epiF f (snocE x a) = (a : EReal) := epiF_snocE_of_eq hfx
  have hfin : ∀ t, f (xs t) = ((f (xs t)).toReal : EReal) := fun t =>
    (EReal.coe_toReal (hreg t).1 (hbot _)).symm
  have hreal : Tendsto (fun t => (f (xs t)).toReal) atTop (𝓝 a) := by
    rw [hfx] at hfxs
    have := (EReal.tendsto_toReal (EReal.coe_ne_top a) (EReal.coe_ne_bot a)).comp hfxs
    exact this
  refine ⟨by rw [hF]; exact EReal.coe_ne_top a, fun t => snocE (xs t) (f (xs t)).toReal,
    fun t => snocE (vs t) 0, ?_, ?_, ?_, fun t => reg_lift f _ _ _ (hfin t) (hreg t)⟩
  · exact (continuous_snocE.tendsto (x, a)).comp (hxs.prodMk_nhds hreal)
  · rw [hF]
    have h2 := (continuous_coe_real_ereal.tendsto a).comp hreal
    refine h2.congr' (Eventually.of_forall fun t => ?_)
    simp only [Function.comp]
    exact (epiF_snocE_of_eq (hfin t)).symm
  · have := (continuous_snocE.tendsto (v, (0 : ℝ))).comp (hvs.prodMk_nhds tendsto_const_nhds)
    exact this

lemma analytic_eval_poly {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : ℕ}
    (Φ : X → Fin K → ℝ) (hΦ : ∀ i, AnalyticOnNhd ℝ (fun x => Φ x i) Set.univ)
    (p : MvPolynomial (Fin K) ℝ) :
    AnalyticOnNhd ℝ (fun x => MvPolynomial.eval (Φ x) p) Set.univ := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using (analyticOnNhd_const : AnalyticOnNhd ℝ (fun _ : X => a) Set.univ)
  | add p q hp hq =>
    intro x hx; simp only [map_add]; exact (hp x hx).add (hq x hx)
  | mul_X p i hp =>
    intro x hx; simp only [map_mul, MvPolynomial.eval_X]; exact (hp x hx).mul (hΦ i x hx)

lemma semi_finset_forall {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {α : Type*} (s : Finset α) (P : α → Set X)
    (h : ∀ a ∈ s, IsSemianalytic (P a)) : IsSemianalytic {x | ∀ a ∈ s, x ∈ P a} := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (semi_univ : IsSemianalytic (Set.univ : Set X))
  | insert a s ha ih =>
    have e : {x | ∀ b ∈ insert a s, x ∈ P b} = P a ∩ {x | ∀ b ∈ s, x ∈ P b} := by
      ext x; simp
    rw [e]
    exact semi_inter (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

lemma semi_of_sa {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {K : ℕ} (Φ : X → Fin K → ℝ) (hΦ : ∀ i, AnalyticOnNhd ℝ (fun x => Φ x i) Set.univ)
    {S : Set (Fin K → ℝ)} (hS : IsSemialgebraicSet S) : IsSemianalytic (Φ ⁻¹' S) := by
  obtain ⟨K', eqs, lts, rfl⟩ := hS
  rw [Set.preimage_iUnion]
  apply semi_iUnion
  intro i
  have e : Φ ⁻¹' {v | (∀ p ∈ eqs i, MvPolynomial.eval v p = 0) ∧
      ∀ g ∈ lts i, MvPolynomial.eval v g < 0} =
      {x | ∀ p ∈ eqs i, x ∈ {x | MvPolynomial.eval (Φ x) p = 0}} ∩
      {x | ∀ g ∈ lts i, x ∈ {x | 0 < -MvPolynomial.eval (Φ x) g}} := by
    ext x; simp
  rw [e]
  exact semi_inter (semi_finset_forall _ _ fun p _ => semi_zero (analytic_eval_poly Φ hΦ p))
    (semi_finset_forall _ _ fun g _ => semi_pos (analytic_eval_poly Φ hΦ g).neg)

lemma epiF_ne_bot (f : EuclideanSpace ℝ (Fin N) → EReal) (w : EuclideanSpace ℝ (Fin (N + 1))) :
    epiF f w ≠ ⊥ := by
  unfold epiF; split_ifs <;> simp

lemma epiF_dom (f : EuclideanSpace ℝ (Fin N) → EReal) :
    {w | epiF f w ≠ ⊤} = {w | f (initE w) ≤ ((lastE w : ℝ) : EReal)} := by
  ext w; simp only [Set.mem_setOf_eq, epiF]; split_ifs with h <;> simp [h]

lemma epiF_isClosed (f : EuclideanSpace ℝ (Fin N) → EReal) (hlsc : LowerSemicontinuous f) :
    IsClosed {w | epiF f w ≠ ⊤} := by
  rw [epiF_dom]
  have hc : Continuous fun w : EuclideanSpace ℝ (Fin (N + 1)) =>
      (initE w, ((lastE w : ℝ) : EReal)) :=
    continuous_initE.prodMk (continuous_coe_real_ereal.comp continuous_lastE)
  exact hlsc.isClosed_epigraph.preimage hc

lemma epiF_contOn (f : EuclideanSpace ℝ (Fin N) → EReal) :
    ContinuousOn (epiF f) {w | epiF f w ≠ ⊤} := by
  refine (continuous_coe_real_ereal.comp continuous_lastE).continuousOn.congr ?_
  intro w hw
  simp only [Set.mem_setOf_eq] at hw
  simp only [Function.comp]
  unfold epiF at hw ⊢
  split_ifs at hw ⊢ with h
  · rfl
  · exact absurd rfl hw

lemma epiF_subanalytic (f : EuclideanSpace ℝ (Fin N) → EReal) (hbot : ∀ u, f u ≠ ⊥)
    (hf : IsSemialgebraicFn f) : IsSubanalyticFn (epiF f) := by
  let Φ : EuclideanSpace ℝ (Fin (N + 1)) × ℝ → Fin (N + 2) → ℝ :=
    fun p => (Fin.snoc (WithLp.ofLp p.1) p.2 : Fin (N + 2) → ℝ)
  have hΦ : ∀ i, AnalyticOnNhd ℝ (fun x => Φ x i) Set.univ := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have e : (fun x => Φ x (Fin.last (N + 1))) = fun x => x.2 := by
        funext x; simp [Φ]
      rw [e]; intro x _; exact analyticAt_snd
    · have e : (fun x => Φ x (Fin.castSucc j)) =
          fun x => (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (N + 1) => ℝ) j) x.1 := by
        funext x; simp [Φ]
      rw [e]; intro x _
      exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (N + 1) => ℝ) j).analyticAt _).comp analyticAt_fst
  have hepi := SA.epigraph hbot hf
  have hinit := SA.preimage_poly (fun i : Fin (N + 1) => MvPolynomial.X (Fin.castSucc i)) hepi
  have einit : (fun w : Fin (N + 2) → ℝ => fun i : Fin (N + 1) =>
      MvPolynomial.eval w (MvPolynomial.X (Fin.castSucc i))) = Fin.init := by
    funext w i; simp [Fin.init]
  rw [einit] at hinit
  have hS := SA.inter hinit (SA.zero_set (MvPolynomial.X (Fin.last (N + 1)) -
    MvPolynomial.X (Fin.castSucc (Fin.last N)) : MvPolynomial (Fin (N + 2)) ℝ))
  have hsemi := semi_of_sa Φ hΦ hS
  unfold IsSubanalyticFn
  convert sub_of_semi hsemi using 1
  ext ⟨w, s⟩
  simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_inter_iff, Φ, Fin.init_snoc,
    MvPolynomial.eval_sub, MvPolynomial.eval_X, Fin.snoc_last, Fin.snoc_castSucc]
  unfold epiF initE lastE
  split_ifs with h
  · constructor
    · intro hs; refine ⟨h, ?_⟩
      have := EReal.coe_injective hs; rw [this]; ring
    · rintro ⟨-, hs⟩; congr 1; linarith
  · constructor
    · intro hs; exact absurd hs.symm (EReal.coe_ne_top _)
    · rintro ⟨h', -⟩; exact absurd h' h

lemma deriv_phi {c θ s : ℝ} (hs : 0 < s) :
    deriv (fun s : ℝ => c * s ^ (1 - θ)) s = c * (1 - θ) * s ^ (-θ) := by
  have h := ((Real.hasDerivAt_rpow_const (p := 1 - θ) (Or.inl hs.ne')).const_mul c).deriv
  rw [h, show 1 - θ - 1 = -θ by ring]; ring

lemma desing {c θ η : ℝ} (hc : 0 < c) (h0 : 0 ≤ θ) (h1 : θ < 1) :
    IsDesingularizer η (fun s => c * s ^ (1 - θ)) := by
  have hp : 0 < 1 - θ := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (continuous_const.mul (Real.continuous_rpow_const hp.le)).continuousOn
  · have h := (Real.concaveOn_rpow hp.le (by linarith)).subset Set.Ico_subset_Ici_self
      (convex_Ico 0 η)
    simpa [smul_eq_mul] using h.smul hc.le
  · intro s hs; exact mul_nonneg hc.le (Real.rpow_nonneg hs.1 _)
  · simp [Real.zero_rpow hp.ne']
  · intro s hs
    exact (contDiffAt_const.mul (Real.contDiffAt_rpow_const_of_ne hs.1.ne')).contDiffWithinAt
  · intro s hs; rw [deriv_phi hs.1]; exact mul_pos (mul_pos hc hp) (Real.rpow_pos_of_pos hs.1 _)

lemma diag (f : EuclideanSpace ℝ (Fin N) → EReal) (hbot : ∀ y, f y ≠ ⊥)
    (xhat : EuclideanSpace ℝ (Fin N)) (a : ℝ) (hfa : f xhat = a) (v : EuclideanSpace ℝ (Fin N))
    (H : ∀ k : ℕ, ∃ x u : EuclideanSpace ℝ (Fin N), ‖x - xhat‖ < 1 / ((k : ℝ) + 1) ∧
      (∃ b : ℝ, f x = b ∧ |b - a| < 1 / ((k : ℝ) + 1)) ∧ ‖u - v‖ < 1 / ((k : ℝ) + 1) ∧
      u ∈ LimitingSubdiff f x) :
    v ∈ LimitingSubdiff f xhat := by
  have H' : ∀ k : ℕ, ∃ x u : EuclideanSpace ℝ (Fin N), ‖x - xhat‖ < 2 / ((k : ℝ) + 1) ∧
      (∃ c : ℝ, f x = c ∧ |c - a| < 2 / ((k : ℝ) + 1)) ∧ ‖u - v‖ < 2 / ((k : ℝ) + 1) ∧
      IsRegularSubgrad f x u := by
    intro k
    obtain ⟨x, u, hx, ⟨b, hb, hba⟩, hu, hsub⟩ := H k
    obtain ⟨-, xs, vs, hxs, hfxs, hvs, hreg⟩ := hsub
    have hδ0 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have h2 : (2 : ℝ) / ((k : ℝ) + 1) = 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) := by ring
    set δ := 1 / ((k : ℝ) + 1) with hδ
    have e1 : ∀ᶠ t in atTop, ‖xs t - x‖ < δ := by
      filter_upwards [hxs.eventually (Metric.ball_mem_nhds x hδ0)] with t ht
      simpa [dist_eq_norm] using ht
    have e2 : ∀ᶠ t in atTop, f (xs t) ∈ Set.Ioo (((b - δ : ℝ)) : EReal) ((b + δ : ℝ) : EReal) := by
      rw [hb] at hfxs
      exact hfxs.eventually (Ioo_mem_nhds (EReal.coe_lt_coe_iff.2 (by linarith))
        (EReal.coe_lt_coe_iff.2 (by linarith)))
    have e3 : ∀ᶠ t in atTop, ‖vs t - u‖ < δ := by
      filter_upwards [hvs.eventually (Metric.ball_mem_nhds u hδ0)] with t ht
      simpa [dist_eq_norm] using ht
    obtain ⟨t, ht1, ht2, ht3⟩ := (e1.and (e2.and e3)).exists
    refine ⟨xs t, vs t, ?_, ?_, ?_, hreg t⟩
    · calc ‖xs t - xhat‖ = ‖(xs t - x) + (x - xhat)‖ := by congr 1; abel
        _ ≤ ‖xs t - x‖ + ‖x - xhat‖ := norm_add_le _ _
        _ < δ + δ := add_lt_add ht1 hx
        _ = 2 / ((k : ℝ) + 1) := h2.symm
    · have hne_top : f (xs t) ≠ ⊤ := ne_top_of_lt ht2.2
      refine ⟨(f (xs t)).toReal, (EReal.coe_toReal hne_top (hbot _)).symm, ?_⟩
      have h3 := ht2
      rw [← EReal.coe_toReal hne_top (hbot _)] at h3
      obtain ⟨l, r⟩ := h3
      rw [EReal.coe_lt_coe_iff] at l r
      rw [abs_lt] at hba ⊢
      constructor <;> linarith
    · calc ‖vs t - v‖ = ‖(vs t - u) + (u - v)‖ := by congr 1; abel
        _ ≤ ‖vs t - u‖ + ‖u - v‖ := norm_add_le _ _
        _ < δ + δ := add_lt_add ht3 hu
        _ = 2 / ((k : ℝ) + 1) := h2.symm
  choose xs vs hx hc hv hreg using H'
  choose c hcf hca using hc
  have h0 : Tendsto (fun k : ℕ => 2 / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (2 : ℝ)
    simp only [mul_zero] at this
    refine this.congr (fun k => ?_)
    ring
  refine ⟨by rw [hfa]; exact EReal.coe_ne_top a, xs, vs, ?_, ?_, ?_, hreg⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun k => (hx k).le) h0
  · have hcT : Tendsto c atTop (𝓝 a) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ => norm_nonneg _)
        (fun k => by rw [Real.norm_eq_abs]; exact (hca k).le) h0
    rw [hfa]
    refine ((continuous_coe_real_ereal.tendsto a).comp hcT).congr (fun k => ?_)
    simp [Function.comp, hcf k]
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun k => (hv k).le) h0

lemma between {f : EuclideanSpace ℝ (Fin N) → EReal} {x xhat : EuclideanSpace ℝ (Fin N)}
    {a η : ℝ} (hfa : f xhat = a) (h1 : f xhat < f x) (h2 : f x < f xhat + (η : EReal)) :
    ∃ b : ℝ, f x = b ∧ a < b ∧ b < a + η ∧ (f x - f xhat).toReal = b - a := by
  rw [hfa, ← EReal.coe_add] at h2
  rw [hfa] at h1
  have ht : f x ≠ ⊤ := ne_top_of_lt h2
  have hb : f x ≠ ⊥ := ne_bot_of_gt h1
  refine ⟨(f x).toReal, (EReal.coe_toReal ht hb).symm, ?_, ?_, ?_⟩
  · rw [← EReal.coe_toReal ht hb] at h1; exact EReal.coe_lt_coe_iff.1 h1
  · rw [← EReal.coe_toReal ht hb] at h2; exact EReal.coe_lt_coe_iff.1 h2
  · rw [hfa, ← EReal.coe_toReal ht hb, ← EReal.coe_sub, EReal.toReal_coe, EReal.toReal_coe]

theorem kl_point (f : EuclideanSpace ℝ (Fin N) → EReal) (hprop : IsProperFn f)
    (hlsc : LowerSemicontinuous f) (hsa : IsSemialgebraicFn f) (xhat : EuclideanSpace ℝ (Fin N))
    (hne : (LimitingSubdiff f xhat).Nonempty) :
    ∃ c : ℝ, 0 < c ∧ ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∃ η : ℝ, 0 < η ∧ ∃ V ∈ 𝓝 xhat,
      KLIneq f xhat η V (fun s => c * s ^ (1 - θ)) := by
  have hbot := hprop.1
  obtain ⟨v0, hv0⟩ := hne
  have htop : f xhat ≠ ⊤ := hv0.1
  set a := (f xhat).toReal with ha
  have hfa : f xhat = a := (EReal.coe_toReal htop (hbot _)).symm
  by_cases hcrit : (0 : EuclideanSpace ℝ (Fin N)) ∈ LimitingSubdiff f xhat
  · have hc : snocE xhat a ∈ crit (epiF f) := by
      show (0 : EuclideanSpace ℝ (Fin (N + 1))) ∈ LimitingSubdiff (epiF f) (snocE xhat a)
      rw [← snocE_zero]; exact lim_lift f hbot xhat 0 a hfa hcrit
    obtain ⟨θ, hθ0, hθ1, C, U, hU, hL⟩ := lojasiewicz_continuous_subanalytic (epiF f)
      (epiF_ne_bot f) (epiF_isClosed f hlsc) (epiF_contOn f) (epiF_subanalytic f hbot hsa) _ hc
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hU
    have hC' : 0 < max C 1 := lt_max_of_lt_right one_pos
    refine ⟨max C 1 / (1 - θ), div_pos hC' (by linarith), θ, hθ0, hθ1, δ / 2, by positivity,
      Metric.ball xhat (δ / 2), Metric.ball_mem_nhds _ (by positivity), ?_⟩
    intro x hx h1 h2 v hv
    obtain ⟨b, hfb, hab, hb, hsub⟩ := between hfa h1 h2
    rw [hsub, deriv_phi (sub_pos.2 hab)]
    have hxn : ‖x - xhat‖ < δ / 2 := by simpa [dist_eq_norm] using hx
    have hw : snocE x b ∈ U := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, snocE_sub]
      calc ‖snocE (x - xhat) (b - a)‖ ≤ ‖x - xhat‖ + |b - a| := norm_snocE_le _ _
        _ < δ / 2 + δ / 2 := by rw [abs_of_pos (sub_pos.2 hab)]; linarith
        _ = δ := by ring
    have hineq := hL _ hw _ (lim_lift f hbot x v b hfb hv)
    rw [epiF_snocE_of_eq hfb, epiF_snocE_of_eq hfa, EReal.toReal_coe, EReal.toReal_coe,
      norm_snocE_zero, abs_of_pos (sub_pos.2 hab)] at hineq
    have hs : 0 < (b - a) ^ θ := Real.rpow_pos_of_pos (sub_pos.2 hab) θ
    have hineq' : (b - a) ^ θ ≤ max C 1 * ‖v‖ :=
      hineq.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    have e : max C 1 / (1 - θ) * (1 - θ) * (b - a) ^ (-θ) * ‖v‖ = max C 1 * ‖v‖ / (b - a) ^ θ := by
      rw [Real.rpow_neg (sub_pos.2 hab).le]
      have : (1 - θ) ≠ 0 := by linarith
      field_simp
    rw [e, one_le_div hs]; exact hineq'
  · obtain ⟨ε, hε, hgood⟩ : ∃ ε > 0, ∀ x, ‖x - xhat‖ < ε → ∀ b : ℝ, f x = b → |b - a| < ε →
        ∀ v ∈ LimitingSubdiff f x, ε ≤ ‖v‖ := by
      by_contra hcon
      push Not at hcon
      apply hcrit
      apply diag f hbot xhat a hfa 0
      intro k
      have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      obtain ⟨x, hx, b, hb, hba, v, hv, hvn⟩ := hcon _ hk
      exact ⟨x, v, hx, ⟨b, hb, hba⟩, by simpa using hvn, hv⟩
    refine ⟨1 / ε, by positivity, 0, le_rfl, one_pos, ε, hε, Metric.ball xhat ε,
      Metric.ball_mem_nhds _ hε, ?_⟩
    intro x hx h1 h2 v hv
    obtain ⟨b, hfb, hab, hb, hsub⟩ := between hfa h1 h2
    rw [hsub, deriv_phi (sub_pos.2 hab)]
    have := hgood x (by simpa [dist_eq_norm] using hx) b hfb
      (by rw [abs_of_pos (sub_pos.2 hab)]; linarith) v hv
    have e : 1 / ε * (1 - 0) * (b - a) ^ (-(0 : ℝ)) * ‖v‖ = ‖v‖ / ε := by
      simp; ring
    rw [e, one_le_div hε]; exact this

end M8Aux

end M8Body

open NonconvexSplitting.Shared NonconvexSplitting.ADMMKL
open Filter Topology
open scoped InnerProductSpace

theorem solution {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → EReal)
    (hprop : IsProperFn f) (hlsc : LowerSemicontinuous f) (hsa : IsSemialgebraicFn f) :
    IsKLFunction f ∧
      ∀ xhat, (LimitingSubdiff f xhat).Nonempty →
        ∃ c : ℝ, 0 < c ∧ ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∃ η : ℝ, 0 < η ∧ ∃ V ∈ 𝓝 xhat,
          KLIneq f xhat η V (fun s => c * s ^ (1 - θ)) := by
  have key := fun xhat (hne : (LimitingSubdiff f xhat).Nonempty) =>
    M8Aux.kl_point f hprop hlsc hsa xhat hne
  refine ⟨⟨hprop, hlsc, fun xhat hne => ?_⟩, key⟩
  obtain ⟨c, hc, θ, h0, h1, η, hη, V, hV, hK⟩ := key xhat hne
  exact ⟨η, hη, V, hV, _, M8Aux.desing hc h0 h1, hK⟩
