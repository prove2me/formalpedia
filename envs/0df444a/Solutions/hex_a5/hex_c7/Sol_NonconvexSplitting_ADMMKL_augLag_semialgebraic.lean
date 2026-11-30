-- Prove2me | solution 1 for NonconvexSplitting.ADMMKL.augLag_semialgebraic
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:09:51.348701+00:00
-- url     : https://prove2.me/submissions/5f53ac48-2961-4e02-b023-413922bcdfd9

import Mathlib
import Definitions.hex_26.hex_64.Def_NonconvexSplitting_ADMMKL_Semialgebraic
import Theorems.hex_cb.hex_c8.Thm_NonsmoothLojasiewicz_Continuous_tarski_seidenberg_parametric
import Definitions.hex_c0.hex_4d.Def_NonconvexSplitting_Shared_IsProxADMMSeq
import Definitions.hex_04.hex_dc.Def_NonconvexSplitting_ADMMKL_AugLagProd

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

open NonconvexSplitting.Shared

open Filter Topology
open scoped InnerProductSpace

namespace NonconvexSplitting.ADMMKL.M7Aux

open MvPolynomial

/-- `g : ℝᴷ → ℝ` is a polynomial function. -/
def IsPolyFn {K : ℕ} (g : (Fin K → ℝ) → ℝ) : Prop :=
  ∃ p : MvPolynomial (Fin K) ℝ, ∀ u, g u = MvPolynomial.eval u p

theorem IsPolyFn.const {K : ℕ} (c : ℝ) : IsPolyFn (fun _ : Fin K → ℝ => c) :=
  ⟨C c, fun u => by simp⟩

theorem IsPolyFn.coord {K : ℕ} (i : Fin K) : IsPolyFn (fun u : Fin K → ℝ => u i) :=
  ⟨X i, fun u => by simp⟩

theorem IsPolyFn.add {K : ℕ} {f g : (Fin K → ℝ) → ℝ} (hf : IsPolyFn f) (hg : IsPolyFn g) :
    IsPolyFn (fun u => f u + g u) := by
  obtain ⟨p, hp⟩ := hf; obtain ⟨q, hq⟩ := hg; exact ⟨p + q, fun u => by simp [hp, hq]⟩

theorem IsPolyFn.sub {K : ℕ} {f g : (Fin K → ℝ) → ℝ} (hf : IsPolyFn f) (hg : IsPolyFn g) :
    IsPolyFn (fun u => f u - g u) := by
  obtain ⟨p, hp⟩ := hf; obtain ⟨q, hq⟩ := hg; exact ⟨p - q, fun u => by simp [hp, hq]⟩

theorem IsPolyFn.mul {K : ℕ} {f g : (Fin K → ℝ) → ℝ} (hf : IsPolyFn f) (hg : IsPolyFn g) :
    IsPolyFn (fun u => f u * g u) := by
  obtain ⟨p, hp⟩ := hf; obtain ⟨q, hq⟩ := hg; exact ⟨p * q, fun u => by simp [hp, hq]⟩

theorem IsPolyFn.neg {K : ℕ} {f : (Fin K → ℝ) → ℝ} (hf : IsPolyFn f) :
    IsPolyFn (fun u => - f u) := by
  obtain ⟨p, hp⟩ := hf; exact ⟨-p, fun u => by simp [hp]⟩

theorem IsPolyFn.pow {K : ℕ} {f : (Fin K → ℝ) → ℝ} (hf : IsPolyFn f) (k : ℕ) :
    IsPolyFn (fun u => f u ^ k) := by
  obtain ⟨p, hp⟩ := hf; exact ⟨p ^ k, fun u => by simp [hp]⟩

theorem IsPolyFn.congr {K : ℕ} {f g : (Fin K → ℝ) → ℝ} (hf : IsPolyFn f) (h : ∀ u, f u = g u) :
    IsPolyFn g := by
  obtain ⟨p, hp⟩ := hf; exact ⟨p, fun u => by rw [← h, hp]⟩

theorem IsPolyFn.sum {K : ℕ} {ι : Type*} (s : Finset ι) (f : ι → (Fin K → ℝ) → ℝ)
    (hf : ∀ i ∈ s, IsPolyFn (f i)) : IsPolyFn (fun u => ∑ i ∈ s, f i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsPolyFn.const (K := K) 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem zero_set_of_poly {K : ℕ} {g : (Fin K → ℝ) → ℝ} (hg : IsPolyFn g) :
    IsSemialgebraicSet {u : Fin K → ℝ | g u = 0} := by
  obtain ⟨p, hp⟩ := hg
  have : {u : Fin K → ℝ | g u = 0} = {u | MvPolynomial.eval u p = 0} := by
    ext u; simp [hp]
  rw [this]; exact SA.zero_set p

theorem preimage_of_poly {K N : ℕ} (F : (Fin K → ℝ) → Fin N → ℝ)
    (hF : ∀ i, IsPolyFn (fun u => F u i)) {S : Set (Fin N → ℝ)} (hS : IsSemialgebraicSet S) :
    IsSemialgebraicSet (F ⁻¹' S) := by
  choose q hq using hF
  have : F = fun w i => MvPolynomial.eval w (q i) := by funext w i; exact hq i w
  rw [this]; exact SA.preimage_poly q hS

theorem snoc_poly {K N : ℕ} (f : (Fin K → ℝ) → Fin N → ℝ) (g : (Fin K → ℝ) → ℝ)
    (hf : ∀ i, IsPolyFn (fun u => f u i)) (hg : IsPolyFn g) :
    ∀ i, IsPolyFn (fun u => (Fin.snoc (f u) (g u) : Fin (N + 1) → ℝ) i) := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [Fin.snoc_last] using hg
  · simpa only [Fin.snoc_castSucc] using hf j

theorem M_apply_eq {n m : ℕ} (M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    (M x) i = ∑ j, x j * (M (EuclideanSpace.single j 1)) i := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr x]
  simp [map_sum, map_smul, EuclideanSpace.basisFun_apply]

/-- The polynomial part of the augmented Lagrangian. -/
noncomputable def Qf {n m : ℕ} (M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (β : ℝ) (x : EuclideanSpace ℝ (Fin n)) (y z : EuclideanSpace ℝ (Fin m)) : ℝ :=
  -⟪z, M x - y⟫_ℝ + β / 2 * ‖M x - y‖ ^ 2

theorem Qf_eq {n m : ℕ} (M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (β : ℝ) (x : EuclideanSpace ℝ (Fin n)) (y z : EuclideanSpace ℝ (Fin m)) :
    Qf M β x y z = -(∑ i, z i * ((∑ j, x j * (M (EuclideanSpace.single j 1)) i) - y i)) +
      β / 2 * ∑ i, ((∑ j, x j * (M (EuclideanSpace.single j 1)) i) - y i) ^ 2 := by
  unfold Qf
  have h1 : ⟪z, M x - y⟫_ℝ = ∑ i, z i * (M x - y) i := by simp [PiLp.inner_apply, mul_comm]
  have h2 : ‖M x - y‖ ^ 2 = ∑ i, (M x - y) i ^ 2 := by simp [EuclideanSpace.norm_sq_eq]
  have h3 : ∀ i, (M x) i = ∑ j, x j * (M (EuclideanSpace.single j 1)) i := M_apply_eq M x
  rw [h1, h2]
  simp only [PiLp.sub_apply, h3]

theorem Qf_poly {K n m : ℕ} (M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (β : ℝ) (x : (Fin K → ℝ) → EuclideanSpace ℝ (Fin n)) (y z : (Fin K → ℝ) → EuclideanSpace ℝ (Fin m))
    (hx : ∀ j, IsPolyFn (fun u => x u j)) (hy : ∀ i, IsPolyFn (fun u => y u i))
    (hz : ∀ i, IsPolyFn (fun u => z u i)) :
    IsPolyFn (fun u => Qf M β (x u) (y u) (z u)) := by
  refine IsPolyFn.congr ?_ (fun u => (Qf_eq M β (x u) (y u) (z u)).symm)
  have hMx : ∀ i, IsPolyFn (fun u => (∑ j, x u j * (M (EuclideanSpace.single j 1)) i) - y u i) :=
    fun i => (IsPolyFn.sum _ _ (fun j _ => (hx j).mul (IsPolyFn.const _))).sub (hy i)
  refine (IsPolyFn.neg (IsPolyFn.sum _ _ (fun i _ => (hz i).mul (hMx i)))).add
    ((IsPolyFn.const _).mul (IsPolyFn.sum _ _ (fun i _ => (hMx i).pow 2)))

end NonconvexSplitting.ADMMKL.M7Aux

open NonconvexSplitting.ADMMKL NonconvexSplitting.ADMMKL.M7Aux in
theorem solution {n m : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ) (P : EuclideanSpace ℝ (Fin m) → EReal)
    (M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) (β : ℝ)
    (hh : IsSemialgebraicFn (fun u : EuclideanSpace ℝ (Fin n) => ((h u : ℝ) : EReal)))
    (hP : IsSemialgebraicFn P) :
    IsSemialgebraicFn (fun v : EuclideanSpace ℝ (Fin (n + m + m)) => augLagX h P M β (xyzOfCoords v)) := by
  -- coordinates of `c : ℝ^{n+m+m}`
  let xo : (Fin (n + m + m) → ℝ) → EuclideanSpace ℝ (Fin n) := fun c =>
    WithLp.toLp 2 fun i : Fin n => c (Fin.castAdd m (Fin.castAdd m i))
  let yo : (Fin (n + m + m) → ℝ) → EuclideanSpace ℝ (Fin m) := fun c =>
    WithLp.toLp 2 fun j : Fin m => c (Fin.castAdd m (Fin.natAdd n j))
  let zo : (Fin (n + m + m) → ℝ) → EuclideanSpace ℝ (Fin m) := fun c =>
    WithLp.toLp 2 fun j : Fin m => c (Fin.natAdd (n + m) j)
  have hL : ∀ c : Fin (n + m + m) → ℝ, augLagX h P M β (xyzOfCoords (WithLp.toLp 2 c)) =
      ((h (xo c) : ℝ) : EReal) + P (yo c) + ((Qf M β (xo c) (yo c) (zo c) : ℝ) : EReal) := by
    intro c; rfl
  -- key equivalence
  have key : ∀ (c : Fin (n + m + m) → ℝ) (r : ℝ),
      augLagX h P M β (xyzOfCoords (WithLp.toLp 2 c)) = ((r : ℝ) : EReal) ↔
      ∃ a b : ℝ, h (xo c) = a ∧ P (yo c) = ((b : ℝ) : EReal) ∧
        r - a - b - Qf M β (xo c) (yo c) (zo c) = 0 := by
    intro c r
    rw [hL]
    generalize P (yo c) = p
    induction p using EReal.rec with
    | bot => simp
    | top =>
      simp only [EReal.coe_add_top, EReal.top_add_coe]
      constructor
      · intro h'; exact absurd h'.symm (EReal.coe_ne_top r)
      · rintro ⟨a, b, -, hb, -⟩; exact absurd hb.symm (EReal.coe_ne_top b)
    | coe b =>
      constructor
      · intro h'
        refine ⟨h (xo c), b, rfl, rfl, ?_⟩
        have : h (xo c) + b + Qf M β (xo c) (yo c) (zo c) = r := by exact_mod_cast h'
        linarith
      · rintro ⟨a, b', ha, hb, hr⟩
        have hb' : b' = b := by exact_mod_cast hb.symm
        subst hb' ha
        have : r = h (xo c) + b' + Qf M β (xo c) (yo c) (zo c) := by linarith
        rw [this]; norm_cast
  -- the lifted set in `ℝ^{(n+m+m)+1+2}`
  let cu : (Fin (n + m + m + 1 + 2) → ℝ) → Fin (n + m + m) → ℝ := fun u k => u (Fin.castAdd 2 (Fin.castSucc k))
  let ia : Fin (n + m + m + 1 + 2) := Fin.natAdd (n + m + m + 1) (0 : Fin 2)
  let ib : Fin (n + m + m + 1 + 2) := Fin.natAdd (n + m + m + 1) (1 : Fin 2)
  let ir : Fin (n + m + m + 1 + 2) := Fin.castAdd 2 (Fin.last (n + m + m))
  let Gh : Set (Fin (n + 1) → ℝ) := {v | ((h (WithLp.toLp 2 (Fin.init v)) : ℝ) : EReal) =
    ((v (Fin.last n) : ℝ) : EReal)}
  let GP : Set (Fin (m + 1) → ℝ) := {v | P (WithLp.toLp 2 (Fin.init v)) =
    ((v (Fin.last m) : ℝ) : EReal)}
  have hGh : IsSemialgebraicSet Gh := hh
  have hGP : IsSemialgebraicSet GP := hP
  let F1 : (Fin (n + m + m + 1 + 2) → ℝ) → Fin (n + 1) → ℝ := fun u =>
    Fin.snoc (fun j : Fin n => (xo (cu u)) j) (u ia)
  let F2 : (Fin (n + m + m + 1 + 2) → ℝ) → Fin (m + 1) → ℝ := fun u =>
    Fin.snoc (fun j : Fin m => (yo (cu u)) j) (u ib)
  let S : Set (Fin (n + m + m + 1 + 2) → ℝ) := F1 ⁻¹' Gh ∩ F2 ⁻¹' GP ∩
    {u | u ir - u ia - u ib - Qf M β (xo (cu u)) (yo (cu u)) (zo (cu u)) = 0}
  have hS : IsSemialgebraicSet S := by
    refine SA.inter (SA.inter ?_ ?_) ?_
    · exact preimage_of_poly F1 (snoc_poly _ _ (fun j => (IsPolyFn.coord
        (Fin.castAdd 2 (Fin.castSucc (Fin.castAdd m (Fin.castAdd m j))))).congr (fun u => by simp [xo, yo, zo, cu]))
        (IsPolyFn.coord _)) hGh
    · exact preimage_of_poly F2 (snoc_poly _ _ (fun j => (IsPolyFn.coord
        (Fin.castAdd 2 (Fin.castSucc (Fin.castAdd m (Fin.natAdd n j))))).congr (fun u => by simp [xo, yo, zo, cu]))
        (IsPolyFn.coord _)) hGP
    · refine zero_set_of_poly (((IsPolyFn.coord _).sub (IsPolyFn.coord _)).sub
        (IsPolyFn.coord _) |>.sub ?_)
      exact Qf_poly M β _ _ _
        (fun j => (IsPolyFn.coord
          (Fin.castAdd 2 (Fin.castSucc (Fin.castAdd m (Fin.castAdd m j))))).congr (fun u => by simp [xo, yo, zo, cu]))
        (fun j => (IsPolyFn.coord
          (Fin.castAdd 2 (Fin.castSucc (Fin.castAdd m (Fin.natAdd n j))))).congr (fun u => by simp [xo, yo, zo, cu]))
        (fun j => (IsPolyFn.coord
          (Fin.castAdd 2 (Fin.castSucc (Fin.natAdd (n + m) j)))).congr (fun u => by simp [xo, yo, zo, cu]))
  have hproj := SA.exists_append (N := n + m + m + 1) (K := 2) hS
  show IsSemialgebraicSet _
  convert hproj using 2
  ext v
  simp only [Set.mem_setOf_eq]
  have hcu : ∀ w : Fin 2 → ℝ, cu (Fin.append v w) = Fin.init v := by
    intro w; funext k; simp [cu, Fin.init, Fin.append_left]
  rw [key (Fin.init v) (v (Fin.last (n + m + m)))]
  constructor
  · rintro ⟨a, b, ha, hb, hr⟩
    refine ⟨![a, b], ⟨⟨?_, ?_⟩, ?_⟩⟩
    · simp [F1, Gh, hcu, ia, Fin.init_snoc, Fin.snoc_last, Fin.append_right, ha]
    · simp [F2, GP, hcu, ib, Fin.init_snoc, Fin.snoc_last, Fin.append_right, hb]
    · simpa [hcu, ia, ib, ir, Fin.append_right, Fin.append_left] using hr
  · rintro ⟨w, ⟨⟨h1, h2⟩, h3⟩⟩
    refine ⟨w 0, w 1, ?_, ?_, ?_⟩
    · simpa [F1, Gh, hcu, ia, Fin.init_snoc, Fin.snoc_last, Fin.append_right] using h1
    · simpa [F2, GP, hcu, ib, Fin.init_snoc, Fin.snoc_last, Fin.append_right] using h2
    · simpa [hcu, ia, ib, ir, Fin.append_right, Fin.append_left] using h3
