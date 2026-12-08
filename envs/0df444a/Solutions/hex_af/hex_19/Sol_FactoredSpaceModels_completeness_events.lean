-- Prove2me | solution 1 for FactoredSpaceModels.completeness_events
-- status  : ACCEPTED   (prove)
-- author  : @holgerdell
-- created : 2026-12-08T15:27:40.463745+00:00
-- url     : https://prove2.me/submissions/62d5363e-7022-48c7-b6c8-4cceecd2969b

import Mathlib
import Definitions.hex_ef.hex_d0.Def_FactoredSpaceModels_Probability

set_option autoImplicit true
set_option maxRecDepth 4096

namespace EventCompleteness

set_option maxHeartbeats 4000000

section
universe u v
open Classical Finset

/-- A factored space, presented by its family of factors. Its outcomes are
indexed families of factor values. Finiteness is assumed where needed. -/
structure FactoredSpace (I : Type u) where
  Factor : I → Type v

/-- Outcomes of a factored space are indexed families of factor values. -/
instance FactoredSpace.instCoeSort : CoeSort (FactoredSpace I) (Type _) :=
  ⟨fun Ω => (i : I) → Ω.Factor i⟩

/-- The factored space on a subset of the coordinates. -/
abbrev FactoredSpace.restrict (Ω : FactoredSpace I) (J : Finset I) : FactoredSpace ↥J :=
  ⟨fun j => Ω.Factor j⟩

variable {I : Type*} [Fintype I]
variable {Ω : FactoredSpace I}

/-- The background variable at factor `i` is coordinate projection. -/
def backgroundVariable (i : I) (ω : Ω) : Ω.Factor i := ω i

/-- `Y` is derived from `X` on `C` (`def:derived`): a single function of
`X` recovers `Y` at every outcome in the event. -/
def DerivedOn {S α β : Type*} (X : S → α) (Y : S → β) (C : Set S) : Prop :=
  ∃ f : α → β, ∀ ω ∈ C, Y ω = f (X ω)

/-- The unconditional version of the paper's derived-variable relation. -/
abbrev Derived {S α β : Type*} (X : S → α) (Y : S → β) : Prop :=
  DerivedOn X Y Set.univ

/-- With a nonempty output type, being derived is equivalent to constancy on
fibres. Nonemptiness supplies values of the function outside `X(C)`. -/
lemma derivedOn_iff_fibres {S α β : Type*} [Nonempty β]
    (X : S → α) (Y : S → β) (C : Set S) :
    DerivedOn X Y C ↔ ∀ ω₁ ∈ C, ∀ ω₂ ∈ C, X ω₁ = X ω₂ → Y ω₁ = Y ω₂ := by
  constructor
  · rintro ⟨f, hf⟩ ω₁ h₁ ω₂ h₂ heq
    rw [hf ω₁ h₁, hf ω₂ h₂, heq]
  · intro h
    let f : α → β := fun x =>
      if hx : ∃ ω ∈ C, X ω = x then Y hx.choose else Classical.arbitrary β
    refine ⟨f, fun ω hω => ?_⟩
    have hx : ∃ ω' ∈ C, X ω' = X ω := ⟨ω, hω, rfl⟩
    dsimp [f]
    rw [dif_pos hx]
    exact h ω hω hx.choose hx.choose_spec.1 hx.choose_spec.2.symm

/-- Projection of an indexed outcome to a coordinate set. -/
def projectCoords (J : Finset I) (ω : Ω) : Ω.restrict J :=
  fun j => ω j

/-- Projection of an event, as in the paper's operations on indexed families. -/
def projectEvent (J : Finset I) (C : Set Ω) : Set (Ω.restrict J) :=
  projectCoords J '' C

-- ---------------------------------------------------------------------------
-- § Merge
-- ---------------------------------------------------------------------------

/-- Recombine two outcomes, taking coordinates in `J` from `ω₁` and all other
coordinates from `ω₂`. This implements the paper's merge of the restricted
families `ω₁_J` and `ω₂_{I\J}` in the full factored space. -/
noncomputable def merge (J : Finset I) (ω₁ ω₂ : Ω) : Ω :=
  fun i => if i ∈ J then ω₁ i else ω₂ i

omit [Fintype I] in
@[simp] lemma merge_mem (J : Finset I) (ω₁ ω₂ : Ω) {i : I} (hi : i ∈ J) :
    merge J ω₁ ω₂ i = ω₁ i := if_pos hi

omit [Fintype I] in
@[simp] lemma merge_not_mem (J : Finset I) (ω₁ ω₂ : Ω) {i : I} (hi : i ∉ J) :
    merge J ω₁ ω₂ i = ω₂ i := if_neg hi

omit [Fintype I] in
lemma merge_self (J : Finset I) (ω : Ω) : merge J ω ω = ω := by ext i; simp [merge]
lemma merge_univ (ω₁ ω₂ : Ω) : merge Finset.univ ω₁ ω₂ = ω₁ := by ext i; simp [merge]
omit [Fintype I] in
lemma merge_empty (ω₁ ω₂ : Ω) : merge ∅ ω₁ ω₂ = ω₂ := by ext i; simp [merge]

omit [Fintype I] in
lemma merge_eq_of_agree {J : Finset I} {ω₁ ω₂ : Ω}
    (h : ∀ i ∈ J, ω₁ i = ω₂ i) : merge J ω₁ ω₂ = ω₂ := by
  ext i; by_cases hi : i ∈ J
  · rw [merge_mem _ _ _ hi, h i hi]
  · rw [merge_not_mem _ _ _ hi]

-- ---------------------------------------------------------------------------
-- § Disintegration (Definition 4.5)
-- ---------------------------------------------------------------------------

def Disintegrates (J : Finset I) (C : Set Ω) : Prop :=
  ∀ ω₁ ω₂, ω₁ ∈ C → ω₂ ∈ C → merge J ω₁ ω₂ ∈ C

/-- Merge closure is exactly the paper's equation `C = C_J × C_{I\J}`.
The product is represented in the ambient outcome space by its two projections. -/
lemma disintegrates_iff_projected_rectangle (J : Finset I) (C : Set Ω) :
    Disintegrates J C ↔ C = {ω | projectCoords J ω ∈ projectEvent J C ∧
      projectCoords (Finset.univ \ J) ω ∈ projectEvent (Finset.univ \ J) C} := by
  constructor
  · intro h
    ext ω
    refine ⟨fun hω => ⟨⟨ω, hω, rfl⟩, ⟨ω, hω, rfl⟩⟩, ?_⟩
    rintro ⟨⟨a, ha, hJ⟩, ⟨b, hb, hK⟩⟩
    suffices merge J a b = ω from this ▸ h a b ha hb
    funext i
    by_cases hi : i ∈ J
    · simpa only [merge, projectCoords, if_pos hi] using congrFun hJ ⟨i, hi⟩
    · simpa only [merge, projectCoords, if_neg hi] using congrFun hK ⟨i, by simp [hi]⟩
  · intro h a b ha hb
    rw [h]
    constructor
    · exact ⟨a, ha, funext fun j => (merge_mem J a b j.property).symm⟩
    · exact ⟨b, hb, funext fun j => (merge_not_mem J a b (Finset.mem_sdiff.mp j.property).2).symm⟩

@[simp] lemma disintegrates_univ (C : Set Ω) : Disintegrates Finset.univ C :=
  fun ω₁ ω₂ h₁ _ => by rw [merge_univ]; exact h₁

omit [Fintype I] in
@[simp] lemma disintegrates_empty (C : Set Ω) : Disintegrates ∅ C :=
  fun ω₁ ω₂ _ h₂ => by rw [merge_empty]; exact h₂

omit [Fintype I] in
/-- Disintegration is closed under intersection (Lemma A.1). -/
lemma disintegrates_inter (J K : Finset I) (C : Set Ω)
    (hJ : Disintegrates J C) (hK : Disintegrates K C) : Disintegrates (J ∩ K) C := by
  intro ω₁ ω₂ h₁ h₂
  have h₃ : merge J ω₁ ω₂ ∈ C := hJ ω₁ ω₂ h₁ h₂
  have key : merge (J ∩ K) ω₁ ω₂ = merge K (merge J ω₁ ω₂) ω₂ := by
    ext i
    by_cases hk : i ∈ K
    · by_cases hj : i ∈ J
      · rw [merge_mem _ _ _ (Finset.mem_inter.mpr ⟨hj, hk⟩),
             merge_mem K _ _ hk, merge_mem J _ _ hj]
      · have hjk : i ∉ J ∩ K := fun h => hj (Finset.mem_inter.mp h).1
        rw [merge_not_mem _ _ _ hjk, merge_mem K _ _ hk, merge_not_mem J _ _ hj]
    · have hjk : i ∉ J ∩ K := fun h => hk (Finset.mem_inter.mp h).2
      rw [merge_not_mem _ _ _ hjk, merge_not_mem K _ _ hk]
  rw [key]; exact hK _ _ h₃ h₂

omit [Fintype I] in
/-- Disintegration is closed under union (Lemma A.1). -/
lemma disintegrates_union (J K : Finset I) (C : Set Ω)
    (hJ : Disintegrates J C) (hK : Disintegrates K C) : Disintegrates (J ∪ K) C := by
  intro ω₁ ω₂ h₁ h₂
  have h₃ : merge K ω₁ ω₂ ∈ C := hK ω₁ ω₂ h₁ h₂
  have key : merge (J ∪ K) ω₁ ω₂ = merge J ω₁ (merge K ω₁ ω₂) := by
    ext i
    by_cases hj : i ∈ J <;> by_cases hk : i ∈ K <;> simp [Finset.mem_union, hj, hk]
  rw [key]; exact hJ _ _ h₁ h₃

omit [Fintype I] in
/-- Both conclusions of the paper's closure lemma for disintegration. -/
lemma disintegrates_inter_union (J K : Finset I) (C : Set Ω)
    (hJ : Disintegrates J C) (hK : Disintegrates K C) :
    Disintegrates (J ∩ K) C ∧ Disintegrates (J ∪ K) C :=
  ⟨disintegrates_inter J K C hJ hK, disintegrates_union J K C hJ hK⟩

omit [Fintype I] in
/-- Finite union of disintegrating sets disintegrates. -/
lemma disintegrates_biUnion {α : Type*} (f : α → Finset I)
    (C : Set Ω) (s : Finset α) (h : ∀ x ∈ s, Disintegrates (f x) C) :
    Disintegrates (s.biUnion f) C := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.biUnion_insert]
    exact disintegrates_union _ _ _ (h a (Finset.mem_insert_self a t))
      (ih fun x hx => h x (Finset.mem_insert.mpr (Or.inr hx)))

-- ---------------------------------------------------------------------------
-- § Generation (Definition 4.7)
-- ---------------------------------------------------------------------------

/-- On the event `C`, the value of `X` depends only on coordinates in `J`:
any two outcomes in `C` agreeing on `J` have the same value of `X`.
For a nonempty value type, this is equivalent to the paper's derived-variable
condition `U_J ▷_C X`; see `onlyDependsOn_iff_derivedOn`. -/
def OnlyDependsOn {α : Type*} (J : Finset I) (X : Ω → α)
    (C : Set Ω) : Prop :=
  ∀ ω₁ ω₂, ω₁ ∈ C → ω₂ ∈ C → (∀ i ∈ J, ω₁ i = ω₂ i) → X ω₁ = X ω₂

omit [Fintype I] in
/-- The dependence clause in generation is exactly the paper's
`U_J →_C X`, for nonempty value types. -/
lemma onlyDependsOn_iff_derivedOn {α : Type*} [Nonempty α]
    (J : Finset I) (X : Ω → α) (C : Set Ω) :
    OnlyDependsOn J X C ↔ DerivedOn (fun ω (j : ↥J) => ω j) X C := by
  rw [derivedOn_iff_fibres]
  constructor
  · intro h ω₁ h₁ ω₂ h₂ heq
    exact h ω₁ ω₂ h₁ h₂ (fun j hj => congrFun heq ⟨j, hj⟩)
  · intro h ω₁ ω₂ h₁ h₂ hagree
    exact h ω₁ h₁ ω₂ h₂ (funext fun j => hagree j j.property)

def Generates {α : Type*} (J : Finset I) (X : Ω → α)
    (C : Set Ω) : Prop :=
  Disintegrates J C ∧ OnlyDependsOn J X C

lemma generates_univ {α : Type*} (X : Ω → α)
    (C : Set Ω) : Generates Finset.univ X C :=
  ⟨disintegrates_univ C, fun _ω₁ _ω₂ _ _ h =>
    congr_arg X (funext fun i => h i (mem_univ i))⟩

omit [Fintype I] in
/-- Generation is closed under intersection (Lemma A.2). -/
lemma generates_inter {α : Type*} (J K : Finset I) (X : Ω → α)
    (C : Set Ω) (hJ : Generates J X C) (hK : Generates K X C) :
    Generates (J ∩ K) X C := by
  refine ⟨disintegrates_inter J K C hJ.1 hK.1, fun ω₁ ω₂ h₁ h₂ hJK => ?_⟩
  have h₃ : merge J ω₁ ω₂ ∈ C := hJ.1 ω₁ ω₂ h₁ h₂
  exact (hJ.2 ω₁ _ h₁ h₃ fun i hi => (merge_mem J ω₁ ω₂ hi).symm).trans
    (hK.2 _ ω₂ h₃ h₂ fun i hi => by
      by_cases hj : i ∈ J
      · exact (merge_mem J ω₁ ω₂ hj).trans (hJK i (mem_inter.mpr ⟨hj, hi⟩))
      · exact merge_not_mem J ω₁ ω₂ hj)

omit [Fintype I] in
lemma generates_fst {α β : Type*} (J : Finset I)
    (X : Ω → α) (Y : Ω → β)
    (C : Set Ω) (h : Generates J (fun ω => (X ω, Y ω)) C) : Generates J X C :=
  ⟨h.1, fun ω₁ ω₂ h₁ h₂ hagree => (Prod.mk.inj (h.2 ω₁ ω₂ h₁ h₂ hagree)).1⟩

omit [Fintype I] in
lemma generates_snd {α β : Type*} (J : Finset I)
    (X : Ω → α) (Y : Ω → β)
    (C : Set Ω) (h : Generates J (fun ω => (X ω, Y ω)) C) : Generates J Y C :=
  ⟨h.1, fun ω₁ ω₂ h₁ h₂ hagree => (Prod.mk.inj (h.2 ω₁ ω₂ h₁ h₂ hagree)).2⟩

-- ---------------------------------------------------------------------------
-- § History (Definition 4.7)
-- ---------------------------------------------------------------------------

noncomputable def ℋ {α : Type*} (X : Ω → α)
    (C : Set Ω) : Finset I :=
  (⋂ (J : Finset I) (_ : Generates J X C), (J : Set I)).toFinset

/-- The history of event `A` given `C`: the history of its membership indicator,
as in the paper's `ℋ(A ∣ C) = ℋ(1_A ∣ C)`. The Boolean indicator is `true` on `A`
and `false` outside it. The subscript distinguishes event history from the
variable history `ℋ` in Lean. -/
noncomputable def ℋₑ (A C : Set Ω) : Finset I :=
  ℋ (fun ω => (decide (ω ∈ A) : Bool)) C

lemma mem_history_iff {α : Type*} (X : Ω → α)
    (C : Set Ω) (i : I) :
    i ∈ ℋ X C ↔ ∀ J : Finset I, Generates J X C → i ∈ J := by simp [ℋ]

lemma history_minimal {α : Type*} (X : Ω → α)
    (C : Set Ω) (J : Finset I) (hJ : Generates J X C) : ℋ X C ⊆ J :=
  fun i hi => (mem_history_iff X C i).mp hi J hJ

/-- A witness for membership in the history: if two outcomes of `C` differ only at the factor
    `i₀` and `X` takes different values on them, then no generating set can omit `i₀`, so
    `i₀ ∈ ℋ(X ∣ C)`. -/
lemma mem_history_of_pair {α : Type*} (X : Ω → α)
    (C : Set Ω) (i₀ : I) (ω₁ ω₂ : Ω)
    (h₁ : ω₁ ∈ C) (h₂ : ω₂ ∈ C) (hagree : ∀ i, i ≠ i₀ → ω₁ i = ω₂ i)
    (hne : X ω₁ ≠ X ω₂) : i₀ ∈ ℋ X C := by
  rw [mem_history_iff]
  intro J hJ
  by_contra hi
  exact hne (hJ.2 ω₁ ω₂ h₁ h₂ (fun k hk => hagree k (fun hkeq => hi (hkeq ▸ hk))))

-- ---------------------------------------------------------------------------
-- § History is the minimal generating set (Lemma 4.8)
-- ---------------------------------------------------------------------------

private lemma generates_fin_inf {α : Type*} (X : Ω → α)
    (C : Set Ω) (s : Finset (Finset I))
    (h : ∀ J ∈ s, Generates J X C) : Generates (s.inf id) X C := by
  induction s using Finset.induction with
  | empty => simpa [Finset.inf_empty] using generates_univ X C
  | @insert a t _ ih =>
    rw [Finset.inf_insert]; simp only [id]
    exact generates_inter a (t.inf id) X C
      (h a (Finset.mem_insert_self a t))
      (ih fun J hJ => h J (Finset.mem_insert.mpr (Or.inr hJ)))

/-- `ℋ X C` generates X given C (Lemma 4.8). -/
lemma history_generates {α : Type*} (X : Ω → α)
    (C : Set Ω) : Generates (ℋ X C) X C := by
  let gens : Finset (Finset I) := Finset.univ.filter (fun J => Generates J X C)
  have hℋ : ℋ X C = gens.inf id := by
    ext i; rw [mem_history_iff, Finset.mem_inf]
    exact ⟨fun h J hJ => h J (Finset.mem_filter.mp hJ).2,
           fun h J hJgen => h J (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJgen⟩)⟩
  rw [hℋ]
  exact generates_fin_inf X C gens fun J hJ => (Finset.mem_filter.mp hJ).2

/-- The history is the unique least generating set, as in the paper. -/
lemma history_isLeast {α : Type*} (X : Ω → α)
    (C : Set Ω) :
    IsLeast {J : Finset I | Generates J X C} (ℋ X C) :=
  ⟨history_generates X C, fun J hJ => history_minimal X C J hJ⟩


end

section
open Classical Finset BigOperators

/-- Uniform probability mass on a nonempty finite type. -/
noncomputable def uniformPMF (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ => (Fintype.card α : ENNReal)⁻¹) (by
    simp [Fintype.card_ne_zero, ENNReal.mul_inv_cancel])

@[simp] lemma uniformPMF_apply (α : Type*) [Fintype α] [Nonempty α] (x : α) :
    uniformPMF α x = (Fintype.card α : ENNReal)⁻¹ := rfl

/-- The finite-sum presentation used by coordinate and polynomial proofs. -/
lemma PMF.toOuterMeasure_apply_eq_sum_filter {Ω : Type*} [Fintype Ω] (P : PMF Ω) (S : Set Ω) :
    P.toOuterMeasure S = ∑ ω ∈ Finset.univ.filter (· ∈ S), P ω := by
  simp [PMF.toOuterMeasure_apply_fintype, Finset.sum_filter, Set.indicator_apply]

lemma _root_.PMF.toOuterMeasure_apply_ne_top {Ω : Type*} (p : PMF Ω) (S : Set Ω) :
    p.toOuterMeasure S ≠ ⊤ := by
  have huniv : p.toOuterMeasure Set.univ = 1 :=
    (p.toOuterMeasure_apply_eq_one_iff Set.univ).2 (Set.subset_univ _)
  exact ne_top_of_le_ne_top (huniv.trans_ne ENNReal.one_ne_top)
    (p.toOuterMeasure.mono (Set.subset_univ S))

/-- Conditional independence of events, in division-free form.
This equation also applies when the conditioning event has probability zero. -/
def CondIndepEvents {Ω : Type*} (p : PMF Ω) (A B C : Set Ω) : Prop :=
  let P := p.toOuterMeasure
  P (A ∩ C) * P (B ∩ C) = P (A ∩ B ∩ C) * P C

/-- Two random variables are independent given an event `C` if, for every `x` and `y`,
their level sets are independent given `C`. -/
def CondIndepGivenEvent {Ω : Type*} {α β : Type*} (P : PMF Ω)
    (X : Ω → α) (Y : Ω → β) (C : Set Ω) : Prop :=
  ∀ x y, CondIndepEvents P {ω | X ω = x} {ω | Y ω = y} C

/-- Conditional independence of random variables under a PMF. -/
def CondIndep {Ω : Type*} {α β γ : Type*}
    (P : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) : Prop :=
  ∀ x y z, CondIndepEvents P {ω | X ω = x} {ω | Y ω = y} {ω | Z ω = z}

/-- Every pair of events is conditionally independent given a null event. -/
lemma condIndepEvents_of_measure_eq_zero {Ω : Type*}
    (P : PMF Ω) (A B C : Set Ω) (hC : P.toOuterMeasure C = 0) :
    CondIndepEvents P A B C := by
  have hAC : P.toOuterMeasure (A ∩ C) = 0 := by
    exact le_antisymm ((P.toOuterMeasure.mono Set.inter_subset_right).trans hC.le) zero_le
  simp only [CondIndepEvents, hAC, hC, zero_mul, mul_zero]

-- A concrete ordinary sample space, without a supplied factored-space structure.
example (P : PMF Bool) (X Y : Bool → Nat) :
    CondIndep P X Y (fun b => b) := by
  intro x y z
  simp only [CondIndepEvents, PMF.toOuterMeasure_apply_eq_sum_filter, Finset.sum_filter]
  cases z <;> simp <;> split_ifs <;> simp_all

variable {I : Type*} [Fintype I]
variable {Ω : FactoredSpace I} [∀ i, Fintype (Ω.Factor i)]

-- ---------------------------------------------------------------------------
-- § Factorizing distributions (Definition 4.3)
-- ---------------------------------------------------------------------------

/-- A product-distribution witness. `factorizes_iff_hasProductFactors` identifies this with
the paper's marginal-product predicate `Factorizes`. -/
def HasProductFactors (P : PMF Ω) : Prop :=
  ∃ (Pᵢ : ∀ i, PMF (Ω.Factor i)),
    ∀ ω : Ω, P ω = ∏ i, Pᵢ i (ω i)

-- ---------------------------------------------------------------------------
-- § Factored space model (Definition 4.4)
-- ---------------------------------------------------------------------------

-- ---------------------------------------------------------------------------
-- § Marginal distributions
-- ---------------------------------------------------------------------------

/-- The masses of the coordinate fibres sum to one: each outcome contributes
to exactly one value of coordinate `i₀`. This supplies the normalization proof
for the marginal distribution `marginal P i₀`. -/
lemma marginal_mass_one (P : PMF Ω) (i₀ : I) :
    ∑ x : Ω.Factor i₀, ∑ ω : Ω, (if ω i₀ = x then P ω else 0) = 1 := by
  rw [Finset.sum_comm]
  simpa [Finset.sum_ite_eq, tsum_fintype] using P.tsum_coe

/-- The marginal of `P` on factor `i₀`: `P_i₀(x) = Σ_{ω: ω_{i₀}=x} P(ω)`. -/
noncomputable def marginal (P : PMF Ω) (i₀ : I) : PMF (Ω.Factor i₀) :=
  PMF.ofFintype (fun x => ∑ ω : Ω, if ω i₀ = x then P ω else 0)
    (marginal_mass_one P i₀)

lemma marginal_apply (P : PMF Ω) (i₀ : I) (x : Ω.Factor i₀) :
    marginal P i₀ x = ∑ ω : Ω, if ω i₀ = x then P ω else 0 := by
  simp [marginal, PMF.ofFintype_apply]

private lemma marginal_eq_factor {P : PMF Ω} {Pᵢ : ∀ i, PMF (Ω.Factor i)}
    (hP : ∀ ω, P ω = ∏ i, Pᵢ i (ω i)) (i₀ : I) (x : Ω.Factor i₀) :
    marginal P i₀ x = Pᵢ i₀ x := by
  rw [marginal_apply]; simp_rw [hP]
  let f : (i : I) → Ω.Factor i → ENNReal := fun i y => if h : i = i₀ then (if h ▸ y = x then (Pᵢ i₀) (h ▸ y) else 0) else (Pᵢ i) y
  have hf : ∀ ω : Ω, (if ω i₀ = x then ∏ i, (Pᵢ i) (ω i) else 0) = ∏ i, f i (ω i) := by
    intro ω; simp only [f]; split_ifs with h
    · apply Finset.prod_congr rfl; intro i _
      by_cases hi : i = i₀
      · subst hi; simp [h]
      · simp [dif_neg hi]
    · symm; apply Finset.prod_eq_zero (Finset.mem_univ i₀); simp [h]
  have hsum : (∑ x_1 : Ω, if x_1 i₀ = x then ∏ i, (Pᵢ i) (x_1 i) else 0) =
      ∑ x_1 : Ω, ∏ i, f i (x_1 i) :=
    Finset.sum_congr rfl (fun ω _ => hf ω)
  rw [hsum]
  rw [← Fintype.prod_sum]
  have norm0 : ∑ y : Ω.Factor i₀, f i₀ y = (Pᵢ i₀) x := by
    simp only [f, dif_pos rfl]; exact Finset.sum_ite_eq' Finset.univ x ((Pᵢ i₀)) |>.trans (by simp)
  have norm_ne : ∀ i, i ≠ i₀ → ∑ y : Ω.Factor i, f i y = 1 := by
    intro i hi; simp only [f, dif_neg hi]; exact by have := (Pᵢ i).tsum_coe; rwa [tsum_fintype] at this
  rw [Finset.prod_eq_single i₀ (fun i _ hi => by rw [norm_ne i hi]) (by simp)]
  exact norm0

/-- If `P` factorizes, it equals the product of its marginals. -/
lemma factorizes_eq_product (P : PMF Ω) (hP : HasProductFactors P) :
    ∀ ω, P ω = ∏ i, marginal P i (ω i) := by
  obtain ⟨Pᵢ, hP⟩ := hP
  intro ω
  rw [hP]
  apply Finset.prod_congr rfl; intro i _
  exact (marginal_eq_factor hP i (ω i)).symm

/-- Factorization in the paper's literal marginal-product form. -/
def Factorizes (P : PMF Ω) : Prop :=
  ∀ ω, P ω = ∏ i, marginal P i (ω i)

/-- The product-witness formulation used in proofs is equivalent to the
paper's marginal-product formulation. -/
lemma factorizes_iff_hasProductFactors (P : PMF Ω) :
    Factorizes P ↔ HasProductFactors P :=
  ⟨fun h => ⟨marginal P, h⟩, factorizes_eq_product P⟩

/-- The marginal on an arbitrary set of coordinates (`def:marginal`). Unlike
`margProd`, this retains dependence between the coordinates for arbitrary `P`. -/
noncomputable def jointMarginal (P : PMF Ω) (J : Finset I) :
    PMF (Ω.restrict J) := P.map (fun ω j => ω j)

lemma jointMarginal_apply (P : PMF Ω) (J : Finset I)
    (x : Ω.restrict J) :
    jointMarginal P J x = ∑ ω ∈ Finset.univ.filter (fun ω => (fun j : ↥J => ω j) = x), P ω := by
  simp only [jointMarginal, PMF.map_apply, tsum_fintype, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro ω _
  rw [eq_comm (a := x)]
  by_cases h : (fun j : ↥J => ω ↑j) = x <;> simp only [h, ite_true, ite_false]

omit [Fintype I] in
/-- The pointwise product of distributions on disjoint coordinate sets has
total mass one. Restricting an outcome on `J ∪ K` identifies it with a pair of
outcomes on `J` and `K`, so the sum is the product of the two total masses.
This supplies the normalization proof for `outerProduct`. -/
lemma outerProduct_mass_one {J K : Finset I} (hJK : Disjoint J K)
    (P : PMF (Ω.restrict J)) (Q : PMF (Ω.restrict K)) :
    ∑ x : Ω.restrict (J ∪ K),
      P ((Equiv.piFinsetUnion Ω.Factor hJK).symm x).1 *
        Q ((Equiv.piFinsetUnion Ω.Factor hJK).symm x).2 = 1 := by
  rw [Fintype.sum_equiv (Equiv.piFinsetUnion Ω.Factor hJK).symm _
    (fun p => P p.1 * Q p.2) (fun _ => rfl)]
  rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum]
  have hP : ∑ x, P x = 1 := by simpa only [tsum_fintype] using P.tsum_coe
  have hQ : ∑ x, Q x = 1 := by simpa only [tsum_fintype] using Q.tsum_coe
  rw [hP, hQ, one_mul]

/-- The outer product on two disjoint coordinate sets (`def:outer-product`),
with no assumption that the sets cover the whole index type. -/
noncomputable def outerProduct {J K : Finset I} (hJK : Disjoint J K)
    (P : PMF (Ω.restrict J)) (Q : PMF (Ω.restrict K)) :
    PMF (Ω.restrict (J ∪ K)) :=
  PMF.ofFintype
    (fun x => P ((Equiv.piFinsetUnion Ω.Factor hJK).symm x).1 *
      Q ((Equiv.piFinsetUnion Ω.Factor hJK).symm x).2)
    (outerProduct_mass_one hJK P Q)

omit [Fintype I] in
/-- The outer product has precisely the pointwise formula printed in the paper. -/
lemma outerProduct_apply {J K : Finset I} (hJK : Disjoint J K)
    (P : PMF (Ω.restrict J)) (Q : PMF (Ω.restrict K))
    (x : Ω.restrict (J ∪ K)) :
    outerProduct hJK P Q x =
      P (fun j => x ⟨j, Finset.mem_union_left K j.property⟩) *
      Q (fun k => x ⟨k, Finset.mem_union_right J k.property⟩) := by
  let e := Equiv.piFinsetUnion Ω.Factor hJK
  have hL : (e.symm x).1 = fun j : ↥J => x ⟨j, Finset.mem_union_left K j.property⟩ := by
    funext j
    have h := Equiv.piFinsetUnion_left Ω.Factor hJK (f := (e.symm x).1)
      (g := (e.symm x).2) j.property (Finset.mem_union_left K j.property)
    change e (e.symm x) _ = _ at h
    rw [e.apply_symm_apply] at h
    exact h.symm
  have hR : (e.symm x).2 = fun k : ↥K => x ⟨k, Finset.mem_union_right J k.property⟩ := by
    funext k
    have h := Equiv.piFinsetUnion_right Ω.Factor hJK (f := (e.symm x).1)
      (g := (e.symm x).2) k.property (Finset.mem_union_right J k.property)
    change e (e.symm x) _ = _ at h
    rw [e.apply_symm_apply] at h
    exact h.symm
  change (PMF.ofFintype _ _) x = _
  rw [PMF.ofFintype_apply]
  change P ((e.symm x).1) * Q ((e.symm x).2) = _
  rw [hL, hR]

end

section
open Classical Finset BigOperators

set_option maxHeartbeats 200000

variable {I : Type*} [Fintype I]
variable {Ω : FactoredSpace I} [∀ i, Fintype (Ω.Factor i)]

/-- Events `A` and `B` are conditionally independent given `C` under every
distribution that factorizes over the factored space. This is the paper's
universal event independence `A ⊥^⊗ B ∣ C`. -/
def UnivIndepEvents (A B C : Set Ω) : Prop :=
  ∀ P : PMF Ω, Factorizes P → CondIndepEvents P A B C

-- ---------------------------------------------------------------------------
-- § J generates event A given C ↔ set identity (Lemma C.6)
-- ---------------------------------------------------------------------------

/-- Coordinates `J` generate event `A` given `C` when they generate its membership
indicator `1_A`. The indicator is represented by a Boolean: `true` on `A` and
`false` outside it. Thus `J` must disintegrate `C`, and membership in `A` must
depend only on the `J` coordinates within `C`. -/
def GeneratesEvent (J : Finset I) (A C : Set Ω) : Prop :=
  Generates J (fun ω => (decide (ω ∈ A) : Bool)) C

omit [Fintype I] [(i : I) → Fintype (Ω.Factor i)] in
lemma generates_event_iff (J : Finset I) (A C : Set Ω)
    (hJ : Disintegrates J C) :
    GeneratesEvent J A C ↔
    ∀ ω₁ ω₂, ω₁ ∈ C → ω₂ ∈ C → (merge J ω₁ ω₂ ∈ A ↔ ω₁ ∈ A) := by
  unfold GeneratesEvent Generates OnlyDependsOn
  constructor
  · intro ⟨_, hOnly⟩ ω₁ ω₂ h₁ h₂
    have hAgree : ∀ i ∈ J, (merge J ω₁ ω₂) i = ω₁ i := fun i hi => merge_mem J ω₁ ω₂ hi
    have := hOnly (merge J ω₁ ω₂) ω₁ (hJ ω₁ ω₂ h₁ h₂) h₁ hAgree
    rwa [decide_eq_decide] at this
  · intro h
    refine ⟨hJ, fun ω₁ ω₂ h₁ h₂ hAgree => ?_⟩
    have hmerge_eq : merge J ω₁ ω₂ = ω₂ := merge_eq_of_agree hAgree
    have hiff := h ω₁ ω₂ h₁ h₂
    rw [hmerge_eq] at hiff
    rw [decide_eq_decide]; exact hiff.symm

-- ---------------------------------------------------------------------------
-- § Soundness for events (Lemma C.9)
-- ---------------------------------------------------------------------------

-- Key: merge J ω₁ ω₂ = merge (univ\J) ω₂ ω₁
omit [(i : I) → Fintype (Ω.Factor i)] in
private lemma merge_compl_eq (J : Finset I) (ω₁ ω₂ : Ω) :
    merge J ω₁ ω₂ = merge (Finset.univ \ J) ω₂ ω₁ := by
  ext i
  by_cases hi : i ∈ J
  · simp [merge, hi, Finset.mem_sdiff, Finset.mem_univ]
  · simp [merge, hi, Finset.mem_sdiff, Finset.mem_univ]

-- Key: P(merge J ω₁ ω₂) · P(merge (univ\J) ω₁ ω₂) = P(ω₁) · P(ω₂) when P factorizes
omit [(i : I) → Fintype (Ω.Factor i)] in
private lemma factorizes_merge_prod {Pᵢ : ∀ i : I, PMF (Ω.Factor i)} (J : Finset I)
    (ω₁ ω₂ : Ω) :
    (∏ i, Pᵢ i (merge J ω₁ ω₂ i)) * (∏ i, Pᵢ i (merge (Finset.univ \ J) ω₁ ω₂ i)) =
    (∏ i, Pᵢ i (ω₁ i)) * (∏ i, Pᵢ i (ω₂ i)) := by
  have : (∏ i, Pᵢ i (merge J ω₁ ω₂ i)) * (∏ i, Pᵢ i (merge (Finset.univ \ J) ω₁ ω₂ i)) =
      ∏ i, (Pᵢ i (merge J ω₁ ω₂ i) * Pᵢ i (merge (Finset.univ \ J) ω₁ ω₂ i)) :=
    (Finset.prod_mul_distrib).symm
  rw [this]
  have : (∏ i, Pᵢ i (ω₁ i)) * (∏ i, Pᵢ i (ω₂ i)) =
      ∏ i, (Pᵢ i (ω₁ i) * Pᵢ i (ω₂ i)) :=
    (Finset.prod_mul_distrib).symm
  rw [this]
  apply Finset.prod_congr rfl; intro i _
  by_cases hi : i ∈ J
  · simp [merge, hi, Finset.mem_sdiff, Finset.mem_univ]
  · simp [merge, hi, Finset.mem_sdiff, Finset.mem_univ, mul_comm]

/-- Soundness for events: disjoint histories → independence for all factorizing P. -/
lemma soundness_events (A B C : Set Ω)
    (h : ℋₑ A C ∩ ℋₑ B C = ∅) :
    ∀ P : PMF Ω, Factorizes P → CondIndepEvents P A B C := by
  intro P hP
  obtain ⟨Pᵢ, hPᵢ⟩ := (factorizes_iff_hasProductFactors P).mp hP
  set J := ℋₑ A C
  have hJdis := (history_generates (fun ω => (decide (ω ∈ A) : Bool)) C).1
  -- ℋₑ B C ⊆ univ \ J
  have hB_sub : ℋₑ B C ⊆ Finset.univ \ J := fun i hi => by
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    intro hiA
    have : i ∈ (∅ : Finset I) := h ▸ Finset.mem_inter.mpr ⟨hiA, hi⟩
    simp at this
  -- univ\J disintegrates C: merge (univ\J) ω₁ ω₂ = merge J ω₂ ω₁ ∈ C
  have hJcdis : Disintegrates (Finset.univ \ J) C := fun ω₁ ω₂ h₁ h₂ => by
    rw [merge_compl_eq J ω₂ ω₁ |>.symm]; exact hJdis ω₂ ω₁ h₂ h₁
  -- fiber property of A
  have hA_fib : ∀ ω₁ ω₂ : Ω, ω₁ ∈ C → ω₂ ∈ C → (merge J ω₁ ω₂ ∈ A ↔ ω₁ ∈ A) :=
    (generates_event_iff J A C hJdis).mp (history_generates _ C)
  -- fiber property of B: since ℋₑ B C ⊆ univ\J, univ\J generates B given C
  have hB_fib : ∀ ω₁ ω₂ : Ω, ω₁ ∈ C → ω₂ ∈ C →
      (merge (Finset.univ \ J) ω₁ ω₂ ∈ B ↔ ω₁ ∈ B) := by
    apply (generates_event_iff _ B C hJcdis).mp
    exact ⟨hJcdis, fun ω₁ ω₂ h₁ h₂ hagree =>
      (history_generates (fun ω => (decide (ω ∈ B) : Bool)) C).2 ω₁ ω₂ h₁ h₂
        (fun i hi => hagree i (hB_sub hi))⟩
  simp only [CondIndepEvents, PMF.toOuterMeasure_apply_eq_sum_filter]
  simp_rw [hPᵢ]
  -- Expand products into double sums, then apply bijection
  -- (∑ A∩C, P) * (∑ B∩C, P) = ∑_{(A∩C)×(B∩C)}, P⊗P = ∑_{(A∩B∩C)×C}, P⊗P = (∑ A∩B∩C, P) * (∑ C, P)
  have expand_prod : ∀ (s t : Finset Ω) (f g : Ω → ENNReal),
      (∑ ω ∈ s, f ω) * (∑ ω ∈ t, g ω) = ∑ p ∈ s ×ˢ t, f p.1 * g p.2 := by
    intro s t f g
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, ← Finset.sum_product']
  rw [expand_prod, expand_prod]
  -- Now apply bijection (ω₁, ω₂) ↦ (merge J ω₁ ω₂, merge (univ\J) ω₁ ω₂)
  -- Inverse: (ω₃, ω₄) ↦ (merge J ω₃ ω₄, merge J ω₄ ω₃)
  apply Finset.sum_nbij' (fun p => (merge J p.1 p.2, merge (Finset.univ \ J) p.1 p.2))
                          (fun p => (merge J p.1 p.2, merge J p.2 p.1))
  · -- Forward map lands in (A∩B∩C) × C
    intro ⟨ω₁, ω₂⟩ hmem
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
               Set.mem_inter_iff] at hmem ⊢
    obtain ⟨⟨hω₁A, hω₁C⟩, ⟨hω₂B, hω₂C⟩⟩ := hmem
    exact ⟨⟨⟨(hA_fib ω₁ ω₂ hω₁C hω₂C).mpr hω₁A,
              merge_compl_eq J ω₁ ω₂ ▸ (hB_fib ω₂ ω₁ hω₂C hω₁C).mpr hω₂B⟩,
             hJdis ω₁ ω₂ hω₁C hω₂C⟩,
           hJcdis ω₁ ω₂ hω₁C hω₂C⟩
  · -- Inverse map lands in (A∩C) × (B∩C)
    intro ⟨ω₃, ω₄⟩ hmem
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
               Set.mem_inter_iff] at hmem ⊢
    obtain ⟨⟨⟨hω₃A, hω₃B⟩, hω₃C⟩, hω₄C⟩ := hmem
    exact ⟨⟨(hA_fib ω₃ ω₄ hω₃C hω₄C).mpr hω₃A, hJdis ω₃ ω₄ hω₃C hω₄C⟩,
           ⟨merge_compl_eq J ω₄ ω₃ ▸ (hB_fib ω₃ ω₄ hω₃C hω₄C).mpr hω₃B,
            hJdis ω₄ ω₃ hω₄C hω₃C⟩⟩
  · -- left_inv: forward ∘ inverse = id
    intro ⟨ω₃, ω₄⟩ _
    simp only [Prod.mk.injEq]
    constructor <;> { ext i; by_cases hi : i ∈ J <;> simp [merge, hi, Finset.mem_sdiff, Finset.mem_univ] }
  · -- right_inv: inverse ∘ forward = id
    intro ⟨ω₁, ω₂⟩ _
    simp only [Prod.mk.injEq]
    constructor <;> { ext i; by_cases hi : i ∈ J <;> simp [merge, hi, Finset.mem_sdiff, Finset.mem_univ] }
  · -- Summand preserved: ∏ f (merge J ω₁ ω₂) · ∏ f (merge (univ\J) ω₁ ω₂) = ∏ f ω₁ · ∏ f ω₂
    intro ⟨ω₁, ω₂⟩ _
    exact (factorizes_merge_prod J ω₁ ω₂).symm

-- ---------------------------------------------------------------------------
-- § Cohistory (Definition C.11)
-- ---------------------------------------------------------------------------


-- ---------------------------------------------------------------------------
-- § Notation for the completeness-for-events section (`sec:completeevents`)
-- ---------------------------------------------------------------------------

/-- `𝒟_CΩ` (`sec:completeevents`): distributions that factorize over the space and
    assign positive probability to `C`. -/
def FactPos (P : PMF Ω) (C : Set Ω) : Prop :=
  Factorizes P ∧ 0 < P.toOuterMeasure C

/-- `𝒟_{C,i}Ω` (`sec:completeevents`): pairs `(P, Q)` in `𝒟_CΩ` whose marginals agree
    on every factor `j ≠ i` (they can differ only in factor `i`). -/
def FactPosPair (P Q : PMF Ω) (C : Set Ω) (i : I) : Prop :=
  FactPos P C ∧ FactPos Q C ∧ ∀ j ≠ i, marginal P j = marginal Q j

/-- Factor `i` is **`(P,Q)`-irrelevant** to `A` given `C` (`sec:completeevents`): the pointwise
    notion `P(A ∣ C) = Q(A ∣ C)` written division-free as a cross-multiplication. This is the
    per-pair version of the global condition baked into `cohistory`. -/
def PQIrrelevant {Ω : Type*} (p q : PMF Ω) (A C : Set Ω) : Prop :=
  let P := p.toOuterMeasure
  let Q := q.toOuterMeasure
  P (A ∩ C) * Q C = Q (A ∩ C) * P C

/-- Factor `i` is **`(P,Q)`-relevant** to `A` given `C`: the negation of `(P,Q)`-irrelevance. -/
def PQRelevant {Ω : Type*} [Fintype Ω] (P Q : PMF Ω) (A C : Set Ω) : Prop :=
  ¬ PQIrrelevant P Q A C

/-- The cohistory consists of factors whose variation preserves the conditional
probability of `A`, whenever `C` has positive probability in both distributions. -/
noncomputable def cohistory (A C : Set Ω) : Finset I :=
  univ.filter (fun i => ∀ P Q : PMF Ω,
    FactPosPair P Q C i → PQIrrelevant P Q A C)

/-- Factor `i` is **(globally) relevant** to `A` given `C` (`sec:completeevents`): it is not in the
    cohistory, i.e. there is some pair `(P,Q) ∈ 𝒟_{C,i}Ω` for which `i` is `(P,Q)`-relevant. -/
def Relevant (A C : Set Ω) (i : I) : Prop :=
  i ∉ cohistory A C

/-- The "all factorizing `P`" version of conditional independence of an **event** `B` and a
    **random variable** `Y` given `C` (paper `B ⊥* Y ∣ C`): `B ⊥ᴾ {Y = y} ∣ C` for all `y`
    and all factorizing `P`. -/
def UnivIndepEventVar {δ : Type*} (B : Set Ω) (Y : Ω → δ)
    (C : Set Ω) : Prop :=
  ∀ P : PMF Ω, Factorizes P →
    ∀ y, CondIndepEvents P B {ω | Y ω = y} C

/-- The "all factorizing `P`" version of conditional independence of two **random variables**
    `X`, `Y` given `C` (paper `X ⊥* Y ∣ C`). -/
def UnivIndepVars {δ ε : Type*} (X : Ω → δ) (Y : Ω → ε)
    (C : Set Ω) : Prop :=
  ∀ P : PMF Ω, Factorizes P → CondIndepGivenEvent P X Y C

/-- Conditional independence of an event `B` and a random variable `Y` given `C` under a single
    `P` (paper `B ⊥ᴾ Y ∣ C`): `B ⊥ᴾ {Y = y} ∣ C` for all values `y`. -/
def CondIndepEventVar {Ω : Type*} [Fintype Ω] {δ : Type*} (P : PMF Ω) (B : Set Ω)
    (Y : Ω → δ) (C : Set Ω) : Prop :=
  ∀ y, CondIndepEvents P B {ω | Y ω = y} C

-- ---------------------------------------------------------------------------
-- § Completeness: two key lemmas (Lemmas C.12, C.13, C.19)
-- ---------------------------------------------------------------------------

-- ---------------------------------------------------------------------------
-- § Internal lemmas of `sec:completeevents`
-- ---------------------------------------------------------------------------

/-- Build a factorizing PMF from a family of marginals. -/
noncomputable def mkProdPMF (m : ∀ i : I, PMF (Ω.Factor i)) : PMF Ω :=
  PMF.ofFintype (fun ω => ∏ i, m i (ω i)) (by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one (fun i _ => by
      have := (m i).tsum_coe; rw [tsum_fintype] at this; exact this))

private lemma mkProdPMF_apply (m : ∀ i : I, PMF (Ω.Factor i)) (ω : Ω) :
    mkProdPMF m ω = ∏ i, m i (ω i) := by
  simp [mkProdPMF, PMF.ofFintype_apply]

private lemma mkProdPMF_factorizes (m : ∀ i : I, PMF (Ω.Factor i)) : Factorizes (mkProdPMF m) :=
  (factorizes_iff_hasProductFactors _).mpr ⟨m, fun ω => mkProdPMF_apply m ω⟩

/-- Product PMF over an arbitrary finite index type, used to build the halves `P_J`
and `P_{J^c}` of a factorizing `P`. -/
noncomputable def prodPMF {κ : Type*} [Fintype κ] {W : κ → Type*} [∀ k, Fintype (W k)]
    (m : ∀ k, PMF (W k)) : PMF ((k : κ) → W k) :=
  PMF.ofFintype (fun w => ∏ k, m k (w k)) (by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one (fun k _ => by
      have := (m k).tsum_coe; rwa [tsum_fintype] at this))

private lemma prodPMF_apply {κ : Type*} [Fintype κ] {W : κ → Type*} [∀ k, Fintype (W k)]
    (m : ∀ k, PMF (W k)) (w : (k : κ) → W k) : prodPMF m w = ∏ k, m k (w k) := by
  simp [prodPMF, PMF.ofFintype_apply]

/-- **Contraction for conditional independence of events.**  If `A ⊥ B ∣ C ∩ D` and
    `A ⊥ D ∣ C`, then `A ⊥ (B ∩ D) ∣ C`.  This is the event-level form of the contraction
    axiom of `tab:semigraphoid`; the proof is the usual chain of conditional probabilities,
    written division-free (multiply through by `P(D ∩ C)`, and treat `P(D ∩ C) = 0`
    separately). -/
lemma cond_indep_events_contraction {Ω : Type*} [Fintype Ω] (P : PMF Ω) (A B C D : Set Ω)
    (h1 : CondIndepEvents P A B (C ∩ D)) (h2 : CondIndepEvents P A D C) :
    CondIndepEvents P A (B ∩ D) C := by
  dsimp only [CondIndepEvents] at h1 h2 ⊢
  let μ := P.toOuterMeasure
  have e1 : A ∩ (C ∩ D) = A ∩ D ∩ C := by ext ω; simp only [Set.mem_inter_iff]; tauto
  have e2 : B ∩ (C ∩ D) = B ∩ D ∩ C := by ext ω; simp only [Set.mem_inter_iff]; tauto
  have e3 : A ∩ B ∩ (C ∩ D) = A ∩ (B ∩ D) ∩ C := by ext ω; simp only [Set.mem_inter_iff]; tauto
  have e4 : C ∩ D = D ∩ C := Set.inter_comm C D
  rw [e1, e2, e3, e4] at h1
  by_cases hd : μ (D ∩ C) = 0
  · have hb : μ (B ∩ D ∩ C) = 0 :=
      le_antisymm (hd ▸ P.toOuterMeasure.mono (fun ω hω => ⟨hω.1.2, hω.2⟩)) (zero_le)
    have hc : μ (A ∩ (B ∩ D) ∩ C) = 0 :=
      le_antisymm (hd ▸ P.toOuterMeasure.mono (fun ω hω => ⟨hω.1.2.2, hω.2⟩)) (zero_le)
    rw [hb, hc, mul_zero, zero_mul]
  · refine (ENNReal.mul_left_inj hd (PMF.toOuterMeasure_apply_ne_top P (D ∩ C))).mp ?_
    calc μ (A ∩ C) * μ (B ∩ D ∩ C) * μ (D ∩ C)
        = μ (A ∩ C) * μ (D ∩ C) * μ (B ∩ D ∩ C) := by ac_rfl
      _ = μ (A ∩ D ∩ C) * μ C * μ (B ∩ D ∩ C) := by rw [h2]
      _ = (μ (A ∩ D ∩ C) * μ (B ∩ D ∩ C)) * μ C := by ac_rfl
      _ = (μ (A ∩ (B ∩ D) ∩ C) * μ (D ∩ C)) * μ C := by rw [h1]
      _ = μ (A ∩ (B ∩ D) ∩ C) * μ C * μ (D ∩ C) := by ac_rfl

/-- **Mutual exclusion principle** (`lemma:exclusion_principle`). For a *fixed* pair
    `(P, Q) ∈ 𝒟_{C,i}Ω` with `A ⊥* B ∣ C`, the factor `i` cannot be `(P,Q)`-relevant to
    both `A` given `C` and `B` given `C`. Equivalently, `i` is `(P,Q)`-irrelevant to `A` given
    `C` or `(P,Q)`-irrelevant to `B` given `C`. Distinct from `cohistory_covers_index`, which is
    the *global* per-index statement. -/
lemma exclusion_principle (A B C : Set Ω)
    (hAB : UnivIndepEvents A B C) (i : I) (P Q : PMF Ω)
    (hPQ : FactPosPair P Q C i) :
    PQIrrelevant P Q A C ∨ PQIrrelevant P Q B C := by
  let μ := P.toOuterMeasure
  let ν := Q.toOuterMeasure
  obtain ⟨hP, hQ, hagree⟩ := hPQ
  have hP_indep : μ (A ∩ C) * μ (B ∩ C) = μ (A ∩ B ∩ C) * μ C :=
    hAB P hP.1
  have hQ_indep : ν (A ∩ C) * ν (B ∩ C) = ν (A ∩ B ∩ C) * ν C :=
    hAB Q hQ.1
  -- `R = ⊗_j (marginal P j + marginal Q j)/2`: factorizes, and equals `(P+Q)/2` pointwise
  -- because `P, Q` share all marginals except factor `i`.
  let mR : ∀ j : I, PMF (Ω.Factor j) := fun j =>
    PMF.ofFintype (fun x => (marginal P j x + marginal Q j x) / 2) (by
      have hP := (marginal P j).tsum_coe; rw [tsum_fintype] at hP
      have hQ := (marginal Q j).tsum_coe; rw [tsum_fintype] at hQ
      rw [show ∑ x : Ω.Factor j, ((marginal P j) x + (marginal Q j) x) / 2 = 1 from by
        simp_rw [ENNReal.div_eq_inv_mul]
        rw [← Finset.mul_sum, Finset.sum_add_distrib, hP, hQ,
          show (1:ENNReal) + 1 = 2 from by norm_num,
          ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]])
  let R := mkProdPMF mR
  have hR_fac : Factorizes R := mkProdPMF_factorizes mR
  have hR_eq : ∀ ω, R ω = (P ω + Q ω) / 2 := by
    intro ω
    simp only [R, mkProdPMF_apply, mR, PMF.ofFintype_apply]
    rw [hP.1 ω, hQ.1 ω]
    have hj_agree : ∀ j : I, j ≠ i →
        marginal P j (ω j) = marginal Q j (ω j) :=
      fun j hji => congrFun (congrArg DFunLike.coe (hagree j hji)) (ω j)
    -- Split off factor `i` from all three products; the `j ≠ i` factors agree.
    rw [← Finset.mul_prod_erase Finset.univ (fun j => marginal P j (ω j)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (fun j => marginal Q j (ω j)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ
          (fun j => (marginal P j (ω j) + marginal Q j (ω j)) / 2) (Finset.mem_univ i)]
    have hfg : ∏ j ∈ Finset.univ.erase i, (marginal P j (ω j) + marginal Q j (ω j)) / 2
        = ∏ j ∈ Finset.univ.erase i, marginal P j (ω j) := by
      apply Finset.prod_congr rfl; intro j hj
      rw [hj_agree j (Finset.mem_erase.mp hj).1, ← two_mul, mul_comm,
        ENNReal.mul_div_cancel_right (by norm_num : (2:ENNReal) ≠ 0) (by norm_num)]
    have hgf : ∏ j ∈ Finset.univ.erase i, marginal Q j (ω j)
        = ∏ j ∈ Finset.univ.erase i, marginal P j (ω j) := by
      apply Finset.prod_congr rfl; intro j hj
      exact (hj_agree j (Finset.mem_erase.mp hj).1).symm
    rw [hfg, hgf]
    simp only [ENNReal.div_eq_inv_mul, mul_add, add_mul]
    ac_rfl
  have hR_pr : ∀ S, R.toOuterMeasure S = (P.toOuterMeasure S + Q.toOuterMeasure S) / 2 := by
    intro S; simp only [PMF.toOuterMeasure_apply_eq_sum_filter]
    simp_rw [hR_eq, ENNReal.div_eq_inv_mul]
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have hR_indep : R.toOuterMeasure (A ∩ C) * R.toOuterMeasure (B ∩ C) = R.toOuterMeasure (A ∩ B ∩ C) * R.toOuterMeasure C :=
    hAB R hR_fac
  rw [hR_pr (A ∩ C), hR_pr (B ∩ C), hR_pr (A ∩ B ∩ C), hR_pr C] at hR_indep
  -- All event probabilities are finite.
  have hPac : μ (A ∩ C) ≠ ⊤ := P.toOuterMeasure_apply_ne_top _
  have hQac : ν (A ∩ C) ≠ ⊤ := Q.toOuterMeasure_apply_ne_top _
  have hPbc : μ (B ∩ C) ≠ ⊤ := P.toOuterMeasure_apply_ne_top _
  have hQbc : ν (B ∩ C) ≠ ⊤ := Q.toOuterMeasure_apply_ne_top _
  have hPabc : μ (A ∩ B ∩ C) ≠ ⊤ := P.toOuterMeasure_apply_ne_top _
  have hQabc : ν (A ∩ B ∩ C) ≠ ⊤ := Q.toOuterMeasure_apply_ne_top _
  have hPc : μ C ≠ ⊤ := P.toOuterMeasure_apply_ne_top _
  have hQc : ν C ≠ ⊤ := Q.toOuterMeasure_apply_ne_top _
  have e1 : (μ (A ∩ C)).toReal * (μ (B ∩ C)).toReal
      = (μ (A ∩ B ∩ C)).toReal * (μ C).toReal := by
    rw [← ENNReal.toReal_mul, ← ENNReal.toReal_mul, hP_indep]
  have e2 : (ν (A ∩ C)).toReal * (ν (B ∩ C)).toReal
      = (ν (A ∩ B ∩ C)).toReal * (ν C).toReal := by
    rw [← ENNReal.toReal_mul, ← ENNReal.toReal_mul, hQ_indep]
  have e3 := congrArg ENNReal.toReal hR_indep
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_ofNat] at e3
  rw [ENNReal.toReal_add hPac hQac, ENNReal.toReal_add hPbc hQbc,
    ENNReal.toReal_add hPabc hQabc, ENNReal.toReal_add hPc hQc] at e3
  -- Clear the `/2`s.
  have hr3 : ((μ (A ∩ C)).toReal + (ν (A ∩ C)).toReal)
        * ((μ (B ∩ C)).toReal + (ν (B ∩ C)).toReal)
      = ((μ (A ∩ B ∩ C)).toReal + (ν (A ∩ B ∩ C)).toReal)
        * ((μ C).toReal + (ν C).toReal) := by
    linear_combination 4 * e3
  -- The crux: relevance to `A` and relevance to `B` cannot both hold.
  have keyprod : ((μ (A ∩ C)).toReal * (ν C).toReal
        - (ν (A ∩ C)).toReal * (μ C).toReal)
      * ((μ (B ∩ C)).toReal * (ν C).toReal
        - (ν (B ∩ C)).toReal * (μ C).toReal) = 0 := by
    linear_combination ((μ C).toReal * (ν C).toReal + (ν C).toReal ^ 2) * e1
      + ((μ C).toReal * (ν C).toReal + (μ C).toReal ^ 2) * e2
      - ((μ C).toReal * (ν C).toReal) * hr3
  rcases mul_eq_zero.mp keyprod with h | h
  · left
    dsimp only [PQIrrelevant]
    rw [← ENNReal.ofReal_toReal (ENNReal.mul_ne_top hPac hQc),
        ← ENNReal.ofReal_toReal (ENNReal.mul_ne_top hQac hPc)]
    apply congrArg ENNReal.ofReal
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul]
    linarith [h]
  · right
    dsimp only [PQIrrelevant]
    rw [← ENNReal.ofReal_toReal (ENNReal.mul_ne_top hPbc hQc),
        ← ENNReal.ofReal_toReal (ENNReal.mul_ne_top hQbc hPc)]
    apply congrArg ENNReal.ofReal
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul]
    linarith [h]

/-- `lemma:C_positivity_preserved` (~1280). For `P, P' ∈ 𝒟_CΩ` and `λ ∈ [0,1]`, the factorwise
    convex combination `Pᵏ_j = (1-λ)·P_j + λ·P'_j` and its product `Pᵏ = ⊗_j Pᵏ_j` again lie in
    `𝒟_CΩ`. We encode the interpolated distribution abstractly: `Pᵏ` is *any* factorizing
    distribution whose `j`-th marginal is the stated convex combination of `marginal P j` and
    `marginal P' j`. -/
lemma C_positivity_preserved (C : Set Ω) (P P' Plam : PMF Ω)
    (hP : FactPos P C) (hP' : FactPos P' C) (lam : ENNReal) (hlam : lam ≤ 1)
    (hfac : Factorizes Plam)
    (hmarg : ∀ j x, marginal Plam j x = (1 - lam) * marginal P j x + lam * marginal P' j x) :
    FactPos Plam C := by
  unfold FactPos
  refine ⟨hfac, ?_⟩
  simp only [FactPos, PMF.toOuterMeasure_apply_eq_sum_filter] at hP hP'
  rcases eq_or_lt_of_le hlam with rfl | hlam'
  · -- lam = 1: Plam ω = P' ω for all ω, so Plam.toOuterMeasure C = P'.toOuterMeasure C > 0
    simp only [PMF.toOuterMeasure_apply_eq_sum_filter] at *
    obtain ⟨ω, hωC, hP'ω⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hP'.2)
    have heq : Plam ω = P' ω := by
      rw [hfac, hP'.1]
      apply Finset.prod_congr rfl; intro i _; simp [hmarg]
    calc 0 < P' ω := hP'ω.bot_lt
      _ = Plam ω := heq.symm
      _ ≤ ∑ ω ∈ Finset.univ.filter (· ∈ C), Plam ω :=
          Finset.single_le_sum (fun a _ => by exact bot_le) hωC
  · -- lam < 1: (1 - lam) > 0; for ω ∈ supp P ∩ C, marginal Plam i (ω i) ≥ (1-lam)*marginal P i (ω i) > 0
    simp only [PMF.toOuterMeasure_apply_eq_sum_filter] at *
    obtain ⟨ω, hωC, hPω⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hP.2)
    -- Plam ω > 0: each factor marginal Plam i (ω i) ≥ (1-lam)*marginal P i (ω i) > 0
    have hPlamω : Plam ω ≠ 0 := by
      rw [hfac]
      rw [Finset.prod_ne_zero_iff]
      intro i hi
      rw [hmarg]
      -- (1-lam)*marginal P i (ω i) + lam*marginal P' i (ω i) ≠ 0
      -- since (1-lam) > 0 and marginal P i (ω i) > 0
      have hPi : marginal P i (ω i) ≠ 0 := by
        intro h0
        apply hPω; rw [hP.1]
        exact Finset.prod_eq_zero (Finset.mem_univ i) h0
      intro hsum
      have hterm0 : (1 - lam) * marginal P i (ω i) = 0 := (add_eq_zero.mp hsum).1
      simp only [mul_eq_zero] at hterm0
      rcases hterm0 with h | h
      · have h1 : 1 ≤ lam := by rwa [tsub_eq_zero_iff_le] at h
        exact absurd h1 (not_le.mpr hlam')
      · exact hPi h
    calc 0 < Plam ω := hPlamω.bot_lt
      _ ≤ ∑ ω ∈ Finset.univ.filter (· ∈ C), Plam ω :=
          Finset.single_le_sum (fun a _ => by exact bot_le) hωC

/-- A distribution **splits over `J`** with halves `P_J` and `P_{J^c}` if it is their outer
    product: `P(ω) = P_J(ω_J) · P_{J^c}(ω_{J^c})`. Faithful encoding of the paper's
    `P = P_J ⊗ P_{J^c}` that does *not* require full factorization over all of `I`. -/
def SplitsOver (J : Finset I) (P : PMF Ω)
    (PJ : PMF (Ω.restrict J)) (PJc : PMF (Ω.restrict (Finset.univ \ J))) : Prop :=
  ∀ ω, P ω = PJ (projectCoords J ω) * PJc (projectCoords (Finset.univ \ J) ω)

/-- A distribution that factorizes over all of `I` splits over every `J ⊆ I`:
    `P = P_J ⊗ P_{J^c}` with both halves again products of the factors. -/
noncomputable def margProd (P : PMF Ω) (J : Finset I) :
    PMF (Ω.restrict J) := prodPMF (fun j : ↥J => marginal P ↑j)

lemma splitsOver_margProd (J : Finset I) (P : PMF Ω) (hP : Factorizes P) :
    SplitsOver J P (margProd P J) (margProd P (Finset.univ \ J)) := by
  intro ω
  rw [hP ω, margProd, margProd, prodPMF_apply, prodPMF_apply]
  show (∏ i : I, marginal P i (ω i))
      = (∏ j : ↥J, marginal P ↑j (ω j)) * ∏ j : ↥(Finset.univ \ J), marginal P ↑j (ω j)
  rw [Finset.prod_coe_sort J (fun i => marginal P i (ω i)),
      Finset.prod_coe_sort (Finset.univ \ J) (fun i => marginal P i (ω i)), mul_comm,
      Finset.prod_sdiff (Finset.subset_univ J)]

lemma margProd_congr {P Q : PMF Ω} {J : Finset I}
    (h : ∀ j ∈ J, marginal P j = marginal Q j) : margProd P J = margProd Q J := by
  ext x
  simp only [margProd, prodPMF_apply]
  exact Finset.prod_congr rfl (fun j _ => by rw [h ↑j j.2])

lemma factorizes_splitsOver (J : Finset I) (P : PMF Ω) (hP : Factorizes P) :
    ∃ (PJ : PMF (Ω.restrict J)) (PJc : PMF (Ω.restrict (Finset.univ \ J))),
      SplitsOver J P PJ PJc :=
  ⟨_, _, splitsOver_margProd J P hP⟩

private lemma mkProdPMF_marginal (m : ∀ i : I, PMF (Ω.Factor i)) (i₀ : I) :
    marginal (mkProdPMF m) i₀ = m i₀ := by
  ext x
  simp only [marginal, PMF.ofFintype_apply]
  simp_rw [mkProdPMF_apply m]
  let f : (i : I) → Ω.Factor i → ENNReal :=
    fun i y => if h : i = i₀ then (if h ▸ y = x then m i₀ (h ▸ y) else 0) else m i y
  have hf : ∀ ω : Ω, (if ω i₀ = x then ∏ i, m i (ω i) else 0) = ∏ i, f i (ω i) := by
    intro ω; simp only [f]; split_ifs with h
    · apply Finset.prod_congr rfl; intro i _
      by_cases hi : i = i₀
      · subst hi; simp [h]
      · simp [dif_neg hi]
    · symm; apply Finset.prod_eq_zero (Finset.mem_univ i₀); simp [h]
  simp_rw [hf, ← Fintype.prod_sum]
  have norm0 : ∑ y : Ω.Factor i₀, f i₀ y = m i₀ x := by
    simp only [f, dif_pos rfl]; exact Finset.sum_ite_eq' Finset.univ x (m i₀) |>.trans (by simp)
  have norm_ne : ∀ i, i ≠ i₀ → ∑ y : Ω.Factor i, f i y = 1 := by
    intro i hi; simp only [f, dif_neg hi]
    have := (m i).tsum_coe; rwa [tsum_fintype] at this
  rw [Finset.prod_eq_single i₀ (fun i _ hi => by rw [norm_ne i hi]) (by simp)]
  exact norm0

/-- `lemma:support_statements` part 1 (~1359). Support monotonicity: if `supp P ⊆ supp Q` and
    `P(C) > 0`, then `Q(C) > 0`. `P, Q` need not factorize. -/
lemma support_statements_mono (C : Set Ω) (P Q : PMF Ω)
    (hsupp : ∀ ω, P ω ≠ 0 → Q ω ≠ 0) (hPC : 0 < P.toOuterMeasure C) :
    0 < Q.toOuterMeasure C := by
  simp only [PMF.toOuterMeasure_apply_eq_sum_filter] at *
  obtain ⟨ω, hω, hP⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hPC)
  exact lt_of_lt_of_le ((hsupp ω hP).bot_lt)
    (Finset.single_le_sum (fun a _ => by exact bot_le) hω)

omit [(i : I) → Fintype (Ω.Factor i)] in
/-- `lemma:support_statements` part 2 (~1359). Cartesian-support identity: if `P` splits over `J`
    with halves `P_J, P_{J^c}`, then `supp P = supp P_J × supp P_{J^c}`, i.e. `ω ∈ supp P` iff its
    two projections lie in the supports of the respective halves. -/
lemma support_statements_prod (J : Finset I) (P : PMF Ω)
    (PJ : PMF (Ω.restrict J)) (PJc : PMF (Ω.restrict (Finset.univ \ J)))
    (hsplit : SplitsOver J P PJ PJc) :
    ∀ ω, P ω ≠ 0 ↔ PJ (projectCoords J ω) ≠ 0 ∧ PJc (projectCoords (Finset.univ \ J) ω) ≠ 0 := by
  intro ω; rw [hsplit ω]; exact mul_ne_zero_iff

/-- `lemma:support_statements` part 3 (~1359). Marginal-domination transfer: if `P` and `Q` split
    over `J` and `supp P_J ⊆ supp Q_J`, with `P(C) > 0`, then `Q(C) > 0`.

    NOTE (faithful narrowing): the printed statement allows a general `Q = Q_J ⊗ Q_{J^c}`, but the
    paper's own proof (and every use site) silently shares the `J^c`-half between `P` and `Q`; a
    truly disjoint `Q_{J^c}` would break the conclusion. We therefore require a common `Pc`, which
    matches the paper's proof and intended lemma. -/
lemma support_statements_split (J : Finset I) (C : Set Ω)
    (PJ QJ : PMF (Ω.restrict J)) (Pc : PMF (Ω.restrict (Finset.univ \ J)))
    (P Q : PMF Ω)
    (hP : SplitsOver J P PJ Pc) (hQ : SplitsOver J Q QJ Pc)
    (hsupp : ∀ x, PJ x ≠ 0 → QJ x ≠ 0) (hPC : 0 < P.toOuterMeasure C) :
    0 < Q.toOuterMeasure C := by
  apply support_statements_mono C P Q _ hPC
  intro ω hω; rw [hP ω] at hω; rw [hQ ω]
  have := (mul_ne_zero_iff.mp hω)
  exact mul_ne_zero (hsupp _ this.1) this.2

-- Step 1: cross-mult assuming m₂'s cohistory factors have full support
private lemma prog_irr_step_pos (A C : Set Ω)
    (m₁ m₂ : ∀ i : I, PMF (Ω.Factor i))
    (hm12 : ∀ j, j ∉ cohistory A C → m₁ j = m₂ j)
    (hpos : ∀ i ∈ cohistory A C, ∀ x, m₂ i x ≠ 0)
    (h1C : 0 < (mkProdPMF m₁).toOuterMeasure C) :
    (mkProdPMF m₁).toOuterMeasure (A ∩ C) * (mkProdPMF m₂).toOuterMeasure C =
    (mkProdPMF m₂).toOuterMeasure (A ∩ C) * (mkProdPMF m₁).toOuterMeasure C := by
  suffices h : ∀ F : Finset I, F ⊆ cohistory A C →
      let R := mkProdPMF (fun i => if i ∈ F then m₂ i else m₁ i)
      (mkProdPMF m₁).toOuterMeasure (A ∩ C) * R.toOuterMeasure C = R.toOuterMeasure (A ∩ C) * (mkProdPMF m₁).toOuterMeasure C
      ∧ 0 < R.toOuterMeasure C by
    have hcohistory := h (cohistory A C) Finset.Subset.rfl
    simp only at hcohistory
    have hReq : (fun i => if i ∈ cohistory A C then m₂ i else m₁ i) = m₂ := by
      funext i; split_ifs with hi
      · rfl
      · exact hm12 i hi
    simp only [hReq] at hcohistory
    exact hcohistory.1
  intro F
  induction F using Finset.induction with
  | empty =>
    intro _
    have hReq0 : (fun i => if i ∈ (∅ : Finset I) then m₂ i else m₁ i) = m₁ := by
      funext i; simp
    simp only [hReq0]
    exact ⟨trivial, h1C⟩
  | @insert i F' hi_nF' ih =>
    intro hF
    have hF' : F' ⊆ cohistory A C := (Finset.subset_insert i F').trans hF
    have hi_coh : i ∈ cohistory A C := hF (Finset.mem_insert_self i F')
    have ⟨ih_eq, ih_pos⟩ := ih hF'
    let RF' := mkProdPMF (fun j => if j ∈ F' then m₂ j else m₁ j)
    let RFi := mkProdPMF (fun j => if j ∈ insert i F' then m₂ j else m₁ j)
    have hdiff : ∀ j ≠ i, marginal RF' j = marginal RFi j := by
      intro j hji
      simp only [RF', RFi, mkProdPMF_marginal, Finset.mem_insert, hji, false_or]
    have hRFi_pos : 0 < RFi.toOuterMeasure C := by
      apply support_statements_mono C RF' RFi _ ih_pos
      intro ω hω
      simp only [RF', RFi, mkProdPMF_apply] at *
      rw [Finset.prod_ne_zero_iff] at *
      intro j _
      by_cases hji : j = i
      · rw [hji]; simp [Finset.mem_insert]; exact hpos i hi_coh _
      · have hj := hω j (Finset.mem_univ _)
        simp only [Finset.mem_insert, hji, false_or] at hj ⊢
        exact hj
    have hcoh_step : RF'.toOuterMeasure (A ∩ C) * RFi.toOuterMeasure C = RFi.toOuterMeasure (A ∩ C) * RF'.toOuterMeasure C := by
      simp only [cohistory, Finset.mem_filter, Finset.mem_univ, true_and] at hi_coh
      simpa [PQIrrelevant, PMF.toOuterMeasure_apply_eq_sum_filter, RF', RFi] using hi_coh RF' RFi
        ⟨⟨mkProdPMF_factorizes _, ih_pos⟩, ⟨mkProdPMF_factorizes _, hRFi_pos⟩, hdiff⟩
    have hRF'_ne_top := RF'.toOuterMeasure_apply_ne_top C
    let μ := (mkProdPMF m₁).toOuterMeasure
    let ν := RFi.toOuterMeasure
    let ν' := RF'.toOuterMeasure
    constructor
    · have h_cancel : (μ (A ∩ C) * ν C) * ν' C =
          (ν (A ∩ C) * μ C) * ν' C := by
        calc (μ (A ∩ C) * ν C) * ν' C
            = (μ (A ∩ C) * ν' C) * ν C := by ac_rfl
          _ = (ν' (A ∩ C) * μ C) * ν C := by rw [ih_eq]
          _ = ν' (A ∩ C) * ν C * μ C := by ac_rfl
          _ = ν (A ∩ C) * ν' C * μ C := by rw [hcoh_step]
          _ = (ν (A ∩ C) * μ C) * ν' C := by ac_rfl
      exact (ENNReal.mul_left_inj (ne_of_gt ih_pos) hRF'_ne_top).mp h_cancel
    · exact hRFi_pos

-- Full prog_irr_step: relay via strictly positive Q'
private lemma prog_irr_step (A C : Set Ω)
    (m₁ m₂ : ∀ i : I, PMF (Ω.Factor i))
    (hm12 : ∀ j, j ∉ cohistory A C → m₁ j = m₂ j)
    (h1C : 0 < (mkProdPMF m₁).toOuterMeasure C) (h2C : 0 < (mkProdPMF m₂).toOuterMeasure C) :
    (mkProdPMF m₁).toOuterMeasure (A ∩ C) * (mkProdPMF m₂).toOuterMeasure C =
    (mkProdPMF m₂).toOuterMeasure (A ∩ C) * (mkProdPMF m₁).toOuterMeasure C := by
  -- From h1C, the product space is nonempty
  have hne_space : ∀ i, Nonempty (Ω.Factor i) := by
    simp only [PMF.toOuterMeasure_apply_eq_sum_filter] at h1C
    obtain ⟨ω, _, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt h1C)
    exact fun i => ⟨ω i⟩
  -- Relay via strictly positive m' (uniform on cohistory, = m₁ elsewhere)
  have : ∀ i, Nonempty (Ω.Factor i) := hne_space
  let m' : ∀ i : I, PMF (Ω.Factor i) := fun i =>
    if i ∈ cohistory A C then uniformPMF (Ω.Factor i) else m₁ i
  have hm'_pos : ∀ i ∈ cohistory A C, ∀ x, m' i x ≠ 0 := by
    intro i hi x; simp only [m', hi, if_pos]
    rw [uniformPMF_apply]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top (Fintype.card (Ω.Factor i)))
  have hm1m' : ∀ j, j ∉ cohistory A C → m₁ j = m' j := by
    intro j hj; simp [m', hj]
  have hm2m' : ∀ j, j ∉ cohistory A C → m₂ j = m' j := by
    intro j hj; simp [m', hj]; exact (hm12 j hj).symm
  have hm'C : 0 < (mkProdPMF m').toOuterMeasure C := by
    apply support_statements_mono C (mkProdPMF m₁) (mkProdPMF m') _ h1C
    intro ω hω
    simp only [mkProdPMF_apply] at hω ⊢
    rw [Finset.prod_ne_zero_iff] at hω ⊢
    intro i _
    by_cases hi : i ∈ cohistory A C
    · exact hm'_pos i hi _
    · simpa [m', hi] using hω i (Finset.mem_univ _)
  have h1 := prog_irr_step_pos A C m₁ m' hm1m' hm'_pos h1C
  have h2 := prog_irr_step_pos A C m₂ m' hm2m' hm'_pos h2C
  let μ₁ := (mkProdPMF m₁).toOuterMeasure
  let μ₂ := (mkProdPMF m₂).toOuterMeasure
  let ν := (mkProdPMF m').toOuterMeasure
  have hchain : (μ₁ (A ∩ C) * μ₂ C) * ν C =
      (μ₂ (A ∩ C) * μ₁ C) * ν C := by
    calc (μ₁ (A ∩ C) * μ₂ C) * ν C
        = μ₁ (A ∩ C) * ν C * μ₂ C := by ac_rfl
      _ = ν (A ∩ C) * μ₁ C * μ₂ C := by rw [h1]
      _ = ν (A ∩ C) * μ₂ C * μ₁ C := by ac_rfl
      _ = μ₂ (A ∩ C) * ν C * μ₁ C := by rw [h2]
      _ = (μ₂ (A ∩ C) * μ₁ C) * ν C := by ac_rfl
  have hm'C_ne_top := (mkProdPMF m').toOuterMeasure_apply_ne_top C
  exact (ENNReal.mul_left_inj (ne_of_gt hm'C) hm'C_ne_top).mp hchain

/-- `lemma:progressive_application_irrelevance` (~1395). For `P, Q ∈ 𝒟_CΩ` agreeing on the
    marginals of every factor that is relevant to `A` given `C`, we have `P(A ∣ C) = Q(A ∣ C)`
    (division-free: cross-multiplication). -/
lemma progressive_application_irrelevance (A C : Set Ω)
    (P Q : PMF Ω) (hP : FactPos P C) (hQ : FactPos Q C)
    (hagree : ∀ j, Relevant A C j → marginal P j = marginal Q j) :
    P.toOuterMeasure (A ∩ C) * Q.toOuterMeasure C = Q.toOuterMeasure (A ∩ C) * P.toOuterMeasure C := by
  -- Replace P and Q by their mkProdPMF versions (same probabilities)
  have hPeq : ∀ S, P.toOuterMeasure S = (mkProdPMF (marginal P)).toOuterMeasure S := by
    intro S
    simp only [PMF.toOuterMeasure_apply_eq_sum_filter]
    simp [mkProdPMF_apply, ← factorizes_eq_product P ((factorizes_iff_hasProductFactors P).mp hP.1)]
  have hQeq : ∀ S, Q.toOuterMeasure S = (mkProdPMF (marginal Q)).toOuterMeasure S := by
    intro S
    simp only [PMF.toOuterMeasure_apply_eq_sum_filter]
    simp [mkProdPMF_apply, ← factorizes_eq_product Q ((factorizes_iff_hasProductFactors Q).mp hQ.1)]
  rw [hPeq (A ∩ C), hPeq C, hQeq (A ∩ C), hQeq C]
  apply prog_irr_step A C (marginal P) (marginal Q)
  · intro j hj; exact hagree j hj
  · rw [← hPeq C]; exact hP.2
  · rw [← hQeq C]; exact hQ.2

-- ---------------------------------------------------------------------------
-- § Interpolation between factorizing distributions, and polynomiality
--   (`lemma:obtain_polynomial`, ~1125)
-- ---------------------------------------------------------------------------

/-- The interpolated marginals `(1-λ)·m_i + λ·m'_i`, for `λ ∈ [0,1]`. -/
noncomputable def interpMarg (m m' : ∀ i : I, PMF (Ω.Factor i)) (lam : ENNReal) (hlam : lam ≤ 1)
    (i : I) : PMF (Ω.Factor i) :=
  PMF.ofFintype (fun y => (1 - lam) * m i y + lam * m' i y) (by
    have h1 : ∑ y, m i y = 1 := by have := (m i).tsum_coe; rwa [tsum_fintype] at this
    have h2 : ∑ y, m' i y = 1 := by have := (m' i).tsum_coe; rwa [tsum_fintype] at this
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, h2, mul_one, mul_one,
      tsub_add_cancel_of_le hlam])

/-- The interpolated product distribution `R^λ = ⨂_i ((1-λ)·m_i + λ·m'_i)`. -/
noncomputable def interpPMF (m m' : ∀ i : I, PMF (Ω.Factor i)) (lam : ENNReal) (hlam : lam ≤ 1) :
    PMF Ω := mkProdPMF (interpMarg m m' lam hlam)

lemma interpPMF_factorizes (m m' : ∀ i : I, PMF (Ω.Factor i)) (lam : ENNReal) (hlam : lam ≤ 1) :
    Factorizes (interpPMF m m' lam hlam) := mkProdPMF_factorizes _

lemma interpPMF_marginal (m m' : ∀ i : I, PMF (Ω.Factor i)) (lam : ENNReal) (hlam : lam ≤ 1) (i : I)
    (y : Ω.Factor i) :
    marginal (interpPMF m m' lam hlam) i y = (1 - lam) * m i y + lam * m' i y := by
  rw [interpPMF, mkProdPMF_marginal, interpMarg, PMF.ofFintype_apply]

open Polynomial in
/-- `R^λ(S)`, viewed as a real polynomial in `λ` (`lemma:obtain_polynomial`). -/
noncomputable def interpPoly (m m' : ∀ i : I, PMF (Ω.Factor i)) (S : Set Ω) :
    Polynomial ℝ :=
  ∑ ω ∈ Finset.univ.filter (· ∈ S),
    ∏ i : I, ((1 - Polynomial.X) * Polynomial.C ((m i (ω i)).toReal)
      + Polynomial.X * Polynomial.C ((m' i (ω i)).toReal))

/-- The degree bound in `lemma:obtain_polynomial`: there is at most one power
of the interpolation parameter from each factor. -/
lemma interpPoly_natDegree_le (m m' : ∀ i : I, PMF (Ω.Factor i)) (S : Set Ω) :
    (interpPoly m m' S).natDegree ≤ Fintype.card I := by
  unfold interpPoly
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro ω _
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : I, 1 := by
      apply Finset.sum_le_sum
      intro i _
      apply Polynomial.natDegree_add_le_of_degree_le
      · refine Polynomial.natDegree_mul_le.trans ?_
        simpa using Polynomial.natDegree_sub_le (1 : Polynomial ℝ) Polynomial.X
      · simpa using Polynomial.natDegree_mul_le (p := Polynomial.X)
          (q := Polynomial.C ((m' i (ω i)).toReal))
    _ = Fintype.card I := by simp

lemma interpPoly_eval (m m' : ∀ i : I, PMF (Ω.Factor i)) (S : Set Ω)
    (t : ℝ) (ht0 : 0 ≤ t) (hlam1 : ENNReal.ofReal t ≤ 1) :
    (interpPoly m m' S).eval t
      = ((interpPMF m m' (ENNReal.ofReal t) hlam1).toOuterMeasure S).toReal := by
  have hlamR : (ENNReal.ofReal t).toReal = t := ENNReal.toReal_ofReal ht0
  have hsubR : (1 - ENNReal.ofReal t).toReal = 1 - t := by
    rw [ENNReal.toReal_sub_of_le hlam1 ENNReal.one_ne_top, hlamR, ENNReal.toReal_one]
  have hpt : ∀ ω : Ω,
      (interpPMF m m' (ENNReal.ofReal t) hlam1 ω).toReal
        = ∏ i : I, ((1 - t) * (m i (ω i)).toReal + t * (m' i (ω i)).toReal) := by
    intro ω
    rw [interpPMF, mkProdPMF_apply, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [interpMarg, PMF.ofFintype_apply,
      ENNReal.toReal_add
        (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _))
        (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, hsubR, hlamR]
  simp only [interpPoly, PMF.toOuterMeasure_apply_eq_sum_filter, Polynomial.eval_finsetSum]
  rw [ENNReal.toReal_sum (fun ω _ => PMF.apply_ne_top _ _)]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  rw [hpt ω]
  simp only [Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C]

lemma toOuterMeasure_mkProdPMF_marginal (P : PMF Ω) (hP : Factorizes P)
    (S : Set Ω) : (mkProdPMF (marginal P)).toOuterMeasure S = P.toOuterMeasure S := by
  simp only [PMF.toOuterMeasure_apply_eq_sum_filter]
  exact Finset.sum_congr rfl (fun ω _ => by rw [mkProdPMF_apply, ← hP])

lemma interpPMF_congr_lam (m m' : ∀ i : I, PMF (Ω.Factor i)) {lam lam' : ENNReal}
    (h : lam ≤ 1) (h' : lam' ≤ 1) (heq : lam = lam') :
    interpPMF m m' lam h = interpPMF m m' lam' h' := by subst heq; rfl

lemma interpPMF_zero (m m' : ∀ i : I, PMF (Ω.Factor i)) (h : (0 : ENNReal) ≤ 1) :
    interpPMF m m' 0 h = mkProdPMF m := by
  ext ω
  rw [interpPMF, mkProdPMF_apply, mkProdPMF_apply]
  exact Finset.prod_congr rfl (fun i _ => by simp [interpMarg, PMF.ofFintype_apply])

lemma interpPMF_one (m m' : ∀ i : I, PMF (Ω.Factor i)) (h : (1 : ENNReal) ≤ 1) :
    interpPMF m m' 1 h = mkProdPMF m' := by
  ext ω
  rw [interpPMF, mkProdPMF_apply, mkProdPMF_apply]
  exact Finset.prod_congr rfl (fun i _ => by simp [interpMarg, PMF.ofFintype_apply])

/-- The cross-multiplied "irrelevance defect" `P(A∩C)Q(C) − Q(A∩C)P(C)` along the interpolation,
    as a real polynomial in `λ`. -/
noncomputable def crossPoly (m m' n n' : ∀ i : I, PMF (Ω.Factor i)) (A C : Set Ω) :
    Polynomial ℝ :=
  interpPoly m m' (A ∩ C) * interpPoly n n' C - interpPoly n n' (A ∩ C) * interpPoly m m' C

private lemma toReal_mul_eq_iff {a b c d : ENNReal} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hc : c ≠ ⊤)
    (hd : d ≠ ⊤) : a.toReal * b.toReal = c.toReal * d.toReal ↔ a * b = c * d := by
  rw [← ENNReal.toReal_mul, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top ha hb) (ENNReal.mul_ne_top hc hd)

/-- `crossPoly` vanishes at `λ = t` exactly when the interpolated pair is irrelevant. -/
lemma crossPoly_eval_eq_zero_iff (m m' n n' : ∀ i : I, PMF (Ω.Factor i)) (A C : Set Ω)
    (t : ℝ) (ht0 : 0 ≤ t) (hlam1 : ENNReal.ofReal t ≤ 1) :
    (crossPoly m m' n n' A C).eval t = 0 ↔
      PQIrrelevant (interpPMF m m' (ENNReal.ofReal t) hlam1)
        (interpPMF n n' (ENNReal.ofReal t) hlam1) A C := by
  rw [crossPoly, PQIrrelevant]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul,
    interpPoly_eval m m' _ t ht0 hlam1, interpPoly_eval n n' _ t ht0 hlam1]
  rw [sub_eq_zero]
  apply toReal_mul_eq_iff <;> apply PMF.toOuterMeasure_apply_ne_top

/-- The conditional-independence defect `P(A∩C)P(B∩C) − P(A∩B∩C)P(C)` along the interpolation,
    as a real polynomial in `λ` (`lemma:obtain_polynomial`, ~1125). -/
noncomputable def indepPoly (m m' : ∀ i : I, PMF (Ω.Factor i)) (A B C : Set Ω) :
    Polynomial ℝ :=
  interpPoly m m' (A ∩ C) * interpPoly m m' (B ∩ C)
    - interpPoly m m' (A ∩ B ∩ C) * interpPoly m m' C

lemma indepPoly_eval_eq_zero_iff (m m' : ∀ i : I, PMF (Ω.Factor i)) (A B C : Set Ω)
    (t : ℝ) (ht0 : 0 ≤ t) (hlam1 : ENNReal.ofReal t ≤ 1) :
    (indepPoly m m' A B C).eval t = 0 ↔
      CondIndepEvents (interpPMF m m' (ENNReal.ofReal t) hlam1) A B C := by
  rw [indepPoly]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, interpPoly_eval m m' _ t ht0 hlam1]
  rw [sub_eq_zero]
  apply toReal_mul_eq_iff <;> apply PMF.toOuterMeasure_apply_ne_top

/-- Unfolded characterization of the cohistory. -/
lemma mem_cohistory_iff (A C : Set Ω) (i : I) :
    i ∈ cohistory A C ↔ ∀ P Q : PMF Ω, Factorizes P → Factorizes Q →
      (∀ j ≠ i, marginal P j = marginal Q j) → 0 < P.toOuterMeasure C → 0 < Q.toOuterMeasure C →
      PQIrrelevant P Q A C := by
  simp only [cohistory, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h P Q hP hQ hagree hPC hQC
    exact h P Q ⟨⟨hP, hPC⟩, ⟨hQ, hQC⟩, hagree⟩
  · intro h P Q ⟨⟨hP, hPC⟩, ⟨hQ, hQC⟩, hagree⟩
    exact h P Q hP hQ hagree hPC hQC

private lemma interp_marginal_agree (m m' n n' : ∀ i : I, PMF (Ω.Factor i)) (lam : ENNReal)
    (hlam : lam ≤ 1) (j : I) (h1 : m j = n j) (h2 : m' j = n' j) :
    marginal (interpPMF m m' lam hlam) j = marginal (interpPMF n n' lam hlam) j := by
  ext y; rw [interpPMF_marginal, interpPMF_marginal, h1, h2]

private lemma interp_factPos (C : Set Ω) (P P' : PMF Ω)
    (hP : FactPos P C) (hP' : FactPos P' C) (lam : ENNReal) (hlam : lam ≤ 1) :
    FactPos (interpPMF (marginal P) (marginal P') lam hlam) C :=
  C_positivity_preserved C P P' _ hP hP' lam hlam (interpPMF_factorizes _ _ _ _)
    (fun j x => interpPMF_marginal _ _ _ _ j x)

/-- Per-index global irrelevance (pointwise form of paper Lemma `completeness_cohistory`):
    if `A ⊥* B | C`, every factor `i` is globally irrelevant to `A` given `C` or to `B` given `C`.
    NOTE: this is the *global* per-index statement, not the paper's mutual-exclusion principle
    (`lemma:exclusion_principle`), which concerns relevance for a single fixed pair `(P, Q)`. -/
lemma cohistory_covers_index (A B C : Set Ω)
    (hAB : UnivIndepEvents A B C) (i : I) :
    i ∈ cohistory A C ∨ i ∈ cohistory B C := by
  by_cases hA : i ∈ cohistory A C
  · exact Or.inl hA
  refine Or.inr ?_
  -- A witness pair `(P, Q)` for which `i` is relevant to `A` given `C`.
  rw [mem_cohistory_iff] at hA
  push Not at hA
  obtain ⟨P, Q, hPf, hQf, hagree, hPC, hQC, hArel⟩ := hA
  rw [mem_cohistory_iff]
  intro P' Q' hP'f hQ'f hagree' hP'C hQ'C
  -- Interpolate `P → P'` and `Q → Q'` and read off the two defect polynomials.
  set gA := crossPoly (marginal P) (marginal P') (marginal Q) (marginal Q') A C with hgA
  set gB := crossPoly (marginal P) (marginal P') (marginal Q) (marginal Q') B C with hgB
  have hle : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → ENNReal.ofReal t ≤ 1 :=
    fun t ht => by simpa using ENNReal.ofReal_le_ofReal ht.2
  -- At `λ = 0` the interpolation is `(P, Q)`, where `i` is relevant to `A`.
  have hzero : ∀ (D : Set Ω) (h0 : ENNReal.ofReal (0 : ℝ) ≤ 1),
      PQIrrelevant (interpPMF (marginal P) (marginal P') (ENNReal.ofReal (0 : ℝ)) h0)
        (interpPMF (marginal Q) (marginal Q') (ENNReal.ofReal (0 : ℝ)) h0) D C
        ↔ PQIrrelevant P Q D C := by
    intro D h0
    have hz : ENNReal.ofReal (0 : ℝ) = 0 := by simp
    have e1 : interpPMF (marginal P) (marginal P') (ENNReal.ofReal (0 : ℝ)) h0
        = mkProdPMF (marginal P) :=
      (interpPMF_congr_lam _ _ h0 zero_le_one hz).trans (interpPMF_zero _ _ zero_le_one)
    have e2 : interpPMF (marginal Q) (marginal Q') (ENNReal.ofReal (0 : ℝ)) h0
        = mkProdPMF (marginal Q) :=
      (interpPMF_congr_lam _ _ h0 zero_le_one hz).trans (interpPMF_zero _ _ zero_le_one)
    rw [PQIrrelevant, PQIrrelevant, e1, e2, toOuterMeasure_mkProdPMF_marginal P hPf,
      toOuterMeasure_mkProdPMF_marginal P hPf, toOuterMeasure_mkProdPMF_marginal Q hQf, toOuterMeasure_mkProdPMF_marginal Q hQf]
  have hgA0 : Polynomial.eval 0 gA ≠ 0 := by
    rw [hgA]
    intro hc
    rw [crossPoly_eval_eq_zero_iff _ _ _ _ A C 0 le_rfl (hle 0 (by norm_num))] at hc
    exact hArel ((hzero A (hle 0 (by norm_num))).mp hc)
  have hgAne : gA ≠ 0 := fun h => hgA0 (by rw [h]; simp)
  -- `gB` vanishes on the (infinite) set of `λ ∈ [0,1]` that are not roots of `gA`.
  have hTinf : (Set.Icc (0 : ℝ) 1 \ {x | gA.IsRoot x}).Infinite :=
    (Set.Icc_infinite (by norm_num)).sdiff (Polynomial.finite_setOfPred_isRoot hgAne)
  have hroot : ∀ t ∈ Set.Icc (0 : ℝ) 1 \ {x | gA.IsRoot x}, gB.IsRoot t := by
    rintro t ⟨htI, htR⟩
    have hlam1 := hle t htI
    have hPl : FactPos (interpPMF (marginal P) (marginal P') (ENNReal.ofReal t) hlam1) C :=
      interp_factPos C P P' ⟨hPf, hPC⟩ ⟨hP'f, hP'C⟩ _ hlam1
    have hQl : FactPos (interpPMF (marginal Q) (marginal Q') (ENNReal.ofReal t) hlam1) C :=
      interp_factPos C Q Q' ⟨hQf, hQC⟩ ⟨hQ'f, hQ'C⟩ _ hlam1
    have hmarg : ∀ j ≠ i,
        marginal (interpPMF (marginal P) (marginal P') (ENNReal.ofReal t) hlam1) j
          = marginal (interpPMF (marginal Q) (marginal Q') (ENNReal.ofReal t) hlam1) j :=
      fun j hj => interp_marginal_agree _ _ _ _ _ hlam1 j (hagree j hj) (hagree' j hj)
    rcases exclusion_principle A B C hAB i _ _ ⟨hPl, hQl, hmarg⟩ with h | h
    · exact absurd ((crossPoly_eval_eq_zero_iff _ _ _ _ A C t htI.1 hlam1).mpr h) htR
    · exact (crossPoly_eval_eq_zero_iff _ _ _ _ B C t htI.1 hlam1).mpr h
  have hgBzero : gB = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot gB (hTinf.mono hroot)
  -- Evaluate at `λ = 1`, which is the pair `(P', Q')`.
  have h1 := (crossPoly_eval_eq_zero_iff (marginal P) (marginal P') (marginal Q) (marginal Q')
    B C 1 zero_le_one (hle 1 (by norm_num))).mp (by rw [← hgB, hgBzero]; simp)
  have ho : ENNReal.ofReal (1 : ℝ) = 1 := by simp
  have e1 : interpPMF (marginal P) (marginal P') (ENNReal.ofReal (1 : ℝ))
      (hle 1 (by norm_num)) = mkProdPMF (marginal P') :=
    (interpPMF_congr_lam _ _ (hle 1 (by norm_num)) le_rfl ho).trans (interpPMF_one _ _ le_rfl)
  have e2 : interpPMF (marginal Q) (marginal Q') (ENNReal.ofReal (1 : ℝ))
      (hle 1 (by norm_num)) = mkProdPMF (marginal Q') :=
    (interpPMF_congr_lam _ _ (hle 1 (by norm_num)) le_rfl ho).trans (interpPMF_one _ _ le_rfl)
  rw [PQIrrelevant, e1, e2, toOuterMeasure_mkProdPMF_marginal P' hP'f, toOuterMeasure_mkProdPMF_marginal P' hP'f,
    toOuterMeasure_mkProdPMF_marginal Q' hQ'f, toOuterMeasure_mkProdPMF_marginal Q' hQ'f] at h1
  exact h1

/-- Cohistory union covers everything: if A ⊥* B | C, then
    every factor is irrelevant to A or to B. -/
lemma cohistory_union_full (A B C : Set Ω)
    (h : UnivIndepEvents A B C) :
    cohistory A C ∪ cohistory B C = Finset.univ := by
  ext i
  simp [Finset.mem_union, Finset.mem_univ, iff_true]
  exact cohistory_covers_index A B C h i

/-- `lemma:decomposition_graphoid_rule` (~1437). Decomposition of mixed independence:
    `B ⊥ᴾ (Y, Z) ∣ C` implies `B ⊥ᴾ Y ∣ C`. -/
lemma decomposition_graphoid_rule {Ω : Type*} [Fintype Ω] {δ ε : Type*}
    (P : PMF Ω) (B C : Set Ω)
    (Y : Ω → δ) (Z : Ω → ε)
    (h : CondIndepEventVar P B (fun ω => (Y ω, Z ω)) C) :
    CondIndepEventVar P B Y C := by
  intro y
  simp only [CondIndepEventVar, CondIndepEvents, PMF.toOuterMeasure_apply_eq_sum_filter, Set.mem_inter_iff, Set.mem_ofPred_eq] at *
  -- Partition {Y=y}∩C and B∩{Y=y}∩C by fiber over Z
  let Zimg := (Finset.univ : Finset Ω).image Z
  -- sum_{Y=y, C} = sum_z sum_{Z=z, Y=y, C}
  have hpart1 : ∑ ω ∈ Finset.univ.filter (fun ω => Y ω = y ∧ ω ∈ C), P ω =
      ∑ z ∈ Zimg, ∑ ω ∈ Finset.univ.filter (fun ω => Z ω = z ∧ Y ω = y ∧ ω ∈ C), P ω := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Z) (f := fun ω => P ω)
          (t := Zimg) (s := Finset.univ.filter (fun ω => Y ω = y ∧ ω ∈ C))]
    · apply Finset.sum_congr rfl; intro z _; apply Finset.sum_congr _ (fun _ _ => rfl); ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and];
      tauto
    · intro ω _; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  -- sum_{B, Y=y, C} = sum_z sum_{B, Z=z, Y=y, C}
  have hpart2 : ∑ ω ∈ Finset.univ.filter (fun ω => ω ∈ B ∧ Y ω = y ∧ ω ∈ C), P ω =
      ∑ z ∈ Zimg, ∑ ω ∈ Finset.univ.filter (fun ω => ω ∈ B ∧ Z ω = z ∧ Y ω = y ∧ ω ∈ C), P ω := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Z) (f := fun ω => P ω)
          (t := Zimg) (s := Finset.univ.filter (fun ω => ω ∈ B ∧ Y ω = y ∧ ω ∈ C))]
    · apply Finset.sum_congr rfl; intro z _; apply Finset.sum_congr _ (fun _ _ => rfl); ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and];
      tauto
    · intro ω _; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  -- From h, for each z: (∑_BC) * (∑_{Z=z,Y=y,C}) = (∑_{B,Z=z,Y=y,C}) * (∑_C)
  have hfib : ∀ z ∈ Zimg,
      (∑ ω ∈ Finset.univ.filter (fun ω => ω ∈ B ∧ ω ∈ C), P ω) *
      (∑ ω ∈ Finset.univ.filter (fun ω => Z ω = z ∧ Y ω = y ∧ ω ∈ C), P ω) =
      (∑ ω ∈ Finset.univ.filter (fun ω => ω ∈ B ∧ Z ω = z ∧ Y ω = y ∧ ω ∈ C), P ω) *
      (∑ ω ∈ Finset.univ.filter (fun ω => ω ∈ C), P ω) := by
    intro z _
    have hz := h (y, z)
    simp only [Prod.mk.injEq] at hz
    convert hz using 2 <;>
    { apply Finset.sum_congr _ (fun _ _ => rfl); ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto }
  rw [show ∑ x ∈ Finset.univ.filter (fun x => (x ∈ B ∧ Y x = y) ∧ x ∈ C), P x =
      ∑ x ∈ Finset.univ.filter (fun x => x ∈ B ∧ Y x = y ∧ x ∈ C), P x by
    apply Finset.sum_congr _ (fun _ _ => rfl); ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto]
  rw [hpart1, hpart2, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro z _
  by_cases hzZ : z ∈ Zimg
  · exact hfib z hzZ
  · -- z ∉ Zimg means no ω has Z ω = z, so both fiber sums are 0
    have hnoZ : ∀ ω : Ω, Z ω ≠ z := by
      intro ω heq; exact hzZ (heq ▸ Finset.mem_image_of_mem Z (Finset.mem_univ ω))
    have h1 : ∑ ω ∈ Finset.univ.filter (fun ω => Z ω = z ∧ Y ω = y ∧ ω ∈ C), P ω = 0 := by
      apply Finset.sum_eq_zero; intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
      exact absurd hω.1 (hnoZ ω)
    have h2 : ∑ ω ∈ Finset.univ.filter (fun ω => ω ∈ B ∧ Z ω = z ∧ Y ω = y ∧ ω ∈ C), P ω = 0 := by
      apply Finset.sum_eq_zero; intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
      exact absurd hω.2.1 (hnoZ ω)
    simp [h1, h2]

/-- `cor:decomposition` (~1445). For `J' ⊆ J ⊆ I`, the independence `B ⊥ᴾ U_J ∣ C` implies
    `B ⊥ᴾ U_{J'} ∣ C`. -/
lemma decomposition_proj (P : PMF Ω) (B C : Set Ω)
    (J' J : Finset I) (hJ : J' ⊆ J)
    (h : CondIndepEventVar P B (projectCoords J) C) :
    CondIndepEventVar P B (projectCoords J') C := by
  -- Apply decomposition_graphoid_rule with Z = projectCoords (J \ J')
  apply decomposition_graphoid_rule P B C (projectCoords J') (projectCoords (J \ J'))
  -- Need: B ⊥ᴾ (projectCoords J', projectCoords (J\J')) ∣ C
  -- The key: {ω | (projectCoords J' ω, projectCoords (J\J') ω) = (α, β)} = {ω | projectCoords J ω = merge_proj α β}
  -- where merge_proj reconstructs the J-projection from the J' and J\J' parts.
  intro ⟨α, β⟩
  -- {ω | (projectCoords J' ω, projectCoords (J\J') ω) = (α, β)}
  --   = {ω | projectCoords J ω = (fun j : ↥J => if h : j.1 ∈ J' then α ⟨j.1, h⟩ else β ⟨j.1, Finset.mem_sdiff.mpr ⟨j.2, h⟩⟩)}
  have hset : {ω : Ω | (projectCoords J' ω, projectCoords (J \ J') ω) = (α, β)} =
      {ω : Ω | projectCoords J ω =
        fun j : ↥J => if h : (j : I) ∈ J' then α ⟨j, h⟩
                      else β ⟨j, Finset.mem_sdiff.mpr ⟨j.2, h⟩⟩} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Prod.mk.injEq, projectCoords, funext_iff, Subtype.forall]
    constructor
    · intro ⟨h1, h2⟩ i hiJ
      by_cases hiJ' : i ∈ J'
      · simp [hiJ', h1 i hiJ']
      · simp [hiJ', h2 i (Finset.mem_sdiff.mpr ⟨hiJ, hiJ'⟩)]
    · intro hproj
      constructor
      · intro i hiJ'; have hiJ_mem := hJ hiJ'
        have := hproj i hiJ_mem; simp [hiJ'] at this; exact this
      · intro i hiJd
        have hiJ_mem := (Finset.mem_sdiff.mp hiJd).1
        have hiJ'_not := (Finset.mem_sdiff.mp hiJd).2
        have := hproj i hiJ_mem; simp [hiJ'_not] at this; exact this
  rw [hset]; exact h _

/-- `lemma:cartesian_product_distribution` (~1464). If `P` splits over `J` with halves
    `P_J, P_{J^c}`, then for `A_J ⊆ Ω_J` and `A_{J^c} ⊆ Ω_{J^c}`,
    `P(A_J × A_{J^c}) = P_J(A_J) · P_{J^c}(A_{J^c})`. The product event `A_J × A_{J^c}` is the set
    of `ω` whose `J`-projection lies in `A_J` and whose `J^c`-projection lies in `A_{J^c}`. -/
lemma cartesian_product_distribution (J : Finset I) (P : PMF Ω)
    (PJ : PMF (Ω.restrict J)) (PJc : PMF (Ω.restrict (Finset.univ \ J)))
    (hsplit : SplitsOver J P PJ PJc)
    (AJ : Set (Ω.restrict J)) (AJc : Set (Ω.restrict (Finset.univ \ J))) :
    P.toOuterMeasure {ω : Ω | projectCoords J ω ∈ AJ ∧ projectCoords (Finset.univ \ J) ω ∈ AJc}
      = (∑ x ∈ Finset.univ.filter (· ∈ AJ), PJ x)
        * (∑ x ∈ Finset.univ.filter (· ∈ AJc), PJc x) := by
  simp only [PMF.toOuterMeasure_apply_eq_sum_filter, SplitsOver] at *
  simp_rw [hsplit]
  -- Rewrite RHS as a product sum over AJ ×ˢ AJc
  rw [show (∑ x ∈ Finset.univ.filter (· ∈ AJ), PJ x) * ∑ x ∈ Finset.univ.filter (· ∈ AJc), PJc x =
      ∑ p ∈ Finset.univ.filter (· ∈ AJ) ×ˢ Finset.univ.filter (· ∈ AJc), PJ p.1 * PJc p.2 by
    rw [Finset.sum_product]; simp_rw [← Finset.mul_sum]; rw [Finset.sum_mul]]
  -- Use bijection ω ↦ (projectCoords J ω, projectCoords (univ\J) ω) from domain to AJ ×ˢ AJc
  let inv := fun (p : (Ω.restrict J) × (Ω.restrict (Finset.univ \ J))) =>
      (fun i : I => if h : i ∈ J then p.1 ⟨i, h⟩ else
        p.2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩)
  apply Finset.sum_nbij'
    (fun ω => (projectCoords J ω, projectCoords (Finset.univ \ J) ω)) inv
  · -- Forward membership
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hω
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hω
  · -- Inverse membership
    intro ⟨a, b⟩ hab
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · show projectCoords J (inv (a, b)) ∈ AJ
      have : projectCoords J (inv (a, b)) = a := by
        funext j; simp only [inv, projectCoords, dif_pos j.2]
      rw [this]; exact hab.1
    · show projectCoords (Finset.univ \ J) (inv (a, b)) ∈ AJc
      have : projectCoords (Finset.univ \ J) (inv (a, b)) = b := by
        funext j; simp only [inv, projectCoords, dif_neg (Finset.mem_sdiff.mp j.2).2]
      rw [this]; exact hab.2
  · -- Left inverse: inv (projectCoords J ω, projectCoords (univ\J) ω) = ω
    intro ω _
    simp only [inv, projectCoords]
    funext i
    by_cases hi : i ∈ J
    · simp [dif_pos hi]
    · simp [dif_neg hi]
  · -- Right inverse: (projectCoords J (inv p), projectCoords (univ\J) (inv p)) = p
    intro ⟨a, b⟩ _
    have hfwd1 : projectCoords J (inv (a, b)) = a := by
      funext j; simp only [inv, projectCoords, dif_pos j.2]
    have hfwd2 : projectCoords (Finset.univ \ J) (inv (a, b)) = b := by
      funext j; simp only [inv, projectCoords, dif_neg (Finset.mem_sdiff.mp j.2).2]
    simp [hfwd1, hfwd2]
  · -- Summand preserved
    intro ω _
    rfl

/-- The event `D^α = {ω ∈ D : U_J ω = α}` (paper eq. `eq:D_alpha`, ~1477). -/
def eventAt (J : Finset I) (D : Set Ω) (α : Ω.restrict J) :
    Set Ω :=
  {ω ∈ D | projectCoords J ω = α}

/-- `lemma:preparation_independence_cohistory` (~1486). Let `P` factorize over `Ω`, `J ⊆ I`,
    `α ∈ Ω_J`, `D ⊆ Ω`, and let `δ_α` be the Dirac distribution at `α` on `Ω_J`. With `P_J, P_{J^c}`
    the marginal halves of `P`, and `D^α_{J^c}` the `J^c`-projection of `D^α`:
    1. `P(D^α) = P_J(α) · P_{J^c}(D^α_{J^c})`.
    2. `(δ_α ⊗ P_{J^c})(D) = P_{J^c}(D^α_{J^c})`.
    Both halves and `δ_α ⊗ P_{J^c}` are supplied as hypotheses (`SplitsOver`-style) so the
    statement avoids constructing product PMFs. -/
lemma preparation_independence_cohistory (J : Finset I) (P : PMF Ω)
    (_hP : Factorizes P) (α : Ω.restrict J) (D : Set Ω)
    (PJ : PMF (Ω.restrict J)) (PJc : PMF (Ω.restrict (Finset.univ \ J)))
    (hsplit : SplitsOver J P PJ PJc)
    (δP : PMF Ω)
    (hδ : ∀ ω, δP ω = (if projectCoords J ω = α then 1 else 0) * PJc (fun j => ω j)) :
    P.toOuterMeasure (eventAt J D α)
        = PJ α * (∑ y ∈ Finset.univ.filter
            (fun y => ∃ ω ∈ eventAt J D α, projectCoords (Finset.univ \ J) ω = y), PJc y)
      ∧ δP.toOuterMeasure D
        = (∑ y ∈ Finset.univ.filter
            (fun y => ∃ ω ∈ eventAt J D α, projectCoords (Finset.univ \ J) ω = y), PJc y) := by
  -- The map ω ↦ projectCoords (univ\J) ω is a bijection on eventAt J D α:
  -- all ω in eventAt have projectCoords J ω = α, so ω is determined by its J^c projection.
  let ev : Finset Ω := Finset.univ.filter (fun ω => ω ∈ eventAt J D α)
  let yFiber : Finset (Ω.restrict (Finset.univ \ J)) :=
    Finset.univ.filter (fun y => ∃ ω ∈ eventAt J D α, projectCoords (Finset.univ \ J) ω = y)
  -- Inverse of projectCoords (univ\J) on eventAt: reconstruct ω from α and y
  let inv_fn : (Ω.restrict (Finset.univ \ J)) → Ω := fun y =>
    fun i => if h : i ∈ J then α ⟨i, h⟩
             else y ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩
  -- Bijection: ∑_ω∈ev, PJc (projectCoords (univ\J) ω) = ∑_y∈yFiber, PJc y
  have hcore : ∑ ω ∈ ev, PJc (projectCoords (Finset.univ \ J) ω) = ∑ y ∈ yFiber, PJc y := by
    apply Finset.sum_nbij' (fun ω => projectCoords (Finset.univ \ J) ω) inv_fn
    · -- Forward: ev → yFiber
      intro ω hω
      simp only [ev, Finset.mem_filter, Finset.mem_univ, true_and] at hω
      simp only [yFiber, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨ω, hω, rfl⟩
    · -- Backward: yFiber → ev
      intro y hy
      simp only [yFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      obtain ⟨ω₀, hω₀, hproj⟩ := hy
      simp only [ev, Finset.mem_filter, Finset.mem_univ, true_and]
      -- Show inv_fn y ∈ eventAt J D α
      rw [show inv_fn y = ω₀ from by
        rw [← hproj]
        funext i
        by_cases hi : i ∈ J
        · simp only [inv_fn, dif_pos hi]
          simp only [eventAt] at hω₀
          exact (congrFun hω₀.2 ⟨i, hi⟩).symm
        · simp [inv_fn, dif_neg hi, projectCoords]]
      exact hω₀
    · -- Left inverse: inv_fn (projectCoords (univ\J) ω) = ω for ω ∈ ev
      intro ω hω
      simp only [ev, Finset.mem_filter, Finset.mem_univ, true_and] at hω
      funext i
      by_cases hi : i ∈ J
      · simp only [inv_fn, dif_pos hi]
        simp only [eventAt] at hω
        exact (congrFun hω.2 ⟨i, hi⟩).symm
      · simp [inv_fn, dif_neg hi, projectCoords]
    · -- Right inverse: projectCoords (univ\J) (inv_fn y) = y for y ∈ yFiber
      intro y _
      funext ⟨i, hi⟩
      simp [inv_fn, projectCoords, (Finset.mem_sdiff.mp hi).2]
    · -- Summand preserved
      intros; rfl
  -- Part 1: P.toOuterMeasure (eventAt J D α) = PJ α * ∑_y∈yFiber, PJc y
  refine ⟨?_, ?_⟩
  · simp only [PMF.toOuterMeasure_apply_eq_sum_filter]
    conv_lhs =>
      rw [show Finset.univ.filter (· ∈ eventAt J D α) = ev from rfl]
    -- Replace P ω by PJ α * PJc (projectCoords (univ\J) ω) using hsplit and that ev elements have projectCoords J ω = α
    conv_lhs =>
      arg 2; ext ω
      rw [hsplit ω]
    -- Now goal: ∑ ω ∈ ev, PJ (projectCoords J ω) * PJc (projectCoords (univ\J) ω) = PJ α * ...
    have heqsum : ∑ ω ∈ ev, PJ (projectCoords J ω) * PJc (projectCoords (Finset.univ \ J) ω) =
        PJ α * ∑ ω ∈ ev, PJc (projectCoords (Finset.univ \ J) ω) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro ω hω
      simp only [ev, Finset.mem_filter, Finset.mem_univ, true_and] at hω
      rw [hω.2]
    rw [heqsum, hcore]
  · -- Part 2: δP.toOuterMeasure D = ∑_y∈yFiber, PJc y
    simp only [PMF.toOuterMeasure_apply_eq_sum_filter]
    simp_rw [hδ]
    -- ∑_ω∈D, (if projectCoords J ω = α then 1 else 0) * PJc (fun j => ω j)
    -- = ∑_ω∈{ω∈D | projectCoords J ω = α}, PJc (projectCoords (univ\J) ω)
    -- = ∑_ω∈ev, PJc (projectCoords (univ\J) ω)
    -- Rewrite (if p then 1 else 0) * f = if p then f else 0 (in ENNReal)
    have hfilt : ∑ ω ∈ Finset.univ.filter (· ∈ D),
          (if projectCoords J ω = α then 1 else 0) * PJc (fun j => ω j) =
        ∑ ω ∈ ev, PJc (projectCoords (Finset.univ \ J) ω) := by
      conv_lhs =>
        arg 2; ext ω
        rw [show (if projectCoords J ω = α then (1 : ENNReal) else 0) * PJc (fun j => ω j) =
            if projectCoords J ω = α then PJc (fun j => ω j) else 0 by
          split_ifs <;> simp]
      rw [← Finset.sum_filter]
      apply Finset.sum_congr
      · ext ω
        simp only [ev, eventAt, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_sep_iff]
      · intro ω hω
        simp only [ev, Finset.mem_filter, Finset.mem_univ, true_and] at hω
        rfl
    rw [hfilt, hcore]

/-- If `J` disintegrates `C` (`C = C_J × C_{J^c}`), then under every factorizing `P` the two
    projections `U_J` and `U_{J^c}` are conditionally independent given `C`: every event in
    sight is a rectangle, so `cartesian_product_distribution` splits all four probabilities.
    This is the computation behind `lemma:similar_indep_properties` (~1510). -/
lemma projectCoords_indep_of_disintegrates (C : Set Ω) (J : Finset I)
    (hdis : Disintegrates J C) :
    UnivIndepVars (projectCoords J) (projectCoords (Finset.univ \ J)) C := by
  intro P hP α β
  obtain ⟨PJ, PJc, hsplit⟩ := factorizes_splitsOver J P hP
  set CJ : Set (Ω.restrict J) := {x | ∃ ω ∈ C, projectCoords J ω = x} with hCJ
  set CJc : Set (Ω.restrict (Finset.univ \ J)) :=
    {y | ∃ ω ∈ C, projectCoords (Finset.univ \ J) ω = y} with hCJc
  -- The disintegration `C = C_J × C_{J^c}`, in membership form.
  have hCprod : ∀ ω, ω ∈ C ↔ (projectCoords J ω ∈ CJ ∧ projectCoords (Finset.univ \ J) ω ∈ CJc) := by
    intro ω
    refine ⟨fun hω => ⟨⟨ω, hω, rfl⟩, ⟨ω, hω, rfl⟩⟩, ?_⟩
    rintro ⟨⟨ω₁, hω₁, h₁⟩, ⟨ω₂, hω₂, h₂⟩⟩
    have hmerge : merge J ω₁ ω₂ = ω := by
      funext i
      by_cases hi : i ∈ J
      · rw [merge_mem J ω₁ ω₂ hi]; exact congrFun h₁ ⟨i, hi⟩
      · rw [merge_not_mem J ω₁ ω₂ hi]
        exact congrFun h₂ ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩
    exact hmerge ▸ hdis ω₁ ω₂ hω₁ hω₂
  -- Every event below is a rectangle, so `cartesian_product_distribution` applies.
  have key : ∀ (AJ : Set (Ω.restrict J)) (AJc : Set (Ω.restrict (Finset.univ \ J)))
      (S : Set Ω),
      (∀ ω, ω ∈ S ↔ (projectCoords J ω ∈ AJ ∧ projectCoords (Finset.univ \ J) ω ∈ AJc)) →
      P.toOuterMeasure S = (∑ x ∈ Finset.univ.filter (· ∈ AJ), PJ x)
        * (∑ x ∈ Finset.univ.filter (· ∈ AJc), PJc x) := by
    intro AJ AJc S hS
    rw [show S = {ω | projectCoords J ω ∈ AJ ∧ projectCoords (Finset.univ \ J) ω ∈ AJc} from Set.ext hS]
    exact cartesian_product_distribution J P PJ PJc hsplit AJ AJc
  dsimp only [CondIndepEvents]
  rw [key ({α} ∩ CJ) CJc _ (fun ω => by
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        exact ⟨fun h => ⟨⟨h.1, ((hCprod ω).mp h.2).1⟩, ((hCprod ω).mp h.2).2⟩,
               fun h => ⟨h.1.1, (hCprod ω).mpr ⟨h.1.2, h.2⟩⟩⟩),
      key CJ ({β} ∩ CJc) _ (fun ω => by
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        exact ⟨fun h => ⟨((hCprod ω).mp h.2).1, ⟨h.1, ((hCprod ω).mp h.2).2⟩⟩,
               fun h => ⟨h.2.1, (hCprod ω).mpr ⟨h.1, h.2.2⟩⟩⟩),
      key ({α} ∩ CJ) ({β} ∩ CJc) _ (fun ω => by
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        exact ⟨fun h => ⟨⟨h.1.1, ((hCprod ω).mp h.2).1⟩, ⟨h.1.2, ((hCprod ω).mp h.2).2⟩⟩,
               fun h => ⟨⟨h.1.1, h.2.1⟩, (hCprod ω).mpr ⟨h.1.2, h.2.2⟩⟩⟩),
      key CJ CJc C hCprod]
  ac_rfl

/-- `lemma:similar_indep_properties` (~1510). For `J = ℋ(A ∣ C)` (the history), the projection
    variables satisfy `U_J ⊥* U_{J^c} ∣ C`; the history disintegrates `C` by definition. -/
lemma similar_indep_properties (A C : Set Ω) (J : Finset I)
    (hJ : J = ℋₑ A C) :
    UnivIndepVars (projectCoords J) (projectCoords (Finset.univ \ J)) C :=
  projectCoords_indep_of_disintegrates C J (by rw [hJ]; exact (history_generates _ _).1)

/-- `lemma:intermediate_independence_claim` (~1530). For `J = cohistory A C`, the event `A` is
    independent of the projection `U_J` given `C` for all factorizing `P`: `A ⊥* U_J ∣ C`. -/
-- Helper: `δ_α ⊗ P_{J^c}`, realized as a product PMF (point masses on `J`, the marginals of
-- `P` off `J`), so that it visibly factorizes over `Ω` (paper `eq:delta_factorizes`, ~1554).
private noncomputable def diracProd (J : Finset I) (α : Ω.restrict J)
    (P : PMF Ω) : PMF Ω :=
  mkProdPMF (fun i => if h : i ∈ J then PMF.pure (α ⟨i, h⟩) else marginal P i)

private lemma diracProd_apply (J : Finset I) (α : Ω.restrict J)
    (P : PMF Ω) (ω : Ω) :
    diracProd J α P ω
      = (if projectCoords J ω = α then 1 else 0)
        * margProd P (Finset.univ \ J) (projectCoords (Finset.univ \ J) ω) := by
  rw [diracProd, mkProdPMF_apply, margProd, prodPMF_apply]
  set g : I → ENNReal :=
    fun i => (dite (i ∈ J) (fun h => PMF.pure (α ⟨i, h⟩)) (fun _ => marginal P i) :
      PMF (Ω.Factor i)) (ω i) with hg
  have h1 : (∏ i, g i) = (∏ i ∈ Finset.univ \ J, g i) * ∏ i ∈ J, g i :=
    (Finset.prod_sdiff (Finset.subset_univ J)).symm
  have h2 : (∏ i ∈ Finset.univ \ J, g i)
      = ∏ j : ↥(Finset.univ \ J), marginal P ↑j (ω j) := by
    rw [Finset.prod_coe_sort (Finset.univ \ J) (fun i => marginal P i (ω i))]
    exact Finset.prod_congr rfl
      (fun i hi => by simp only [hg, dif_neg (Finset.mem_sdiff.mp hi).2])
  have h3 : (∏ i ∈ J, g i) = if projectCoords J ω = α then 1 else 0 := by
    by_cases h : projectCoords J ω = α
    · rw [if_pos h]
      refine Finset.prod_eq_one (fun i hi => ?_)
      simp only [hg, dif_pos hi, PMF.pure_apply]
      exact if_pos (congrFun h ⟨i, hi⟩)
    · rw [if_neg h]
      obtain ⟨j, hj⟩ := Function.ne_iff.mp h
      refine Finset.prod_eq_zero j.2 ?_
      simp only [hg, dif_pos j.2, PMF.pure_apply]
      exact if_neg hj
  rw [h1, h2, h3, mul_comm]
  rfl

private lemma diracProd_marginal (J : Finset I) (α : Ω.restrict J)
    (P : PMF Ω) {j : I} (hj : j ∉ J) :
    marginal (diracProd J α P) j = marginal P j := by
  rw [diracProd, mkProdPMF_marginal]; exact dif_neg hj

lemma intermediate_independence_claim (A C : Set Ω) (J : Finset I)
    (hJ : J = cohistory A C) :
    UnivIndepEventVar A (projectCoords J) C := by
  intro P hP α
  dsimp only [CondIndepEvents]
  set B : Set Ω := {ω | projectCoords J ω = α} with hB
  have hBC : B ∩ C = eventAt J C α := by
    ext ω; simp only [hB, eventAt, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
  have hABC : A ∩ B ∩ C = eventAt J (A ∩ C) α := by
    ext ω; simp only [hB, eventAt, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
  have hsplit := splitsOver_margProd J P hP
  have hδ : ∀ ω, diracProd J α P ω
      = (if projectCoords J ω = α then 1 else 0) * margProd P (Finset.univ \ J) (fun j => ω j) :=
    diracProd_apply J α P
  obtain ⟨hp1C, hp2C⟩ := preparation_independence_cohistory J P hP α C _ _ hsplit _ hδ
  obtain ⟨hp1A, hp2A⟩ := preparation_independence_cohistory J P hP α (A ∩ C) _ _ hsplit _ hδ
  rw [← hp2C] at hp1C
  rw [← hp2A] at hp1A
  by_cases hzero : P.toOuterMeasure (B ∩ C) = 0
  · have h1 : P.toOuterMeasure (A ∩ B ∩ C) = 0 :=
      le_antisymm (hzero ▸ P.toOuterMeasure.mono (fun ω hω => ⟨hω.1.2, hω.2⟩)) zero_le
    rw [hzero, h1, mul_zero, zero_mul]
  · -- `P(B ∩ C) = P_J(α) · (δ_α ⊗ P_{J^c})(C) ≠ 0`, so both factors are nonzero.
    rw [hBC] at hzero
    have hδCpos : 0 < (diracProd J α P).toOuterMeasure C :=
      pos_iff_ne_zero.mpr (fun h => hzero (by rw [hp1C, h, mul_zero]))
    have hsub : eventAt J C α ⊆ C := fun ω hω => hω.1
    have hPCpos : 0 < P.toOuterMeasure C :=
      lt_of_lt_of_le (pos_iff_ne_zero.mpr hzero) (P.toOuterMeasure.mono hsub)
    have hagree : ∀ j, Relevant A C j → marginal P j = marginal (diracProd J α P) j := by
      intro j hj
      exact (diracProd_marginal J α P (by rw [hJ]; exact hj)).symm
    have hprog := progressive_application_irrelevance A C P (diracProd J α P)
      ⟨hP, hPCpos⟩ ⟨mkProdPMF_factorizes _, hδCpos⟩ hagree
    rw [hBC, hABC, hp1C, hp1A]
    let μ := P.toOuterMeasure
    let ν := (diracProd J α P).toOuterMeasure
    calc μ (A ∩ C) * (margProd P J α * ν C)
        = margProd P J α * (μ (A ∩ C) * ν C) := by ac_rfl
      _ = margProd P J α * (ν (A ∩ C) * μ C) := by rw [hprog]
      _ = margProd P J α * ν (A ∩ C) * μ C := by ac_rfl

/-- `lemma:cohistory_has_independence_property` (~1599). For `J = cohistory A C`, the projection
    variables satisfy `U_J ⊥* U_{J^c} ∣ C`. -/
lemma cohistory_has_independence_property (A C : Set Ω) (J : Finset I)
    (hJ : J = cohistory A C) :
    UnivIndepVars (projectCoords J) (projectCoords (Finset.univ \ J)) C := by
  intro P hP α β
  set B : Set Ω := {ω | projectCoords J ω = α} with hB
  -- `A ⊥* B ∣ C` by `intermediate_independence_claim`.
  have hAB : UnivIndepEvents A B C :=
    fun P' hP' => intermediate_independence_claim A C J hJ P' hP' α
  -- Hence `J^c ⊆ cohistory B C`, by `lemma:completeness_cohistory`.
  have hcov : Finset.univ \ J ⊆ cohistory B C := by
    intro i hi
    rcases Finset.mem_union.mp (cohistory_union_full A B C hAB ▸ Finset.mem_univ i) with h | h
    · exact absurd h (by rw [← hJ]; exact (Finset.mem_sdiff.mp hi).2)
    · exact h
  -- `B ⊥* U_{cohistory B C} ∣ C`, then decompose down to `J^c`.
  have hBK : CondIndepEventVar P B (projectCoords (cohistory B C)) C :=
    fun y => intermediate_independence_claim B C (cohistory B C) rfl P hP y
  exact decomposition_proj P B C (Finset.univ \ J) (cohistory B C) hcov hBK β

/-- `lemma:cohistory_disintegrates` (~1618). For `J = cohistory A C`, the cohistory disintegrates
    `C`: `C = C_J × C_{J^c}`, i.e. `J` disintegrates `C` in the sense of `Disintegrates`. -/

-- Helper: a rectangle event splits along a `SplitsOver` decomposition built from marginals.
private lemma measure_rectangle (J : Finset I) (P : PMF Ω) (hP : Factorizes P)
    (AJ : Set (Ω.restrict J)) (AJc : Set (Ω.restrict (Finset.univ \ J)))
    (S : Set Ω)
    (hS : ∀ ω, ω ∈ S ↔ (projectCoords J ω ∈ AJ ∧ projectCoords (Finset.univ \ J) ω ∈ AJc)) :
    P.toOuterMeasure S = (∑ x ∈ Finset.univ.filter (· ∈ AJ), margProd P J x)
      * (∑ x ∈ Finset.univ.filter (· ∈ AJc), margProd P (Finset.univ \ J) x) := by
  rw [show S = {ω | projectCoords J ω ∈ AJ ∧ projectCoords (Finset.univ \ J) ω ∈ AJc} from Set.ext hS]
  exact cartesian_product_distribution J P _ _ (splitsOver_margProd J P hP) AJ AJc

-- Helper: `J` disintegrates `C` iff its complement does (`C = C_J × C_{J^c}` is symmetric).
omit [(i : I) → Fintype (Ω.Factor i)] in
private lemma disintegrates_compl (J : Finset I) (C : Set Ω)
    (h : Disintegrates J C) : Disintegrates (Finset.univ \ J) C := by
  intro ω₁ ω₂ h₁ h₂
  have := h ω₂ ω₁ h₂ h₁
  rwa [merge_compl_eq] at this

-- Helper: `δ_ω`, the point mass at `ω₀`, written as a product of point masses so that it
-- visibly factorizes over `Ω` (paper `eq:delta_factorizes`, ~1554).
private noncomputable def diracPMF (ω₀ : Ω) : PMF Ω :=
  mkProdPMF (fun i => PMF.pure (ω₀ i))

private lemma diracPMF_apply (ω₀ ω : Ω) :
    diracPMF ω₀ ω = if ω = ω₀ then 1 else 0 := by
  simp only [diracPMF, mkProdPMF_apply, PMF.pure_apply]
  by_cases h : ω = ω₀
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private lemma diracPMF_event (ω₀ : Ω) (S : Set Ω) :
    (diracPMF ω₀).toOuterMeasure S = if ω₀ ∈ S then 1 else 0 := by
  simp only [PMF.toOuterMeasure_apply_eq_sum_filter]
  simp_rw [diracPMF_apply]
  rw [Finset.sum_ite_eq' (Finset.univ.filter (· ∈ S)) ω₀ (fun _ => (1 : ENNReal))]
  simp [Finset.mem_filter]

private lemma diracPMF_marginal (ω₀ : Ω) (j : I) :
    marginal (diracPMF ω₀) j = PMF.pure (ω₀ j) := mkProdPMF_marginal _ j

-- Helper: an event containing a point of positive mass has positive probability.
private lemma measure_pos_of_mem (P : PMF Ω) (S : Set Ω) (ω : Ω)
    (hω : ω ∈ S) (hp : 0 < P ω) : 0 < P.toOuterMeasure S := by
  simp only [PMF.toOuterMeasure_apply_eq_sum_filter]
  exact lt_of_lt_of_le hp
    (Finset.single_le_sum (fun a _ => zero_le) (by simp [Finset.mem_filter, hω]))

lemma cohistory_disintegrates (A C : Set Ω) (J : Finset I)
    (hJ : J = cohistory A C) :
    Disintegrates J C := by
  intro ω₁ ω₂ h₁ h₂
  have : ∀ i, Nonempty (Ω.Factor i) := fun i => ⟨ω₁ i⟩
  -- A strictly positive factorizing distribution: the uniform product.
  set P : PMF Ω := mkProdPMF (fun i => uniformPMF (Ω.Factor i)) with hPdef
  have hPpos : ∀ ω, 0 < P ω := by
    intro ω
    rw [hPdef, mkProdPMF_apply]
    refine pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun i _ => ?_))
    simp only [uniformPMF_apply, ne_eq, ENNReal.inv_eq_zero]
    exact ENNReal.natCast_ne_top _
  set Aev : Set Ω := {ω | projectCoords J ω = projectCoords J ω₁} with hAev
  set Bev : Set Ω :=
    {ω | projectCoords (Finset.univ \ J) ω = projectCoords (Finset.univ \ J) ω₂} with hBev
  have hIndep : CondIndepEvents P Aev Bev C :=
    cohistory_has_independence_property A C J hJ P (mkProdPMF_factorizes _)
      (projectCoords J ω₁) (projectCoords (Finset.univ \ J) ω₂)
  dsimp only [CondIndepEvents] at hIndep
  have hposA : 0 < P.toOuterMeasure (Aev ∩ C) := measure_pos_of_mem P _ ω₁ ⟨rfl, h₁⟩ (hPpos ω₁)
  have hposB : 0 < P.toOuterMeasure (Bev ∩ C) := measure_pos_of_mem P _ ω₂ ⟨rfl, h₂⟩ (hPpos ω₂)
  have hposprod : P.toOuterMeasure (Aev ∩ Bev ∩ C) * P.toOuterMeasure C ≠ 0 := by
    rw [← hIndep]
    exact mul_ne_zero hposA.ne' hposB.ne'
  have hne : P.toOuterMeasure (Aev ∩ Bev ∩ C) ≠ 0 := fun h => hposprod (by rw [h, zero_mul])
  simp only [PMF.toOuterMeasure_apply_eq_sum_filter] at hne
  obtain ⟨ω, hωmem, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff] at hωmem
  -- `Aev ∩ Bev` is the single point `merge J ω₁ ω₂`.
  have hωeq : ω = merge J ω₁ ω₂ := by
    funext k
    by_cases hk : k ∈ J
    · rw [merge_mem J ω₁ ω₂ hk]; exact congrFun hωmem.1.1 ⟨k, hk⟩
    · rw [merge_not_mem J ω₁ ω₂ hk]
      exact congrFun hωmem.1.2 ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩⟩
  exact hωeq ▸ hωmem.2

/-- `lemma:cohistory_is_complement` (~1206). Cohistory = complement of history:
    `cohistory A C = I \ ℋ(A ∣ C)`. -/
theorem cohistory_eq_complement (A C : Set Ω) :
    cohistory A C = Finset.univ \ ℋₑ A C := by
  -- `⊇`: a factor outside the history is irrelevant, because `P(A ∣ C)` only depends on the
  -- `J`-half of `P` for `J = ℋ(A ∣ C)` (tex ~1655).
  have hA : Finset.univ \ ℋₑ A C ⊆ cohistory A C := by
    intro i hi
    have hiJ : i ∉ ℋₑ A C := (Finset.mem_sdiff.mp hi).2
    set J := ℋₑ A C with hJdef
    have hgen : GeneratesEvent J A C := history_generates _ _
    have hdis : Disintegrates J C := hgen.1
    have hfib := (generates_event_iff J A C hdis).mp hgen
    simp only [cohistory, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro P Q ⟨⟨hPf, _⟩, ⟨hQf, _⟩, hagree⟩
    -- The three rectangles `A ∩ C = (A ∩ C)_J × C_{J^c}` and `C = C_J × C_{J^c}`.
    set ACJ : Set (Ω.restrict J) := {x | ∃ ω ∈ A ∩ C, projectCoords J ω = x} with hACJ
    set CJ : Set (Ω.restrict J) := {x | ∃ ω ∈ C, projectCoords J ω = x} with hCJ
    set CJc : Set (Ω.restrict (Finset.univ \ J)) :=
      {y | ∃ ω ∈ C, projectCoords (Finset.univ \ J) ω = y} with hCJc
    have hmerge : ∀ ω ω₁ ω₂ : Ω, projectCoords J ω₁ = projectCoords J ω →
        projectCoords (Finset.univ \ J) ω₂ = projectCoords (Finset.univ \ J) ω → merge J ω₁ ω₂ = ω := by
      intro ω ω₁ ω₂ h₁ h₂
      funext k
      by_cases hk : k ∈ J
      · rw [merge_mem J ω₁ ω₂ hk]; exact congrFun h₁ ⟨k, hk⟩
      · rw [merge_not_mem J ω₁ ω₂ hk]
        exact congrFun h₂ ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩⟩
    have hCrect : ∀ ω, ω ∈ C ↔ (projectCoords J ω ∈ CJ ∧ projectCoords (Finset.univ \ J) ω ∈ CJc) := by
      intro ω
      refine ⟨fun hω => ⟨⟨ω, hω, rfl⟩, ⟨ω, hω, rfl⟩⟩, ?_⟩
      rintro ⟨⟨ω₁, hω₁, h₁⟩, ⟨ω₂, hω₂, h₂⟩⟩
      exact hmerge ω ω₁ ω₂ h₁ h₂ ▸ hdis ω₁ ω₂ hω₁ hω₂
    have hACrect : ∀ ω, ω ∈ A ∩ C ↔ (projectCoords J ω ∈ ACJ ∧ projectCoords (Finset.univ \ J) ω ∈ CJc) := by
      intro ω
      refine ⟨fun hω => ⟨⟨ω, hω, rfl⟩, ⟨ω, hω.2, rfl⟩⟩, ?_⟩
      rintro ⟨⟨ω₁, hω₁, h₁⟩, ⟨ω₂, hω₂, h₂⟩⟩
      have heq := hmerge ω ω₁ ω₂ h₁ h₂
      refine ⟨heq ▸ (hfib ω₁ ω₂ hω₁.2 hω₂).mpr hω₁.1, heq ▸ hdis ω₁ ω₂ hω₁.2 hω₂⟩
    -- The `J`-halves of `P` and `Q` coincide, since they differ only in factor `i ∉ J`.
    have hhalf : margProd P J = margProd Q J :=
      margProd_congr (fun j hj => hagree j (fun hji => hiJ (hji ▸ hj)))
    have hPr : P.toOuterMeasure (A ∩ C) * Q.toOuterMeasure C = Q.toOuterMeasure (A ∩ C) * P.toOuterMeasure C := by
      rw [measure_rectangle J P hPf ACJ CJc _ hACrect, measure_rectangle J P hPf CJ CJc C hCrect,
          measure_rectangle J Q hQf ACJ CJc _ hACrect, measure_rectangle J Q hQf CJ CJc C hCrect, hhalf]
      ac_rfl
    exact hPr
  -- `⊆`: the complement `K` of the cohistory generates `A` given `C`, hence contains the
  -- history (tex ~1668).  Two Dirac distributions that agree on `K` give the same `P(A ∣ C)`.
  have hB : ℋₑ A C ⊆ Finset.univ \ cohistory A C := by
    set K := Finset.univ \ cohistory A C with hK
    refine history_minimal _ _ K ?_
    have hdisK : Disintegrates K C :=
      disintegrates_compl _ C (cohistory_disintegrates A C _ rfl)
    refine (generates_event_iff K A C hdisK).mpr ?_
    intro ω₁ ω₂ h₁ h₂
    have hω'C : merge K ω₁ ω₂ ∈ C := hdisK ω₁ ω₂ h₁ h₂
    have hagree : ∀ j, Relevant A C j →
        marginal (diracPMF ω₁) j = marginal (diracPMF (merge K ω₁ ω₂)) j := by
      intro j hj
      have hjK : j ∈ K := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
      rw [diracPMF_marginal, diracPMF_marginal, merge_mem K ω₁ ω₂ hjK]
    have hstep := progressive_application_irrelevance A C
      (diracPMF ω₁) (diracPMF (merge K ω₁ ω₂))
      ⟨mkProdPMF_factorizes _, by rw [diracPMF_event]; simp [h₁]⟩
      ⟨mkProdPMF_factorizes _, by rw [diracPMF_event]; simp [hω'C]⟩ hagree
    rw [diracPMF_event, diracPMF_event, diracPMF_event, diracPMF_event] at hstep
    by_cases hA1 : ω₁ ∈ A <;> by_cases hA2 : merge K ω₁ ω₂ ∈ A <;>
      simp [hA1, hA2, h₁, hω'C] at hstep ⊢
  ext i
  refine ⟨fun hi => Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, fun hiH => ?_⟩, fun hi => hA hi⟩
  exact (Finset.mem_sdiff.mp (hB hiH)).2 hi

/-- Completeness for events: if A ⊥* B | C then histories are disjoint. -/
lemma completeness_events (A B C : Set Ω)
    (h : ∀ P : PMF Ω, Factorizes P → CondIndepEvents P A B C) :
    ℋₑ A C ∩ ℋₑ B C = ∅ := by
  have hfull := cohistory_union_full A B C h
  ext i
  simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
  intro hiA hiB
  have hmem : i ∈ cohistory A C ∪ cohistory B C := hfull ▸ Finset.mem_univ i
  rcases Finset.mem_union.mp hmem with hc | hc
  · rw [cohistory_eq_complement] at hc
    exact (Finset.mem_sdiff.mp hc).2 hiA
  · rw [cohistory_eq_complement] at hc
    exact (Finset.mem_sdiff.mp hc).2 hiB

end

end EventCompleteness

open FactoredSpaceModels

variable {I : Type*} [Fintype I] [dec : DecidableEq I] {Ω : FactoredSpace I}
variable [∀ i, Fintype (Ω.Factor i)]

theorem solution (A B C : Set Ω)
    (h : ∀ P : PMF Ω, Factorizes P → CondIndepEvents P A B C) :
    ℋₑ A C ∩ ℋₑ B C = ∅ := by
  obtain rfl := Subsingleton.elim dec (Classical.typeDecidableEq I)
  let W : EventCompleteness.FactoredSpace I := ⟨Ω.Factor⟩
  exact EventCompleteness.completeness_events (Ω := W) A B C h
