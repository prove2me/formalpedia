-- Prove2me | solution 1 for OAI.PowerSaving.convolution_main
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T17:02:53.697289+00:00
-- url     : https://prove2.me/submissions/6acbf8ac-c340-49c9-8c26-80837f9c328b

import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.Complex.Circle
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Data.Int.Star
import Definitions.hex_78.hex_91.Def_UniformFourier

namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434
theorem ite_eq_left {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (h : c) :
    (if c then a else b) = a := if_pos h
theorem ite_eq_right {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (h : ¬c) :
    (if c then a else b) = b := if_neg h
theorem dite_eq_left {α : Sort _} {c : Prop} {_ : Decidable c} {a : c → α} {b : ¬c → α} (h : c) :
    dite c a b = a h := dif_pos h
theorem dite_eq_right {α : Sort _} {c : Prop} {_ : Decidable c} {a : c → α} {b : ¬c → α} (h : ¬c) :
    dite c a b = b h := dif_neg h

/-- Mathlib's newer `TensorProduct.inductionOn` (no `zero` case: it is the `tmul` case at
`0 ⊗ₜ 0`); ours has only `TensorProduct.induction_on`, which asks for one. Not named
`TensorProduct.inductionOn`: inside `namespace OAI` that would make `open TensorProduct` open
`OAI.TensorProduct` instead of Mathlib's. -/
@[elab_as_elim]
theorem tensorInductionOn {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] {motive : TensorProduct R M N → Prop} (z : TensorProduct R M N)
    (tmul : ∀ x y, motive (TensorProduct.tmul R x y))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive z :=
  TensorProduct.induction_on z (by simpa using tmul 0 0) tmul add
/-- Mathlib's newer case names for `FreeGroup.induction_on` (`one`, where ours says `C1`). -/
@[elab_as_elim]
theorem freeGroupInductionOn {α : Type*} {C : FreeGroup α → Prop} (z : FreeGroup α) (one : C 1)
    (of : ∀ x, C (FreeGroup.of x)) (inv_of : ∀ x, C (FreeGroup.of x) → C (FreeGroup.of x)⁻¹)
    (mul : ∀ x y, C x → C y → C (x * y)) : C z :=
  FreeGroup.induction_on z one of inv_of mul
/-- The first projection of a probability measure on a product: found by instance search in d13f23b
(total `Measure.map`), here a measurable map. -/
instance isProbabilityMeasure_map_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : MeasureTheory.Measure (α × β)} [MeasureTheory.IsProbabilityMeasure μ] :
    MeasureTheory.IsProbabilityMeasure (μ.map Prod.fst) :=
  MeasureTheory.Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
instance isProbabilityMeasure_map_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : MeasureTheory.Measure (α × β)} [MeasureTheory.IsProbabilityMeasure μ] :
    MeasureTheory.IsProbabilityMeasure (μ.map Prod.snd) :=
  MeasureTheory.Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
instance isProbabilityMeasure_map_subtype_val {α : Type*} [MeasurableSpace α] {p : α → Prop}
    {μ : MeasureTheory.Measure {a // p a}} [MeasureTheory.IsProbabilityMeasure μ] :
    MeasureTheory.IsProbabilityMeasure (μ.map Subtype.val) :=
  MeasureTheory.Measure.isProbabilityMeasure_map measurable_subtype_coe.aemeasurable
/-- Mathlib d13f23b's `YoungDiagram.card_transpose`. -/
@[simp]
theorem _root_.YoungDiagram.card_transpose (μ : YoungDiagram) : μ.transpose.card = μ.card := by
  unfold YoungDiagram.card
  apply Finset.card_bij (fun c _ => c.swap)
  · intro c hc
    have : c ∈ μ.transpose := hc
    rw [YoungDiagram.mem_transpose] at this
    exact this
  · intro a _ b _ h
    simpa using h
  · intro b hb
    refine ⟨b.swap, ?_, by simp⟩
    show b.swap ∈ μ.transpose
    rw [YoungDiagram.mem_transpose]
    simpa using hb
/-- For a measurable equivalence `e`, `IsProbabilityMeasure (μ.map e)` is found by instance search
(Mathlib d13f23b finds it for every map `f`: there `Measure.map` of a non-measurable map is a Dirac
mass, here it is `0`, so only the measurable case can be shimmed). -/
instance isProbabilityMeasure_map_measurableEquiv {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : MeasureTheory.Measure α} [MeasureTheory.IsProbabilityMeasure μ]
    (e : α ≃ᵐ β) : MeasureTheory.IsProbabilityMeasure (μ.map e) :=
  MeasureTheory.Measure.isProbabilityMeasure_map e.measurable.aemeasurable
/-- `simp` closes `2 ≤ ∞` in `WithTop ℕ∞` (the smoothness order) in Mathlib d13f23b; ours has the
lemma only for `1` and casts (AffineBernstein, `isSymmSndFDerivAt (by simp)`, 2026-10-26). -/
@[simp]
theorem ofNat_le_infty (n : ℕ) [n.AtLeastTwo] : (no_index (OfNat.ofNat n) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
  ENat.LEInfty.out
section X
variable {𝕜 𝕜₂ E Eₗ F : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
  {σ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ] [AddCommGroup E] [Module 𝕜 E]
  [NormedAddCommGroup Eₗ] [NormedSpace 𝕜 Eₗ] [NormedAddCommGroup F] [NormedSpace 𝕜₂ F] [CompleteSpace F]

end X
section Y
instance closedSubmoduleNormedAddCommGroup {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (K : ClosedSubmodule 𝕜 E) : NormedAddCommGroup K :=
  inferInstanceAs (NormedAddCommGroup K.toSubmodule)
instance closedSubmoduleNormedSpace {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (K : ClosedSubmodule 𝕜 E) : NormedSpace 𝕜 K :=
  inferInstanceAs (NormedSpace 𝕜 K.toSubmodule)
instance closedSubmoduleInner {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (K : ClosedSubmodule 𝕜 E) : InnerProductSpace 𝕜 K :=
  inferInstanceAs (InnerProductSpace 𝕜 K.toSubmodule)
end Y
/-- d13f23b's `LinearIsometry.completion`: a linear isometry extends to the completions
(Kadison similarity, oaiq-075). -/
noncomputable def _root_.LinearIsometry.completion {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : E →ₗᵢ[𝕜] F) :
    UniformSpace.Completion E →ₗᵢ[𝕜] UniformSpace.Completion F :=
  { toLinearMap := f.toContinuousLinearMap.completion.toLinearMap
    norm_map' := by
      intro x
      refine UniformSpace.Completion.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
      intro y
      simp }
@[simp]
theorem _root_.LinearIsometry.completion_apply_coe {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : E →ₗᵢ[𝕜] F) (x : E) : f.completion (x : UniformSpace.Completion E) = (f x : UniformSpace.Completion F) :=
  ContinuousLinearMap.completion_apply_coe f.toContinuousLinearMap x
/-- Mathlib d13f23b's `Subtype.starOrderedRing`: the order a closed ⋆-subalgebra of a C⋆-algebra inherits
(Kadison similarity, oaiq-075). -/
theorem _root_.Subtype.starOrderedRing {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (S : StarSubalgebra ℂ A) [hS : IsClosed (S : Set A)] :
    StarOrderedRing S := by
  refine StarOrderedRing.of_nonneg_iff' (fun {a b} h c => ?_) (fun {s} => ?_)
  · show ((c : A) + (a : A)) ≤ (c : A) + (b : A)
    exact add_le_add le_rfl (show (a : A) ≤ (b : A) from h)
  · constructor
    · intro hs
      have hs' : (0 : A) ≤ (s : A) := hs
      have hmem : CFC.sqrt (s : A) ∈ S := by
        rw [CFC.sqrt_eq_real_sqrt _ hs']
        exact cfcₙ_mem (𝕜 := ℝ) (𝕜' := ℂ) (s := S) _ s.property
      refine ⟨⟨CFC.sqrt (s : A), hmem⟩, Subtype.ext ?_⟩
      show (s : A) = star (CFC.sqrt (s : A)) * CFC.sqrt (s : A)
      rw [CFC.sqrt_nonneg _ |>.isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self _ hs']
    · rintro ⟨t, rfl⟩
      show (0 : A) ≤ star (t : A) * (t : A)
      exact star_mul_self_nonneg _

/-- The underlying ⋆-subalgebra of a von Neumann algebra is norm closed, found by instance search in
d13f23b (Kadison similarity, oaiq-075). -/
instance vonNeumannToStarSubalgebraIsClosed {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (P : VonNeumannAlgebra H) : IsClosed (P.toStarSubalgebra : Set (H →L[ℂ] H)) := by
  have := Set.isClosed_centralizer (Set.centralizer (P.carrier))
  rw [P.centralizer_centralizer'] at this
  exact this
/-- A closed ⋆-subalgebra of a C⋆-algebra is star ordered (d13f23b finds this by instance search). -/
instance starSubalgebraStarOrderedRing {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (S : StarSubalgebra ℂ A) [IsClosed (S : Set A)] : StarOrderedRing S :=
  Subtype.starOrderedRing S
/-- A closed non-unital ⋆-subalgebra of a C⋆-algebra is star ordered (d13f23b's `Subtype.starOrderedRing` is an
instance for every closed non-unital ⋆-subalgebra class; OpenAI's projection corners rely on it, q360). -/
instance nonUnitalStarSubalgebraStarOrderedRing {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (S : NonUnitalStarSubalgebra ℂ A) [IsClosed (S : Set A)] : StarOrderedRing S := by
  refine StarOrderedRing.of_nonneg_iff' (fun {a b} h c => ?_) (fun {s} => ?_)
  · show ((c : A) + (a : A)) ≤ (c : A) + (b : A)
    exact add_le_add le_rfl (show (a : A) ≤ (b : A) from h)
  · constructor
    · intro hs
      have hs' : (0 : A) ≤ (s : A) := hs
      have hmem : CFC.sqrt (s : A) ∈ S := by
        rw [CFC.sqrt_eq_real_sqrt _ hs']
        exact cfcₙ_mem (𝕜 := ℝ) (𝕜' := ℂ) (s := S) _ s.property
      refine ⟨⟨CFC.sqrt (s : A), hmem⟩, Subtype.ext ?_⟩
      show (s : A) = star (CFC.sqrt (s : A)) * CFC.sqrt (s : A)
      rw [CFC.sqrt_nonneg _ |>.isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self _ hs']
    · rintro ⟨t, rfl⟩
      show (0 : A) ≤ star (t : A) * (t : A)
      exact star_mul_self_nonneg _
instance vonNeumannAlgebraStarOrderedRing {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (P : VonNeumannAlgebra H) : StarOrderedRing P :=
  Subtype.starOrderedRing P.toStarSubalgebra
/-- Mathlib d13f23b's `IsUnital`: a non-unital ring with a two-sided identity element (Kadison similarity,
oaiq-075). -/
class IsUnital (A : Type*) [NonUnitalRing A] : Prop where
  exists_one : ∃ e : A, ∀ a : A, e * a = a ∧ a * e = a

/-- d13f23b's `IsUnital.toNormedRing`: a non-unital normed ring with an identity is a normed ring. -/
@[instance_reducible]
noncomputable def IsUnital.toNormedRing {A : Type*} [NonUnitalNormedRing A] [h : IsUnital A] :
    NormedRing A :=
  let e := h.exists_one.choose
  have he := h.exists_one.choose_spec
  letI : One A := ⟨e⟩
  letI : NatCast A := ⟨Nat.unaryCast⟩
  letI : IntCast A := ⟨Int.castDef⟩
  { ‹NonUnitalNormedRing A› with
    one_mul := fun a => (he a).1
    mul_one := fun a => (he a).2
    natCast_zero := rfl
    natCast_succ := fun n => rfl
    intCast_ofNat := fun n => rfl
    intCast_negSucc := fun n => rfl }

/-- d13f23b's `IsUnital.toCStarAlgebra`: a non-unital C⋆-algebra with an identity is a C⋆-algebra (weak infiniteness, q246). -/
@[instance_reducible]
noncomputable def IsUnital.toCStarAlgebra {A : Type*} [NonUnitalCStarAlgebra A] [IsUnital A] :
    CStarAlgebra A :=
  letI : NormedRing A := IsUnital.toNormedRing
  letI : Algebra ℂ A := Algebra.ofModule (fun r x y => smul_mul_assoc r x y)
    (fun r x y => mul_smul_comm r x y)
  letI : NormedAlgebra ℂ A := { (inferInstance : Algebra ℂ A) with
    norm_smul_le := fun r x => norm_smul_le r x }
  { (inferInstance : NormedRing A), (inferInstance : NormedAlgebra ℂ A) with
    toStarRing := inferInstance
    toCompleteSpace := inferInstance
    toCStarRing := inferInstance
    toStarModule := inferInstance }
/-- A closed commutative ⋆-subalgebra of a C⋆-algebra is a commutative C⋆-algebra, found by instance search
in d13f23b (Kadison similarity, oaiq-075). A def, made a local instance by the port only in modules naming
`CommCStarAlgebra` or `IsMulCommutative` (`oaiport.comm_cstar_line`): as a global instance it made `whnf` time out in
FactorGeneration modules with their own `CStarAlgebra` instances on a subalgebra (oaiq-122). -/
@[reducible]
noncomputable def starSubalgebraCommCStarAlgebra {B : Type*} [CStarAlgebra B] (A : StarSubalgebra ℂ B)
    [IsClosed (A : Set B)] [IsMulCommutative A] : CommCStarAlgebra A :=
  { StarSubalgebra.cstarAlgebra A with
    mul_comm := fun a b => IsMulCommutative.is_comm.comm a b }
open scoped Matrix in
/-- Mathlib d13f23b's `Matrix.posSemidef_is_closed` (real matrices): positive semidefinite matrices are
closed (EinsteinFour JacobiCompressionLimit, oaiq-091). -/
theorem _root_.Matrix.posSemidef_is_closed {n : Type*} [Fintype n] :
    IsClosed {M : Matrix n n ℝ | M.PosSemidef} := by
  have h : {M : Matrix n n ℝ | M.PosSemidef} =
      {M : Matrix n n ℝ | M.IsHermitian} ∩
        ⋂ x : n → ℝ, {M : Matrix n n ℝ | 0 ≤ star x ⬝ᵥ (M *ᵥ x)} := by
    ext M
    simp [Matrix.posSemidef_iff_dotProduct_mulVec]
  rw [h]
  refine IsClosed.inter ?_ (isClosed_iInter fun x => ?_)
  · exact isClosed_eq (Continuous.matrix_conjTranspose continuous_id) continuous_id
  · exact isClosed_le continuous_const (by fun_prop)
section OAIVecLookup
variable {α : Type _}
@[simp] theorem vecCons3_one (a b c : α) : (![a, b, c] : Fin 3 → α) 1 = b := rfl
@[simp] theorem vecCons3_two (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl
@[simp] theorem vecCons4_one (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 1 = b := rfl
@[simp] theorem vecCons4_two (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 2 = c := rfl
@[simp] theorem vecCons4_three (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl
end OAIVecLookup
section OAIVecTail
variable {α : Type _}
@[simp] theorem vecConsTail1_1 (x : α) (f : Fin 1 → α) : (Matrix.vecCons x f : Fin 2 → α) 1 = f 0 := rfl
@[simp] theorem vecConsTail2_1 (x : α) (f : Fin 2 → α) : (Matrix.vecCons x f : Fin 3 → α) 1 = f 0 := rfl
@[simp] theorem vecConsTail2_2 (x : α) (f : Fin 2 → α) : (Matrix.vecCons x f : Fin 3 → α) 2 = f 1 := rfl
@[simp] theorem vecConsTail3_1 (x : α) (f : Fin 3 → α) : (Matrix.vecCons x f : Fin 4 → α) 1 = f 0 := rfl
@[simp] theorem vecConsTail3_2 (x : α) (f : Fin 3 → α) : (Matrix.vecCons x f : Fin 4 → α) 2 = f 1 := rfl
@[simp] theorem vecConsTail3_3 (x : α) (f : Fin 3 → α) : (Matrix.vecCons x f : Fin 4 → α) 3 = f 2 := rfl
@[simp] theorem vecConsTail4_1 (x : α) (f : Fin 4 → α) : (Matrix.vecCons x f : Fin 5 → α) 1 = f 0 := rfl
@[simp] theorem vecConsTail4_2 (x : α) (f : Fin 4 → α) : (Matrix.vecCons x f : Fin 5 → α) 2 = f 1 := rfl
@[simp] theorem vecConsTail4_3 (x : α) (f : Fin 4 → α) : (Matrix.vecCons x f : Fin 5 → α) 3 = f 2 := rfl
@[simp] theorem vecConsTail4_4 (x : α) (f : Fin 4 → α) : (Matrix.vecCons x f : Fin 5 → α) 4 = f 3 := rfl
end OAIVecTail
@[simp] theorem fin3_mk_0 (h : 0 < 3) : (⟨0, h⟩ : Fin 3) = 0 := rfl
@[simp] theorem fin3_mk_1 (h : 1 < 3) : (⟨1, h⟩ : Fin 3) = 1 := rfl
@[simp] theorem fin3_mk_2 (h : 2 < 3) : (⟨2, h⟩ : Fin 3) = 2 := rfl
@[simp] theorem fin4_mk_0 (h : 0 < 4) : (⟨0, h⟩ : Fin 4) = 0 := rfl
@[simp] theorem fin4_mk_1 (h : 1 < 4) : (⟨1, h⟩ : Fin 4) = 1 := rfl
@[simp] theorem fin4_mk_2 (h : 2 < 4) : (⟨2, h⟩ : Fin 4) = 2 := rfl
@[simp] theorem fin4_mk_3 (h : 3 < 4) : (⟨3, h⟩ : Fin 4) = 3 := rfl
@[simp] theorem fin5_mk_0 (h : 0 < 5) : (⟨0, h⟩ : Fin 5) = 0 := rfl
@[simp] theorem fin5_mk_1 (h : 1 < 5) : (⟨1, h⟩ : Fin 5) = 1 := rfl
@[simp] theorem fin5_mk_2 (h : 2 < 5) : (⟨2, h⟩ : Fin 5) = 2 := rfl
@[simp] theorem fin5_mk_3 (h : 3 < 5) : (⟨3, h⟩ : Fin 5) = 3 := rfl
@[simp] theorem fin5_mk_4 (h : 4 < 5) : (⟨4, h⟩ : Fin 5) = 4 := rfl
/-- `norm_num` cannot decide equalities of `Fin` literals here (oaiq-091). -/
@[simp] theorem fin3_lit_0_1 : ((0 : Fin 3) = 1) ↔ False := by decide
@[simp] theorem fin3_lit_0_2 : ((0 : Fin 3) = 2) ↔ False := by decide
@[simp] theorem fin3_lit_1_0 : ((1 : Fin 3) = 0) ↔ False := by decide
@[simp] theorem fin3_lit_1_2 : ((1 : Fin 3) = 2) ↔ False := by decide
@[simp] theorem fin3_lit_2_0 : ((2 : Fin 3) = 0) ↔ False := by decide
@[simp] theorem fin3_lit_2_1 : ((2 : Fin 3) = 1) ↔ False := by decide
@[simp] theorem fin4_lit_0_1 : ((0 : Fin 4) = 1) ↔ False := by decide
@[simp] theorem fin4_lit_0_2 : ((0 : Fin 4) = 2) ↔ False := by decide
@[simp] theorem fin4_lit_0_3 : ((0 : Fin 4) = 3) ↔ False := by decide
@[simp] theorem fin4_lit_1_0 : ((1 : Fin 4) = 0) ↔ False := by decide
@[simp] theorem fin4_lit_1_2 : ((1 : Fin 4) = 2) ↔ False := by decide
@[simp] theorem fin4_lit_1_3 : ((1 : Fin 4) = 3) ↔ False := by decide
@[simp] theorem fin4_lit_2_0 : ((2 : Fin 4) = 0) ↔ False := by decide
@[simp] theorem fin4_lit_2_1 : ((2 : Fin 4) = 1) ↔ False := by decide
@[simp] theorem fin4_lit_2_3 : ((2 : Fin 4) = 3) ↔ False := by decide
@[simp] theorem fin4_lit_3_0 : ((3 : Fin 4) = 0) ↔ False := by decide
@[simp] theorem fin4_lit_3_1 : ((3 : Fin 4) = 1) ↔ False := by decide
@[simp] theorem fin4_lit_3_2 : ((3 : Fin 4) = 2) ↔ False := by decide
@[simp] theorem fin5_lit_0_1 : ((0 : Fin 5) = 1) ↔ False := by decide
@[simp] theorem fin5_lit_0_2 : ((0 : Fin 5) = 2) ↔ False := by decide
@[simp] theorem fin5_lit_0_3 : ((0 : Fin 5) = 3) ↔ False := by decide
@[simp] theorem fin5_lit_0_4 : ((0 : Fin 5) = 4) ↔ False := by decide
@[simp] theorem fin5_lit_1_0 : ((1 : Fin 5) = 0) ↔ False := by decide
@[simp] theorem fin5_lit_1_2 : ((1 : Fin 5) = 2) ↔ False := by decide
@[simp] theorem fin5_lit_1_3 : ((1 : Fin 5) = 3) ↔ False := by decide
@[simp] theorem fin5_lit_1_4 : ((1 : Fin 5) = 4) ↔ False := by decide
@[simp] theorem fin5_lit_2_0 : ((2 : Fin 5) = 0) ↔ False := by decide
@[simp] theorem fin5_lit_2_1 : ((2 : Fin 5) = 1) ↔ False := by decide
@[simp] theorem fin5_lit_2_3 : ((2 : Fin 5) = 3) ↔ False := by decide
@[simp] theorem fin5_lit_2_4 : ((2 : Fin 5) = 4) ↔ False := by decide
@[simp] theorem fin5_lit_3_0 : ((3 : Fin 5) = 0) ↔ False := by decide
@[simp] theorem fin5_lit_3_1 : ((3 : Fin 5) = 1) ↔ False := by decide
@[simp] theorem fin5_lit_3_2 : ((3 : Fin 5) = 2) ↔ False := by decide
@[simp] theorem fin5_lit_3_4 : ((3 : Fin 5) = 4) ↔ False := by decide
@[simp] theorem fin5_lit_4_0 : ((4 : Fin 5) = 0) ↔ False := by decide
@[simp] theorem fin5_lit_4_1 : ((4 : Fin 5) = 1) ↔ False := by decide
@[simp] theorem fin5_lit_4_2 : ((4 : Fin 5) = 2) ↔ False := by decide
@[simp] theorem fin5_lit_4_3 : ((4 : Fin 5) = 3) ↔ False := by decide
/-- Mathlib d13f23b's `MeasurableSpace Circle` (Mathlib.MeasureTheory.Group.Circle): the subtype structure. A def,
turned on as a local instance in the modules that use the characters `𝐞`/`fourierChar`/`probChar` (q141). -/
@[reducible] def circleMeasurableSpace : MeasurableSpace Circle :=
  inferInstanceAs <| MeasurableSpace <| Subtype (· ∈ Submonoid.unitSphere ℂ)
/-- Mathlib d13f23b's `MeasurableSpace (Matrix m n α)` (Mathlib/Analysis/Matrix/MeasurableSpace.lean): the product structure
(InvariantIsing, q251). Explicitly named: the platform's `Def_InvariantIsing` declares an anonymous copy of the same
instance. -/
instance _root_.Matrix.compatMeasurableSpace {m n α : Type*} [MeasurableSpace α] :
    MeasurableSpace (Matrix m n α) :=
  inferInstanceAs <| MeasurableSpace (m → n → α)
/-- Mathlib d13f23b's `BorelSpace (Matrix m n α)` (Mathlib/Analysis/Matrix/MeasurableSpace.lean; InvariantIsing, q258). -/
instance _root_.Matrix.compatBorelSpace {m n α : Type*} [Countable m] [Countable n] [MeasurableSpace α]
    [TopologicalSpace α] [SecondCountableTopology α] [BorelSpace α] : BorelSpace (Matrix m n α) :=
  inferInstanceAs <| BorelSpace (m → n → α)
/-- d13f23b's `CFC.measurable_sqrt` (Mathlib/Analysis/SpecialFunctions/ContinuousFunctionalCalculus/Rpow/Measurable.lean; q258). -/
lemma _root_.CFC.measurable_sqrt {A : Type*} [NonUnitalNormedRing A] [StarRing A] [NormedSpace ℝ A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [PartialOrder A] [StarOrderedRing A]
    [NonnegSpectrumClass ℝ A] [NonUnitalIsometricContinuousFunctionalCalculus ℝ A IsSelfAdjoint]
    [CompleteSpace A] [ContinuousStar A] [OrderClosedTopology A] [MeasurableSpace A] [BorelSpace A] :
    Measurable (CFC.sqrt : A → A) := by
  have h_measurable : MeasurableSet {S : A | 0 ≤ S} :=
    (isClosed_le continuous_const continuous_id).measurableSet
  classical
  convert CFC.continuousOn_sqrt.measurable_piecewise (continuousOn_const (c := 0)) h_measurable
  ext S
  by_cases hS : 0 ≤ S
  · simp [hS]
  · simp [hS, CFC.sqrt_of_not_nonneg]
end OAICompat434
open scoped MatrixOrder in
/-- The Loewner order on real matrices is closed (d13f23b has `OrderClosedTopology` for it; InvariantIsing, q258): the set
`A ≤ B` is the preimage of the closed positive semidefinite cone. -/
instance _root_.Matrix.compatOrderClosedTopology {n : Type*} [Fintype n] [DecidableEq n] :
    OrderClosedTopology (Matrix n n ℝ) :=
  ⟨by
    have h : {p : Matrix n n ℝ × Matrix n n ℝ | p.1 ≤ p.2} =
        (fun p : Matrix n n ℝ × Matrix n n ℝ => p.2 - p.1) ⁻¹' {M | M.PosSemidef} := by
      ext p; exact Matrix.le_iff
    rw [h]
    exact Matrix.posSemidef_is_closed.preimage (continuous_snd.sub continuous_fst)⟩
open Matrix in
/-- d13f23b's `Matrix.continuous_uncurry_toEuclideanCLM`, for real matrices (q258). -/
theorem _root_.Matrix.continuous_uncurry_toEuclideanCLM_real {n : Type*} [Fintype n] [DecidableEq n] :
    Continuous (fun p : Matrix n n ℝ × EuclideanSpace ℝ n => toEuclideanCLM (n := n) (𝕜 := ℝ) p.1 p.2) := by
  have h : (fun p : Matrix n n ℝ × EuclideanSpace ℝ n => toEuclideanCLM (n := n) (𝕜 := ℝ) p.1 p.2) =
      fun p => WithLp.toLp 2 (p.1 *ᵥ p.2.ofLp) := by
    ext p i
    simp
  rw [h]
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun i => ?_
  simp only [Matrix.mulVec, dotProduct]
  fun_prop
open Matrix in
@[fun_prop]
theorem _root_.Matrix.measurable_uncurry_toEuclideanCLM_real {n : Type*} [Fintype n] [DecidableEq n] :
    Measurable (fun p : Matrix n n ℝ × EuclideanSpace ℝ n => toEuclideanCLM (n := n) (𝕜 := ℝ) p.1 p.2) :=
  Matrix.continuous_uncurry_toEuclideanCLM_real.measurable
open scoped MatrixOrder in
@[fun_prop]
theorem _root_.Matrix.measurable_cfc_sqrt_real {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Measurable (fun S : Matrix ι ι ℝ => CFC.sqrt S) := by
  open scoped Matrix.Norms.L2Operator in
  exact CFC.measurable_sqrt

end OAI

universe u v U V Z

section
section
namespace OAI

/-!
# Exact scalar and index RAM used for the algorithm

Finite, first-order, expression/program syntax. Arrays below are random-access arrays of
registers (an array-valued register holds its address). An expression building an array uses
a fresh array; `sow` builds by a loop of writes instead of a loop supplying consecutive
entries. Programs have their usual sequential stack evaluation. Evaluation here records work
(including stack, index and array work), the high water mark on produced/logically looped-over
integer values (addresses *within* arrays are integers too), the value, and the side condition
required along the executed path (in particular no division by zero). The charged units of
work are constant time; as usual constant rescalings between ways to charge a fixed number
of scalar or address operations are immaterial.

Enough address bits must be provided BOTH for the integer high water mark (and inputs), AND
for the work bound together with input size, as will be required in the theorem. Indeed we
use the particularly simple RAM convention where temporaries aren't reused: one work unit can
leave at most a constant number of cells (stack, pairs or array cells); whenever many array
entries are made their number is charged. So a constant number of words of those sizes also
suffices for arena addresses. Nothing charges constant work for changing an already published
array to a different array as a whole. Register and stack layouts, and the convention whether
registers hold pairs or addresses of pairs, only have constant factors (the program is fixed).

Scalar and data field registers are separated. Tests and loop/request sizes are on nonnegative
integer registers. There is no instruction for an arbitrary complex constant. A supplied
specified root will be an input. Divisions are on prepared scalars; valid runs require every
such denominator nonzero; the side condition is *not* a test performed by the algorithm.
The Bool mode on the syntax allows or prohibits general products (two-input convolution
versus the transform); even when allowed we use separate register kinds before and after
the bilinear products.

Definitions are mathematical operation-count semantics, not a model of running Lean code.
E.g. a function on Fin n represents the n cells of a random-access array, not a function
closure at runtime.
-/

namespace PowerSaving


variable {α : Type u} {β : Type v}


namespace Tape









end Tape

namespace RAM



open Ty





namespace Bill







end Bill












end RAM
end PowerSaving

end OAI
end
end

section
section
namespace OAI

namespace PowerSaving
open Finset

variable {α β : Type*}

namespace Tape

theorem ext_look {a b : Tape α} (hlen : a.len = b.len)
    (z : α) (h : ∀ i, i<a.len → a.look i z = b.look i z) : a=b := by
  rcases a with ⟨n,f⟩
  rcases b with ⟨m,g⟩
  change n = m at hlen
  subst m
  congr 1
  funext i
  simpa [Tape.look, i.isLt] using (h i i.isLt)

@[simp] theorem len_tab (n : ℕ) (f : ℕ → α) : (Tape.tab n f).len = n := rfl

theorem look_tab (n : ℕ) (f : ℕ → α) (i z) :
    (tab n f).look i z = if i<n then f i else z := by
  by_cases i<n <;> simp [Tape.look, Tape.tab, *]

@[simp] theorem len_set (v : Tape α) (i x) : (v.set i x).len = v.len := rfl

theorem look_set_ne (v : Tape α) (i j z y) (h : j ≠ i) :
    (v.set i y).look j z = v.look j z := by
  by_cases j<v.len <;> simp [look, set, *]

theorem look_set_eq (v : Tape α) (i z y) (h : i < v.len) :
    (v.set i y).look i z = y := by simp [look, set, h]

@[simp] theorem sow_zero (n : ℕ) (z : α) (f) :
    sow n 0 z f = tab n (fun _ => z) := rfl

@[simp] theorem sow_succ (n k : ℕ) (z : α) f :
    sow n (k+1) z f = (sow n k z f).set (f k).1 (f k).2 := by rfl

@[simp] theorem len_sow (n k : ℕ) (z : α) f : (sow n k z f).len = n := by
  induction k <;> simp_all

theorem sow_look_written {n k i j : ℕ} {z out : α} {f : ℕ → ℕ × α}
    (hin : i<n) (hj : j<k) (hf : (f j).1 = i)
    (hlast : ∀ s, j < s → s<k → (f s).1 ≠ i) :
    (sow n k z f).look i out = (f j).2 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [sow_succ]
    rcases eq_or_ne k j with rfl|hh
    · rw [hf]
      apply look_set_eq
      simpa using hin
    · rw [look_set_ne _ _ _ _ _ (Ne.symm (hlast k (by omega) (by omega)))]
      exact ih (by omega) (fun s h1 h2 => hlast s h1 (by omega))

theorem sow_consecutive (n : ℕ) (z : α) (f : ℕ → α) :
    (sow n n z fun i => (i,f i)) = tab n f := by
  apply ext_look (by simp) z
  intro i hi
  rw [look_tab, ite_eq_left (by simpa using hi)]
  have hil : i < n := by simpa using hi
  exact sow_look_written hil hil rfl (fun s h _ => Nat.ne_of_gt h)

end Tape

namespace RAM

/-- Evaluation guarantee. -/
structure Bill.OK (b : Bill α) (x : α) (w p : ℕ) : Prop where
  result : b.val = x
  time : b.work ≤ w
  bound : b.peak ≤ p
  valid : b.valid

namespace Bill

variable {x : α} {y : β} {w w' p p' z t : ℕ}

theorem OK.mono {b : Bill α} (h : b.OK (x:α) w p) (u : w ≤ w') (v : p ≤ p') :
    b.OK x w' p' := ⟨h.result,h.time.trans u,h.bound.trans v,h.valid⟩

theorem OK.pass {b : Bill α} (h : b.OK (x:α) w p) {f : α → Bill β}
    (g : (f x).OK y w' p) : (b.pass f).OK y (w+w') p := by
  rw [← h.result] at g
  exact ⟨g.result, Nat.add_le_add h.time g.time,
         max_le h.bound g.bound, h.valid,g.valid⟩

theorem OK.pay {b : Bill α} (h : b.OK (x:α) w p) (h' : z ≤ p) :
    (b.pay t z).OK x (w+t) p :=
  ⟨h.result,Nat.add_le_add_right h.time _,max_le h.bound h', h.valid⟩

theorem one_ok (x : α) (p : ℕ) : (one x).OK x 1 p :=
  ⟨rfl,le_rfl,Nat.zero_le _,trivial⟩

theorem word_ok {x p : ℕ} (h : x≤p) : (word x).OK x 1 p :=
  ⟨rfl,le_rfl,h,trivial⟩

theorem steps_ok {v : ℕ → α} {f : ℕ → α → Bill α}
    (W : ℕ → ℕ) (n p : ℕ) (hn : n ≤ p)
    (h : ∀ i, i<n → (f i (v i)).OK (v (i+1)) (W i) p) :
    (steps (v 0) f n).OK (v n) (1+∑ i ∈ range n, (W i+1)) p := by
  induction n with
  | zero => simpa [steps] using one_ok (v 0) p
  | succ n ih =>
    rw [Finset.sum_range_succ, steps]
    have hg := ih (by omega) (fun i hi => h i (by omega))
    have hh := (hg.pass (h n (by omega))).pay (t:=1) hn
    simpa [add_assoc] using hh

theorem sow_ok {v : ℕ → ℕ × α} {f : ℕ → Bill (ℕ × α)}
    (W : ℕ → ℕ) (len n p : ℕ) (z : α) (hl : len ≤ p) (hn : n ≤ p)
    (h : ∀ i, i<n → (f i).OK (v i) (W i) p) :
    (sow len n z f).OK (Tape.sow len n z v)
      ((1+∑ i ∈ range n, (W i+2))+(1+len)) p := by
  unfold sow
  have hs (i) (hi : i<n) :
      ((f i).pass (fun s => one ((Tape.sow len i z v).set s.1 s.2))).OK
          (Tape.sow len (i+1) z v) (W i+1) p := by
    rw [Tape.sow_succ]
    exact (h i hi).pass (one_ok _ _)
  have hh := steps_ok (v:=fun i => Tape.sow len i z v)
    (f:=fun i x => (f i).pass (fun s => one (x.set s.1 s.2)))
    (fun i => W i+1) n p hn hs
  simpa [add_assoc] using hh.pay (t:=1+len) hl

theorem tab_ok {v : ℕ → α} {f : ℕ → Bill α}
    (W : ℕ → ℕ) (len p : ℕ) (z : α) (hl : len ≤ p)
    (h : ∀ i, i<len → (f i).OK (v i) (W i) p) :
    (tab len z f).OK (Tape.tab len v)
      ((1+∑ i ∈ range len, (W i+3))+(1+len)) p := by
  rw [← Tape.sow_consecutive len z]
  unfold tab
  have hs (i) (hi : i<len) :
      ((f i).pass (fun y => one (i,y))).OK (i,v i) (W i+1) p :=
    (h i hi).pass (one_ok _ _)
  simpa [add_assoc] using (sow_ok
    (v:=fun i => (i,v i)) (fun i => W i + 1)
    len len p z hl hl hs)

end Bill
end RAM
end PowerSaving

end OAI
end
end

section
section
namespace OAI

/-! Uniform elementary bound helpers (natural envelopes; later compare to the real bounds). -/
namespace PowerSaving.RAM
open Finset


/-- Pointwise polynomial bound with absolute constants. The bound relevant to word sizes
  will use n as B. Local computations may also have polynomial *work* in a different B. -/
def Small {ι : Type u} (B F : ι → ℕ) : Prop := ∃ d : ℕ, ∀ i, F i ≤ (B i+2)^d

namespace Small
variable {ι : Type u} {κ : Type v} {B C F G : ι → ℕ}

theorem const (B : ι → ℕ) (n : ℕ) : Small B (fun _ => n) := by
  refine ⟨n, fun i => ?_⟩
  have hh : n < 2^n := Nat.lt_two_pow_self
  exact hh.le.trans (Nat.pow_le_pow_left (by omega) _)

theorem self (B : ι → ℕ) : Small B B := ⟨1, by simp⟩

theorem reindex (h : Small B F) (f : κ → ι) : Small (fun j => B (f j)) (fun j => F (f j)) :=
  let ⟨d, hd⟩ := h
  ⟨d, fun j => hd (f j)⟩

theorem mono (h : Small B F) (hh : ∀ i, G i ≤ F i) : Small B G :=
  let ⟨d, hd⟩ := h
  ⟨d, fun i => (hh i).trans (hd i)⟩

theorem mul (h : Small B F) (g : Small B G) : Small B (fun i => F i * G i) := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨e,he⟩ := g
  exact ⟨d+e, fun i => by simpa [pow_add] using Nat.mul_le_mul (hd i) (he i)⟩

theorem pow_mono_degree (b : ℕ) {d e : ℕ} (h : d ≤ e) :
    (b+2)^d ≤ (b+2)^e :=
  Nat.pow_le_pow_right (by omega) h

theorem add (h : Small B F) (g : Small B G) : Small B (fun i => F i + G i) := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨e,he⟩ := g
  refine ⟨d+e+1, fun i => ?_⟩
  have a := (hd i).trans (pow_mono_degree _ (Nat.le_add_right d e))
  have b := (he i).trans (pow_mono_degree _ (Nat.le_add_left e d))
  rw [pow_succ]
  calc
    F i + G i ≤ ((B i+2)^(d+e))*2 := by omega
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

theorem max (h : Small B F) (g : Small B G) :
    Small B (fun i => Max.max (F i) (G i)) :=
  (h.add g).mono (fun i => by omega)

theorem pow (h : Small B F) (n : ℕ) : Small B (fun i => (F i)^n) := by
  induction n with
  | zero => simpa using Small.const B 1
  | succ n ih => simpa [pow_succ] using ih.mul h

theorem trans (h : Small B F) (g : Small C B) : Small C F := by
  obtain ⟨d,hd⟩ := h
  exact ((g.add (Small.const C 2)).pow d).mono hd

end Small

/-- Least data needed for a "big-O with +1" natural work budget convenience. -/
def Dom {ι : Type u} (W F : ι → ℕ) : Prop :=
  ∃ C : ℕ, ∀ i, F i+1 ≤ C*(W i+1)

namespace Dom
variable {ι : Type u} {W F G : ι → ℕ}

theorem of_le (h : ∀ i, F i ≤ W i) : Dom W F :=
  ⟨1, fun i => by simpa using Nat.add_le_add_right (h i) 1⟩

theorem self (W : ι → ℕ) : Dom W W := of_le (fun _ => le_rfl)

theorem const (W : ι → ℕ) (n : ℕ) : Dom W (fun _ => n) := by
  refine ⟨n+1, ?_⟩
  intro i
  simp [mul_add]

theorem add (a : Dom W F) (b : Dom W G) : Dom W (fun i => F i + G i) := by
  obtain ⟨d,hd⟩ := a
  obtain ⟨e,he⟩ := b
  refine ⟨d+e, fun i => ?_⟩
  specialize hd i
  specialize he i
  dsimp
  rw [add_mul]
  omega

theorem trans (a : Dom W F) (b : Dom F G) : Dom W G := by
  obtain ⟨d,hd⟩ := a
  obtain ⟨e,he⟩ := b
  exact ⟨e*d, fun i => (he i).trans (by simpa [mul_assoc] using Nat.mul_le_mul_left e (hd i))⟩

end Dom
end PowerSaving.RAM

end OAI
end
end

section
section
namespace OAI

/-! Compositional proofs of operation/word bounds. -/
namespace PowerSaving.RAM
open Ty Finset


/-- Parameters for one uniform open code guarantee. When doing recursion proofs the
  index i can range over arbitrary environments including call bounds. -/
structure Bank (r : Port) (ι : Type U) where
  B : ι → ℕ
  ext : ι → ℕ             -- additional bound allowed on words of external calls
  use : ι → Handler r

variable {ι : Type U} {r : Port}

def Bank.cap (b : Bank r ι) (d : ℕ) (i : ι) : ℕ :=
  max ((b.B i+2)^d) (b.ext i)

theorem Bank.cm (b : Bank r ι) {d e} (h : d ≤ e) (i : ι) : b.cap d i ≤ b.cap e i :=
  max_le_max (Small.pow_mono_degree _ h) le_rfl

def Bank.closed {ι : Type U} (B : ι → ℕ) : Bank none ι := ⟨B, fun _ => 0, fun _ => ()⟩

def Bank.comap {ι : Type U} {κ : Type V} (b : Bank r ι) (f : κ → ι) : Bank r κ :=
  ⟨fun i => b.B (f i), fun i => b.ext (f i), fun i => b.use (f i)⟩

/-- The charge Z is additive work allowed (used in body proofs for calls).
  Unlike the budget W it does not get an implicit constant multiplier. -/
def Able {r} {ι : Type U} (m : Bool) (b : Bank r ι) (s t)
    (x : ι → T s) (y : ι → T t) (W Z : ι → ℕ) : Prop :=
  ∃ (f : Code m r s t) (C d : ℕ), ∀ i,
    (f.run (b.use i) (x i)).OK (y i) (C*(W i+1)+Z i) (b.cap d i)

/-- Ordinary closed computation guarantee. -/
abbrev Can {ι : Type U} (m : Bool) (B : ι → ℕ) (s t)
    (x : ι → T s) (y : ι → T t) (W : ι → ℕ) : Prop :=
  Able m (Bank.closed B) s t x y W (fun _ => 0)

namespace Able
variable {ι : Type U} {κ : Type V}
  {m : Bool} {r : Port} {b : Bank r ι} {s t u : Ty}
  {x : ι → T s} {y : ι → T t} {z : ι → T u}
  {W Z W' Z' : ι → ℕ}

theorem reindex (h : Able m b s t x y W Z) (f : κ → ι) :
    Able m (b.comap f) s t (fun i => x (f i)) (fun i => y (f i))
      (fun i => W (f i)) (fun i => Z (f i)) :=
  let ⟨pr,d,e,hp⟩ := h
  ⟨pr,d,e,fun i => hp (f i)⟩

theorem cong (h : Able m b s t x y W Z) {x' y'} (hx : ∀ i, x i = x' i)
    (hy : ∀ i, y i = y' i) : Able m b s t x' y' W Z := by
  rwa [funext hx, funext hy] at h

theorem weaken (h : Able m b s t x y W Z) (hW : Dom W' W)
    (hZ : ∀ i, Z i ≤ Z' i) : Able m b s t x y W' Z' := by
  obtain ⟨f,C,d,h⟩ := h
  obtain ⟨D,hW⟩ := hW
  exact ⟨f,C*D,d, fun i => (h i).mono
    (Nat.add_le_add (by simpa [mul_assoc] using Nat.mul_le_mul_left C (hW i)) (hZ i)) le_rfl⟩

theorem mono (h : Able m b s t x y W Z) (hW : ∀ i, W i ≤ W' i)
    (hZ : ∀ i, Z i ≤ Z' i) : Able m b s t x y W' Z' :=
  h.weaken (Dom.of_le hW) hZ

/-- Change word budget. -/
theorem rebank {b' : Bank r ι} (h : Able m b s t x y W Z)
    (hB : Small b'.B b.B) (hH : ∀ i, b.ext i ≤ b'.ext i) (hU : b.use = b'.use) :
    Able m b' s t x y W Z := by
  obtain ⟨f,C,d,h⟩ := h
  obtain ⟨e,he⟩ := (hB.add (Small.const _ 2)).pow d
  refine ⟨f,C,e,fun i => ?_⟩
  rw [← hU]
  exact (h i).mono le_rfl (max_le_max (he i) (hH i))

private theorem combine_time (C D w v y z : ℕ) :
    (C*(w+1)+y)+(D*(v+1)+z)+1 ≤ (C+D+1)*(w+v+1)+(y+z) := by
  simp only [mul_add, add_mul, one_mul, mul_one]
  omega

theorem comp (h : Able m b s t x y W Z) (g : Able m b t u y z W' Z') :
    Able m b s u x z (fun i => W i + W' i) (fun i => Z i + Z' i) := by
  obtain ⟨f,C,d,hf⟩ := h
  obtain ⟨j,D,e,hj⟩ := g
  refine ⟨.comp f j, C+D+1, max d e, fun i => ?_⟩
  rw [Code.run]
  have h := (hf i).mono le_rfl (b.cm (le_max_left d e) i)
  have g := (hj i).mono le_rfl (b.cm (le_max_right d e) i)
  exact ((h.pass g).pay (Nat.zero_le _)).mono (combine_time _ _ _ _ _ _) le_rfl

theorem comp_keep (h : Able m b s t x y W Z) (g : Able m b t u y z W Z') :
    Able m b s u x z W (fun i => Z i + Z' i) :=
  (h.comp g).weaken ((Dom.self W).add (Dom.self W)) (fun _ => le_rfl)

theorem fork (h : Able m b s t x y W Z) (g : Able m b s u x z W' Z') :
    Able m b s (p t u) x (fun i => (y i,z i)) (fun i => W i+W' i) (fun i => Z i+Z' i) := by
  obtain ⟨f,C,d,hf⟩ := h
  obtain ⟨j,D,e,hj⟩ := g
  refine ⟨.fork f j, C+D+1, max d e, fun i => ?_⟩
  rw [Code.run]
  have h := (hf i).mono le_rfl (b.cm (le_max_left d e) i)
  have g := (hj i).mono le_rfl (b.cm (le_max_right d e) i)
  refine (h.pass (g.pass (Bill.one_ok (y i,z i) _))).mono ?_ le_rfl
  simpa [add_assoc] using combine_time C D (W i) (W' i) (Z i) (Z' i)

theorem fork_keep (h : Able m b s t x y W Z) (g : Able m b s u x z W Z') :
    Able m b s (p t u) x (fun i => (y i,z i)) W (fun i => Z i+Z' i) :=
  (h.fork g).weaken ((Dom.self W).add (Dom.self W)) (fun _ => le_rfl)

theorem use_call {b : Bank (some (s,t)) ι}
    (h : ∀ i, (b.use i (x i)).OK (y i) (Z i) (b.ext i)) :
    Able m b s t x y (fun _ => 0) Z := by
  refine ⟨.call,1,1, fun i => ?_⟩
  rw [Code.run]
  exact ((h i).pay (Nat.zero_le _)).mono (by simp [add_comm]) (le_max_right _ _)

/-- Bring in a closed program; charges its work normally. -/
theorem of_can (h : Can m b.B s t x y W) :
    Able m b s t x y W (fun _ => 0) := by
  obtain ⟨f,C,d,h⟩ := h
  refine ⟨.importClosed f,C+1,d,fun i => ?_⟩
  rw [Code.run]
  refine ((h i).pay (Nat.zero_le _)).mono ?_ ?_
  · dsimp
    rw [add_mul]
    omega
  · exact max_le_max le_rfl (Nat.zero_le _)

/-- One primitive, with whatever polynomial word bound its result takes. -/
theorem atom_small (f : Atom m s t) {P : ι → ℕ} (hP : Small b.B P)
    (h : ∀ i, (f.run (x i)).OK (y i) 1 (P i)) :
    Able m b s t x y W Z := by
  obtain ⟨d,hd⟩ := hP
  refine ⟨.atom f,1,d,fun i => ?_⟩
  rw [Code.run]
  exact (h i).mono (by omega) ((hd i).trans (le_max_left _ _))

theorem atom_one (f : Atom m s t) (h : ∀ i, f.run (x i) = Bill.one (y i)) :
    Able m b s t x y W Z :=
  atom_small f (Small.const b.B 0) (fun i => by rw [h]; apply Bill.one_ok)

theorem id : Able m b s s x x W Z :=
  atom_one .id (fun _ => rfl)

theorem first {v : ι → T (p s t)} : Able m b (p s t) s v (fun i => (v i).1) W Z :=
  atom_one .fst (fun _ => rfl)

theorem second {v : ι → T (p s t)} : Able m b (p s t) t v (fun i => (v i).2) W Z :=
  atom_one .snd (fun _ => rfl)

theorem fst {v : ι → T (p t u)} (h : Able m b s (p t u) x v W Z) :
    Able m b s t x (fun i => (v i).1) W Z :=
  h.comp_keep (first (Z:=fun _ => 0))

theorem snd {v : ι → T (p t u)} (h : Able m b s (p t u) x v W Z) :
    Able m b s u x (fun i => (v i).2) W Z :=
  h.comp_keep (second (Z:=fun _ => 0))

/-- let-bind an expression, retaining environment. -/
theorem save (h : Able m b s t x y W Z)
    (g : Able m b (p s t) u (fun i => (x i,y i)) z W' Z') :
    Able m b s u x z (fun i => W i + W' i) (fun i => Z i + Z' i) := by
  have hh := id (m:=m) (W:=W) (Z:=fun _ => 0) |>.fork_keep h
  simpa using hh.comp g

theorem save_keep (h : Able m b s t x y W Z)
    (g : Able m b (p s t) u (fun i => (x i,y i)) z W Z') :
    Able m b s u x z W (fun i => Z i + Z' i) :=
  (h.save g).weaken ((Dom.self W).add (Dom.self W)) (fun _ => le_rfl)

end Able
end PowerSaving.RAM

end OAI
end
end

section
section
namespace OAI

namespace PowerSaving.RAM
open Ty Finset


/-- Parameters on which a loop body must be uniform. -/
structure During {ι : Type U} (n : ι → ℕ) where
  i : ι
  j : ℕ
  hj : j < n i

namespace Able
variable {ι : Type U}
  {m : Bool} {r : Port} {b : Bank r ι} {s t : Ty}
  {x : ι → T s} {y : ι → T t}
  {W Z W' Z' Wl Zl n : ι → ℕ} {Wb Zb : ι → ℕ → ℕ}

private theorem sum_time (C n d : ℕ) (P Q : ℕ → ℕ) :
    ∑ j ∈ range n, (C*(P j+1)+Q j+d)
      = C*(∑ j ∈ range n, P j) + (∑ j ∈ range n, Q j) + C*n + d*n := by
  induction n with
  | zero => simp
  | succ n ih => simp only [sum_range_succ, ih] <;> ring

theorem loop {v : ι → ℕ → T t}
    (h : Able m b s w x n W Z)
    (hi : Able m b s t x (fun i => v i 0) W' Z')
    (hs : Able m (b.comap (During.i (n:=n))) (p s (p w t)) t
      (fun d => (x d.i,(d.j,v d.i d.j))) (fun d => v d.i (d.j+1))
      (fun d => Wb d.i d.j) (fun d => Zb d.i d.j))
    (hc : Small b.B n) :
    Able m b s t x (fun i => v i (n i))
      (fun i => W i + W' i + n i + ∑ j ∈ range (n i), Wb i j)
      (fun i => Z i + Z' i + ∑ j ∈ range (n i), Zb i j) := by
  obtain ⟨l,A,da,ha⟩ := h
  obtain ⟨q,L,dl,hl⟩ := hi
  obtain ⟨f,F,df,hf⟩ := hs
  obtain ⟨e,he⟩ := hc
  let d := da+dl+df+e
  refine ⟨.loop l q f,A+L+F+10,d,fun i => ?_⟩
  have ga := (ha i).mono le_rfl (b.cm (show da≤d by dsimp [d]; omega) i)
  have gl := (hl i).mono le_rfl (b.cm (show dl≤d by dsimp [d]; omega) i)
  let g := fun j z => f.run (b.use i) (x i,(j,z))
  let Y := fun j => F*(Wb i j+1)+Zb i j
  have hh (j) (hj : j<n i) : (g j (v i j)).OK (v i (j+1)) (Y j) (b.cap d i) :=
    (hf ⟨i,j,hj⟩).mono le_rfl (b.cm (show df≤d by dsimp [d]; omega) i)
  have hlen : n i ≤ b.cap d i :=
    (he i).trans ((le_max_left _ _).trans
      (b.cm (show e≤d by dsimp [d]; omega) i))
  rw [Code.run]
  have H := ga.pass (f:=fun k : ℕ => (q.run (b.use i) (x i)).pass
    (fun v0 => Bill.steps v0 g k)) (gl.pass (f:=fun v0 => Bill.steps v0 g (n i)) (Bill.steps_ok (f:=g) (v:=v i)
    Y (n i) _ hlen hh))
  refine (H.pay (Nat.zero_le _)).mono ?_ le_rfl
  change _ + ((L*(_+1)+_) + (1+∑ j ∈ range (n i), (F*(Wb i j+1)+Zb i j+1))) + 1 ≤ _
  rw [sum_time]
  simp only [mul_add, add_mul, mul_one]
  omega

theorem tab {v : ι → ℕ → T t}
    (h : Able m b s w x n W Z)
    (hs : Able m (b.comap (During.i (n:=n))) (p s w) t
      (fun d => (x d.i,d.j)) (fun d => v d.i d.j)
      (fun d => Wb d.i d.j) (fun d => Zb d.i d.j))
    (hc : Small b.B n) :
    Able m b s (a t) x (fun i => Tape.tab (n i) (v i))
      (fun i => W i + n i + ∑ j ∈ range (n i), Wb i j)
      (fun i => Z i + ∑ j ∈ range (n i), Zb i j) := by
  obtain ⟨l,A,da,ha⟩ := h
  obtain ⟨f,F,df,hf⟩ := hs
  obtain ⟨e,he⟩ := hc
  let d := da+df+e
  refine ⟨.tab l f,A+F+10,d,fun i => ?_⟩
  have ga := (ha i).mono le_rfl (b.cm (show da≤d by dsimp [d]; omega) i)
  let g := fun j => f.run (b.use i) (x i,j)
  let Y := fun j => F*(Wb i j+1)+Zb i j
  have hh (j) (hj : j<n i) : (g j).OK (v i j) (Y j) (b.cap d i) :=
    (hf ⟨i,j,hj⟩).mono le_rfl (b.cm (show df≤d by dsimp [d]; omega) i)
  have hlen : n i ≤ b.cap d i :=
    (he i).trans ((le_max_left _ _).trans
      (b.cm (show e≤d by dsimp [d]; omega) i))
  rw [Code.run]
  have H := ga.pass (f:=fun k : ℕ => Bill.tab k t.blank g) (Bill.tab_ok (f:=g) (v:=v i) Y (n i) _ t.blank hlen hh)
  refine (H.pay (Nat.zero_le _)).mono ?_ le_rfl
  change _ + ((1 + ∑ j ∈ range (n i), (F*(Wb i j+1)+Zb i j+3))+(1+n i)) + 1 ≤ _
  rw [sum_time]
  simp only [mul_add, add_mul, mul_one]
  omega

theorem sow {v : ι → ℕ → ℕ × T t} {len : ι → ℕ}
    (hx : Able m b s w x len Wl Zl)
    (h : Able m b s w x n W Z)
    (hs : Able m (b.comap (During.i (n:=n))) (p s w) (p w t)
      (fun d => (x d.i,d.j)) (fun d => v d.i d.j)
      (fun d => Wb d.i d.j) (fun d => Zb d.i d.j))
    (hg : Small b.B len) (hc : Small b.B n) :
    Able m b s (a t) x (fun i => Tape.sow (len i) (n i) t.blank (v i))
      (fun i => Wl i + W i + len i + n i + ∑ j ∈ range (n i), Wb i j)
      (fun i => Zl i + Z i + ∑ j ∈ range (n i), Zb i j) := by
  obtain ⟨l,A,da,ha⟩ := hx
  obtain ⟨q,L,dl,hl⟩ := h
  obtain ⟨f,F,df,hf⟩ := hs
  obtain ⟨e1,h1⟩ := hg
  obtain ⟨e,he⟩ := hc
  let d := da+dl+df+e+e1
  refine ⟨.sow l q f,A+L+F+10,d,fun i => ?_⟩
  have ga := (ha i).mono le_rfl (b.cm (show da≤d by dsimp [d]; omega) i)
  have gl := (hl i).mono le_rfl (b.cm (show dl≤d by dsimp [d]; omega) i)
  let g := fun j => f.run (b.use i) (x i,j)
  let Y := fun j => F*(Wb i j+1)+Zb i j
  have hh (j) (hj : j<n i) : (g j).OK (v i j) (Y j) (b.cap d i) :=
    (hf ⟨i,j,hj⟩).mono le_rfl (b.cm (show df≤d by dsimp [d]; omega) i)
  have hlen : len i ≤ b.cap d i :=
    (h1 i).trans ((le_max_left _ _).trans
      (b.cm (show e1≤d by dsimp [d]; omega) i))
  have hcount : n i ≤ b.cap d i :=
    (he i).trans ((le_max_left _ _).trans
      (b.cm (show e≤d by dsimp [d]; omega) i))
  rw [Code.run]
  have H := ga.pass (f:=fun l : ℕ => (q.run (b.use i) (x i)).pass
    (fun k => Bill.sow l k t.blank g)) (gl.pass
    (f:=fun k => Bill.sow (len i) k t.blank g) (Bill.sow_ok (f:=g) (v:=v i)
    Y (len i) (n i) _ t.blank hlen hcount hh))
  refine (H.pay (Nat.zero_le _)).mono ?_ le_rfl
  change _ + ((L*(_+1)+_) + ((1+∑ j ∈ range (n i), (F*(Wb i j+1)+Zb i j+2))+(1+len i)))+1 ≤ _
  rw [sum_time]
  simp only [mul_add, add_mul, mul_one]
  omega

/-- Only require the guarantee on the active branch. Budget/charge functions of i can
  also depend on the branch. -/
theorem ifz
    (hx : Able m b s w x n W' Z')
    (hz : Able m (b.comap (fun i : {i // n i = 0} => i.val)) s t
      (fun i => x i.val) (fun i => y i.val) (fun i => W i.val) (fun i => Z i.val))
    (hn : Able m (b.comap (fun i : {i // n i ≠ 0} => i.val)) s t
      (fun i => x i.val) (fun i => y i.val) (fun i => W i.val) (fun i => Z i.val)) :
    Able m b s t x y (fun i => W' i+W i) (fun i => Z' i+Z i) := by
  obtain ⟨q,A,da,ha⟩ := hx
  obtain ⟨f,C,dc,hc⟩ := hz
  obtain ⟨g,D,dd,hd⟩ := hn
  let d := da+dc+dd
  refine ⟨.ifz q f g, A+C+D+1, d, fun i => ?_⟩
  have hh :
      (if n i = 0 then f.run (b.use i) (x i) else g.run (b.use i) (x i)).OK
        (y i) ((C+D)*(W i+1)+Z i) (b.cap d i) := by
    split
    next h =>
      refine (hc ⟨i,h⟩).mono ?_ (b.cm (show dc≤d by dsimp [d]; omega) i)
      simp only [add_mul]
      omega
    next h =>
      refine (hd ⟨i,h⟩).mono ?_ (b.cm (show dd≤d by dsimp [d]; omega) i)
      simp only [add_mul]
      omega
  have hq := (ha i).mono le_rfl (b.cm (show da≤d by dsimp [d]; omega) i)
  rw [Code.run]
  have H := hq.pass (f:=fun j : ℕ => if j=0 then _ else _) hh
  refine (H.pay (Nat.zero_le _)).mono ?_ le_rfl
  simp only [add_mul, mul_add, mul_one, one_mul]
  omega

end Able
end PowerSaving.RAM

end OAI
end
end

section
section
namespace OAI

namespace PowerSaving.RAM
open Ty Finset


namespace Can
variable {ι : Type U} {κ : Type V}
  {m : Bool} {s t u : Ty}
  {B B' W W' W'' : ι → ℕ}
  {x : ι → T s} {y : ι → T t} {z : ι → T u}

theorem unfold_bound (h : Can m B s t x y W) :
    ∃ (f : Prog m s t) (C d : ℕ), ∀ i,
      (run f (x i)).OK (y i) (C*(W i+1)) ((B i+2)^d) := by
  obtain ⟨f,C,d,h⟩ := h
  refine ⟨f,C,d,fun i => ?_⟩
  simpa [Bank.cap,Bank.closed] using h i

theorem reindex (h : Can m B s t x y W) (f : κ → ι) :
    Can m (fun j => B (f j)) s t (fun j => x (f j)) (fun j => y (f j))
      (fun j => W (f j)) :=
  Able.reindex h f

theorem cong (h : Can m B s t x y W) {x' y'} (hx : ∀ i, x i = x' i)
    (hy : ∀ i, y i = y' i) : Can m B s t x' y' W :=
  Able.cong h hx hy

theorem weaken (h : Can m B s t x y W) (h' : Dom W' W) :
    Can m B s t x y W' :=
  Able.weaken h h' (fun _ => le_rfl)

theorem mono (h : Can m B s t x y W) (h' : ∀ i, W i ≤ W' i) :
    Can m B s t x y W' :=
  h.weaken (Dom.of_le h')

theorem ambient (h : Can m B s t x y W) (h' : Small B' B) :
    Can m B' s t x y W :=
  Able.rebank h h' (fun _ => le_rfl) rfl

theorem pipe (h : Can m B s t x y W) (g : Can m B t u y z W') :
    Can m B s u x z (fun i => W i+ W' i) :=
  Able.comp h g

theorem then_do (h : Can m B s t x y W) (g : Can m B t u y z W) :
    Can m B s u x z W :=
  Able.comp_keep h g

theorem fork (h : Can m B s t x y W) (g : Can m B s u x z W') :
    Can m B s (p t u) x (fun i => (y i,z i)) (fun i => W i+W' i) :=
  Able.fork h g

theorem pair (h : Can m B s t x y W) (g : Can m B s u x z W) :
    Can m B s (p t u) x (fun i => (y i,z i)) W :=
  Able.fork_keep h g

theorem save (h : Can m B s t x y W) (g : Can m B (p s t) u (fun i => (x i,y i)) z W') :
    Can m B s u x z (fun i => W i+ W' i) :=
  Able.save h g

theorem bind (h : Can m B s t x y W) (g : Can m B (p s t) u (fun i => (x i,y i)) z W) :
    Can m B s u x z W :=
  Able.save_keep h g

theorem id : Can m B s s x x W := Able.id

theorem first {v : ι → T (p s t)} : Can m B (p s t) s v (fun i => (v i).1) W :=
  Able.first

theorem second {v : ι → T (p s t)} : Can m B (p s t) t v (fun i => (v i).2) W :=
  Able.second

theorem fst {v : ι → T (p t u)} (h : Can m B s (p t u) x v W) :
    Can m B s t x (fun i => (v i).1) W := Able.fst h

theorem snd {v : ι → T (p t u)} (h : Can m B s (p t u) x v W) :
    Can m B s u x (fun i => (v i).2) W := Able.snd h

theorem wc (n : ℕ) : Can m B s w x (fun _ => n) W := by
  apply Able.atom_small (.lit n) (Small.const _ n)
  intro i; rw [Atom.run]; apply Bill.word_ok le_rfl

theorem zero {cl} : Can m B s (c cl) x (fun _ => 0) W :=
  Able.atom_one (.cz _) (fun _ => rfl)

theorem one : Can m B s sc x (fun _ => 1) W :=
  Able.atom_one .cone (fun _ => rfl)

variable {cl : Paint} {f g : ι → ℂ}

theorem add (h : Can m B s (c cl) x f W) (k : Can m B s (c cl) x g W) :
    Can m B s (c cl) x (fun i => f i + g i) W :=
  (h.pair k).then_do (Able.atom_one (.add _) (fun _ => rfl))

theorem sub (h : Can m B s (c cl) x f W) (k : Can m B s (c cl) x g W) :
    Can m B s (c cl) x (fun i => f i - g i) W :=
  (h.pair k).then_do (Able.atom_one (.sub _) (fun _ => rfl))

theorem mul (h : Can m B s sc x f W) (k : Can m B s (c cl) x g W) :
    Can m B s (c cl) x (fun i => f i * g i) W :=
  (h.pair k).then_do (Able.atom_one (.scale _) (fun _ => rfl))

theorem cross (h : Can true B s (c .left) x f W)
    (k : Can true B s (c .right) x g W) :
    Can true B s (c .both) x (fun i => f i * g i) W :=
  (h.pair k).then_do (Able.atom_one (.cross rfl) (fun _ => rfl))

theorem inv (h : Can m B s sc x f W) (k : ∀ i, f i ≠ 0) :
    Can m B s sc x (fun i => (f i)⁻¹) W :=
  h.then_do (Able.atom_small .inv (Small.const _ 0)
    (fun i => ⟨rfl,le_rfl,le_rfl,k i⟩))

variable {n q : ι → ℕ} {v : ι → Tape (T t)}

theorem look (h : Can m B s (a t) x v W) (k : Can m B s w x n W) :
    Can m B s t x (fun i => (v i).look (n i) t.blank) W :=
  (h.pair k).then_do (Able.atom_one .look (fun _ => rfl))

theorem len (h : Can m B s (a t) x v W) (k : Small B fun i => (v i).len) :
    Can m B s w x (fun i => (v i).len) W := by
  apply h.then_do (Able.atom_small .len k _)
  intro; exact Bill.word_ok le_rfl

theorem nop (h : Can m B s w x n W) (k : Can m B s w x q W)
    (op : NOp) {r : ι → ℕ}
    (hr : ∀ i, op.run (n i,q i) = Bill.word (r i)) (hb : Small B r) :
    Can m B s w x r W := by
  apply (h.pair k).then_do (Able.atom_small (.int op) hb _)
  intro i
  rw [Atom.run]
  change (op.run (n i,q i)).OK _ 1 _
  rw [hr]
  exact Bill.word_ok le_rfl


theorem wadd (h : Can m B s w x n W) (k : Can m B s w x q W)
    (hb : Small B (fun i => n i + q i)) :
    Can m B s w x (fun i => n i + q i) W :=
  h.nop k .add (fun _ => rfl) hb

theorem wsub (h : Can m B s w x n W) (k : Can m B s w x q W)
    (hb : Small B (fun i => n i - q i)) :
    Can m B s w x (fun i => n i - q i) W :=
  h.nop k .sub (fun _ => rfl) hb

theorem wmul (h : Can m B s w x n W) (k : Can m B s w x q W)
    (hb : Small B (fun i => n i * q i)) :
    Can m B s w x (fun i => n i * q i) W :=
  h.nop k .mul (fun _ => rfl) hb

theorem wdiv (h : Can m B s w x n W) (k : Can m B s w x q W)
    (hb : Small B (fun i => n i / q i)) :
    Can m B s w x (fun i => n i / q i) W :=
  h.nop k .div (fun _ => rfl) hb

theorem wmod (h : Can m B s w x n W) (k : Can m B s w x q W)
    (hb : Small B (fun i => n i % q i)) :
    Can m B s w x (fun i => n i % q i) W :=
  h.nop k .mod (fun _ => rfl) hb

theorem wlt (h : Can m B s w x n W) (k : Can m B s w x q W) :
    Can m B s w x (fun i => if n i < q i then 1 else 0) W :=
  h.nop k .lt (fun _ => rfl) ((Small.const B 1).mono (fun i => by split <;> omega))

theorem testz (h : Can m B s w x n W)
    (g : Can m (fun i : {i // n i = 0} => B i.val) s t
      (fun i => x i.val) (fun i => y i.val) (fun i => W i.val))
    (j : Can m (fun i : {i // n i ≠ 0} => B i.val) s t
      (fun i => x i.val) (fun i => y i.val) (fun i => W i.val)) :
    Can m B s t x y W := by
  have H : Can m B s t x y (fun i => W i+W i) :=
    Able.ifz (b:=Bank.closed B) (Z:=fun _ => 0) h g j
  exact H.weaken ((Dom.self W).add (Dom.self W))

variable {uB : ι → ℕ → ℕ}

theorem loop {v : ι → ℕ → T t}
    (h : Can m B s w x n W)
    (hi : Can m B s t x (fun i => v i 0) W')
    (hs : Can m (fun d : During n => B d.i) (p s (p w t)) t
      (fun d => (x d.i,d.j,v d.i d.j)) (fun d => v d.i (d.j+1)) (fun d => uB d.i d.j))
    (hc : Small B n) :
    Can m B s t x (fun i => v i (n i))
      (fun i => W i + W' i + n i + ∑ j ∈ range (n i), uB i j) := by
  have H := Able.loop (b:=Bank.closed B) (v:=v) (Wb:=uB) (Zb:=fun _ _ => 0) h hi hs hc
  simpa [Can] using H

theorem tab {v : ι → ℕ → T t}
    (h : Can m B s w x n W)
    (hs : Can m (fun d : During n => B d.i) (p s w) t
      (fun d => (x d.i,d.j)) (fun d => v d.i d.j) (fun d => uB d.i d.j))
    (hc : Small B n) :
    Can m B s (a t) x (fun i => Tape.tab (n i) (v i))
      (fun i => W i + n i + ∑ j ∈ range (n i), uB i j) := by
  have H := Able.tab (b:=Bank.closed B) (v:=v) (Wb:=uB) (Zb:=fun _ _ => 0) h hs hc
  simpa [Can] using H

theorem sow {v : ι → ℕ → ℕ × T t}
    (hl : Can m B s w x q W')
    (h : Can m B s w x n W)
    (hs : Can m (fun d : During n => B d.i) (p s w) (p w t)
      (fun d => (x d.i,d.j)) (fun d => v d.i d.j) (fun d => uB d.i d.j))
    (hg : Small B q) (hc : Small B n) :
    Can m B s (a t) x (fun i => Tape.sow (q i) (n i) t.blank (v i))
      (fun i => W' i + W i + q i + n i + ∑ j ∈ range (n i), uB i j) := by
  have H := Able.sow (b:=Bank.closed B) (v:=v) (Wb:=uB) (Zb:=fun _ _ => 0) hl h hs hg hc
  simpa [Can] using H

end Can
end PowerSaving.RAM

end OAI
end
end

section
section
namespace OAI

namespace PowerSaving.RAM
open Ty Finset


/-- One algorithm; time is polynomial in (S+2), integer bounds polynomial in (B+2). Often
  S polylogarithmic in B. -/
def PolyCan {ι : Type U} (m : Bool) (B S : ι → ℕ) (s t) (x : ι → T s) (y : ι → T t) : Prop :=
  ∃ d : ℕ, Can m B s t x y (fun i => (S i+2)^d)

namespace PolyCan
variable {ι : Type U} {κ : Type V}
  {m : Bool} {s t u : Ty}
  {B S B' S' W : ι → ℕ}
  {x : ι → T s} {y : ι → T t} {z : ι → T u}

theorem of_can (h : Can m B s t x y W) (g : Small S W) :
    PolyCan m B S s t x y :=
  let ⟨d,hd⟩ := g
  ⟨d,h.mono hd⟩

theorem cong (h : PolyCan m B S s t x y) {x' y'} (hx : ∀ i, x i = x' i)
    (hy : ∀ i, y i = y' i) : PolyCan m B S s t x' y' :=
  let ⟨d, hd⟩ := h
  ⟨d,hd.cong hx hy⟩

theorem reindex (h : PolyCan m B S s t x y) (f : κ → ι) :
    PolyCan m (fun j => B (f j)) (fun j => S (f j)) s t (fun j => x (f j)) (fun j => y (f j)) :=
  let ⟨d,hd⟩ := h
  ⟨d,hd.reindex f⟩

theorem poly_power (S : ι → ℕ) (d : ℕ) : Small S (fun i => (S i+2)^d) :=
  ⟨d,fun _ => le_rfl⟩

theorem weaken (h : PolyCan m B S s t x y) (a : Small B' B) (b : Small S' S) :
    PolyCan m B' S' s t x y :=
  let ⟨d,hd⟩ := h
  of_can (hd.ambient a) ((poly_power S d).trans b)

theorem pipe (h : PolyCan m B S s t x y) (g : PolyCan m B S t u y z) :
    PolyCan m B S s u x z :=
  let ⟨d,hd⟩ := h
  let ⟨e,he⟩ := g
  of_can (hd.pipe he) ((poly_power S d).add (poly_power S e))

theorem pair (h : PolyCan m B S s t x y) (g : PolyCan m B S s u x z) :
    PolyCan m B S s (p t u) x (fun i => (y i,z i)) :=
  let ⟨d,hd⟩ := h
  let ⟨e,he⟩ := g
  of_can (hd.fork he) ((poly_power S d).add (poly_power S e))

theorem bind (h : PolyCan m B S s t x y)
    (g : PolyCan m B S (p s t) u (fun i => (x i,y i)) z) :
    PolyCan m B S s u x z :=
  let ⟨d,hd⟩ := h
  let ⟨e,he⟩ := g
  of_can (hd.save he) ((poly_power S d).add (poly_power S e))

theorem id : PolyCan m B S s s x x :=
  ⟨1,Can.id⟩

theorem fst {v : ι → T (p t u)} (h : PolyCan m B S s (p t u) x v) :
    PolyCan m B S s t x (fun i => (v i).1) :=
  let ⟨d,hd⟩ := h
  ⟨d,hd.fst⟩

theorem snd {v : ι → T (p t u)} (h : PolyCan m B S s (p t u) x v) :
    PolyCan m B S s u x (fun i => (v i).2) :=
  let ⟨d,hd⟩ := h
  ⟨d,hd.snd⟩

theorem first {x : ι → T (p t u)} : PolyCan m B S (p t u) t x (fun i => (x i).1) :=
  id.fst

theorem second {x : ι → T (p t u)} : PolyCan m B S (p t u) u x (fun i => (x i).2) :=
  id.snd

theorem wc (n : ℕ) : PolyCan m B S s w x (fun _ => n) := ⟨1,Can.wc _⟩

theorem zero {cl} : PolyCan m B S s (c cl) x (fun _ => 0) := ⟨1,Can.zero⟩

theorem one : PolyCan m B S s sc x (fun _ => 1) := ⟨1,Can.one⟩

variable {cl : Paint} {f g : ι → ℂ}

theorem add (h : PolyCan m B S s (c cl) x f)
    (k : PolyCan m B S s (c cl) x g) :
    PolyCan m B S s (c cl) x (fun i => f i + g i) :=
  (h.pair k).pipe ⟨1,Can.add Can.first Can.second⟩

theorem sub (h : PolyCan m B S s (c cl) x f)
    (k : PolyCan m B S s (c cl) x g) :
    PolyCan m B S s (c cl) x (fun i => f i - g i) :=
  (h.pair k).pipe ⟨1,Can.sub Can.first Can.second⟩

theorem mul (h : PolyCan m B S s sc x f)
    (k : PolyCan m B S s (c cl) x g) :
    PolyCan m B S s (c cl) x (fun i => f i * g i) :=
  (h.pair k).pipe ⟨1,Can.mul Can.first Can.second⟩

theorem inv (h : PolyCan m B S s sc x f) (hk : ∀ i, f i ≠ 0) :
    PolyCan m B S s sc x (fun i => (f i)⁻¹) :=
  h.pipe ⟨1,Can.inv Can.id hk⟩

variable {n q : ι → ℕ} {v : ι → Tape (T t)}

theorem look (h : PolyCan m B S s (a t) x v) (k : PolyCan m B S s w x n) :
    PolyCan m B S s t x (fun i => (v i).look (n i) t.blank) :=
  (h.pair k).pipe ⟨1,Can.look Can.first Can.second⟩


theorem wadd (h : PolyCan m B S s w x n) (k : PolyCan m B S s w x q)
    (hb : Small B (fun i => n i + q i)) :
    PolyCan m B S s w x (fun i => n i + q i) :=
  (h.pair k).pipe ⟨1,Can.wadd Can.first Can.second hb⟩

theorem wsub (h : PolyCan m B S s w x n) (k : PolyCan m B S s w x q)
    (hb : Small B (fun i => n i - q i)) :
    PolyCan m B S s w x (fun i => n i - q i) :=
  (h.pair k).pipe ⟨1,Can.wsub Can.first Can.second hb⟩

theorem wmul (h : PolyCan m B S s w x n) (k : PolyCan m B S s w x q)
    (hb : Small B (fun i => n i * q i)) :
    PolyCan m B S s w x (fun i => n i * q i) :=
  (h.pair k).pipe ⟨1,Can.wmul Can.first Can.second hb⟩

theorem wdiv (h : PolyCan m B S s w x n) (k : PolyCan m B S s w x q)
    (hb : Small B (fun i => n i / q i)) :
    PolyCan m B S s w x (fun i => n i / q i) :=
  (h.pair k).pipe ⟨1,Can.wdiv Can.first Can.second hb⟩

theorem wmod (h : PolyCan m B S s w x n) (k : PolyCan m B S s w x q)
    (hb : Small B (fun i => n i % q i)) :
    PolyCan m B S s w x (fun i => n i % q i) :=
  (h.pair k).pipe ⟨1,Can.wmod Can.first Can.second hb⟩

theorem wlt (h : PolyCan m B S s w x n) (k : PolyCan m B S s w x q) :
    PolyCan m B S s w x (fun i => if n i < q i then 1 else 0) :=
  (h.pair k).pipe ⟨1,Can.wlt Can.first Can.second⟩

theorem loop {v : ι → ℕ → T t}
    (h : PolyCan m B S s w x n)
    (hi : PolyCan m B S s t x (fun i => v i 0))
    (hs : PolyCan m (fun d : During n => B d.i) (fun d => S d.i)
      (p s (p w t)) t
      (fun d => (x d.i,d.j,v d.i d.j)) (fun d => v d.i (d.j+1)))
    (hc : Small B n) (hd : Small S n) :
    PolyCan m B S s t x (fun i => v i (n i)) := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨l,hl⟩ := hi
  obtain ⟨f,hf⟩ := hs
  refine of_can (Can.loop (v:=v) (uB:=fun i _ => (S i+2)^f) hu hl hf hc) ?_
  simpa using (((poly_power S u).add (poly_power S l)).add hd).add (hd.mul (poly_power S f))

theorem tab {v : ι → ℕ → T t}
    (h : PolyCan m B S s w x n)
    (hs : PolyCan m (fun d : During n => B d.i) (fun d => S d.i)
      (p s w) t (fun d => (x d.i,d.j)) (fun d => v d.i d.j))
    (hc : Small B n) (hd : Small S n) :
    PolyCan m B S s (a t) x (fun i => Tape.tab (n i) (v i)) := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨f,hf⟩ := hs
  refine of_can (Can.tab (v:=v) (uB:=fun i _ => (S i+2)^f) hu hf hc) ?_
  simpa using ((poly_power S u).add hd).add (hd.mul (poly_power S f))

theorem testz (h : PolyCan m B S s w x n)
    (g : PolyCan m (fun i : {i // n i = 0} => B i.val) (fun i => S i.val) s t
      (fun i => x i.val) (fun i => y i.val))
    (j : PolyCan m (fun i : {i // n i ≠ 0} => B i.val) (fun i => S i.val) s t
      (fun i => x i.val) (fun i => y i.val)) :
    PolyCan m B S s t x y := by
  obtain ⟨l,hl⟩ := h
  obtain ⟨u,hu⟩ := g
  obtain ⟨k,hk⟩ := j
  refine ⟨l+u+k,Can.testz (n:=n) (hl.mono ?_) (hu.mono ?_) (hk.mono ?_)⟩ <;>
    intro i <;> apply Small.pow_mono_degree <;> omega

end PolyCan
end PowerSaving.RAM

end OAI
end
end

section
section
namespace OAI

/-! Additional composition library for local compilation -- time and all integer words
polynomial in the ambient width. -/
namespace PowerSaving.RAM
open Ty Finset
noncomputable section


structure Bench (m : Bool) (ι : Type U) where
  size : ι→ℕ
  tray : Ty
  env : ι → T tray

namespace Bench
variable {m : Bool} {ι : Type U} {κ : Type V}

def Makes (b : Bench m ι) (t : Ty) (f : ι → T t) : Prop :=
  PolyCan m b.size b.size b.tray t b.env f

structure Digit (b : Bench m ι) (f : ι→ℕ) : Prop where
  run : b.Makes w f
  small : Small b.size f

def along (b : Bench m ι) (f : κ → ι) : Bench m κ :=
  ⟨fun i => b.size (f i), b.tray, fun i => b.env (f i)⟩

def extend (b : Bench m ι) (t : Ty) (x : ι→T t) : Bench m ι :=
  ⟨b.size,p b.tray t,fun i => (b.env i,x i)⟩

def scrutin (b : Bench m ι) (P : ι→Prop) : Bench m {i // P i} :=
  b.along Subtype.val

def scan (b : Bench m ι) (n : ι→ℕ) : Bench m (During n) :=
  (b.along During.i).extend w During.j

def climbs (b : Bench m ι) (n : ι→ℕ) (t : Ty) (x : ι → ℕ → T t) :
    Bench m (During n) :=
  (b.along During.i).extend (p w t) fun d => (d.j,x d.i d.j)

-- Access another bench. b prepares q's inputs.
structure Feeds (b : Bench m ι) (q : Bench m κ) (f : ι→κ) : Prop where
  inputs : b.Makes q.tray (fun i => q.env (f i))
  size : Small b.size (fun i => q.size (f i))

variable {b : Bench m ι} {q : Bench m κ} {s t : Ty}

namespace Makes

lemma congr {x y : ι→T t} (h : b.Makes t x) (H : ∀ i, x i=y i) :
    b.Makes t y := PolyCan.cong h (fun _ => rfl) H

lemma pair {x : ι→T s} {y : ι→T t} (h : b.Makes s x) (g : b.Makes t y) :
    b.Makes (p s t) (fun i => (x i,y i)) := PolyCan.pair h g

lemma fst {x : ι→T (p s t)} (h : b.Makes (p s t) x) :
    b.Makes s (fun i => (x i).1) := PolyCan.fst h
lemma snd {x : ι→T (p s t)} (h : b.Makes (p s t) x) :
    b.Makes t (fun i => (x i).2) := PolyCan.snd h

lemma wc (n : ℕ) : b.Makes w (fun _ => n) := PolyCan.wc n

lemma zero {cl} : b.Makes (c cl) (fun _ => 0) := PolyCan.zero
lemma one : b.Makes sc (fun _ => 1) := PolyCan.one
lemma add {cl} {x y : ι→ℂ} (h : b.Makes (c cl) x) (g : b.Makes (c cl) y) :
    b.Makes (c cl) (fun i => x i+y i) := PolyCan.add h g
lemma sub {cl} {x y : ι→ℂ} (h : b.Makes (c cl) x) (g : b.Makes (c cl) y) :
    b.Makes (c cl) (fun i => x i-y i) := PolyCan.sub h g
lemma neg {cl} {x : ι→ℂ} (h : b.Makes (c cl) x) :
    b.Makes (c cl) (fun i => -x i) := (zero.sub h).congr (fun _ => zero_sub _)
lemma mul {cl} {x y : ι→ℂ} (h : b.Makes sc x) (g : b.Makes (c cl) y) :
    b.Makes (c cl) (fun i => x i*y i) := PolyCan.mul h g
lemma inv {x : ι→ℂ} (h : b.Makes sc x) (g : ∀ i, x i ≠ 0) :
    b.Makes sc (fun i => (x i)⁻¹) := PolyCan.inv h g
lemma look {x : ι→Tape (T t)} {n} (h : b.Makes (a t) x) (g : b.Makes w n) :
    b.Makes t (fun i => (x i).look (n i) t.blank) := PolyCan.look h g

end Makes

lemma prepares (b : Bench m ι) : b.Makes b.tray b.env := PolyCan.id

lemma pull {f : ι→κ} (h : b.Feeds q f) {x : κ→T t} (g : q.Makes t x) :
    b.Makes t (fun i => x (f i)) :=
  PolyCan.pipe h.inputs (PolyCan.weaken (PolyCan.reindex g f) h.size h.size)

lemma draw {f : ι→κ} (h : b.Feeds q f) {x} (g : q.Digit x) :
    b.Digit (fun i => x (f i)) :=
  ⟨pull h g.run,(g.small.reindex f).trans h.size⟩

lemma Feeds.along (b : Bench m ι) (f : κ→ι) :
    (b.along f).Feeds b f :=
  ⟨prepares _,Small.self _⟩

lemma toppings (b : Bench m ι) (f : ι→T t) :
    (b.extend t f).Makes t f := PolyCan.second

lemma trayLeft (b : Bench m ι) (f : ι→T t) :
    (b.extend t f).Makes b.tray b.env := PolyCan.first

lemma Feeds.extend (b : Bench m ι) (t : Ty) (f : ι→T t) :
    (b.extend t f).Feeds b id := ⟨trayLeft _ f,Small.self _⟩

lemma Feeds.next {μ : Type Z} {a : Bench m μ} {f : ι→κ} {g : κ→μ}
    (h : b.Feeds q f) (j : q.Feeds a g) :
    b.Feeds a (fun i => g (f i)) :=
  ⟨pull h j.inputs,(j.size.reindex f).trans h.size⟩

namespace Digit

variable {x y : ι→ℕ}

lemma wc (n : ℕ) : b.Digit (fun _ => n) := ⟨Makes.wc n,Small.const _ n⟩

lemma congr (h : b.Digit x) (g : ∀ i, x i=y i) : b.Digit y := by rwa [← funext g]

lemma add (h : b.Digit x) (g : b.Digit y) :
    b.Digit (fun i => x i + y i) :=
  ⟨PolyCan.wadd h.run g.run (h.small.add g.small), h.small.add g.small⟩
lemma sub (h : b.Digit x) (g : b.Digit y) :
    b.Digit (fun i => x i-y i) :=
  have hs := h.small.mono (G:=fun i => x i-y i) (fun _ => Nat.sub_le ..)
  ⟨PolyCan.wsub h.run g.run hs, hs⟩
lemma mul (h : b.Digit x) (g : b.Digit y) :
    b.Digit (fun i => x i * y i) :=
  ⟨PolyCan.wmul h.run g.run (h.small.mul g.small), h.small.mul g.small⟩
lemma minimum (h : b.Digit x) (g : b.Digit y) :
    b.Digit (fun i => min (x i) (y i)) := by
  refine (h.sub (h.sub g)).congr ?_
  intro i; omega

lemma isLess (h : b.Digit x) (g : b.Digit y) :
    b.Digit (fun i => if x i<y i then 1 else 0) :=
  ⟨PolyCan.wlt h.run g.run,(Small.const b.size 1).mono (fun i => by split <;> omega)⟩

end Digit

namespace Feeds

variable {n : ι→ℕ}

lemma scan (b : Bench m ι) (n : ι→ℕ) : (b.scan n).Feeds b During.i :=
  (Feeds.extend (b.along During.i) w During.j).next (Feeds.along b During.i)

lemma climbs (b : Bench m ι) (n : ι→ℕ) (x : ι → ℕ → T t) :
    (b.climbs n t x).Feeds b During.i :=
  (Feeds.extend (b.along During.i) _ _).next (Feeds.along b During.i)
end Feeds

variable {n : ι→ℕ}
lemma slot (h : b.Digit n) :
    (b.scan n).Digit During.j :=
  ⟨toppings (t:=w) (b.along During.i) During.j,
    (h.small.reindex During.i).mono (fun j : During n => j.hj.le)⟩

lemma tab (h : b.Digit n) (x : ι→ℕ→T t) (g : (b.scan n).Makes t (fun d => x d.i d.j)) :
    b.Makes (a t) (fun i => Tape.tab (n i) (x i)) :=
  PolyCan.tab h.run g h.small h.small

lemma stepi (h : b.Digit n) (x : ι → ℕ → T t) :
    (b.climbs n t x).Digit During.j := ⟨
  (toppings (b.along During.i) (t:=p w t) (fun d : During n => (d.j,x d.i d.j))).fst,
  (slot h).small⟩

lemma stepsum (b : Bench m ι) (n : ι→ℕ) (x : ι → ℕ → T t) :
    (b.climbs n t x).Makes t (fun d => x d.i d.j) :=
  (toppings (b.along During.i) (t:=p w t) (fun d : During n => (d.j,x d.i d.j))).snd

lemma loop (h : b.Digit n) (x : ι → ℕ → T t) (g : b.Makes t (fun i => x i 0))
    (k : (b.climbs n t x).Makes t (fun d => x d.i (d.j+1))) :
    b.Makes t (fun i => x i (n i)) :=
  PolyCan.loop h.run g k h.small h.small

-- scan arbitrary stage by computed index
lemma Feeds.select {n : κ→ℕ} {f : ι → During n}
    (h : b.Feeds q (fun i => (f i).i)) (g : b.Makes w (fun i => (f i).j)) :
    b.Feeds (q.scan n) f := ⟨h.inputs.pair g,h.size⟩

end Bench

end
end PowerSaving.RAM

end OAI
end
end

section
section
namespace OAI
/-! Dense indexing on logical array shapes. -/
namespace PowerSaving
open Finset

structure Layout (α : Type*) where
  n : ℕ
  loc : α → ℕ
  bd : ∀ i, loc i < n
  inj : Function.Injective loc
  onto : ∀ j : Fin n, ∃ i, loc i = j.val

namespace Layout

variable {α β μ : Type*}

noncomputable def atFin (L : Layout α) (j : Fin L.n) : α := Classical.choose (L.onto j)
@[simp] theorem loc_atFin (L : Layout α) (j : Fin L.n) :
    L.loc (L.atFin j) = j.val := Classical.choose_spec (L.onto j)

def toIx (L : Layout α) (i : α) : Fin L.n := ⟨L.loc i,L.bd i⟩

noncomputable def index (L : Layout α) : α ≃ Fin L.n :=
  ⟨L.toIx,L.atFin,fun _ => L.inj (loc_atFin _ _), fun _ => Fin.ext (loc_atFin _ _)⟩

noncomputable def tape (L : Layout α) (x : α → μ) : Tape μ :=
  ⟨L.n, fun j => x (L.atFin j)⟩

@[simp] theorem read (L : Layout α) (x : α → μ) (i : α) (z : μ) :
    (L.tape x).look (L.loc i) z = x i := by
  rw [Tape.look_of_lt _ _ (L.bd i)]
  exact congr_arg x (L.index.left_inv _)

theorem verify (L : Layout α) (v : Tape μ) (z : μ) (x : α → μ)
    (h : v.len = L.n) (hx : ∀ i, v.look (L.loc i) z = x i) :
    v = L.tape x := by
  refine Tape.ext_look h z ?_
  intro j hj
  have hl : j<L.n := h ▸ hj
  obtain ⟨i,hi⟩ := L.onto ⟨j,hl⟩
  change L.loc i = j at hi
  subst j
  rw [hx,L.read]

def std (n : ℕ) : Layout (Fin n) :=
  ⟨n,Fin.val, Fin.is_lt, Fin.val_injective, fun j => ⟨j,rfl⟩⟩

theorem card [Fintype α] (X : Layout α) : Fintype.card α = X.n := by
  simpa using Fintype.card_congr X.index

def comap (L : Layout α) (f : β ≃ α) : Layout β where
  n := L.n
  loc := fun j => L.loc (f j)
  bd := fun j => L.bd (f j)
  inj := L.inj.comp f.injective
  onto := fun j => by
    obtain ⟨i,h⟩ := L.onto j
    exact ⟨f.symm i, by simpa using h⟩

/-- A layout on any fixed finite indexing type; only used for fixed operations. -/
noncomputable def someLayout (α : Type*) [Fintype α] : Layout α :=
  (std _).comap (Fintype.equivFin α)

lemma div_join {a b n : ℕ} (hb : b < n) : (a*n+b)/n = a := by
  have hn : n>0 := by omega
  rw [add_comm, Nat.add_mul_div_right b a hn, Nat.div_eq_of_lt hb, zero_add]
lemma mod_join {a b n : ℕ} (hb : b < n) : (a*n+b)%n = b := by
  simp [Nat.mod_eq_of_lt hb]
lemma lt_join {a b m n : ℕ} (h : a < m) (g : b < n) : a*n+b  <  m*n := by
  calc
    _ < a*n+n := Nat.add_lt_add_left g _
    _ ≤ _ := by simpa [add_mul] using Nat.mul_le_mul_right n h

/-- First factor slow, second factor fast. -/
def pair (X : Layout α) (Y : Layout β) : Layout (α × β) where
  n := X.n * Y.n
  loc := fun i => X.loc i.1*Y.n + Y.loc i.2
  bd := fun i => lt_join (X.bd _) (Y.bd _)
  inj := fun {a b} h => by
    change X.loc a.1*Y.n+Y.loc a.2=X.loc b.1*Y.n+Y.loc b.2 at h
    apply Prod.ext
    · apply X.inj
      exact (div_join (Y.bd a.2)).symm.trans ((congr_arg (· / Y.n) h).trans (div_join (Y.bd b.2)))
    · apply Y.inj
      exact (mod_join (Y.bd a.2)).symm.trans ((congr_arg (· % Y.n) h).trans (mod_join (Y.bd b.2)))
  onto := fun j => by
    have hj := j.isLt
    have hy : 0 < Y.n := Nat.pos_of_ne_zero (fun g => by simp [g] at hj)
    obtain ⟨i,hi⟩ := X.onto ⟨j.val/Y.n, (Nat.div_lt_iff_lt_mul hy).mpr hj⟩
    obtain ⟨k,hk⟩ := Y.onto ⟨j.val%Y.n,Nat.mod_lt _ hy⟩
    exact ⟨(i,k),by
      dsimp
      rw [hi,hk,Nat.mul_comm]
      exact Nat.div_add_mod _ _⟩

@[simp] lemma pair_len (X : Layout α) (Y : Layout β) :
    (X.pair Y).n = X.n*Y.n := rfl

@[simp] lemma pair_loc (X : Layout α) (Y : Layout β) (i) :
    (X.pair Y).loc i = X.loc i.1*Y.n+Y.loc i.2 := rfl

lemma pair_div (X : Layout α) (Y : Layout β) (i) :
    (X.pair Y).loc i / Y.n = X.loc i.1 := div_join (Y.bd _)
lemma pair_mod (X : Layout α) (Y : Layout β) (i) :
    (X.pair Y).loc i % Y.n = Y.loc i.2 := mod_join (Y.bd _)

/-- Disjoint coordinate intervals. -/
def cat (X : Layout α) (Y : Layout β) : Layout (α ⊕ β) where
  n := X.n+Y.n
  loc := Sum.elim X.loc (fun i => X.n+Y.loc i)
  bd := by
    rintro (i|i)
    · exact lt_of_lt_of_le (X.bd i) (Nat.le_add_right ..)
    · exact Nat.add_lt_add_left (Y.bd i) _
  inj := by
    rintro (i|i) (j|j) h
    · exact congr_arg Sum.inl (X.inj h)
    · have := X.bd i; simp only [Sum.elim_inl,Sum.elim_inr] at h; omega
    · have := X.bd j; simp only [Sum.elim_inl,Sum.elim_inr] at h; omega
    · exact congr_arg Sum.inr (Y.inj (Nat.add_left_cancel h))
  onto := by
    intro j
    by_cases h : j.val < X.n
    · obtain ⟨i,hi⟩ := X.onto ⟨j.val,h⟩
      exact ⟨.inl i,hi⟩
    · have := j.isLt
      obtain ⟨i,hi⟩ := Y.onto ⟨j.val-X.n,by omega⟩
      refine ⟨.inr i,?_⟩
      change X.n + Y.loc i = _
      dsimp at hi
      omega

/- vector layout: position zero digit is fastest. -/

private def expand (X : Layout α) {k} (x : Fin k→α) :=
  ∑ i, X.loc (x i)*X.n^i.val

private lemma expand_zero (X : Layout α) (x : Fin 0→α) : expand X x=0 := by simp [expand]

private lemma expand_succ (X : Layout α) {k} (x : Fin (k+1)→α) :
    expand X x=expand X (fun i : Fin k => x i.succ)*X.n + X.loc (x 0) := by
  unfold expand
  rw [Fin.sum_univ_succ]
  simp [pow_succ, sum_mul, mul_assoc, Nat.add_comm]

private lemma expand_lt (X : Layout α) {k} (x : Fin k→α) : expand X x < X.n^k := by
  induction k with
  | zero => simp [expand_zero]
  | succ k ih => rw [expand_succ,pow_succ]; exact lt_join (ih _) (X.bd _)

private lemma expand_entry (X : Layout α) {k} (x : Fin k→α) (i : Fin k) :
    expand X x / X.n^i.val % X.n = X.loc (x i) := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [expand_succ]
      simpa using mod_join (a:=expand X (fun i : Fin k => x i.succ)) (X.bd (x 0))
    · rw [expand_succ,Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul, div_join (X.bd _)]
      exact ih _ j

private lemma expand_onto (X : Layout α) (k) (i : ℕ) (hi : i<X.n^k) :
    ∃ x : Fin k → α, expand X x=i := by
  induction k generalizing i with
  | zero => exact ⟨Fin.elim0, by simp at hi; simp [expand_zero,hi]⟩
  | succ k ih =>
    rw [pow_succ] at hi
    have h : 0<X.n := Nat.pos_of_ne_zero fun a => by simp [a] at hi
    obtain ⟨y,hy⟩ := ih (i/X.n) ((Nat.div_lt_iff_lt_mul h).mpr hi)
    obtain ⟨z,hz⟩ := X.onto ⟨i%X.n,Nat.mod_lt _ h⟩
    refine ⟨Fin.cons z y,?_⟩
    rw [expand_succ]
    simp [hy,hz,Nat.div_add_mod, Nat.mul_comm]

def vecFin (X : Layout α) (k : ℕ) : Layout (Fin k → α) where
  n := X.n^k
  loc := expand X
  bd := expand_lt X
  inj := by
    intro a b h
    funext i
    apply X.inj
    rw [← expand_entry X a i, ← expand_entry X b i, h]
  onto := fun j => expand_onto X k j j.isLt

/-- Uniform radix on axes in layout J. -/
def permFn (e : α ≃ β) (μ : Type*) : (α → μ) ≃ (β → μ) where
  toFun f := f ∘ e.symm
  invFun f := f ∘ e
  left_inv f := by ext; simp
  right_inv f := by ext; simp

noncomputable def digits (J : Layout β) (X : Layout α) : Layout (β → α) :=
  (vecFin X J.n).comap (permFn J.index α)

@[simp] theorem digits_len (J : Layout β) (X : Layout α) :
    (digits J X).n=X.n^J.n := rfl

theorem digits_code [Fintype β] (J : Layout β) (X : Layout α) (x : β→α) :
    (digits J X).loc x = ∑ j, X.loc (x j)*X.n^(J.loc j) := by
  change ∑ i : Fin J.n, X.loc ((x ∘ J.index.symm) i)*X.n^i.val=_
  rw [← Equiv.sum_comp J.index]
  apply sum_congr rfl
  intro j hj
  simp [show J.loc j = (J.index j).val from rfl]

theorem digits_entry (J : Layout β) (X : Layout α) (x : β→α) (j : β) :
    (digits J X).loc x / X.n^(J.loc j) % X.n=X.loc (x j) := by
  change expand X (x∘J.index.symm) / X.n^(J.index j).val % X.n = _
  simp [expand_entry]

end Layout
end PowerSaving

end OAI
end
end

section
section
namespace OAI

/-! Programming over a logical layout. Case splits over *fixed* finite sets are fine.
No computation of Layout etc occurs in code; all needed address calculations use RAM
combinators. -/
namespace PowerSaving.RAM
open Ty Finset
noncomputable section

variable {ι : Type U} {α : ι → Type V}

private lemma as_tab {μ η : Type*} (L : Layout μ) (x : μ → η) (z : η) :
    Tape.tab L.n (fun j => if h : j < L.n then x (L.atFin ⟨j,h⟩) else z)
    = L.tape x := by
  unfold Tape.tab Layout.tape; congr 1
  funext i; simp [i.isLt]

namespace Able
variable {m : Bool} {r : Port} {b : Bank r ι} {s t : Ty}
  {x : ι → T s} {W Z P H : ι → ℕ}

theorem layout {L : ∀ i, Layout (α i)} {v : ∀ i, α i → T t}
    (h : Able m b s w x (fun i => (L i).n) W Z)
    (hs : Able m (b.comap (Sigma.fst (β:=α))) (p s w) t
      (fun d => (x d.1,(L d.1).loc d.2)) (fun d => v d.1 d.2)
      (fun d => P d.1) (fun d => H d.1))
    (hc : Small b.B fun i => (L i).n) :
    Able m b s (a t) x (fun i => (L i).tape (v i))
      (fun i => W i+(L i).n+(L i).n*P i) (fun i => Z i+(L i).n*H i) := by
  let n i := (L i).n
  let vals (i : ι) (j : ℕ) : T t :=
    if hg : j < n i then v i ((L i).atFin ⟨j,hg⟩) else t.blank
  let k (q : During n) : Σ i, α i :=
    ⟨q.i, (L q.i).atFin ⟨q.j,q.hj⟩⟩
  have hx := hs.reindex k
  have hh : Able m (b.comap (During.i (n:=n))) (p s w) t
      (fun d => (x d.i,d.j)) (fun d => vals d.i d.j)
      (fun d => P d.i) (fun d => H d.i) := by
    refine hx.cong ?_ ?_
    · rintro ⟨i,j,hj⟩; simp [k]
    · rintro ⟨i,j,hj⟩; simp [vals,k,hj]
  have ht := Able.tab (n:=n) (v:=vals) (Wb:=fun i _ => P i) (Zb:=fun i _ => H i) h hh hc
  have he (i) : Tape.tab (n i) (vals i) = (L i).tape (v i) :=
    as_tab _ _ _
  simpa only [he,sum_const,card_range,nsmul_eq_mul,Nat.cast_id] using ht

end Able

namespace Small

lemma loc {B : ι → ℕ} {x : ∀ i, α i} {L : ∀ i, Layout (α i)}
    (h : Small B fun i => (L i).n) :
    Small B fun i => (L i).loc (x i) :=
  h.mono fun i => ((L i).bd _).le

end Small

namespace Can
variable {m : Bool} {s t : Ty} {x : ι → T s}
  {B W P : ι → ℕ} {L : ∀ i, Layout (α i)} {v : ∀ i, α i → T t}

theorem layout (h : Can m B s w x (fun i => (L i).n) W)
    (g : Can m (fun d : Σ i, α i => B d.1) (p s w) t
      (fun d => (x d.1,(L d.1).loc d.2)) (fun d => v d.1 d.2) (fun d => P d.1))
    (hn : Small B fun i => (L i).n) :
    Can m B s (a t) x (fun i => (L i).tape (v i))
      (fun i => W i+(L i).n+(L i).n*P i) := by
  have ht := Able.layout (b:=Bank.closed B) (L:=L) (v:=v)
    (P:=P) (H:=fun _ => 0) h g hn
  simpa [Can] using ht

theorem fetch {i : ∀ d, α d}
    (h : Can m B s (a t) x (fun i => (L i).tape (v i)) W)
    (g : Can m B s w x (fun d => (L d).loc (i d)) W) :
    Can m B s t x (fun d => v d (i d)) W :=
  (h.look g).cong (fun _ => rfl) (fun _ => Layout.read ..)

variable {μ : Type V}

/-- Equality test via comparison operations. -/
theorem eqbit {n q : ι → ℕ} (h : Can m B s w x n W) (k : Can m B s w x q W) :
    Can m B s w x (fun i => if n i = q i then 0 else 1) W := by
  let f i := if n i < q i then 1 else 0
  let g i := if q i < n i then 1 else 0
  have a : Small B f := by
    apply (Small.const B 1).mono; intro; unfold f; split <;> omega
  have b : Small B g := by
    apply (Small.const B 1).mono; intro; unfold g; split <;> omega
  refine ((h.wlt k).wadd (k.wlt h) (a.add b)).cong (fun _ => rfl) ?_
  intro i
  rcases lt_trichotomy (n i) (q i) with h|h|h
  · simp [h, not_lt.mpr h.le, ne_of_lt h]
  · simp [h]
  · simp [h, not_lt.mpr h.le, ne_of_gt h]

private def blankProg (m : Bool) (s : Ty) : (t : Ty) → Prog m s t
  | .w => .atom (.lit 0)
  | .c e => .atom (.cz e)
  | .p q u => .fork (blankProg m s q) (blankProg m s u)
  | .a q => .tab (.atom (.lit 0)) (.comp (.atom .fst) (blankProg m s q))

/-- split according to a fixed finite value on which code is allowed to depend. -/
theorem cases_code [DecidableEq μ] [Fintype μ] {y : ι → T t} {q : ι→μ}
    (D : Layout μ) (h : Can m B s w x (fun i => D.loc (q i)) W)
    (g : ∀ f : μ, Can m (fun i : {i // q i=f} => B i.1) s t
      (fun i => x i.1) (fun i => y i.1) (fun i => W i.1)) :
    Can m B s t x y W := by
  have hg (l : Finset μ) : Can m (fun i : {i // q i∈l} => B i.1) s t
      (fun i => x i.1) (fun i => y i.1) (fun i => W i.1) := by
    induction l using Finset.induction with
    | empty =>
      refine ⟨blankProg m s t,0,0,?_⟩
      rintro ⟨i,hi⟩; simp at hi
    | insert i l hi ih =>
      let K := {j // q j∈insert i l}
      let n (a : K) := if D.loc (q a.1)=D.loc i then 0 else 1
      apply Can.testz (n:=n) ((h.reindex (fun j : K => j.1)).eqbit (Can.wc _))
      · let p (f : {j : K // n j=0}) : {j // q j=i} := ⟨f.1.1, by
          have hh := f.2
          apply D.inj
          unfold n at hh
          split at hh
          next h => exact h
          next h => simp at hh⟩
        exact (g i).reindex p
      · let p (f : {j : K // n j ≠ 0}) : {j // q j∈l} :=
          ⟨f.1.1,by
            have hh := f.2
            have hg := f.1.2
            rw [mem_insert] at hg
            rcases hg with g|g
            · simp [n,g] at hh
            · exact g⟩
        exact ih.reindex p
  exact (hg univ).reindex (fun i => ⟨i, mem_univ _⟩)

/-- An arbitrary RAM word sum over a fixed finite set. -/
theorem sum_wconst [Fintype μ] {v : μ → ι → ℕ}
    (h : ∀ i : μ, Can m B s w x (v i) W)
    (g : ∀ i : μ, Small B (v i)) :
    Can m B s w x (fun j => ∑ i, v i j) W := by
  classical
  have hh (l : Finset μ) :
      Can m B s w x (fun j => ∑ i ∈ l, v i j) W ∧ Small B (fun j => ∑ i ∈ l, v i j) := by
    induction l using Finset.induction with
    | empty =>
      simpa using And.intro (Can.wc (B:=B) (m:=m) (x:=x) (W:=W) 0)
        (Small.const B 0)
    | insert i l hi ih =>
      have ht := (g i).add ih.2
      simpa [hi] using And.intro ((h i).wadd ih.1 ht) ht
  exact (hh _).1

theorem sum_cconst [Fintype μ] {cl} {v : μ → ι → ℂ}
    (h : ∀ i : μ, Can m B s (c cl) x (v i) W) :
    Can m B s (c cl) x (fun j => ∑ i, v i j) W := by
  classical
  have hh (l : Finset μ) :
      Can m B s (c cl) x (fun j => ∑ i ∈ l, v i j) W := by
    induction l using Finset.induction with
    | empty => simpa using (Can.zero (cl:=cl) (m:=m) (B:=B) (x:=x) (W:=W))
    | insert i l hi ih =>
      simpa [hi] using (h i).add ih
  exact hh _

end Can
end
end PowerSaving.RAM

end OAI
end
end

section
section
namespace OAI

namespace PowerSaving.RAM
open Ty Finset
noncomputable section

variable {ι : Type U} {m : Bool}

namespace Small
variable {B P Q : ι → ℕ}

theorem sub (h : Small B P) : Small B (fun i => P i-Q i) :=
  h.mono fun _ => Nat.sub_le _ _

theorem div (h : Small B P) : Small B (fun i => P i/Q i) :=
  h.mono fun _ => Nat.div_le_self _ _

theorem mod (h : Small B P) : Small B (fun i => P i%Q i) :=
  h.mono fun _ => Nat.mod_le _ _
end Small

namespace Can
variable {s t : Ty} {x : ι → T s} {B W A Q : ι → ℕ}

lemma minus (h : Can m B s w x A W) (k : Can m B s w x Q W)
    (hh : Small B A) : Can m B s w x (fun i => A i - Q i) W :=
  h.wsub k hh.sub

lemma times (h : Can m B s w x A W) (k : Can m B s w x Q W)
    (hh : Small B A) (gg : Small B Q) : Can m B s w x (fun i => A i * Q i) W :=
  h.wmul k (hh.mul gg)

lemma plus (h : Can m B s w x A W) (k : Can m B s w x Q W)
    (hh : Small B A) (gg : Small B Q) : Can m B s w x (fun i => A i + Q i) W :=
  h.wadd k (hh.add gg)

lemma dvdW (h : Can m B s w x A W) (k : Can m B s w x Q W) (hh : Small B A) :
    Can m B s w x (fun i => A i / Q i) W :=
  h.wdiv k hh.div

lemma modW (h : Can m B s w x A W) (k : Can m B s w x Q W) (hh : Small B A) :
    Can m B s w x (fun i => A i % Q i) W :=
  h.wmod k hh.mod

lemma wpow_fixed (n : ℕ) (h : Can m B s w x A W) (hh : Small B A) :
    Can m B s w x (fun i => (A i)^n) W := by
  induction n with
  | zero => simpa using wc (s:=s) (m:=m) (B:=B) (x:=x) (W:=W) 1
  | succ n ih => simpa [pow_succ] using ih.times h (hh.pow n) hh

/-- Cost-sensitive powering of two to a variable exponent by doubling. -/
lemma wTwo (h : Can m B s w x A W) (hh : Small B A)
    (hq : Small B fun i => 2^A i) (ha : Dom W A) :
    Can m B s w x (fun i => 2^A i) W := by
  let v (_ : ι) (n : ℕ) := 2^n
  have hs : Can m (fun d : During A => B d.i) (p s (p w w)) w
      (fun d => (x d.i, d.j, v d.i d.j)) (fun d => v d.i (d.j+1)) (fun _ => 0) := by
    have hp : Small (fun d : During A => B d.i) fun d => v d.i d.j :=
      (hq.reindex During.i).mono (fun d => Nat.pow_le_pow_right (by omega) d.hj.le)
    unfold v at *
    simp only [pow_succ]
    exact (Can.snd Can.second).times (Can.wc _) hp (Small.const ..)
  have ht := Can.loop (t:=w) (v:=v) (W':=fun _ => 0) (uB:=fun _ _ => 0) h
    (by simpa only [v,pow_zero] using (Can.wc (m:=m) (W:=fun _ => 0)
      (B:=B) (s:=s) (x:=x) 1)) hs hh
  simp only [Finset.sum_const_zero,Nat.add_zero] at ht
  exact ht.weaken ((Dom.self W).add ha)

end Can

namespace Can
variable {s t : Ty} {x : ι → T s} {B W A Q : ι → ℕ}

lemma neg {cl} {z : ι→ℂ} (h : Can m B s (c cl) x z W) :
    Can m B s (c cl) x (fun i => -(z i)) W := by
  simpa using (Can.sub Can.zero h)

lemma cNat (n : ℕ) : Can m B s sc x (fun _ => (n:ℂ)) W := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero]
    exact Can.zero
  | succ n ih => simpa using ih.add Can.one

lemma cInt (n : ℤ) : Can m B s sc x (fun _ => (n:ℂ)) W := by
  cases n with
  | ofNat n =>
    simpa using (cNat (s:=s) (m:=m) (B:=B) (W:=W) (x:=x) n)
  | negSucc n =>
    simpa using (cNat (s:=s) (m:=m) (B:=B) (W:=W) (x:=x) (n+1)).neg

lemma rat (z : ℚ) : Can m B s sc x (fun _ => (z:ℂ)) W := by
  rw [Rat.cast_def]
  simp only [div_eq_mul_inv]
  exact (Can.cInt _).mul ((Can.cNat _).inv (by intro i; exact_mod_cast z.den_nz))

lemma prod_cconst {μ : Type*} [Fintype μ] {v : μ→ι→ℂ}
    (h : ∀ i : μ, Can m B s sc x (v i) W) :
    Can m B s sc x (fun j => ∏ i, v i j) W := by
  classical
  have hh (l : Finset μ) : Can m B s sc x (fun j => ∏ i∈l,v i j) W := by
    induction l using Finset.induction with
    | empty =>
      simp only [prod_empty]
      exact Can.one
    | insert i l hi ih =>
      simp only [prod_insert hi]
      exact (h i).mul ih
  exact hh _

end Can

namespace Can
-- product addressing at arbitrary parameter types
variable {s t : Ty} {x : ι → T s} {B W : ι → ℕ}
variable {α β : ι → Type*} {L : ∀ i, Layout (α i)} {R : ∀ i, Layout (β i)}
  {u : ∀ i, α i × β i}

lemma addr_join (h : Can m B s w x (fun i => (L i).loc (u i).1) W)
    (k : Can m B s w x (fun i => (R i).loc (u i).2) W)
    (d : Can m B s w x (fun i => (R i).n) W)
    (hl : Small B fun i => (L i).n) (hr : Small B fun i => (R i).n) :
    Can m B s w x (fun i => ((L i).pair (R i)).loc (u i)) W :=
  (h.times d (Small.loc (x:=fun i => (u i).1) (L:=L) hl) hr).plus k
    ((Small.loc (x:=fun i => (u i).1) (L:=L) hl).mul hr)
    (Small.loc (x:=fun i => (u i).2) (L:=R) hr)

lemma addr_high (h : Can m B s w x (fun i => ((L i).pair (R i)).loc (u i)) W)
    (k : Can m B s w x (fun i => (R i).n) W)
    (hs : Small B fun i => (L i).n*(R i).n) :
    Can m B s w x (fun i => (L i).loc (u i).1) W :=
  (h.dvdW k (Small.loc (L:=fun i => (L i).pair (R i)) (x:=u) hs)).cong
    (fun _ => rfl) (fun _ => Layout.pair_div ..)

lemma addr_low (h : Can m B s w x (fun i => ((L i).pair (R i)).loc (u i)) W)
    (k : Can m B s w x (fun i => (R i).n) W)
    (hs : Small B fun i => (L i).n*(R i).n) :
    Can m B s w x (fun i => (R i).loc (u i).2) W :=
  (h.modW k (Small.loc (L:=fun i => (L i).pair (R i)) (x:=u) hs)).cong
    (fun _ => rfl) (fun _ => Layout.pair_mod ..)

end Can
end
end PowerSaving.RAM

end OAI
end
end

section
section
namespace OAI

/- Cost-sensitive ambient bench combinators. -/
namespace PowerSaving.RAM
open Ty Finset
noncomputable section


namespace Bench
variable {m : Bool} {ι : Type U} {κ : Type V} {μ : Type Z}

def Moves (b : Bench m ι) (W : ι→ℕ) (t : Ty) (f : ι→T t) : Prop :=
  Can m b.size b.tray t b.env f W

structure Nick (b : Bench m ι) (f : ι→ℕ) : Prop where
  close : b.Moves (fun _ => 0) w f
  small : Small b.size f

/-- Constant work setup of another environment. -/
structure Instant (b : Bench m ι) (q : Bench m κ) (f : ι→κ) : Prop where
  prep : b.Moves (fun _ => 0) q.tray fun i => q.env (f i)
  covers : Small b.size fun i => q.size (f i)

variable {b : Bench m ι} {q : Bench m κ} {z : Bench m μ} {s t : Ty} {W : ι → ℕ}
  {x y : ι → T t}

namespace Moves

lemma congr (h : b.Moves W t x) (g : ∀ i, x i=y i) :
    b.Moves W t y := by rwa [← funext g]

lemma weaken {P} (h : b.Moves W t x) (g : Dom P W) :
    b.Moves P t x := Can.weaken h g

lemma ease (h : b.Moves (fun _ => 0) t x) (V : ι → ℕ) :
    b.Moves V t x := h.weaken (Dom.const V 0)

lemma wc (n : ℕ) : b.Moves W w fun _ => n := Can.wc n

lemma pair {u : ι → T s} (h : b.Moves W s u) (g : b.Moves W t x) :
    b.Moves W (p s t) fun i => (u i,x i) := Can.pair h g
lemma fst {v : ι → T (p s t)} (h : b.Moves W (p s t) v) :
    b.Moves W s fun i => (v i).1 := Can.fst h
lemma snd {v : ι → T (p s t)} (h : b.Moves W (p s t) v) :
    b.Moves W t fun i => (v i).2 := Can.snd h

lemma len {v : ι→Tape (T t)} (h : b.Moves W (a t) v) (g : Small b.size fun i => (v i).len) :
    b.Moves W w fun i => (v i).len := Can.len h g

lemma pick {n k : ι → ℕ} (x : ι → ℕ → T t)
    (h : b.Moves W (a t) fun i => Tape.tab (n i) (x i)) (g : b.Moves W w k)
    (hh : ∀ i, k i<n i) :
    b.Moves W t fun i => x i (k i) :=
  (Can.look h g).cong (fun _ => rfl) (fun i => by rw [Tape.look_tab,ite_eq_left (hh i)])

lemma transfer {P : κ→ℕ} {x : κ→T t} (h : q.Moves P t x) {f} (g : b.Instant q f) :
    b.Moves (fun i => P (f i)) t fun i => x (f i) :=
  Can.then_do (g.prep.ease _) ((Can.reindex h f).ambient g.covers)

variable {cl : Paint}
lemma zero : b.Moves W (c cl) (fun _ => 0) := Can.zero
lemma one : b.Moves W sc (fun _ => 1) := Can.one
variable {X Y : ι→ℂ}
lemma add (h : b.Moves W (c cl) X) (g : b.Moves W (c cl) Y) :
    b.Moves W (c cl) fun i => X i+Y i := Can.add h g
lemma mul (h : b.Moves W sc X) (g : b.Moves W (c cl) Y) :
    b.Moves W (c cl) fun i => X i*Y i := Can.mul h g
lemma inv (h : b.Moves W sc X) (k : ∀ i, X i≠0) :
    b.Moves W sc fun i => (X i)⁻¹ := Can.inv h k

end Moves

namespace Nick
variable {x y : ι→ℕ}
lemma wc (n : ℕ) : b.Nick fun _ => n := ⟨Moves.wc n,Small.const _ n⟩

lemma mov (h : b.Nick x) (W : ι→ℕ) : b.Moves W w x := h.close.ease W

lemma congr (h : b.Nick x) (g : ∀ i, x i=y i) :
    b.Nick y := by rwa [← funext g]

lemma transfer {f} {x : κ→ℕ} (h : q.Nick x) (g : b.Instant q f) :
    b.Nick fun i => x (f i) :=
  ⟨h.close.transfer g,(h.small.reindex _).trans g.covers⟩

lemma add (h : b.Nick x) (g : b.Nick y) : b.Nick fun i => x i+y i :=
  ⟨Can.plus h.close g.close h.small g.small,h.small.add g.small⟩
lemma sub (h : b.Nick x) (g : b.Nick y) : b.Nick fun i => x i-y i :=
  ⟨Can.minus h.close g.close h.small,h.small.sub⟩
lemma mul (h : b.Nick x) (g : b.Nick y) : b.Nick fun i => x i*y i :=
  ⟨Can.times h.close g.close h.small g.small,h.small.mul g.small⟩
lemma div (h : b.Nick x) (g : b.Nick y) : b.Nick fun i => x i/y i :=
  ⟨Can.dvdW h.close g.close h.small,h.small.div⟩
lemma residue (h : b.Nick x) (g : b.Nick y) : b.Nick fun i => x i%y i :=
  ⟨Can.modW h.close g.close h.small,h.small.mod⟩
lemma digit (h : b.Nick x) : b.Digit x :=
  ⟨PolyCan.of_can h.close (Small.const _ _),h.small⟩
end Nick

lemma envNow (b : Bench m ι) : b.Moves W b.tray b.env := Can.id
lemma cherry (b : Bench m ι) (x : ι→T t) : (b.extend t x).Moves W t x := Can.second
lemma pie (b : Bench m ι) (x : ι→T t) : (b.extend t x).Moves W b.tray b.env :=
  Can.first
lemma caseM {v : ι→T s} (h : b.Moves W t x) (g : (b.extend t x).Moves W s v) :
    b.Moves W s v := Can.bind h g

namespace Instant
variable {f : ι→κ}

lemma next (h : b.Instant q f) {p : κ→μ} (g : q.Instant z p) :
    b.Instant z fun i => p (f i) :=
  ⟨g.prep.transfer h,(g.covers.reindex _).trans h.covers⟩
lemma extend (b : Bench m ι) (x : ι→T t) : (b.extend t x).Instant b id :=
  ⟨pie b x,Small.self _⟩
lemma along (b : Bench m ι) (f : κ→ι) : (b.along f).Instant b f :=
  ⟨envNow (b.along f),Small.self _⟩
lemma scan (b : Bench m ι) (n : ι→ℕ) : (b.scan n).Instant b During.i :=
  (Instant.extend _ (t:=w) (During.j (n:=n))).next (Instant.along b During.i)
lemma climbs (b : Bench m ι) (n : ι→ℕ) (x : ι → ℕ → T t) :
    (b.climbs n t x).Instant b During.i :=
  (Instant.extend _ (t:=p w t) (fun i : During n => (i.j,x i.i i.j))).next (Instant.along b During.i)
lemma supply (h : b.Instant q f) (x : κ→T t)
    (hx : b.Moves (fun _ => 0) t (fun i => x (f i))) :
    b.Instant (q.extend t x) f := ⟨h.prep.pair hx,h.covers⟩
lemma select {n : κ→ℕ} {f : ι→During n} (h : b.Instant q (fun i => (f i).i))
    (g : b.Moves (fun _ => 0) w (fun i => (f i).j)) :
    b.Instant (q.scan n) f := ⟨h.prep.pair g,h.covers⟩
end Instant

lemma chop {n : ι→ℕ} (h : b.Nick n) :
    (b.scan n).Nick During.j :=
  ⟨cherry (t:=w) _ During.j,
    (h.small.reindex During.i).mono (fun d : During n => d.hj.le)⟩

lemma stride {n : ι→ℕ} (h : b.Nick n) (x : ι → ℕ → T t) :
    (b.climbs n t x).Nick During.j :=
  ⟨(cherry (W:=fun _ => 0) _ (t:=p w t) (fun d : During n => (d.j,x d.i d.j))).fst,
    (chop h).small⟩
lemma tokenNow (b : Bench m ι) (n : ι→ℕ) (x : ι → ℕ → T t) :
    (b.climbs n t x).Moves (fun _ => 0) t (fun i => x i.i i.j) :=
  (cherry (t:=p w t) (W:=fun _ => 0) _ (fun d : During n => (d.j,x d.i d.j))).snd

variable {n : ι→ℕ} {u : ι → ℕ → ℕ}

theorem arrayM (h : b.Nick n) (f : ι→ℕ→T t)
    (hs : (b.scan n).Moves (fun d => u d.i d.j) t (fun d => f d.i d.j)) :
    b.Moves (fun i => n i + ∑ j ∈ range (n i), u i j) (a t)
      (fun i => Tape.tab (n i) (f i)) := by
  have hh := Can.tab (v:=f) (uB:=u) h.close hs h.small
  simpa only [Nat.zero_add,Moves] using hh

theorem arrayNow (h : b.Nick n) (f : ι→ℕ→T t)
    (hs : (b.scan n).Moves (fun _ => 0) t (fun d => f d.i d.j)) :
    b.Moves n (a t) (fun i => Tape.tab (n i) (f i)) := by
  simpa only [Nat.add_zero,sum_const_zero] using arrayM (u:=fun _ _ => 0) h f hs

theorem scatterNow (h : b.Nick n) (f : ι → ℕ → ℕ × T t)
    (hs : (b.scan n).Moves (fun _ => 0) (p w t) (fun d => f d.i d.j)) :
    b.Moves n (a t) (fun i => Tape.sow (n i) (n i) t.blank (f i)) := by
  have H := Can.sow (v:=f) (uB:=fun _ _ => 0) h.close h.close hs h.small h.small
  simp only [Nat.add_zero,Nat.zero_add,sum_const_zero] at H
  exact H.weaken ((Dom.self n).add (Dom.self n))

theorem repeatM (h : b.Nick n) (f : ι → ℕ → T t)
    (hb : b.Moves (fun _ => 0) t fun i => f i 0)
    (hh : (b.climbs n t f).Moves (fun d => u d.i d.j) t fun d => f d.i (d.j+1)) :
    b.Moves (fun i => n i+∑ j ∈ range (n i), u i j) t fun i => f i (n i) := by
  have H := Can.loop (v:=f) (uB:=u) h.close hb hh h.small
  simpa only [Nat.add_zero,Nat.zero_add,Moves] using H

theorem inspectz (h : b.Nick n)
    (hg : (b.along (Subtype.val (p:=fun i => n i = 0))).Moves
      (fun i => W i.val) t (fun i => x i.val))
    (hj : (b.along (Subtype.val (p:=fun i => n i ≠ 0))).Moves
      (fun i => W i.val) t (fun i => x i.val)) :
    b.Moves W t x := Can.testz (h.mov W) hg hj

end Bench

end
end PowerSaving.RAM

end OAI
end
end

section
section
namespace OAI

/-! Primitive O(n) and O(polylog(n)) algorithms for parameters. -/
namespace PowerSaving.RAM
open Ty Finset
noncomputable section

-- halving and log. All-natural iterations.
def tallyH (n : ℕ) : ℕ → ℕ×ℕ
  | 0 => (n,0)
  | k+1 => let p := tallyH n k
           (p.1 / 2,p.2+(if 1<p.1 then 1 else 0))

namespace tallyH

lemma small (n k : ℕ) : (tallyH n k).1 ≤ n ∧ (tallyH n k).2 ≤ k := by
  induction k with
  | zero => exact ⟨le_rfl,le_rfl⟩
  | succ k ih => simp only [tallyH]; split <;> omega

lemma tally (n k : ℕ) :
    Nat.log 2 n = Nat.log 2 (tallyH n k).1 + (tallyH n k).2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [tallyH]; split
    · rename_i H
      conv_lhs => rw [ih,Nat.log_of_one_lt_of_le Nat.one_lt_two H]
      omega
    · rename_i H
      rw [Nat.log_of_lt (show (tallyH n k).1/2<2 by omega)]
      have hx := Nat.log_of_lt (b:=2) (show (tallyH n k).1<2 by omega)
      rw [hx] at ih; omega

lemma quota (n k : ℕ) :
    (tallyH n k).1 ≤ n-k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [tallyH]; omega

lemma end_eq (n : ℕ) : (tallyH n n).2 = Nat.log 2 n := by
  have H := tally n n
  rw [Nat.log_of_lt (show (tallyH n n).1<2 by have := quota n n; omega)] at H
  omega
end tallyH

namespace Bench
variable {m : Bool} {ι : Type U} {b : Bench m ι} {n k : ι→ℕ}

lemma Nick.cmp (h : b.Nick n) (g : b.Nick k) :
    b.Nick fun i => if n i < k i then 1 else 0 :=
  ⟨Can.wlt h.close g.close,(Small.const _ 1).mono fun i => by split <;> omega⟩

lemma Nick.logM (h : b.Nick n) :
    b.Moves n w fun i => Nat.log 2 (n i) := by
  let V (i : ι) j : T (p w w) := tallyH (n i) j
  have F := Instant.climbs b n V (t:=p w w)
  have hk := tokenNow b n V
  have hb := (h.transfer F).small
  let D := b.climbs n (p w w) V
  have hx : D.Nick fun i => (V i.i i.j).1 :=
    ⟨hk.fst,hb.mono fun i => (tallyH.small _ _).1⟩
  have hy : D.Nick fun i => (V i.i i.j).2 :=
    ⟨hk.snd,hb.mono fun i => ((tallyH.small _ _).2).trans i.hj.le⟩
  have hh := repeatM h V (h.close.pair (Moves.wc 0)) (u:=fun _ _ => 0)
    ((hx.div (Nick.wc 2)).close.pair (hy.add ((Nick.wc 1).cmp hx)).close)
  simp only [sum_const_zero,Nat.add_zero] at hh
  exact hh.snd.congr fun i => tallyH.end_eq _

lemma Nick.numeralM (h : b.Nick n) :
    b.Moves n sc fun i => (n i:ℂ) := by
  let V (i : ι) (j : ℕ) : T sc := (j:ℂ)
  have H := repeatM h V (u:=fun _ _ => 0)
    (Moves.zero.congr (fun _ => by simp [V])) (((tokenNow b n V).add Moves.one).congr
      (fun _ => by simp [V]))
  simpa only [sum_const_zero,Nat.add_zero] using H
end Bench
end
end PowerSaving.RAM

end OAI
end
end

section
section
namespace OAI

section
namespace ExactFourier

end ExactFourier
end

end OAI
end
end

section
section
namespace OAI

/-! Main proof targets. -/
namespace PowerSaving
noncomputable section
open RAM RAM.Ty Filter Asymptotics













end
end PowerSaving

end OAI
end
end

section
section
namespace OAI

/- Elementary finite Fourier formulas.
Values beyond a given length are irrelevant. Using natural ranges eases index arithmetic. -/
namespace PowerSaving
open Complex Matrix Finset
noncomputable section

abbrev Line := ℕ → ℂ

namespace Spectral

def freq (n : ℕ) (u : ℂ) (x : Line) : Line :=
  fun i => ∑ j ∈ range n, u ^ (i*j) * x j

def winds (n : ℕ) (u : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => u ^ (i.val*j.val)

def front (n : ℕ) (x : Line) : Vec n := fun i => x i.val

lemma root_primitive (n : ℕ) (hn : 0 < n) : IsPrimitiveRoot (root n) n :=
  Complex.isPrimitiveRoot_exp n (by omega)

lemma root_four : root 4 = I := by
  unfold root ExactFourier.zeta
  convert! Complex.exp_pi_div_two_mul_I using 2
  all_goals try with_reducible_and_instances rfl
  push_cast
  ring

lemma root_mul_pow (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    (root (m*n))^m = root n := by
  unfold root ExactFourier.zeta
  rw [← exp_nat_mul]
  have hm' : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn' : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  congr 1
  push_cast
  field_simp

lemma root_factor {n m : ℕ} (hn : 0<n) (hm : m ∣ n) :
    (root n)^(n/m)=root m := by
  have h := Nat.div_mul_cancel hm
  have h1 : m ≠ 0 := by
    intro g; simp [g] at h; omega
  have h2 : n/m ≠ 0 := by
    intro g; simp [g] at h; omega
  exact ((congrArg (fun a : ℕ => root a ^ (n/m)) h).symm).trans
    (root_mul_pow (n/m) m (Nat.pos_of_ne_zero h2) (Nat.pos_of_ne_zero h1))

lemma power_mod {u : ℂ} {n : ℕ} (hu : u^n=1) (i : ℕ) :
    u^(i%n)=u^i := by
  have h := congrArg (fun a : ℕ => u^a) (Nat.mod_add_div i n)
  simpa [pow_add, pow_mul, hu] using h

lemma norm_of_root {n : ℕ} {u : ℂ} (hn : 0<n) (hu : u^n=1) :
    ‖u‖=1 :=
  (pow_left_inj₀ (norm_nonneg _) (by norm_num) (by omega : n ≠ 0)).mp (by rw [← norm_pow,
    hu, norm_one, one_pow])

lemma conj_of_root {n : ℕ} {u : ℂ} (hn : 0<n) (hu : u^n=1) :
    (starRingEnd ℂ) u = u⁻¹ := by
  have h := norm_of_root hn hu
  have g : normSq u = 1 := by rw [← Complex.sq_norm, h, one_pow]
  exact (inv_eq_of_mul_eq_one_right (by rw [Complex.mul_conj,g,Complex.ofReal_one])).symm

lemma freq_congr {n : ℕ} {x y : Line} (h : ∀ i < n, x i=y i) (u : ℂ) :
    freq n u x = freq n u y := by
  funext j
  exact sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

lemma freq_add (n : ℕ) (u : ℂ) (x y : Line) :
    freq n u (x+y) = freq n u x + freq n u y := by
  ext i; simp [freq, mul_add, sum_add_distrib]

lemma freq_period {n : ℕ} {u : ℂ} (hu : u^n=1) (x : Line) (i : ℕ) :
    freq n u x (n+i) = freq n u x i := by
  simp only [freq, add_mul,pow_add,pow_mul,hu,one_pow,one_mul]

-- Orthogonality in inverse formula
lemma orth {n : ℕ} {u : ℂ} (hu : IsPrimitiveRoot u n) (i j : ℕ)
    (hi : i<n) (hj : j<n) :
    (∑ l ∈ range n, u⁻¹ ^ (i*l) * u ^ (l*j)) =
    if i=j then (n:ℂ) else 0 := by
  have hz : u ≠ 0 := hu.ne_zero (by omega)
  have form (l : ℕ) :
      u⁻¹ ^ (i*l) * u ^ (l*j)=(u^j/u^i)^l := by
    rw [Nat.mul_comm l j]
    simp only [pow_mul, div_pow, inv_pow]
    ring
  simp_rw [form]
  by_cases h : i=j
  · simp [h, hz]
  · rw [ite_eq_right h, geom_sum_eq]
    · have a (j : ℕ) : (u^j)^n=1 := by rw [← pow_mul, Nat.mul_comm,pow_mul,hu.pow_eq_one,one_pow]
      rw [div_pow,a,a]
      norm_num
    · intro hh
      exact h (hu.pow_inj hi hj ((div_eq_one_iff_eq (pow_ne_zero _ hz)).mp hh).symm)

lemma freq_back {n : ℕ} {u : ℂ} (hu : IsPrimitiveRoot u n) (x : Line)
    (i : ℕ) (hi : i<n) :
    freq n u⁻¹ (freq n u x) i = n * x i := by
  simp only [freq,mul_sum]
  rw [sum_comm]
  simp only [← mul_assoc,← sum_mul]
  refine Eq.trans (b := ∑ j ∈ range n, (if i=j then (n:ℂ) else 0) * x j) ?_ ?_
  · exact sum_congr rfl fun j hj => by rw [orth hu i j hi (mem_range.mp hj)]
  · simp [ite_mul, hi]

lemma freq_inv {n : ℕ} {u : ℂ} (hu : IsPrimitiveRoot u n) (x : Line)
    (i : ℕ) (hi : i<n) :
    (n:ℂ)⁻¹ * freq n u⁻¹ (freq n u x) i = x i := by
  rw [freq_back hu x i hi, ← mul_assoc, inv_mul_cancel₀,one_mul]
  exact Nat.cast_ne_zero.mpr (by omega)

-- Circulant acts by difference of row & column
def predAt (n i j : ℕ) := if j ≤ i then i-j else i+n-j

lemma pred_lt {n i j : ℕ} (hi : i<n) (hj : j<n) :
    predAt n i j < n := by unfold predAt; split <;> omega

lemma sum_pred (f : ℕ → ℂ) (n j : ℕ) (hj : j<n) :
    ∑ i ∈ range n, f (predAt n i j) = ∑ i ∈ range n, f i := by
  refine sum_bij (fun a _ => predAt n a j) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro a ha; exact mem_range.mpr (pred_lt (mem_range.mp ha) hj)
  · simp only [mem_range]; intro a ha b hb h
    unfold predAt at h
    split_ifs at h <;> omega
  · simp only [mem_range]; intro i hi
    by_cases h : i+j<n
    · refine ⟨i+j,h,?_⟩
      unfold predAt; split <;> omega
    · refine ⟨i+j-n,by omega,?_⟩
      unfold predAt; split <;> omega

lemma pow_pred {n : ℕ} {u : ℂ} (hu : u^n=1) {i j : ℕ} (hj : j<n) (k : ℕ) :
    u^(k*i)=u^(k*(predAt n i j))*u^(k*j) := by
  rw [← pow_add,← mul_add]
  unfold predAt; split
  case isTrue h => rw [Nat.sub_add_cancel h]
  case isFalse h =>
    rw [Nat.sub_add_cancel (by omega),mul_add,pow_add,Nat.mul_comm k n, pow_mul u n, hu, one_pow,mul_one]

def cyclic (n : ℕ) (h x : Line) : Line :=
  fun i => ∑ j ∈ range n, h (predAt n i j) * x j

lemma freq_cyclic {n : ℕ} {u : ℂ} (hu : u^n=1) (h x : Line) (k : ℕ) :
    freq n u (cyclic n h x) k = freq n u h k * freq n u x k := by
  have form (j : ℕ) (hj : j ∈ range n) :
      ∑ i ∈ range n, u^(k*i)*(h (predAt n i j) * x j) = freq n u h k * (u^(k*j)*x j) := by
    unfold freq
    rw [← sum_pred (fun i => u^(k*i)*h i) n j (mem_range.mp hj),sum_mul]
    refine sum_congr rfl ?_
    intro i hi
    rw [pow_pred hu (mem_range.mp hj) k]
    ring
  unfold freq
  simp only [cyclic,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl form

-- Binary recursion
lemma sum_eo (n : ℕ) (f : ℕ→ℂ) :
    ∑ i ∈ range (n+n), f i =
    ∑ i ∈ range n, f (2*i) + ∑ i ∈ range n, f (2*i+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show n+1+(n+1)=n+n+1+1 by omega]
    rw [sum_range_succ, sum_range_succ, ih, sum_range_succ, sum_range_succ]
    rw [show n+n=2*n by omega]; ring

lemma freq_eo (n : ℕ) (u : ℂ) (i : ℕ) (x : Line) :
    freq (n+n) u x i =
    freq n (u^2) (fun j => x (2*j)) i +
    u^i * freq n (u^2) (fun j => x (2*j+1)) i := by
  simp only [freq,sum_eo,mul_sum]
  have A (j : ℕ) : i*(2*j)=2*(i*j) := by ring
  simp_rw [mul_add,A,pow_add,mul_one,← pow_mul]
  simp [mul_comm, mul_assoc,mul_left_comm]

lemma even_prim {n : ℕ} {u : ℂ} (hu : IsPrimitiveRoot u (n+n)) :
    IsPrimitiveRoot (u^2) n := by
  have h := hu.pow_of_dvd (p:=2) (by omega) (by exact ⟨n,by omega⟩)
  rwa [show (n+n)/2=n by omega] at h

lemma half_power {n : ℕ} {u : ℂ} (hn : 0<n) (hu : IsPrimitiveRoot u (n+n)) :
    u^n = -1 := by
  have h : (u^n)^2=(1:ℂ)^2 := by rw [pow_two,← pow_add, hu.pow_eq_one, one_pow]
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp h).resolve_left (hu.pow_ne_one_of_pos_of_lt
    (by omega) (by omega))

lemma freq_eo' {n : ℕ} {u : ℂ} (hn : 0<n) (hu : IsPrimitiveRoot u (n+n))
    (i : ℕ) (x : Line) :
    freq (n+n) u x (n+i) =
    freq n (u^2) (fun j => x (2*j)) i -
    u^i * freq n (u^2) (fun j => x (2*j+1)) i := by
  rw [freq_eo, freq_period (even_prim hu).pow_eq_one,
    freq_period (even_prim hu).pow_eq_one, pow_add, half_power hn hu]
  ring

end Spectral
end
end PowerSaving

end OAI
end
end

section
section
namespace OAI

/- Positive/negative chirps and consequence for linear convolution. -/
namespace PowerSaving
open Finset Complex Matrix
noncomputable section

namespace Spectral

-- ret true for inverse signs
def pr : Bool→ℕ→ℂ
  | false => root
  | true => fun n => (root n)⁻¹

lemma primitive_pr (n : ℕ) (hn : 0<n) (r : Bool) :
    IsPrimitiveRoot (pr r n) n := by
  cases r
  · exact root_primitive n hn
  · exact (root_primitive n hn).inv
lemma twice_pr (n : ℕ) (hn : 0<n) (r : Bool) :
    (pr r (2*n))^2 = pr r n := by
  cases r with
  | false => exact root_mul_pow 2 n (by norm_num) hn
  | true => simp [pr,inv_pow,root_mul_pow 2 n (by norm_num) hn]
lemma cyc_formula {u : ℂ} {n : ℕ} (hu : IsPrimitiveRoot u n) (x h : Line) {i} (hi : i<n) :
    (n:ℂ)⁻¹ * freq n u⁻¹ (fun j => freq n u h j * freq n u x j) i =
    cyclic n h x i := by
  simp_rw [← freq_cyclic hu.pow_eq_one]
  exact freq_inv hu (cyclic n h x) i hi

lemma range_pad (n N : ℕ) (h : n ≤ N) (x : Line) :
    ∑ i ∈ range N, (if i < n then x i else 0) = ∑ i ∈ range n,x i := by
  induction N, h using Nat.le_induction with
  | base =>
    exact sum_congr rfl fun i hi => ite_eq_left (mem_range.mp hi)
  | succ m hm ih => rw [sum_range_succ,ih,ite_eq_right (not_lt.mpr hm),add_zero]

def epschirp (z : ℂ) : Line := fun i => z ^ (i*i)

lemma eps_eq_sq (z : ℂ) (h : z≠0) (i j k : ℕ)
    (hk : i=j+k ∨ j=i+k) :
    epschirp z i * (epschirp z k)⁻¹ * epschirp z j = (z^2)^(i*j) := by
  have hh : i*i+j*j=2*(i*j)+k*k := by rcases hk with rfl|rfl <;> ring
  unfold epschirp
  rw [show z^(i*i) * (z^(k*k))⁻¹ * z^(j*j)=z^(i*i+j*j)*(z^(k*k))⁻¹ by
    rw [pow_add]; ring, hh,pow_add,mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ h),mul_one,
    pow_mul]

def chirp_seed (n : ℕ) (z : ℂ) (x : Line) : Line :=
  fun i => if i<n then epschirp z i * x i else 0

def legdist (n N : ℕ) (i : ℕ) := if i < n then i else N-i

def fall (n N : ℕ) (z : ℂ) : Line :=
  fun i => (epschirp z (legdist n N i))⁻¹

lemma chirp (z : ℂ) (h : z≠0) (x : Line) {n N : ℕ} (hn : 2*n≤N) (i : ℕ) (hi : i<n) :
    epschirp z i * (cyclic N (fall n N z) (chirp_seed n z x) i) =
    freq n (z^2) x i := by
  have hh (j : ℕ) (hj : j<n) :
      epschirp z i * (fall n N z (predAt N i j) * (epschirp z j * x j)) =
      (z^2)^(i*j)*x j := by
    unfold fall; rw [← mul_assoc,← mul_assoc]
    rw [eps_eq_sq z h i j _ ?_]
    unfold legdist predAt; split_ifs <;> omega
  simp only [cyclic,chirp_seed,mul_sum,mul_ite,mul_zero,freq]
  rw [range_pad n N (by omega)]
  exact sum_congr rfl fun j hj => hh j (mem_range.mp hj)

def pointC (n : ℕ) (u : ℂ) (h x : Line) : Line :=
  fun i => freq n u h i * freq n u x i

def fetchC (n : ℕ) (u : ℂ) (h x : Line) : Line :=
  freq n u⁻¹ (pointC n u h x)

lemma chirps (n N : ℕ) (hn : 0<n) (hh : 2*n ≤ N) (ret : Bool) (x : Line)
    (i : ℕ) (hi : i<n) :
    let z := pr ret (2*n)
    epschirp z i * ((N:ℂ)⁻¹ * fetchC N (pr false N) (fall n N z) (chirp_seed n z x) i)
      = freq n (pr ret n) x i := by
  have hk := primitive_pr N (by omega) false
  have ht := (primitive_pr (2*n) (by omega) ret).ne_zero (by omega)
  dsimp only [fetchC,pointC]
  unfold pointC
  rw [cyc_formula hk _ _ (by omega),chirp _ ht _ hh _ hi,twice_pr _ hn ret]

def padline (n : ℕ) (x : Line) : Line := fun i => if i<n then x i else 0

lemma conv_pad_row (n : ℕ) (x y : Line) {i : ℕ} (hi : i < 2*n-1) (r : ℕ) (hr : r<n) :
    padline n y (predAt (2*n-1) i r) * x r =
    ∑ j ∈ range n, if r+j=i then x r*y j else 0 := by
  unfold padline predAt
  by_cases h : r ≤ i ∧ i-r<n
  · obtain ⟨h,g⟩ := h
    rw [ite_eq_left h,ite_eq_left g]
    rw [sum_eq_single (i-r)]
    · rw [ite_eq_left (by omega),mul_comm]
    · intro b _ h; rw [ite_eq_right (by omega)]
    · intro k; have := k (mem_range.mpr g); contradiction
  · have hh (j : ℕ) (hj : j ∈ range n) : r+j≠i := by have := mem_range.mp hj; omega
    rw [sum_eq_zero (fun j hj => ite_eq_right (hh j hj))]
    split_ifs <;> first | rw [zero_mul] | omega

lemma cyclic_pad (n : ℕ) (x y : Line) (i : ℕ) (hi : i < 2*n-1) :
    cyclic (2*n-1) (padline n y) (padline n x) i =
    ∑ r ∈ range n, ∑ j ∈ range n, if r+j=i then x r*y j else 0 := by
  unfold cyclic padline
  simp_rw [mul_ite,mul_zero]
  rw [range_pad n (2*n-1) (by omega)]
  exact sum_congr rfl fun j hj => conv_pad_row n x y hi j (mem_range.mp hj)

lemma cyclic_pad_front (n : ℕ) (x y : Line) :
    front (2*n-1) (cyclic (2*n-1) (padline n y) (padline n x)) =
    conv n (front n x) (front n y) := by
  funext i
  simp only [front,cyclic_pad n x y _ i.isLt,conv]
  have hh (r : ℕ) : ∑ j : Fin n,(if r+j.val=i.val then x r*y j.val else 0) =
      ∑ j ∈ range n, if r+j=i.val then x r*y j else 0 :=
    Fin.sum_univ_eq_sum_range (fun j => if r+j=i.val then x r*y j else 0) n
  simp_rw [hh]
  exact (Fin.sum_univ_eq_sum_range (fun r => ∑ j ∈ range n, if r+j=i.val then x r*y j else 0) n).symm

lemma freq_pad_row (n : ℕ) (x y : Line) (i : ℕ) (hi : i < 2*n-1) :
    let N := 2*n-1
    (N:ℂ)⁻¹*freq N (pr true N)
      (pointC N (pr false N) (padline n x) (padline n y)) i
      = cyclic N (padline n y) (padline n x) i := by
  let N := 2*n-1
  have H := cyc_formula (primitive_pr N (by dsimp [N]; omega) false)
    (padline n x) (padline n y) hi
  have h (j : ℕ) : pointC N (pr false N) (padline n x) (padline n y) j =
      freq N (pr false N) (padline n y) j * freq N (pr false N) (padline n x) j :=
    mul_comm _ _
  change (N:ℂ)⁻¹* freq N (pr false N)⁻¹ (pointC _ _ _ _) i = _
  rw [show pointC N (pr false N) (padline n x) (padline n y) =
    (fun j => freq N (pr false N) (padline n y) j * freq N (pr false N) (padline n x) j) from
    funext h]; exact H

def extendLine {n : ℕ} (x : Vec n) : Line := fun i => if h : i<n then x ⟨i,h⟩ else 0
lemma front_exact {n : ℕ} (x : Vec n) : front n (extendLine x) = x := by
  funext i; simp [front,extendLine,i.isLt]

end Spectral
end
end PowerSaving

end OAI
end
end

section
section
namespace OAI

/- Linear preparation of power tables. -/
namespace PowerSaving.RAM
open Ty Finset Spectral
noncomputable section

namespace Bench
variable {ι : Type U} {κ : Type V} {m : Bool} {b : Bench m ι}
  {n k S : ι→ℕ} {t : Ty}

lemma Moves.branch {W : ι→ℕ} {x y : ι→T t}
    (h : b.Moves W w n) (g : b.Moves W t x) (j : b.Moves W t y) :
    b.Moves W t fun i => if n i=0 then x i else y i := by
  let v (i : ι) : T t := if n i=0 then x i else y i
  change b.Moves W t v
  refine Can.testz h ?_ ?_
  · exact Moves.congr (g.transfer (Instant.along b (Subtype.val (p:=fun i => n i=0))))
      fun i => (ite_eq_left i.property).symm
  · exact Moves.congr (j.transfer (Instant.along b (Subtype.val (p:=fun i => n i≠0))))
      fun i => (ite_eq_right i.property).symm

lemma Nick.branch {x y : ι→ℕ} (h : b.Nick n) (g : b.Nick x) (j : b.Nick y) :
    b.Nick fun i => if n i=0 then x i else y i :=
  ⟨h.close.branch g.close j.close,(g.small.add j.small).mono fun i => by split <;> omega⟩

lemma tape_congr_sized {n : ℕ} {α : Type*} {f g : ℕ→α} (h : ∀ j<n,f j=g j) :
    Tape.tab n f=Tape.tab n g :=
  congrArg (fun x : Fin n→α => (⟨n,x⟩:Tape α)) (funext fun i => h i.val i.isLt)

lemma pick_all {n k : ι→ℕ} (x : ι→ℕ→T t)
    (h : b.Moves (fun _ => 0) (a t) fun i => Tape.tab (n i) (x i)) (g : b.Nick k) :
    b.Moves (fun _ => 0) t fun i => if k i<n i then x i (k i) else t.blank :=
  Can.cong (Can.look h g.close) (fun _ => rfl) fun _ => Tape.look_tab _ _ _ _

def tablePow (z : ℂ) (k : ℕ) : T (a sc) :=
  Tape.tab (2^k) fun i => z^i

lemma unit_doubling (k : ℕ) :
    ∑ j ∈ range k,2^(j+1)=2*2^k-2 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [sum_range_succ,ih,pow_succ]
    have : 0 < 2^k := by positivity
    omega

lemma pylon (h : b.Nick k)
    (g : Small b.size fun i => 2^k i) {z : ι→ℂ} (hz : b.Moves (fun _ => 0) sc z) :
    b.Moves (fun i => 2^k i) (a sc) fun i => tablePow (z i) (k i) := by
  let V i j : T (a sc) := tablePow (z i) j
  have F := Instant.climbs b k V (t:=a sc)
  have HB : b.Moves (fun _ => 0) (a sc) fun i => V i 0 :=
    ((arrayNow (Nick.wc 1) (t:=sc) (fun _ _ => 1) Moves.one).weaken (Dom.const _ _)).congr
      fun i => by
        simp only [V,tablePow,pow_zero]
        exact tape_congr_sized fun j hj => by simp [show j=0 by omega]
  have hm := tokenNow b k V
  let R (i : During k) := 2^i.j
  let D := b.climbs k (a sc) V
  have hu : Small D.size R := (g.reindex _).mono fun i =>
    Nat.pow_le_pow_right (by omega) i.hj.le
  have hh : D.Nick R := ⟨hm.len hu,hu⟩
  let Y (i : During k) := 2^(i.j+1)
  have hY : D.Nick Y :=
    (hh.mul (Nick.wc 2)).congr fun i => (pow_succ _ _).symm
  have G := Instant.scan D Y
  have hp := chop hY
  have hr := Moves.pick (t:=sc) (n:=fun i => R i.i) (k:=fun i : During Y => i.j/2)
    (fun i j => z i.i.i ^ j) (hm.transfer G) (hp.div (Nick.wc 2)).close (fun i => by
      have hpp : i.j < Y i.i := i.hj
      simp only [R,Y,pow_succ] at *
      omega)
  have hk := repeatM h V HB (u:=fun _ j => 2^(j+1))
    (arrayNow hY (t:=sc) (fun i j => z i.i ^ j) ((((hp.residue (Nick.wc 2)).close.branch
      (hr.mul hr) ((hr.mul hr).mul (hz.transfer (G.next F))))).congr fun i => by
      let x := z i.i.i
      change (if i.j%2=0 then x^(i.j/2)*_ else _)=_
      by_cases H : i.j%2=0
      · rw [ite_eq_left H,← pow_add,show i.j / 2 + i.j/2=i.j by omega]
      · rw [ite_eq_right H,← pow_add,← pow_succ,show i.j/2+i.j/2+1=i.j by omega]))
  exact hk.weaken ⟨4,fun i => by
    dsimp
    rw [unit_doubling]
    have hh : k i < 2^k i := Nat.lt_two_pow_self
    omega⟩

-- index z^(j*j) for root z order d ≤ table length
lemma square_pow (_h : Small b.size fun i => 2^k i)
    {z : ι→ℂ} {u : ι→ℕ}
    (g : b.Moves (fun _ => 0) (a sc) fun i => tablePow (z i) (k i)) (hk : b.Nick n)
    (hn : ∀ i,0<n i ∧ n i≤2^k i) (hz : ∀ i, z i^n i=1) (hu : b.Nick u) :
    b.Moves (fun _ => 0) sc fun i => epschirp (z i) (u i) :=
  (Moves.pick (t:=sc) (n:=fun i => 2^k i)
    (k:=fun i => (u i*u i)%n i) (fun i j => z i^j) g
    ((hu.mul hu).residue hk).close
    (fun i => lt_of_lt_of_le (Nat.mod_lt _ (hn i).1) (hn i).2)).congr
    fun i => power_mod (hz i) _

-- simple padded array
lemma padM (_h : b.Nick n) (g : b.Nick k) {cl} {x : ι→Line}
    (hx : b.Moves (fun _ => 0) (a (c cl)) fun i => Tape.tab (n i) (x i)) :
    b.Moves k (a (c cl)) fun i => Tape.tab (k i) (padline (n i) (x i)) :=
  arrayNow g _ (pick_all (t:=c cl) (n:=fun i : During k => n i.i)
    (x:=fun (i : During k) j => x i.i j)
    (hx.transfer (Instant.scan b k)) (chop g))
end Bench
end
end PowerSaving.RAM

end OAI
end
end

section
section
namespace OAI

/- Poly-log preparation combinators. Cost polynomial in S, integer sizes in Bench.size. -/
namespace PowerSaving.RAM
open Ty
noncomputable section


namespace Bench
variable {m : Bool} {ι : Type U} {κ : Type V} {b : Bench m ι} {q : Bench m κ} {s t : Ty}

def Dry (b : Bench m ι) (S : ι→ℕ) (t : Ty) (f : ι→T t) : Prop :=
  PolyCan m b.size S b.tray t b.env f

structure Grain (b : Bench m ι) (S f : ι→ℕ) : Prop where
  dry : b.Dry S w f
  small : Small b.size f

variable {S : ι→ℕ}

lemma Moves.dry {W x} (h : b.Moves W t x) (g : Small S W) :
    b.Dry S t x := PolyCan.of_can h g
lemma Moves.dunes {x} (h : b.Moves (fun _ => 0) t x) (S : ι→ℕ) :
    b.Dry S t x := h.dry (Small.const _ 0)
lemma Nick.grain {x} (h : b.Nick x) (S : ι→ℕ) :
    b.Grain S x := ⟨h.close.dunes S,h.small⟩

namespace Dry
variable {x y : ι→T t}

lemma congr (h : b.Dry S t x) (g : ∀ i, x i=y i) :
    b.Dry S t y := by rwa [← funext g]
lemma pair {v : ι→T s} (h : b.Dry S t x) (g : b.Dry S s v) :
    b.Dry S (p t s) fun i => (x i,v i) := PolyCan.pair h g
lemma fst {v : ι→T (p s t)} (h : b.Dry S (p s t) v) :
    b.Dry S s fun i => (v i).1 := PolyCan.fst h
lemma snd {v : ι→T (p s t)} (h : b.Dry S (p s t) v) :
    b.Dry S t fun i => (v i).2 := PolyCan.snd h
lemma wc (n : ℕ) : b.Dry S w fun _ => n := PolyCan.wc n
lemma one : b.Dry S sc fun _ => 1 := PolyCan.one
lemma mul {cl} {x y : ι→ℂ} (h : b.Dry S sc x) (g : b.Dry S (c cl) y) :
    b.Dry S (c cl) fun i => x i*y i := PolyCan.mul h g
lemma inv {x : ι→ℂ} (h : b.Dry S sc x) (g : ∀ i, x i≠0) :
    b.Dry S sc fun i => (x i)⁻¹ := PolyCan.inv h g
lemma transfer {f : ι→κ} {S : κ→ℕ} {x : κ→T t} (h : q.Dry S t x) (g : b.Instant q f) :
    b.Dry (fun i => S (f i)) t fun i => x (f i) :=
  PolyCan.pipe (g.prep.dunes _) (PolyCan.weaken (PolyCan.reindex h f) g.covers (Small.self _))
lemma together {v : ι→T s} (h : b.Dry S t x) (g : (b.extend t x).Dry S s v) :
    b.Dry S s v := PolyCan.bind h g
lemma look {x : ι→Tape (T t)} {n} (h : b.Dry S (a t) x) (g : b.Dry S w n) :
    b.Dry S t fun i => (x i).look (n i) t.blank := PolyCan.look h g
lemma pick {x : ι→ℕ→T t} {n k : ι→ℕ} (h : b.Dry S (a t) fun i => Tape.tab (n i) (x i))
    (g : b.Dry S w k) (hk : ∀ i,k i<n i) :
    b.Dry S t fun i => x i (k i) :=
  (h.look g).congr fun i => by rw [Tape.look_tab, ite_eq_left (hk i)]
lemma testz {f} (h : b.Dry S w f)
    (g : (b.along (Subtype.val (p:=fun i => f i = 0))).Dry (fun i => S i.val) t fun i => x i.val)
    (j : (b.along (Subtype.val (p:=fun i => f i ≠ 0))).Dry (fun i => S i.val) t fun i => x i.val) :
    b.Dry S t x := PolyCan.testz h g j
lemma branch {f} (h : b.Dry S w f) (g : b.Dry S t x) (j : b.Dry S t y) :
    b.Dry S t fun i => if f i = 0 then x i else y i := by
  refine testz h ?_ ?_
  · exact (g.transfer (Instant.along b (Subtype.val (p:=fun i => f i = 0)))).congr
      fun i => (ite_eq_left i.property).symm
  · exact (j.transfer (Instant.along b (Subtype.val (p:=fun i => f i ≠ 0)))).congr
      fun i => (ite_eq_right i.property).symm
end Dry
namespace Grain
variable {x y : ι→ℕ}

lemma wc (n : ℕ) : b.Grain S fun _ => n := (Nick.wc n).grain _
lemma add (h : b.Grain S x) (g : b.Grain S y) :
    b.Grain S fun i => x i+y i :=
  ⟨PolyCan.wadd h.dry g.dry (h.small.add g.small),h.small.add g.small⟩
lemma mul (h : b.Grain S x) (g : b.Grain S y) :
    b.Grain S fun i => x i*y i :=
  ⟨PolyCan.wmul h.dry g.dry (h.small.mul g.small),h.small.mul g.small⟩
lemma div (h : b.Grain S x) (g : b.Grain S y) :
    b.Grain S fun i => x i/y i :=
  ⟨PolyCan.wdiv h.dry g.dry h.small.div,h.small.div⟩
lemma residue (h : b.Grain S x) (g : b.Grain S y) :
    b.Grain S fun i => x i%y i :=
  ⟨PolyCan.wmod h.dry g.dry h.small.mod,h.small.mod⟩
lemma cmp (h : b.Grain S x) (g : b.Grain S y) :
    b.Grain S fun i => if x i<y i then 1 else 0 :=
  ⟨PolyCan.wlt h.dry g.dry,(Small.const _ 1).mono fun i => by split <;> omega⟩
lemma congr (h : b.Grain S x) (g : ∀ i,x i=y i) :
    b.Grain S y := by rwa [← funext g]
lemma transfer {f : ι→κ} {S x : κ→ℕ} (h : q.Grain S x) (g : b.Instant q f) :
    b.Grain (fun i => S (f i)) fun i => x (f i) :=
  ⟨h.dry.transfer g,(h.small.reindex _).trans g.covers⟩
lemma logtwo (h : b.Grain S x) (g : Small S x) :
    b.Grain S fun i => Nat.log 2 (x i) := by
  have hh : (b.extend w x).Nick x := ⟨cherry (t:=w) b x,h.small⟩
  exact ⟨h.dry.together (hh.logM.dry g),h.small.mono fun i => Nat.log_le_self 2 _⟩
end Grain

variable {n : ι→ℕ}
lemma strideG (h : b.Grain S n) (x : ι → ℕ → T t) :
    (b.climbs n t x).Grain (fun i => S i.i) During.j :=
  ⟨PolyCan.fst PolyCan.second,
    (h.small.reindex During.i).mono (fun i : During n => i.hj.le)⟩
lemma chopG (h : b.Grain S n) :
    (b.scan n).Grain (fun i => S i.i) During.j :=
  ⟨PolyCan.second,(h.small.reindex During.i).mono (fun i : During n => i.hj.le)⟩

lemma Dry.token (b : Bench m ι) (n S : ι→ℕ) (x : ι → ℕ → T t) :
    (b.climbs n t x).Dry (fun i => S i.i) t fun i => x i.i i.j :=
  (tokenNow b n x).dunes _

lemma cycleG (h : b.Grain S n) (k : Small S n) (x : ι → ℕ → T t)
    (g : b.Dry S t fun i => x i 0)
    (j : (b.climbs n t x).Dry (fun i => S i.i) t fun i => x i.i (i.j+1)) :
    b.Dry S t fun i => x i (n i) :=
  PolyCan.loop h.dry g j h.small k

lemma arrayG (h : b.Grain S n) (k : Small S n) (x : ι→ℕ→T t)
    (g : (b.scan n).Dry (fun i => S i.i) t fun i => x i.i i.j) :
    b.Dry S (a t) fun i => Tape.tab (n i) (x i) := PolyCan.tab h.dry g h.small k

lemma Grain.twoPow (h : b.Grain S n) (k : Small S n)
    (j : Small b.size fun i => 2^n i) :
    b.Grain S fun i => 2^n i := by
  let v (i : ι) (a : ℕ) : T w := 2^a
  let D := b.climbs n w v
  have hh : D.Grain (fun i => S i.i) fun i => v i.i i.j :=
    ⟨Dry.token b n S v,
      (j.reindex During.i).mono fun i => Nat.pow_le_pow_right (by omega) i.hj.le⟩
  refine ⟨cycleG h k v ?_ ((hh.mul (wc 2)).dry.congr fun i => (pow_succ _ _).symm),j⟩
  simpa only [v,pow_zero] using Dry.wc (b:=b) (S:=S) 1

end Bench
end
end PowerSaving.RAM

end OAI
end
end

section
section
namespace OAI
/-! Elementary tensor of local matrices in Pi indexing. -/

namespace PowerSaving
open Matrix Finset

variable {J : Type*} [Fintype J]
variable {κ : J → Type*} {μ : J → Type*} {ν : J → Type*}
variable {R : Type*} [CommSemiring R]

/-- Matrix tensor product indexed by digit tuples. -/
def digitProd (M : ∀ j, Matrix (κ j) (μ j) R) :
    Matrix ((j:J) → κ j) ((j:J) → μ j) R :=
  fun x y => ∏ j, M j (x j) (y j)

@[simp] theorem digitProd_apply (M : ∀ j, Matrix (κ j) (μ j) R) x y :
    digitProd M x y = ∏ j, M j (x j) (y j) := rfl

/-- Product of Kronecker deltas. -/
theorem prod_delta [∀ j, DecidableEq (κ j)] [DecidableEq ((j:J) → κ j)]
    (x y : (j:J) → κ j) :
    ∏ j:J, (if x j = y j then (1:R) else 0)
    = if x=y then 1 else 0 := by
  classical
  by_cases h : x = y
  · simp [h]
  · rw [ite_eq_right h]
    replace h : ∃ j, x j ≠ y j := Classical.byContradiction (by
      intro nh
      apply h
      push Not at nh
      exact funext nh)
    rcases h with ⟨j,hj⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

theorem digitProd_one [∀ j, DecidableEq (κ j)] [DecidableEq ((j:J) → κ j)] :
    digitProd (fun j:J => (1:Matrix (κ j) (κ j) R)) = 1 := by
  ext x y
  simp only [digitProd_apply, one_apply]
  apply prod_delta

theorem digitProd_diagonal [∀ j, DecidableEq (κ j)] [DecidableEq ((j:J) → κ j)]
    (d : ∀ j, κ j → R) :
    digitProd (fun j => Matrix.diagonal (d j))
      = Matrix.diagonal (fun x => ∏ j, d j (x j)) := by
  classical
  ext x y
  by_cases h : x = y
  · subst y; simp
  · simp only [digitProd_apply, diagonal_apply]
    -- diagonal if i=j then ... else 0
    rw [ite_eq_right h]
    replace h : ∃ j, x j ≠ y j := Classical.byContradiction (by
      intro nh
      apply h
      push Not at nh
      exact funext nh)
    obtain ⟨j,hj⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

theorem digitProd_mul [∀ j, Fintype (μ j)] [DecidableEq J]
    (M : ∀ j, Matrix (κ j) (μ j) R) (N : ∀ j, Matrix (μ j) (ν j) R) :
    digitProd M * digitProd N = digitProd (fun j => M j * N j) := by
  classical
  ext x z
  simp only [digitProd_apply, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun j y => M j (x j) y * N j y (z j))).symm

end PowerSaving

end OAI
end
end

section
section
namespace OAI

/-! Binary orthonormal bases and masks for the fixed saving. -/

namespace PowerSaving.Binary
open Finset Matrix

abbrev F := ZMod 2
abbrev Space (α : Type*) := α → F

lemma bit_cases (x : F) : x=0 ∨ x=1 := by
  fin_cases x
  · left; rfl
  · right; rfl

@[simp] theorem cancel (x : F) : x+x=0 := by
  rcases bit_cases x with rfl | rfl <;> decide

@[simp] theorem binary_cancel {α : Type*} (x : Space α) : x+x=0 := by ext; exact cancel _

section Dot
variable {α : Type*} [Fintype α]

def dot (x y : Space α) := ∑ i : α, x i * y i

theorem dot_symm (x y : Space α) : dot x y = dot y x := by simp [dot, mul_comm]

@[simp] theorem dot_add_left (x y z : Space α) :
    dot (x+y) z = dot x z + dot y z := by simp [dot, add_mul, sum_add_distrib]

@[simp] theorem dot_add_right (x y z : Space α) :
    dot x (y+z) = dot x y + dot x z := by simp [dot, mul_add, sum_add_distrib]

@[simp] theorem dot_smul_left (a : F) (x y : Space α) :
    dot (a • x) y = a * dot x y := by simp [dot, mul_sum, mul_assoc]
@[simp] theorem dot_smul_right (a : F) (x y : Space α) :
    dot x (a • y) = a * dot x y := by rw [dot_symm, dot_smul_left, dot_symm]

@[simp] theorem dot_zero_left (x : Space α) : dot 0 x=0 := by simp [dot]

@[simp] theorem dot_zero_right (x : Space α) : dot x 0=0 := by simp [dot]

theorem dot_sum {β : Type*} (x : Space α) (s : Finset β) (f : β → Space α) :
    dot x (∑ j ∈ s, f j) = ∑ j ∈ s, dot x (f j) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s h ih => simp [h, ih]

variable [DecidableEq α]

def eu (i : α) : Space α := fun j => if i=j then 1 else 0

@[simp] theorem dot_eu_left (x : Space α) (i : α) : dot (eu i) x = x i := by
  simp [dot, eu, ite_mul]
@[simp] theorem dot_eu_right (x : Space α) (i : α) : dot x (eu i) = x i := by
  rw [dot_symm]; simp

end Dot

/-- Represent an orthonormal basis with full index set α. -/
structure OBase (α : Type*) [Fintype α] [DecidableEq α] where
  v : α → Space α
  rows : ∀ i j, dot (v i) (v j) = if i=j then 1 else 0

namespace OBase
variable {α : Type*} [Fintype α] [DecidableEq α]

@[simp] theorem self (A : OBase α) (i : α) : dot (A.v i) (A.v i)=1 := by
  simp [A.rows]

theorem nz (A : OBase α) (i : α) : A.v i ≠ 0 := by
  intro h
  have := A.self i
  simp [h] at this

/-- Orthonormality of columns follows from the square matrix identity. -/
theorem cols (A : OBase α) (i j : α) :
    ∑ k, A.v k i * A.v k j = if i=j then 1 else 0 := by
  let M : Matrix α α F := Matrix.of A.v
  have h : M * Mᵀ = 1 := by
    ext i j
    simpa [M, Matrix.mul_apply, one_apply, dot] using A.rows i j
  have g : Mᵀ * M = 1 := mul_eq_one_comm.mp h
  simpa [M, Matrix.mul_apply, one_apply] using congr_fun (congr_fun g i) j

def canonical (α : Type*) [Fintype α] [DecidableEq α] : OBase α :=
  ⟨eu, fun i j => by simp [eu]⟩

def mat (A : OBase α) (s : Finset α) : Matrix α α F :=
  fun i j => ∑ k ∈ s, A.v k i * A.v k j

@[simp] theorem mat_univ (A : OBase α) : A.mat univ = 1 := by
  ext i j
  simpa only [mat, one_apply] using A.cols i j

theorem mat_sub (A : OBase α) (s t : Finset α) (h : t ⊆ s) :
    A.mat (s \ t) = A.mat s - A.mat t := by
  ext i j
  simpa [mat, eq_sub_iff_add_eq] using
    Finset.sum_sdiff h (f:=fun k => A.v k i * A.v k j)

/-- Projection action. -/
def proj (A : OBase α) (s : Finset α) (x : Space α) : Space α :=
  ∑ k ∈ s, dot (A.v k) x • A.v k

theorem proj_apply (A : OBase α) (s : Finset α) (x : Space α) (i : α) :
    A.proj s x i = ∑ j, A.mat s i j*x j := by
  simp only [mat, proj, Finset.sum_apply, dot, sum_mul, Pi.smul_apply, smul_eq_mul]
  rw [sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  ac_rfl

theorem proj_congr (A B : OBase α) (s t : Finset α) (h : A.mat s = B.mat t) :
    A.proj s = B.proj t := by
  funext x i; rw [proj_apply, h, ← proj_apply]

@[simp] theorem proj_univ (A : OBase α) (x : Space α) : A.proj univ x = x := by
  ext i; simp [proj_apply, one_apply, ite_mul]

theorem dot_proj_omit (A : OBase α) {s : Finset α} {i : α} (x : Space α) (hi : i ∉ s) :
    dot (A.v i) (A.proj s x) = 0 := by
  rw [proj, dot_sum]
  apply sum_eq_zero
  intro j hj
  have h : i ≠ j := by intro hh; exact hi (hh ▸ hj)
  simp [A.rows, h]

section Adapt

/-- Transvection carrying a chosen coordinate vector to a given norm-one t on disjoint support. -/
def tv (w x : Space α) := x + dot w x • w

omit [DecidableEq α] in
theorem tv_isom (w x y : Space α) (h : dot w w = 0) :
    dot (tv w x) (tv w y) = dot x y := by
  simp only [tv, dot_add_right, dot_add_left, dot_smul_right, dot_smul_left, h,
    mul_zero, add_zero]
  rw [dot_symm x w, mul_comm (dot w y), add_assoc, cancel, add_zero]

def acted (A : OBase α) (w : Space α) (h : dot w w=0) : OBase α :=
  ⟨fun i => tv w (A.v i), fun i j => by rw [tv_isom _ _ _ h]; apply A.rows⟩

def adapt (A : OBase α) (i : α) (t : Space α) (h1 : dot t t=1)
    (h2 : dot t (A.v i) = 0) : OBase α :=
  acted A (t + A.v i) (by simp [h1, h2, dot_symm (A.v i) t])

theorem adapt_pivot (A : OBase α) (i : α) (t : Space α)
    (h1 : dot t t=1) (h2 : dot t (A.v i) = 0) :
    (adapt A i t h1 h2).v i = t := by
  simp only [adapt, acted, tv, dot_add_left, h2, A.self, zero_add, one_smul]
  rw [add_comm t, ← add_assoc, binary_cancel, zero_add]

theorem adapt_other (A : OBase α) (i j : α) (t : Space α) (hi : i≠j)
    (h1 : dot t t=1) (h2 : dot t (A.v i)=0) (h3 : dot t (A.v j)=0) :
    (adapt A i t h1 h2).v j = A.v j := by simp [adapt, acted, tv, A.rows, hi, h3]

end Adapt

section Tensor
variable {J H : Type*} [Fintype J] [DecidableEq J] [Fintype H] [DecidableEq H]

def pure (A : J → OBase H) (k : J → H) : Space (J → H) :=
  fun l => ∏ j, (A j).v (k j) (l j)

def tensor (A : J → OBase H) : OBase (J → H) where
  v := pure A
  rows := fun x y => by
    classical
    simp only [pure, dot, ← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun j l => (A j).v (x j) l * (A j).v (y j) l)]
    have hh (j : J) : ∑ l, ((A j).v (x j) l * (A j).v (y j) l) =
        if x j=y j then 1 else 0 := (A j).rows (x j) (y j)
    simpa only [hh] using
      (show ∏ j, (∑ l, ((A j).v (x j) l * (A j).v (y j) l)) = _ by
        simp only [hh]
        apply prod_delta)

theorem mat_rect (A : J → OBase H) (s : J → Finset H) :
    (tensor A).mat (Fintype.piFinset s) = digitProd (fun j => (A j).mat (s j)) := by
  ext x y
  simp only [digitProd_apply, mat, tensor, pure, ← prod_mul_distrib]
  exact (prod_univ_sum s (fun j l => (A j).v l (x j) * (A j).v l (y j))).symm

end Tensor
end OBase

end PowerSaving.Binary

end OAI
end
end

section
section
namespace OAI

/-! Fourier frames on one binary column. We use tensor Hadamard for matrix identities only.
All executed scalar constants are in Q(i). -/
namespace PowerSaving.Binary
open Matrix Finset Complex
noncomputable section

def sign (i : F) : ℂ := if i=0 then 1 else -1
def tint (i : F) : ℂ := if i=0 then 1 else I

lemma sign_add (i j : F) : sign (i+j) = sign i * sign j := by
  rcases bit_cases i with rfl|rfl <;>
    rcases bit_cases j with rfl|rfl <;> simp [sign]

lemma sign_sq (i : F) : sign i * sign i = 1 := by
  rw [← sign_add, cancel]; simp [sign]

lemma tint_add (i j : F) : tint (i+j) = tint i * tint j * sign (i*j) := by
  rcases bit_cases i with rfl|rfl <;>
    rcases bit_cases j with rfl|rfl <;> simp [sign,tint]

lemma tint_sq (i : F) : tint i * tint i = sign i := by
  rcases bit_cases i with rfl|rfl <;> simp [sign,tint]

lemma sign_sum {α : Type*} (v : α → F) (s : Finset α) :
    sign (∑ i ∈ s, v i) = ∏ i ∈ s, sign (v i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [sign]
  | insert i s h ih => simp [h, sign_add, ih]

variable {α : Type*} [Fintype α]

def lum (x : Space α) : ℂ := ∏ i, tint (x i)

@[simp] lemma lum_zero : lum (0 : Space α)=1 := by
  simp [lum,tint]

lemma lum_add (x y : Space α) :
    lum (x+y) = lum x * lum y * sign (dot x y) := by
  simp only [dot, lum, Pi.add_apply, tint_add, prod_mul_distrib, sign_sum]

lemma lum_sq (x : Space α) : lum x * lum x = sign (dot x x) := by
  simp only [dot, lum, ← prod_mul_distrib, sign_sum, tint_sq]
  apply prod_congr rfl
  intro j hj
  rcases bit_cases (x j) with h|h <;> simp [h]

lemma lum_nonzero (x : Space α) : lum x ≠ 0 := by
  have h := lum_sq x
  intro ha
  rw [ha, zero_mul, sign] at h
  split at h <;> norm_num at h

lemma lum_of_unit (x : Space α) (h : dot x x=1) :
    lum x = I ∨ lum x = -I := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [pow_two, lum_sq, h]; simp [sign]

def littleH : Matrix F F ℂ := fun i j => sign (i*j)

def littleH' : Matrix F F ℂ := fun i j => sign (i*j)/2

def ca : ℂ := (1+I)/2
def cb : ℂ := (1-I)/2
def littleC : Matrix F F ℂ := fun i j => if i=j then ca else cb

lemma sum_bits (v : F → ℂ) : ∑ i, v i = v 0 + v 1 := by
  have h : (univ : Finset F) = {0,1} := by
    ext i; rcases bit_cases i with rfl|rfl <;> simp
  rw [h]
  simp

lemma littleH_H' : littleH * littleH' = 1 := by
  ext i j
  rw [Matrix.mul_apply,sum_bits,one_apply]
  rcases bit_cases i with rfl|rfl <;> rcases bit_cases j with rfl|rfl <;>
    norm_num [littleH, littleH', sign]

lemma little_phase :
    littleC * littleH = littleH * diagonal tint := by
  ext i j
  rw [Matrix.mul_apply,sum_bits,Matrix.mul_diagonal]
  rcases bit_cases i with rfl|rfl <;> rcases bit_cases j with rfl|rfl <;>
    simp [littleC, ca, cb, littleH, tint, sign] <;> ring

abbrev CMat (α : Type*) := Matrix (Space α) (Space α) ℂ

def kernel (α : Type*) [Fintype α] : CMat α := digitProd fun _ => littleC

def wal (α : Type*) [Fintype α] : CMat α := digitProd fun _ => littleH
def walI (α : Type*) [Fintype α] : CMat α := digitProd fun _ => littleH'

lemma wal_apply (x y : Space α) : wal α x y = sign (dot x y) := by
  simp [wal, littleH, dot, sign_sum]

variable [DecidableEq α]

lemma wal_right (α : Type*) [Fintype α] [DecidableEq α] :
    wal α * walI α = 1 := by rw [wal, walI, digitProd_mul]; simp_rw [littleH_H',digitProd_one]

lemma wal_left (α : Type*) [Fintype α] [DecidableEq α] :
    walI α * wal α = 1 := mul_eq_one_comm.mp (wal_right α)

def wrap (f : Space α → ℂ) : CMat α := wal α * diagonal f * walI α

lemma wrap_of (M : CMat α) (f : Space α → ℂ)
    (h : M * wal α = wal α * diagonal f) : wrap f = M := by
  rw [wrap, ← h, Matrix.mul_assoc, wal_right, mul_one]

lemma wrap_one : wrap (fun _ : Space α => 1) = 1 := by
  simp_rw [wrap, diagonal_one, mul_one, wal_right]

lemma wrap_mul (f g : Space α → ℂ) :
    wrap f * wrap g = wrap fun x => f x * g x := by
  unfold wrap
  rw [show wal α * diagonal f * walI α * (wal α * diagonal g * walI α) =
        wal α * (diagonal f * (walI α * wal α) * diagonal g) * walI α by
      simp only [Matrix.mul_assoc]]
  rw [wal_left, mul_one]
  simp only [diagonal_mul_diagonal]

lemma wrap_comm (f g : Space α → ℂ) : wrap f * wrap g = wrap g * wrap f := by
  rw [wrap_mul, wrap_mul]; simp_rw [mul_comm]

lemma wrap_lum : wrap (lum : Space α → ℂ) = kernel α := by
  apply wrap_of
  unfold kernel wal
  rw [show diagonal (lum : Space α → ℂ) = digitProd (fun _ => diagonal tint) from
      (digitProd_diagonal fun _ : α => tint).symm,
      digitProd_mul, digitProd_mul]
  simp_rw [little_phase]

def shift (z : Space α) : CMat α :=
  fun i j => if i+z = j then 1 else 0

lemma shift_phase (z : Space α) : shift z = wrap (fun x => sign (dot z x)) := by
  symm
  apply wrap_of
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_diagonal]
  simp [shift, wal_apply, ite_mul, sign_add]

lemma shift_sq (z : Space α) : shift z * shift z = 1 := by
  rw [shift_phase, wrap_mul]
  simp only [sign_sq, wrap_one]

/-- Forward directional factor. -/
def dir (z : Space α) : CMat α := ca • 1 + cb • shift z

lemma dir_phase (z : Space α) : dir z = wrap (fun x => tint (dot z x)) := by
  symm
  apply wrap_of
  have hs : shift z * wal α = wal α * diagonal (fun x => sign (dot z x)) := by
    rw [shift_phase, wrap, Matrix.mul_assoc, wal_left, mul_one]
  unfold dir
  rw [add_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul, hs]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul]
  rcases bit_cases (dot z j) with h|h <;> simp [ca, cb, tint, sign, h] <;> ring

lemma dir_sq (z : Space α) : dir z * dir z = shift z := by
  rw [dir_phase, wrap_mul, shift_phase]; simp only [tint_sq]

/-- Basis independent frame from projection. -/
def frame (A : OBase α) (s : Finset α) := wrap fun x => lum (A.proj s x)

@[simp] lemma frame_univ (A : OBase α) : frame A univ = kernel α := by
  simp [frame, wrap_lum]

@[simp] lemma frame_zero (A : OBase α) : frame A ∅ = 1 := by
  simp [frame, OBase.proj, wrap_one]

lemma frame_congr (A B : OBase α) (s t : Finset α)
    (h : A.mat s = B.mat t) : frame A s = frame B t := by
  rw [frame, frame, OBase.proj_congr A B _ _ h]

/-- Frames are invertible (so cancellation along a path suffices). -/
def unframe (A : OBase α) (s : Finset α) := wrap fun x => (lum (A.proj s x))⁻¹

lemma unframe_right (A : OBase α) (s : Finset α) : frame A s * unframe A s = 1 := by
  rw [frame, unframe, wrap_mul]
  simp [lum_nonzero, wrap_one]

/-- Change when adding one orthogonal line in a fixed mask. -/
def delta (z : Space α) := wrap fun x => lum (dot z x • z)

lemma frame_ins (A : OBase α) (s : Finset α) (i : α) (hi : i ∉ s) :
    frame A (insert i s) = delta (A.v i) * frame A s := by
  rw [delta, frame, frame, wrap_mul]
  have hh (x : Space α) :
      lum (A.proj (insert i s) x) = lum (dot (A.v i) x • A.v i) * lum (A.proj s x) := by
    rw [show A.proj (insert i s) x = dot (A.v i) x • A.v i + A.proj s x by
      unfold OBase.proj; rw [sum_insert hi], lum_add]
    simp [OBase.dot_proj_omit A x hi, sign]
  simp_rw [hh]

lemma delta_pos (z : Space α) (h : lum z = I) :
    delta z = dir z := by
  rw [dir_phase, delta]
  apply congrArg wrap
  funext x
  rcases bit_cases (dot z x) with g|g <;> simp [tint, g, h]

lemma delta_neg (z : Space α) (h : lum z = -I) :
    delta z = shift z * dir z := by
  rw [delta, dir_phase, shift_phase, wrap_mul]
  apply congrArg wrap
  funext x
  rcases bit_cases (dot z x) with g|g <;> simp [tint, sign, g, h]

lemma delta_sq (z : Space α) (h : dot z z=1) : delta z * delta z = shift z := by
  obtain hp|hn := lum_of_unit z h
  · rw [delta_pos z hp, dir_sq]
  · have hh : dir z * shift z = shift z * dir z := by
      rw [dir_phase, shift_phase]; apply wrap_comm
    rw [delta_neg z hn, ← mul_assoc, mul_assoc (shift z) (dir z), hh]
    simp [← Matrix.mul_assoc, shift_sq, dir_sq]

lemma delta_comm (z : Space α) (A : OBase α) (s : Finset α) :
    delta z * frame A s = frame A s * delta z :=
  wrap_comm _ _

end
end PowerSaving.Binary

end OAI
end
end

section
section
namespace OAI

/-! Layer words using the binary kernel copies and scaled-index layers. Exact-width by
a closure property on indices touched (indices outside the width never used and are
identity). Arrays modeled on ℕ. Monomial-slot representation doesn't need a permutation
certificate; it works even for a "gather". -/
namespace PowerSaving.Slant

open Binary Spectral Matrix Finset
noncomputable section

structure Stroke where
  ix : ℕ → ℕ
  dye : Line
  partner : ℕ → ℕ

namespace Stroke

def applyM (u : Stroke) (x : Line) : Line := fun i => u.dye i * x (u.ix i)

def applyC (u : Stroke) (x : Line) : Line := fun i =>
  if u.partner i = i then x i else ca * x i + cb * x (u.partner i)

def send (u : Stroke) (x : Line) := u.applyC (u.applyM x)

structure Sound (u : Stroke) (n : ℕ) : Prop where
  bdix : ∀ i < n, u.ix i < n
  bdp : ∀ i < n, u.partner i < n
  pair : ∀ i, u.partner (u.partner i)=i
  awayix : ∀ i, n ≤ i → u.ix i=i
  awayp : ∀ i, n ≤ i → u.partner i=i
  awayd : ∀ i, n ≤ i → u.dye i=1

namespace Sound
variable {u : Stroke} {n n' : ℕ}

lemma wider (h : u.Sound n) (h' : n ≤ n') : u.Sound n' := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, h.pair, fun i hi => h.awayix i (by omega),
    fun i hi => h.awayp i (by omega), fun i hi => h.awayd i (by omega)⟩
  · rcases lt_or_ge i n with g|g
    · exact (h.bdix i g).trans_le h'
    · rwa [h.awayix i g]
  · rcases lt_or_ge i n with g|g
    · exact (h.bdp i g).trans_le h'
    · rwa [h.awayp i g]

theorem same (h : u.Sound n) (x : Line) (i : ℕ) (hi : n ≤ i) :
    u.send x i=x i := by simp [send,applyC,h.awayp i hi,applyM,h.awayix i hi,h.awayd i hi]

theorem send_congr (h : u.Sound n) {x y : Line} (H : ∀ i<n, x i=y i) :
    ∀ i<n, u.send x i=u.send y i := by
  have g (i : ℕ) (hi : i<n) : u.applyM x i=u.applyM y i :=
    congr_arg (u.dye i * ·) (H _ (h.bdix i hi))
  intro i hi
  simp only [send,applyC, g i hi,g _ (h.bdp i hi)]

end Sound

def unmark : Stroke := ⟨id,fun _ => 1,id⟩

@[simp] theorem send_unmark (x : Line) : unmark.send x=x := by ext i; simp [send,unmark,applyC,applyM]

theorem sound_unmark (n : ℕ) : unmark.Sound n :=
  ⟨fun _ hi => hi, fun _ hi => hi,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

/-- A scaled lookup; used for monomial slots. -/
def plain (n : ℕ) (l : ℕ→ℕ) (d : Line) : Stroke :=
  ⟨fun i => if i < n then l i else i, fun i => if i < n then d i else 1, id⟩

theorem plain_sound (n : ℕ) (l : ℕ→ℕ) (d : Line)
    (h : ∀ i<n, l i<n) : (plain n l d).Sound n := by
  refine ⟨fun i hi => ?_,fun i hi => hi,fun i => rfl,fun i hi => ?_,
    fun i hi => rfl,fun i hi => ?_⟩ <;> simp [plain, hi, h, Nat.not_lt.mpr]

theorem plain_send (n : ℕ) (l : ℕ→ℕ) (d : Line) (x : Line) (i : ℕ) :
    (plain n l d).send x i=if i<n then d i*x (l i) else x i := by
  by_cases h : i<n <;> simp [send,plain,applyM,applyC,h]

-- parallel sum
def beside (p : ℕ) (u v : Stroke) : Stroke where
  ix i := if i<p then u.ix i else p+v.ix (i-p)
  dye i := if i<p then u.dye i else v.dye (i-p)
  partner i := if i<p then u.partner i else p+v.partner (i-p)

theorem Sound.beside {p q : ℕ} {u v : Stroke} (hu : u.Sound p) (hv : v.Sound q) :
    (Stroke.beside p u v).Sound (p+q) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i => ?_, fun i hi => ?_,
    fun i hi => ?_, fun i hi => ?_⟩
  · unfold Stroke.beside; dsimp; split
    · rename_i h
      have := hu.bdix i h
      omega
    · have := hv.bdix (i-p) (by omega)
      omega
  · unfold Stroke.beside; dsimp; split
    · rename_i h
      have := hu.bdp i h
      omega
    · have := hv.bdp (i-p) (by omega)
      omega
  · by_cases h : i<p
    · simp only [Stroke.beside,h,↓reduceIte, hu.bdp i h, hu.pair]
    · have HH := hv.pair (i-p)
      simp [Stroke.beside,h,HH,Nat.not_lt.mpr]
      omega
  · simp only [Stroke.beside, ite_eq_right (show ¬i<p by omega),
      hv.awayix _ (show q ≤ i-p by omega)]
    omega
  · simp only [Stroke.beside, ite_eq_right (show ¬i<p by omega),
      hv.awayp _ (show q ≤ i-p by omega)]
    omega
  · simp only [Stroke.beside, ite_eq_right (show ¬i<p by omega),
      hv.awayd _ (show q ≤ i-p by omega)]

def drift (p : ℕ) (x : Line) : Line := fun i => x (p+i)

theorem beside_left (p : ℕ) (u v : Stroke) (hu : u.Sound p) (x : Line)
    (i : ℕ) (hi : i<p) : (beside p u v).send x i=u.send x i := by
  simp only [send,applyM,applyC,beside,ite_eq_left hi,ite_eq_left (hu.bdp i hi)]

theorem beside_right (p : ℕ) (u v : Stroke) (x : Line) :
    drift p ((beside p u v).send x)=v.send (drift p x) := by
  ext i
  simp [send,applyC,applyM,beside,drift,Nat.not_lt.mpr]

end Stroke

open Stroke

/-- Array of strokes; slots read for t < beats. -/
structure Reel where
  beats : ℕ
  atBeat : ℕ → Stroke

namespace Reel

def reach (p : Reel) (x : Line) : ℕ → Line
  | 0 => x
  | t+1 => (p.atBeat t).send (reach p x t)

def go (p : Reel) (x : Line) := p.reach x p.beats

def Sound (p : Reel) (n : ℕ) : Prop := ∀ t<p.beats, (p.atBeat t).Sound n

namespace Sound

variable {u : Reel} {n n' : ℕ}

lemma wider (h : u.Sound n) (g : n ≤ n') : u.Sound n' :=
  fun t ht => (h t ht).wider g

theorem still (h : u.Sound n) (x : Line) (i : ℕ) (hi : n ≤ i) :
    u.go x i=x i := by
  have H (t : ℕ) (ht : t ≤ u.beats) :
      u.reach x t i=x i := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [reach,(h t (by omega)).same _ i hi, ih (by omega)]
  exact H u.beats le_rfl

end Sound

def wait (d : ℕ) : Reel := ⟨d,fun _ => unmark⟩

@[simp] theorem go_wait (d : ℕ) (x : Line) : (wait d).go x=x := by
  have H (t : ℕ) : (wait d).reach x t=x := by
    induction t <;> simp_all [reach,wait]
  exact H _

theorem sound_wait (d n : ℕ) : (wait d).Sound n := fun _ _ => sound_unmark n

def tick (s : Stroke) : Reel := ⟨1,fun _ => s⟩

@[simp] theorem go_tick (s : Stroke) (x : Line) :
    (tick s).go x=s.send x := rfl

lemma sound_tick {n : ℕ} {s : Stroke} (h : s.Sound n) : (tick s).Sound n := fun _ _ => h

/-- Stack layer sequences, a performed first. -/
def stack (a b : Reel) : Reel :=
  ⟨a.beats+b.beats,fun i => if i<a.beats then a.atBeat i else b.atBeat (i-a.beats)⟩

@[simp] lemma go_stack (a b : Reel) (x : Line) :
    (a.stack b).go x=b.go (a.go x) := by
  have H (t : ℕ) (ht : t ≤ a.beats) :
      (a.stack b).reach x t=a.reach x t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [reach,reach,ih (by omega)]
      simp only [stack,ite_eq_left (show t<a.beats by omega)]
  have G (t : ℕ) :
      (a.stack b).reach x (a.beats+t)=b.reach (a.go x) t := by
    induction t with
    | zero => simpa [go,reach] using H _ le_rfl
    | succ t ih =>
      rw [← add_assoc,reach,reach,ih]
      simp [stack]
  exact G b.beats

lemma Sound.stack {n : ℕ} {a b : Reel} (h : a.Sound n) (g : b.Sound n) :
    (a.stack b).Sound n := by
  intro t ht
  change t<a.beats+b.beats at ht
  unfold Reel.stack; dsimp; split
  · rename_i H; exact h t H
  · exact g _ (by omega)

/-- zip in parallel; used with matching lengths. -/
def parallel (p : ℕ) (a b : Reel) : Reel :=
  ⟨a.beats, fun i => beside p (a.atBeat i) (b.atBeat i)⟩

theorem Sound.parallel {p q : ℕ} {a b : Reel} (h : a.Sound p) (g : b.Sound q)
    (hl : a.beats=b.beats) :
    (Reel.parallel p a b).Sound (p+q) :=
  fun i hi => (h i hi).beside (g i (hl ▸ (by exact hi)))

theorem parallel_left (p : ℕ) (a b : Reel) (h : a.Sound p)
    (x : Line) : ∀ i<p, (parallel p a b).go x i=a.go x i := by
  have H (t : ℕ) (ht : t ≤ a.beats) :
      ∀ i<p, (parallel p a b).reach x t i=a.reach x t i := by
    induction t with
    | zero => intros; rfl
    | succ t ih =>
      intro i hi
      have g := h t (by omega)
      exact (beside_left p _ (b.atBeat t) g _ i hi).trans (g.send_congr (ih (by omega)) i hi)
  exact H a.beats le_rfl

theorem parallel_right (p : ℕ) (a b : Reel) (hl : a.beats=b.beats) (x : Line) :
    drift p ((parallel p a b).go x)=b.go (drift p x) := by
  have H (t : ℕ) : drift p ((parallel p a b).reach x t)=b.reach (drift p x) t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      exact (beside_right p _ _ _).trans (congr_arg ((b.atBeat t).send) ih)
  change drift p ((parallel p a b).reach x a.beats)=_
  rw [H,hl]; rfl

/-- Use at offset p. -/
def atBase (p : ℕ) (a : Reel) : Reel := parallel p (wait a.beats) a

lemma Sound.atBase {q : ℕ} {a : Reel} (h : a.Sound q) (p : ℕ) :
    (Reel.atBase p a).Sound (p+q) :=
  (sound_wait _ _).parallel h rfl

lemma atBase_left (p : ℕ) (a : Reel) (x : Line) (i : ℕ) (hi : i<p) :
    (atBase p a).go x i=x i := by
  rw [atBase,parallel_left p _ a (sound_wait a.beats p) x i hi,go_wait]

lemma atBase_right (p : ℕ) (a : Reel) (x : Line) (i : ℕ) :
    (atBase p a).go x (p+i)=a.go (drift p x) i :=
  congr_fun (parallel_right p (wait a.beats) a rfl x) i

-- layer singleton builders
def swatch (n : ℕ) (d : Line) : Reel :=
  tick (Stroke.plain n id d)

def lace (n : ℕ) (q : ℕ→ℕ) : Reel :=
  tick (Stroke.plain n q (fun _ => 1))

lemma sound_swatch (n : ℕ) (d : Line) : (swatch n d).Sound n :=
  sound_tick (Stroke.plain_sound n _ _ fun _ hi => hi)

lemma go_swatch (n : ℕ) (d : Line) (x : Line) (i : ℕ) (hi : i<n) :
    (swatch n d).go x i=d i*x i := by
  rw [swatch,go_tick, plain_send,ite_eq_left hi]; rfl

lemma sound_lace (n : ℕ) (q : ℕ→ℕ) (h : ∀ i<n, q i<n) : (lace n q).Sound n :=
  sound_tick (Stroke.plain_sound n q _ h)

lemma go_lace (n : ℕ) (q : ℕ→ℕ) (x : Line) (i : ℕ) (hi : i<n) :
    (lace n q).go x i=x (q i) := by
  rw [lace,go_tick, plain_send,ite_eq_left hi,one_mul]

end Reel

end
end PowerSaving.Slant

end OAI
end
end

section
section
namespace OAI

/-! Disjoint interval effects of layer words. In particular a composition of two rectangular
maps can be added by a commutator of adds on an arbitrary-content intermediate. -/
namespace PowerSaving.Slant
open Reel Stroke Spectral
noncomputable section

structure Zone where
  lo : ℕ
  wide : ℕ

namespace Zone
def has (u : Zone) (i : ℕ) : Prop := u.lo ≤ i ∧ i < u.lo+u.wide

instance instDecidableHas (u : Zone) (i : ℕ) : Decidable (u.has i) := by
  unfold has
  infer_instance

def Fits (u : Zone) (v : ℕ) : Prop := ∀ i, u.has i → i<v

lemma fits_of (u : Zone) (n : ℕ) (h : u.lo+u.wide ≤ n) : u.Fits n :=
  fun _ hi => hi.2.trans_le h

def Sep (u v : Zone) : Prop := ∀ i, u.has i → ¬ v.has i

lemma sep_of (u v : Zone) (h : u.lo+u.wide ≤ v.lo) : u.Sep v :=
  fun _ hi hj => Nat.not_lt.mpr (h.trans hj.1) hi.2

lemma Sep.symm {u v : Zone} (h : u.Sep v) : v.Sep u := fun i hi g => h i g hi

lemma inside (u : Zone) {i : ℕ} (hi : i<u.wide) : u.has (u.lo+i) :=
  ⟨by omega,by omega⟩

lemma enter (u : Zone) {i : ℕ} (hi : u.has i) :
    i-u.lo < u.wide := by
  unfold has at hi; omega

lemma identify (u : Zone) {i} (hi : u.has i) : u.lo+(i-u.lo)=i := by
  unfold has at hi; omega

lemma boundary (u : Zone) {i : ℕ} (hi : ¬ u.has i) : i<u.lo ∨ u.lo+u.wide ≤ i := by
  unfold has at hi; omega

/-- Only read entries within 'wide'; other values are ignored. -/
def peek (u : Zone) (x : Line) : Line := drift u.lo x

def slim (u : Zone) (n : ℕ) : Zone := ⟨u.lo,n⟩

lemma slim_has (u : Zone) {n i : ℕ} (hn : n ≤ u.wide)
    (hi : (u.slim n).has i) : u.has i := ⟨hi.1,hi.2.trans_le (by change u.lo+n ≤ _; omega)⟩

lemma Fits.slim {u : Zone} {v n : ℕ} (h : u.Fits v) (hn : n ≤ u.wide) :
    (u.slim n).Fits v := fun i hi => h i (slim_has u hn hi)

lemma Sep.slim_left {u v : Zone} (h : u.Sep v) {n : ℕ} (hn : n ≤ u.wide) :
    (u.slim n).Sep v := fun i hi => h i (slim_has u hn hi)

lemma Sep.slim_right {u v : Zone} (h : u.Sep v) {n : ℕ} (hn : n ≤ v.wide) :
    u.Sep (v.slim n) := (h.symm.slim_left hn).symm

end Zone

/-- f read only first p entries for the first q output entries -/
def Reads (p q : ℕ) (f : Line → Line) : Prop :=
  ∀ x y, (∀ i<p, x i=y i) → ∀ i<q, f x i=f y i

def AdditiveOn (q : ℕ) (f : Line → Line) : Prop :=
  ∀ x y, ∀ i<q, f (x+y) i=f x i+f y i

def minusFn (f : Line→Line) : Line → Line := fun x i => -f x i

structure Spill (r : Reel) (u v : Zone) (f : Line→Line) : Prop where
  adds : ∀ (x : Line) (i), i<v.wide → v.peek (r.go x) i=v.peek x i + f (u.peek x) i
  keeps : ∀ (x : Line) (i), ¬ v.has i → r.go x i=x i

namespace Spill
variable {r : Reel} {u v z : Zone} {f g : Line→Line}

lemma preserves (h : Spill r u v f) (hz : z.Sep v) (x : Line) :
    ∀ i<z.wide, z.peek (r.go x) i=z.peek x i :=
  fun _ hi => h.keeps x _ (hz _ (z.inside hi))

lemma congr (h : Spill r u v f) (hg : ∀ (x : Line), ∀ i<v.wide, f x i = g x i) :
    Spill r u v g :=
  ⟨fun x i hi => (h.adds x i hi).trans (by rw [hg _ i hi]),h.keeps⟩

end Spill

open Zone
/-- The commutator construction. Disjoint x->z, z->y adds. -/
def cameo (a b c d : Reel) : Reel := ((a.stack b).stack c).stack d

lemma sound_cameo (a b c d : Reel) (n) (h : a.Sound n) (g : b.Sound n)
    (p : c.Sound n) (q : d.Sound n) :
    (cameo a b c d).Sound n :=
  ((h.stack g).stack p).stack q

theorem spill_cameo {a b c d : Reel} {u v z : Zone}
    {f g : Line→Line}
    (ha : Spill a u z f) (hb : Spill b z v g)
    (hc : Spill c u z (minusFn f)) (hd : Spill d z v (minusFn g))
    (rf : Reads u.wide z.wide f) (rg : Reads z.wide v.wide g)
    (hh : AdditiveOn v.wide g)
    (huv : u.Sep v) (huz : u.Sep z) (hzv : z.Sep v) :
    Spill (cameo a b c d) u v (g ∘ f) := by
  have middle (x : Line) :
      ∀ i < z.wide, z.peek (c.go (b.go (a.go x))) i = z.peek x i := by
    intro i hi
    have H (j : ℕ) (hj : j < u.wide) :
        u.peek (b.go (a.go x)) j = u.peek x j :=
      (hb.preserves huv _ j hj).trans (ha.preserves huz _ j hj)
    rw [hc.adds _ i hi, hb.preserves hzv _ i hi, ha.adds _ i hi, minusFn, rf _ _ H i hi]
    ring
  constructor
  · intro x i hi
    have H := rg _ _ (middle x) i hi
    have mid : g (z.peek (a.go x)) i=g (z.peek x + f (u.peek x)) i := by
      apply rg
      · intro j hj
        exact ha.adds x j hj
      · exact hi
    simp only [cameo,Reel.go_stack]
    rw [hd.adds _ i hi,minusFn,H, hc.preserves hzv.symm _ i hi, hb.adds _ i hi,
      ha.preserves hzv.symm _ i hi,mid, hh _ _ i hi,Function.comp_apply]
    ring
  · intro x i hi
    simp only [cameo,Reel.go_stack]
    rw [hd.keeps _ i hi]
    by_cases h : z.has i
    · have G := middle x (i-z.lo) (z.enter h)
      simpa [Zone.peek, Stroke.drift,z.identify h] using G
    · rw [hc.keeps _ i h,hb.keeps _ i hi,ha.keeps _ i h]

end
end PowerSaving.Slant

end OAI
end
end

section
section
namespace OAI
/-! Word primitives across equal disjoint intervals. Uniform shear realizations. -/
namespace PowerSaving.Slant

open Zone Reel Stroke Spectral Binary Complex
noncomputable section

/- aligned spells with coordinates u and v -/
def shade (u v : Zone) (f g : Line) : Reel :=
  tick ⟨id, (fun i => if u.has i then f (i-u.lo) else if v.has i then g (i-v.lo)
          else 1),id⟩

def jumps (u v : Zone) (i : ℕ) :=
  if u.has i then v.lo+(i-u.lo)
  else if v.has i then u.lo+(i-v.lo) else i

def snap (u v : Zone) : Reel := tick ⟨id,fun _ => 1,jumps u v⟩

theorem sound_shade {u v : Zone} {f g : Line} {n : ℕ} (h : u.Fits n) (k : v.Fits n) :
    (shade u v f g).Sound n := by
  apply Reel.sound_tick
  refine ⟨fun _ hi => hi,fun _ hi => hi,fun _ => rfl,fun _ _ => rfl,
    fun _ _ => rfl,fun i hi => ?_⟩
  exact (ite_eq_right_iff.mpr fun hu => by
    have := h _ hu; omega).trans (ite_eq_right (fun hv => by have := k _ hv; omega))

lemma jumps_u {u v : Zone} {i} (h : i<u.wide) :
    jumps u v (u.lo+i)=v.lo+i := by simp [jumps,u.inside h]

lemma jumps_v {u v : Zone} (h : u.Sep v) {i} (g : i<v.wide) :
    jumps u v (v.lo+i)=u.lo+i := by
  simp [jumps, v.inside g, h.symm _ (v.inside g)]

lemma sound_snap {u v : Zone} {n : ℕ} (h : u.Fits n) (g : v.Fits n)
    (hv : u.wide=v.wide) (hw : u.Sep v) : (snap u v).Sound n := by
  have H1 (i : ℕ) (hi : u.has i) : jumps u v i=v.lo+(i-u.lo) := by rw [jumps,ite_eq_left hi]
  have H2 (i : ℕ) (hi : v.has i) : jumps u v i=u.lo+(i-v.lo) := by
    rw [jumps,ite_eq_right (hw.symm _ hi), ite_eq_left hi]
  apply sound_tick
  refine ⟨fun i hi => hi, fun i hi => ?_, fun i => ?_, fun i hi => rfl,fun i hi => ?_,
    fun i hi => rfl⟩
  · change jumps u v i<n
    by_cases hk : u.has i
    · rw [H1 i hk]; exact g _ (v.inside (hv ▸ u.enter hk))
    by_cases hk' : v.has i
    · rw [H2 i hk']; exact h _ (u.inside (hv.symm ▸ v.enter hk')) -- dep rewrite?
    · simpa only [jumps,ite_eq_right hk,ite_eq_right hk']
  · change jumps u v (jumps u v i)=i
    by_cases hk : u.has i
    · rw [H1 i hk, jumps_v hw (hv ▸ u.enter hk),u.identify hk]
    by_cases hk' : v.has i
    · rw [H2 i hk', jumps_u (hv.symm ▸ v.enter hk'),v.identify hk']
    · simp only [jumps,ite_eq_right hk,ite_eq_right hk']
  · unfold jumps; dsimp
    split
    · rename_i hk; have := h _ hk; omega
    split
    · rename_i hk; have := g _ hk; omega
    · rfl

abbrev Bicolor := ℂ × ℂ

def twinsAt (u v : Zone) (x : Line) (i : ℕ) : Bicolor := (u.peek x i,v.peek x i)

structure Twins (r : Reel) (u v : Zone) (f : ℕ → Bicolor → Bicolor) : Prop where
  acts : ∀ x i, i<u.wide → twinsAt u v (r.go x) i=f i (twinsAt u v x i)
  waits : ∀ x i, ¬u.has i → ¬v.has i → r.go x i=x i

lemma Twins.stack {r s : Reel} {u v f g} (h : Twins r u v f) (k : Twins s u v g) :
    Twins (r.stack s) u v (fun i x => g i (f i x)) :=
  ⟨fun x i hi => by rw [go_stack, k.acts _ i hi,h.acts _ i hi],fun x i hi gi => by
    rw [go_stack,k.waits _ _ hi gi,h.waits _ _ hi gi]⟩

lemma Twins.congr {r : Reel} {u v f g} (h : Twins r u v f)
    (k : ∀ i<u.wide, ∀ t, f i t=g i t) :
    Twins r u v g :=
  ⟨fun x i hi => (h.acts x i hi).trans (k i hi _),h.waits⟩

section
variable {u v : Zone} (hv : u.wide=v.wide) (hw : u.Sep v)

include hv hw

lemma twins_shade (f g : Line) :
    Twins (shade u v f g) u v (fun i t => (f i * t.1, g i * t.2)) := by
  constructor
  · intro x i hi
    have hp := u.inside hi
    have hh := v.inside (hv ▸ hi)
    simp [shade,twinsAt,Zone.peek,drift,send,applyM,applyC,hp,hh,hw.symm _ hh]
  · intro x i hi hk
    simp [shade,send,applyM,applyC,hi,hk]

lemma twins_snap :
    Twins (snap u v) u v (fun _ t => (ca*t.1+cb*t.2,ca*t.2+cb*t.1)) := by
  constructor
  · intro x i hi
    have hh : u.lo ≠ v.lo := by
      intro g
      have H (i) := hw.symm i
      exact H (v.lo+i) (v.inside (hv ▸ hi)) (by rw [← g]; exact u.inside hi)
    simp [snap,twinsAt,Zone.peek,drift,send,applyC,applyM,
      jumps_u (v:=v) hi,jumps_v hw (hv ▸ hi),hh,Ne.symm hh]
  · intro x i hi hk
    simp [snap,send,applyC,applyM,jumps,hi,hk]

end

def hinge (u v : Zone) : Reel :=
  ((shade u v (fun _ => 1) (fun _ => I)).stack (snap u v)).stack
    (shade u v (fun _ => 1-I) (fun _ => 1+I))

def brick (u v : Zone) : Reel :=
  ((((hinge u v).stack (shade u v (fun _ => -3) (fun _ => 1))).stack
      (hinge u v)).stack (shade u v (fun _ => 2) (fun _ => 1))).stack (hinge u v)

/-- Shear strong when f ≠ 0. -/
def spark (u v : Zone) (f : Line) : Reel :=
  ((shade u v (fun i => (4*f i/5)⁻¹) (fun _ => 1)).stack (brick u v)).stack
    (shade u v (fun i => (-1/8)*(4*f i/5)) (fun _ => -1/6))

def blaze (f : Line) : Line := fun i => 1+ f i * starRingEnd ℂ (f i)

/-- Avoid a coefficient zero test: uniform word for adding f*src. -/
def flash (dst src : Zone) (f : Line) : Reel :=
  (spark dst src (blaze f)).stack (spark dst src (fun i => f i-blaze f i))

section
variable {u v : Zone} {n : ℕ} (h : u.Fits n) (g : v.Fits n)
  (hv : u.wide=v.wide) (hw : u.Sep v)

include h g hv hw

lemma sound_hinge : (hinge u v).Sound n :=
  ((sound_shade h g).stack (sound_snap h g hv hw)).stack (sound_shade h g)

lemma sound_brick : (brick u v).Sound n :=
  have hp := sound_hinge h g hv hw
  ((((hp.stack (sound_shade h g)).stack hp).stack (sound_shade h g)).stack hp)

lemma sound_spark (f : Line) : (spark u v f).Sound n :=
  ((sound_shade h g).stack (sound_brick h g hv hw)).stack (sound_shade h g)

lemma sound_flash (f : Line) : (flash u v f).Sound n :=
  (sound_spark h g hv hw _).stack (sound_spark h g hv hw _)

omit h g

lemma twins_hinge :
    Twins (hinge u v) u v (fun _ t => (t.1+t.2,t.1-t.2)) := by
  unfold hinge
  refine (((twins_shade hv hw _ _).stack (twins_snap hv hw)).stack
    (twins_shade hv hw _ _)).congr ?_
  intro i hi t
  apply Prod.ext
  · apply Complex.ext <;> norm_num [ca,cb,mul_re,mul_im] <;> ring
  · apply Complex.ext <;> norm_num [ca,cb,mul_re,mul_im] <;> ring

lemma twins_brick :
    Twins (brick u v) u v (fun _ t => (-8*t.1-10*t.2,-6*t.2)) := by
  unfold brick
  have hp := twins_hinge hv hw
  refine (((((hp.stack (twins_shade hv hw _ _)).stack hp).stack (twins_shade hv hw _ _)).stack hp)).congr ?_
  intro i hi t
  apply Prod.ext <;> dsimp <;> ring

lemma twins_spark (f : Line) (hh : ∀ i<u.wide, f i ≠ 0) :
    Twins (spark u v f) u v (fun i t => (t.1+f i*t.2,t.2)) := by
  unfold spark
  refine (((twins_shade hv hw _ _).stack (twins_brick hv hw)).stack
    (twins_shade hv hw _ _)).congr ?_
  intro i hi t
  have hz := hh i hi
  apply Prod.ext <;> dsimp
  · field_simp
    ring
  · ring

omit hv hw

lemma blaze_ne (f : Line) (i : ℕ) : blaze f i ≠ 0 := by
  rw [blaze,Complex.mul_conj]
  intro h
  have H := congrArg re h
  simp [normSq_apply] at H
  nlinarith

lemma after_ne (f : Line) (i : ℕ) : f i-blaze f i ≠ 0 := by
  rw [blaze,Complex.mul_conj]
  intro h
  have H := congrArg re h
  simp [normSq_apply] at H
  nlinarith

include hv hw

lemma twins_flash (f : Line) :
    Twins (flash u v f) u v (fun i t => (t.1+f i*t.2,t.2)) := by
  unfold flash
  refine ((twins_spark hv hw (blaze f) (fun i _ => blaze_ne f i)).stack (twins_spark hv hw
    (fun i => f i-blaze f i) (fun i _ => after_ne f i))).congr ?_
  intro i hi t
  apply Prod.ext
  · dsimp <;> ring
  · rfl

lemma spill_flash (f : Line) :
    Spill (flash u v f) v u (fun x i => f i * x i) := by
  have h := twins_flash hv hw f
  constructor
  · intro x i hi
    exact congrArg Prod.fst (h.acts x i hi)
  · intro x i hi
    by_cases hk : v.has i
    · have hh := congrArg Prod.snd (h.acts x (i-v.lo) (hv.symm ▸ v.enter hk))
      simpa [Zone.peek,drift,twinsAt, v.identify hk] using hh
    · exact h.waits x i hi hk

end

@[simp] lemma beats_shade (u v : Zone) (f g : Line) : (shade u v f g).beats=1 := rfl
@[simp] lemma beats_snap (u v : Zone) : (snap u v).beats=1 := rfl
@[simp] lemma beats_hinge (u v : Zone) : (hinge u v).beats=3 := rfl
@[simp] lemma beats_brick (u v : Zone) : (brick u v).beats=11 := rfl
@[simp] lemma beats_spark (u v : Zone) (f : Line) : (spark u v f).beats=13 := rfl
@[simp] lemma beats_flash (u v : Zone) (f : Line) : (flash u v f).beats=26 := rfl

end
end PowerSaving.Slant

end OAI
end
end

section
section
namespace OAI

namespace PowerSaving.Slant
open Reel Stroke Zone Spectral
noncomputable section

def initial (n : ℕ) : Zone := ⟨0,n⟩
def ending (n : ℕ) : Zone := ⟨n,n⟩

lemma half_fits (n : ℕ) : (initial n).Fits (n+n) ∧ (ending n).Fits (n+n) :=
  ⟨fits_of _ _ (by change 0+n ≤ _; omega),fits_of _ _ le_rfl⟩
lemma half_sep (n : ℕ) : (initial n).Sep (ending n) :=
  sep_of _ _ (by change 0+n ≤ n; omega)

def deal (n i : ℕ) := if i<n then 2*i else 2*(i-n)+1

def foldPair (n : ℕ) (u : ℂ) : Reel :=
  (shade (initial n) (ending n) (fun _ => 1) (fun i => u^i)).stack
    (hinge (initial n) (ending n))

def duo (n : ℕ) (u : ℂ) (r : Reel) : Reel :=
  ((lace (n+n) (deal n)).stack (parallel n r r)).stack (foldPair n u)

def pulse : ℕ → ℂ → Reel
  | 0,_ => wait 0
  | d+1,u => duo (2^d) u (pulse d (u^2))

lemma sound_foldPair (n : ℕ) (u : ℂ) : (foldPair n u).Sound (n+n) :=
  ((sound_shade (half_fits n).1 (half_fits n).2).stack
    (sound_hinge (half_fits n).1 (half_fits n).2 rfl (half_sep n)))

lemma sound_duo (n : ℕ) (u : ℂ) (r : Reel) (h : r.Sound n) :
    (duo n u r).Sound (n+n) :=
  ((sound_lace (n+n) (deal n) (by
    intro i hi
    unfold deal
    split <;> omega)).stack (h.parallel h rfl)).stack (sound_foldPair n u)

lemma sound_pulse (d : ℕ) (u : ℂ) : (pulse d u).Sound (2^d) := by
  induction d generalizing u with
  | zero => exact sound_wait 0 _
  | succ d ih =>
    rw [pulse, pow_succ (2:ℕ) d, mul_two]
    exact sound_duo _ u _ (ih _)

lemma beats_duo (n : ℕ) (u : ℂ) (r : Reel) : (duo n u r).beats=r.beats+5 := by
  change 1+r.beats+(1+3)=_
  omega

lemma beats_pulse (d : ℕ) (u : ℂ) : (pulse d u).beats=5*d := by
  induction d generalizing u with
  | zero => rfl
  | succ d ih =>
    rw [pulse, beats_duo,ih]; omega

def Flows (r : Reel) (n : ℕ) (f : Line→Line) : Prop :=
  ∀ x, ∀ i<n, r.go x i=f x i

lemma go_foldPair (n : ℕ) (u : ℂ) (x : Line) (i : ℕ) (h : i<n) :
    let z := (foldPair n u).go x
    z i = x i + u^i*x (n+i) ∧
    z (n+i) = x i - u^i*x (n+i) := by
  have hh := ((twins_shade (u:=initial n) (v:=ending n) rfl (half_sep n) (fun _ => 1)
    (fun i => u^i)).stack (twins_hinge rfl (half_sep n))).acts x i h
  simpa [foldPair,twinsAt,Zone.peek,drift,initial,ending,
    Prod.mk.injEq] using hh

lemma flows_duo (n : ℕ) (u : ℂ) (r : Reel) (hn : 0<n)
    (hu : IsPrimitiveRoot u (n+n)) (h : r.Sound n) (hf : Flows r n (freq n (u^2))) :
    Flows (duo n u r) (n+n) (freq (n+n) u) := by
  intro x
  let y := (lace (n+n) (deal n)).go x
  let z := (parallel n r r).go y
  have A (i : ℕ) (hi : i<n) : y i=x (2*i) := by
    rw [show y=(lace (n+n) (deal n)).go x from rfl,go_lace _ _ _ _ (by omega),
      deal,ite_eq_left hi]
  have B (i : ℕ) (hi : i<n) : drift n y i=x (2*i+1) := by
    unfold drift y
    rw [go_lace _ _ _ _ (by omega),deal]
    simp
  have U (i : ℕ) (hi : i<n) : z i=freq n (u^2) (fun j => x (2*j)) i := by
    unfold z
    rw [parallel_left n r r h y i hi,hf y i hi, freq_congr (y:=fun j => x (2*j)) A]
  have V (i : ℕ) (hi : i<n) : z (n+i)=freq n (u^2) (fun j => x (2*j+1)) i := by
    change drift n ((parallel n r r).go y) i=_
    rw [parallel_right n r r rfl,hf _ i hi,freq_congr B]
  intro i hi
  simp only [duo,go_stack]
  change (foldPair n u).go z i=_
  rcases lt_or_ge i n with hg|hg
  · rw [(go_foldPair n u z i hg).1, U i hg,V i hg,freq_eo]
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hg
    have HH : j<n := by omega
    rw [(go_foldPair n u z j HH).2,U j HH,V j HH,freq_eo' hn hu]

lemma flows_pulse (d : ℕ) (u : ℂ) (h : IsPrimitiveRoot u (2^d)) :
    Flows (pulse d u) (2^d) (freq (2^d) u) := by
  induction d generalizing u with
  | zero =>
    intro x i hi
    simp at hi
    simp [pulse,freq,hi]
  | succ d ih =>
    rw [pulse,pow_succ (2:ℕ) d,mul_two]
    rw [pow_succ,mul_two] at h
    exact flows_duo _ u _ (by positivity) h (sound_pulse d _) (ih _ (even_prim h))

def backPulse (d : ℕ) (u : ℂ) : Reel :=
  (pulse d u⁻¹).stack (swatch (2^d) (fun _ => (((2^d:ℕ):ℂ))⁻¹))

lemma sound_back (d : ℕ) (u : ℂ) : (backPulse d u).Sound (2^d) :=
  (sound_pulse d _).stack (sound_swatch _ _)

lemma beats_back (d : ℕ) (u : ℂ) : (backPulse d u).beats=5*d+1 := by
  change (pulse d u⁻¹).beats+1=_
  rw [beats_pulse]

lemma flows_back (d : ℕ) (u : ℂ) (h : IsPrimitiveRoot u (2^d)) :
    Flows (backPulse d u) (2^d) (fun x i => (((2^d:ℕ):ℂ))⁻¹ * freq (2^d) u⁻¹ x i) := by
  intro x i hi
  rw [backPulse,go_stack,go_swatch _ _ _ _ hi, flows_pulse d _ h.inv _ i hi]

/-- mount at offset and effect only on zone. -/
structure Retrace (r : Reel) (u : Zone) (f : Line→Line) : Prop where
  draws : ∀ x, ∀ i<u.wide, u.peek (r.go x) i=f (u.peek x) i
  waits : ∀ x i, ¬u.has i → r.go x i=x i

lemma atBase_retrace {a : Reel} {z : Zone} {f : Line→Line} (h : a.Sound z.wide)
    (g : Flows a z.wide f) :
    Retrace (atBase z.lo a) z f := by
  refine ⟨fun x i hi => ?_,fun x i hi => ?_⟩
  · unfold Zone.peek drift
    rw [atBase_right]
    exact g _ i hi
  · cases z.boundary hi with
    | inl hp => exact atBase_left z.lo a x i hp
    | inr hp => exact (h.atBase z.lo).still x i hp

lemma retrace_preserve {a : Reel} {u v : Zone} {f : Line→Line} (h : Retrace a u f)
    (g : v.Sep u) (x : Line) (i : ℕ) (hi : i<v.wide) :
    v.peek (a.go x) i=v.peek x i := h.waits x _ (g _ (v.inside hi))

end
end PowerSaving.Slant

end OAI
end
end

section
section
namespace OAI

/-! Circulant addition between disjoint dirty intervals by two transformed words and inverses. -/
namespace PowerSaving.Slant
open Reel Zone Stroke Spectral Finset
noncomputable section

def eddy (d : ℕ) (r : ℂ) (u v : Zone) (h : Line) : Reel :=
  let p := pulse d r; let b := backPulse d r
  let f := flash v u (freq (2^d) r h)
  ((((atBase u.lo p).stack (atBase v.lo p)).stack f).stack (atBase u.lo b)).stack
    (atBase v.lo b)

lemma beat_mounted (p : ℕ) (r : Reel) : (atBase p r).beats=r.beats := rfl

lemma beats_eddy (d : ℕ) (r : ℂ) (u v : Zone) (h : Line) :
    (eddy d r u v h).beats=20*d+28 := by
  unfold eddy; dsimp only
  simp only [stack,beat_mounted,beats_pulse,beats_flash,beats_back]
  omega

lemma Zone.Fits.end_le {v : Zone} {n : ℕ} (hv : v.Fits n) (hp : 0<v.wide) :
    v.lo+v.wide ≤ n := by
  have := hv _ (v.inside (by omega : v.wide-1<v.wide))
  omega

lemma Zone.Fits.mount {v : Zone} {n : ℕ} (hv : v.Fits n) (hp : 0<v.wide)
    {r : Reel} (h : r.Sound v.wide) :
    (atBase v.lo r).Sound n :=
  (h.atBase _).wider (hv.end_le hp)

section
variable {u v : Zone} {d n : ℕ} (r : ℂ) (h : Line) (hu : u.wide=2^d)
  (hv : v.wide=2^d) (hs : u.Sep v)

include hu hv hs
theorem sound_eddy (pu : u.Fits n) (pv : v.Fits n) :
    (eddy d r u v h).Sound n := by
  have HU {a : Reel} (h : a.Sound (2^d)) :=
    pu.mount (by rw [hu]; positivity) (show a.Sound u.wide by rwa [hu])
  have HV {a : Reel} (h : a.Sound (2^d)) :=
    pv.mount (by rw [hv]; positivity) (show a.Sound v.wide by rwa [hv])
  have hq : v.wide=u.wide := hv.trans hu.symm
  exact ((((HU (sound_pulse d r)).stack (HV (sound_pulse d r))).stack
    (sound_flash pv pu hq hs.symm _)).stack (HU (sound_back d r))).stack
    (HV (sound_back d r))

theorem spill_eddy (hr : IsPrimitiveRoot r (2^d)) :
    Spill (eddy d r u v h) u v (cyclic (2^d) h) := by
  let q := 2^d
  let f := freq q r
  let g := fun (x : Line) (i : ℕ) => (q:ℂ)⁻¹ * freq q r⁻¹ x i
  let p := pulse d r; let b := backPulse d r
  let pa := atBase u.lo p; let pb := atBase v.lo p
  let ba := atBase u.lo b; let bb := atBase v.lo b
  let fl := flash v u (f h)
  have hq : v.wide=u.wide := hv.trans hu.symm
  have h1 : Retrace pa u f := atBase_retrace (by rw [hu]; exact sound_pulse d _)
    (by rw [hu]; exact flows_pulse d _ hr)
  have h2 : Retrace pb v f := atBase_retrace (by rw [hv]; exact sound_pulse d _)
    (by rw [hv]; exact flows_pulse d _ hr)
  have h4 : Retrace ba u g := atBase_retrace (by rw [hu]; exact sound_back d _)
    (by rw [hu]; exact flows_back d _ hr)
  have h5 : Retrace bb v g := atBase_retrace (by rw [hv]; exact sound_back d _)
    (by rw [hv]; exact flows_back d _ hr)
  have h3 : Spill fl u v (fun x i => f h i*x i) := spill_flash hq hs.symm (f h)
  have gf (x y : Line) (i : ℕ) (hi : i<q) (H : ∀ i<q, x i=f y i) :
      g x i=y i := by
    unfold g
    rw [freq_congr H]
    exact freq_inv hr y i hi
  change u.wide=q at hu; change v.wide=q at hv
  have clean (x : Line) (i : ℕ) (hi : i<u.wide) :
      u.peek ((eddy d r u v h).go x) i=u.peek x i := by
    change u.peek (((((pa.stack pb).stack fl).stack ba).stack bb).go x) i=_
    simp only [go_stack]
    rw [retrace_preserve h5 hs _ i hi,h4.draws _ i hi]
    refine gf _ _ i (hu ▸ hi) ?_
    intro j hj
    have hk : j<u.wide := hu.symm ▸ hj
    rw [h3.preserves hs _ j hk,retrace_preserve h2 hs _ j hk,h1.draws _ j hk]
  constructor
  · intro x i hi
    change v.peek (((((pa.stack pb).stack fl).stack ba).stack bb).go x) i=_
    simp only [go_stack]
    rw [h5.draws _ i hi]
    refine gf _ (v.peek x + cyclic q h (u.peek x)) i (hv ▸ hi) ?_
    intro j hj
    have hk : j<v.wide := hv.symm ▸ hj
    have hp : j<u.wide := hq ▸ hk
    rw [retrace_preserve h4 hs.symm _ j hk,h3.adds _ j hk,h2.draws _ j hk]
    rw [retrace_preserve h2 hs _ j hp, h1.draws _ j hp]
    have hx : freq q r (v.peek (pa.go x)) = f (v.peek x) := freq_congr
      (fun j hj => retrace_preserve h1 hs.symm _ j (hv.symm ▸ hj)) r
    unfold f
    rw [hx, freq_add]
    exact congr_arg (freq q r (v.peek x) j + ·) (freq_cyclic hr.pow_eq_one _ _ _).symm
  · intro x i hi
    by_cases hh : u.has i
    · have H := clean x (i-u.lo) (u.enter hh)
      simpa [Zone.peek,Stroke.drift,u.identify hh] using H
    · change ((((pa.stack pb).stack fl).stack ba).stack bb).go x i=_
      simp only [go_stack]
      rw [h5.waits _ i hi,h4.waits _ i hh,h3.keeps _ i hi,h2.waits _ i hi,h1.waits _ i hh]

end

lemma cyclic_reads (v : ℕ) (h : Line) : Reads v v (cyclic v h) := by
  intro x y hxy i hi
  unfold cyclic
  exact sum_congr rfl fun _ hj => congr_arg (_*·) (hxy _ (mem_range.mp hj))

lemma cyclic_add (v : ℕ) (h : Line) : AdditiveOn v (cyclic v h) := by
  intro x y i _
  simp [cyclic,mul_add,sum_add_distrib]

lemma cyclic_neg (v : ℕ) (h : Line) :
    cyclic v (fun i => -h i) = minusFn (cyclic v h) := by
  ext x i
  simp [cyclic,minusFn]

end
end PowerSaving.Slant

end OAI
end
end

section
section
namespace OAI

/-! Newton-factorization input to the Fourier compiler. -/
namespace PowerSaving.Spectral
open Matrix Polynomial Finset Complex
noncomputable section

/-- Toeplitz entries with lower triangular convention. -/
def rise (h : Line) (i j : ℕ) : ℂ := if j ≤ i then h (i-j) else 0

def stairs (n : ℕ) (h : Line) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => rise h i.val j.val

def gap (u : ℂ) : Line := fun i => ∏ j ∈ range i, (1-u^(j+1))

def roof (u : ℂ) : Line := fun i => ∏ j ∈ range i, (-(u^j))

def floorH (u : ℂ) : Line := fun i => (gap u i)⁻¹

def cog (u : ℂ) : Line := fun i => gap u i * roof u i

abbrev RootMat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def fade (n : ℕ) (d : Line) : RootMat n := Matrix.diagonal (front n d)

/-- Matrix of Newton polynomial values, by its product formula. -/
def steps (n : ℕ) (u : ℂ) : RootMat n :=
    fade n (gap u) * stairs n (floorH u) * fade n (roof u)

lemma steps_apply (n : ℕ) (u : ℂ) (i j : Fin n) :
    steps n u i j = gap u i.val * rise (floorH u) i.val j.val * roof u j.val := by
  unfold steps fade
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  rfl

lemma steps_diag (n : ℕ) (u : ℂ) (i : Fin n) :
    steps n u i i = cog u i.val := by simp [steps_apply,cog,rise,floorH,gap]

lemma steps_zero (n : ℕ) (u : ℂ) (i j : Fin n) (h : i<j) :
    steps n u i j=0 := by
  have hx : ¬ (j.val ≤ i.val) := by omega
  simp [steps_apply,rise,hx]

lemma roof_ne_zero {n : ℕ} (u : ℂ) (h : IsPrimitiveRoot u n) (j : ℕ) (hj : j<n) :
    roof u j ≠ 0 := by
  have hz := h.ne_zero (by omega)
  unfold roof
  exact prod_ne_zero_iff.mpr fun i _ => by simp [hz]

lemma gap_ne_zero {n : ℕ} (u : ℂ) (h : IsPrimitiveRoot u n) (j : ℕ) (hj : j<n) :
    gap u j ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i hi
  exact sub_ne_zero.mpr (Ne.symm (h.pow_ne_one_of_pos_of_lt (by omega)
    (Nat.lt_of_le_of_lt (mem_range.mp hi) hj)))

lemma cog_ne_zero {n : ℕ} (u : ℂ) (h : IsPrimitiveRoot u n) (j : ℕ) (hj : j<n) :
    cog u j ≠ 0 := mul_ne_zero (gap_ne_zero _ h j hj) (roof_ne_zero _ h j hj)

-- P upper from monic Newton basis
def newton (u : ℂ) : ℕ → Polynomial ℂ
  | 0 => 1
  | i+1 => newton u i * (X-C (u^i))

def bridge (n : ℕ) (u : ℂ) : RootMat n :=
  fun i j => (newton u j.val).coeff i.val

lemma newton_monic (u : ℂ) (i : ℕ) : (newton u i).Monic := by
  induction i with
  | zero => exact monic_one
  | succ i ih => exact ih.mul (monic_X_sub_C _)

lemma newton_natDegree (u : ℂ) (i : ℕ) : (newton u i).natDegree = i := by
  induction i with
  | zero => simp [newton]
  | succ i ih =>
    rw [newton,(newton_monic u i).natDegree_mul (monic_X_sub_C _),
      ih, natDegree_X_sub_C]

lemma bridge_zero (n : ℕ) (u : ℂ) (i j : Fin n) (h : j < i) :
    bridge n u i j=0 := by
  unfold bridge
  apply coeff_eq_zero_of_natDegree_lt
  rw [newton_natDegree]; exact h

lemma bridge_diag (n : ℕ) (u : ℂ) (i : Fin n) :
    bridge n u i i=1 := by
  simpa only [bridge,newton_natDegree] using (newton_monic u i.val).coeff_natDegree

lemma bridge_unit (n : ℕ) (u : ℂ) : IsUnit (bridge n u) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have hh : (bridge n u).BlockTriangular id := by
    intro i j hij
    exact bridge_zero _ _ _ _ hij
  rw [Matrix.det_of_isUpperTriangular hh]
  simp [bridge_diag]

lemma newton_zero (u : ℂ) (k i : ℕ) (hi : i<k) :
    (newton u k).eval (u^i) = 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [newton,eval_mul,eval_sub,eval_X,eval_C]
    rcases eq_or_ne i k with rfl|h
    · ring
    · rw [ih (by omega), zero_mul]

lemma newton_eval {n : ℕ} (u : ℂ) (h : IsPrimitiveRoot u n) (i j : ℕ)
    (hi : i<n) (hj : j ≤ i) :
    (newton u j).eval (u^i) = gap u i * (gap u (i-j))⁻¹ * roof u j := by
  induction j with
  | zero =>
    rw [newton, eval_one, roof,prod_range_zero, Nat.sub_zero,
      mul_inv_cancel₀ (gap_ne_zero u h i hi),mul_one]
  | succ j ih =>
    let s := i-(j+1)
    have hs : i-j=s+1 := by dsimp [s]; omega
    rw [newton, eval_mul, eval_sub, eval_X, eval_C, ih (by omega),hs]
    have gh (i : ℕ) : gap u (i+1)=gap u i*(1-u^(i+1)) := prod_range_succ ..
    have rh (i : ℕ) : roof u (i+1)=roof u i * (-u^i) := prod_range_succ ..
    have up : u^i-u^j=(1-u^(s+1))*(-u^j) := by
      conv_lhs => lhs; rw [show i=s+1+j by dsimp [s]; omega, pow_add]
      ring
    change gap u i * _ * _ * _ = gap u i * (gap u s)⁻¹ * _
    have hh := gap_ne_zero u h (s+1) (by omega)
    rw [gh] at hh ⊢
    have hx := left_ne_zero_of_mul hh
    have hz := right_ne_zero_of_mul hh
    rw [up,rh]
    field_simp

lemma winds_bridge (n : ℕ) (u : ℂ) (h : IsPrimitiveRoot u n) :
    winds n u * bridge n u = steps n u := by
  ext i j
  rw [Matrix.mul_apply]
  have hf : (∑ k : Fin n, winds n u i k * bridge n u k j) =
      (newton u j.val).eval (u ^ i.val) := by
    rw [eval_eq_sum_range' (by rw [newton_natDegree]; exact j.isLt : (newton u j.val).natDegree < n),
      ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl ?_
    intro k _
    simp [winds,bridge,pow_mul,mul_comm]
  rw [hf]
  rcases lt_or_ge i j with g|g
  · rw [newton_zero u _ _ g, steps_zero n u i j g]
  · have hh : j.val ≤ i.val := g
    rw [steps_apply, newton_eval u h _ _ i.isLt hh, rise, ite_eq_left hh, floorH]

lemma winds_symm (n : ℕ) (u : ℂ) :
    (winds n u)ᵀ = winds n u := by ext i j; simp [winds,mul_comm]

lemma cog_products (n : ℕ) (u : ℂ) (h : IsPrimitiveRoot u n) :
    (steps n u)ᵀ * bridge n u = fade n (cog u) := by
  let M := (bridge n u)ᵀ * steps n u
  have ht : (steps n u)ᵀ * bridge n u = M := by
    unfold M
    rw [← winds_bridge n u h, transpose_mul, winds_symm, Matrix.mul_assoc]
  have sym : Mᵀ=M := by
    change ((bridge n u)ᵀ * steps n u)ᵀ = _
    rw [transpose_mul,transpose_transpose,ht]
  have hz (i j : Fin n) (hij : i<j) : M i j = 0 := by
    simp only [M,Matrix.mul_apply,transpose_apply]
    refine sum_eq_zero ?_
    intro l hl
    rcases lt_or_ge i l with g|g
    · rw [bridge_zero n u l i g,zero_mul]
    · rw [steps_zero n u l j (by omega),mul_zero]
  have hd (i : Fin n) : M i i = cog u i.val := by
    simp only [M,Matrix.mul_apply,transpose_apply]
    rw [sum_eq_single i,bridge_diag,one_mul,steps_diag]
    · intro l _ hl
      rcases lt_or_ge i l with g|g
      · rw [bridge_zero n u l i g,zero_mul]
      · rw [steps_zero n u l i (by omega),mul_zero]
    · simp
  rw [ht]
  ext i j
  rcases lt_trichotomy i j with g|g|g
  · rw [hz i j g,fade,diagonal_apply,ite_eq_right (by omega)]
  · subst j; rw [hd,fade,diagonal_apply,ite_eq_left rfl]; rfl
  · rw [← sym,transpose_apply,hz j i g,fade,diagonal_apply,ite_eq_right (by omega)]

/-- Newton reduction into diagonal and Toeplitz factors (and transpose). -/
theorem winds_reduction (n : ℕ) (u : ℂ) (h : IsPrimitiveRoot u n) :
    winds n u =
      steps n u * fade n (fun i => (cog u i)⁻¹) * (steps n u)ᵀ := by
  have hh :
      fade n (fun i => (cog u i)⁻¹) * fade n (cog u)=1 := by
    unfold fade
    rw [diagonal_mul_diagonal, show (1 : RootMat n) = diagonal (fun _ => 1) from rfl]
    congr 1
    funext i
    exact inv_mul_cancel₀ (cog_ne_zero u h i.val i.isLt)
  apply (bridge_unit n u).mul_right_cancel
  rw [winds_bridge _ _ h, Matrix.mul_assoc, cog_products _ _ h, Matrix.mul_assoc, hh, mul_one]

end
end PowerSaving.Spectral

end OAI
end
end

section
section
namespace OAI

/-! Finite Toeplitz formulas needed by exact-width construction. -/
namespace PowerSaving.Spectral
open Matrix Polynomial Finset Complex
noncomputable section

def stencil (v : ℕ) (h x : Line) : Line :=
  fun i => ∑ j ∈ range v, rise h i j * x j

def creep (v : ℕ) (h x : Line) : Line :=
  fun i => ∑ j ∈ range v, rise h j i * x j

lemma front_stencil (v : ℕ) (h x : Line) :
    front v (stencil v h x)= stairs v h *ᵥ front v x := by
  ext i
  exact (Fin.sum_univ_eq_sum_range (fun j => rise h i.val j*x j) v).symm

lemma front_creep (v : ℕ) (h x : Line) :
    front v (creep v h x)=(stairs v h)ᵀ *ᵥ front v x := by
  ext i
  exact (Fin.sum_univ_eq_sum_range (fun j => rise h j i.val*x j) v).symm

lemma stencil_reversed (v : ℕ) (h x : Line) (i : ℕ) (hi : i<v) :
    stencil v h (fun j => x (v-1-j)) (v-1-i) = creep v h x i := by
  unfold stencil creep
  rw [← sum_range_reflect (fun j => rise h j i*x j) v]
  refine sum_congr rfl ?_
  intro j hj
  replace hj := mem_range.mp hj
  simp only [rise]
  split_ifs with h1 h2 <;> first | omega | congr 2 <;> omega

lemma rise_both (h : Line) (s i j : ℕ) :
    rise h (s+i) (s+j)=rise h i j := by
  simp [rise, show s+i-(s+j)=i-j by omega]

lemma stencil_left (v w : ℕ) (h x : Line) (i : ℕ) (hi : i<v) :
    stencil (v+w) h x i=stencil v h x i := by
  unfold stencil
  rw [sum_range_add]
  have hz (j : ℕ) : rise h i (v+j) = 0 := by
    rw [rise,ite_eq_right (by omega)]
  simp_rw [hz] <;> simp

lemma stencil_right (v w : ℕ) (h x : Line) (i : ℕ) :
    stencil (v+w) h x (v+i)=stencil v h x (v+i)+stencil w h (fun j => x (v+j)) i := by
  unfold stencil
  rw [sum_range_add]; simp_rw [rise_both]

lemma stencil_congr (v : ℕ) (h : Line) {x y : Line} (H : ∀ i<v, x i=y i) :
    stencil v h x = stencil v h y := funext fun _ => sum_congr rfl
      fun _ hj => congr_arg (_*·) (H _ (mem_range.mp hj))

/-- Reciprocal sequence, with finite truncated calls. -/
def recoil (h : Line) (j : ℕ) : ℂ :=
  match j with
  | 0 => (h 0)⁻¹
  | k+1 => -(∑ l : Fin (k+1), recoil h (k-l.val)*h (l.val+1))/(h 0)
termination_by j
decreasing_by all_goals omega

lemma recoil_zero (h : Line) : recoil h 0=(h 0)⁻¹ := by rw [recoil]

lemma recoil_next (h : Line) (j : ℕ) :
    recoil h (j+1)=-(∑ i ∈ range (j+1), recoil h (j-i)*h (i+1))/(h 0) := by
  rw [← Fin.sum_univ_eq_sum_range]
  rw [recoil]

lemma recoil_conv (h : Line) (hh : h 0≠0) (j : ℕ) :
    (∑ i ∈ range (j+1), recoil h (j-i) * h i) =
      if j=0 then 1 else 0 := by
  cases j with
  | zero => simp [recoil_zero,hh]
  | succ j =>
    rw [sum_range_succ']
    simp only [Nat.add_sub_add_right,
      Nat.sub_zero, Nat.succ_ne_zero, ↓reduceIte]
    rw [recoil_next]
    field_simp
    ring

lemma recoil_orth (v : ℕ) (h : Line) (hh : h 0≠0) (i j : ℕ) (hi : i<v) :
    (∑ k ∈ range v, rise (recoil h) i k * rise h k j) =
    if i=j then 1 else 0 := by
  let f (k : ℕ) := rise (recoil h) i k * rise h k j
  have hz (k : ℕ) : i<k ∨ k<j → f k=0 := by
    unfold f rise
    rintro h1
    split_ifs <;> first | omega | ring
  change (∑ k ∈ range v, f k) = _
  rcases lt_or_ge i j with g|g
  · rw [sum_eq_zero (fun k _ => hz k (by omega)),ite_eq_right (by omega)]
  · let p := i-j
    have hp : j+(p+1)=i+1 := by unfold p; omega
    have hs : (∑ k ∈ range v, f k) =
        ∑ k ∈ range (p+1), recoil h (p-k)*h k := by
      conv_lhs =>
        rw [show v=j+(p+1)+(v-(i+1)) by omega,sum_range_add,sum_range_add]
      have H (k : ℕ) : f (j+(p+1)+k)=0 := hz _ (by omega)
      simp_rw [H]
      rw [sum_const_zero,add_zero,sum_eq_zero (fun k (hk : k∈range j) => hz k (.inr
        (mem_range.mp hk))),zero_add]
      refine sum_congr rfl ?_
      intro k hk
      replace hk := mem_range.mp hk
      simp only [f,rise, ite_eq_left (show j+k ≤ i by omega),ite_eq_left (show j ≤ j+k by omega),
        show i-(j+k)=p-k by omega, show j+k-j=k by omega]
    rw [hs,recoil_conv h hh]
    split_ifs <;> first | rfl | (unfold p at *; omega)

lemma recoil_back (v : ℕ) (h x : Line) (hh : h 0≠0) (i : ℕ) (hi : i<v) :
    stencil v (recoil h) (stencil v h x) i = x i := by
  simp only [stencil,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul]
  simp [recoil_orth v h hh i _ hi, ite_mul, hi]

end
end PowerSaving.Spectral

end OAI
end
end

section
section
namespace OAI

/-! Addition of a Toeplitz block by routing through a large enough circulant. -/
namespace PowerSaving.Slant
open Reel Stroke Zone Spectral Finset
noncomputable section

def trail (u a : Zone) (t : ℂ) : Reel :=
  flash (a.slim u.wide) u (fun _ => t)

def slice (a v : Zone) (t : ℂ) : Reel :=
  flash v (a.slim v.wide) (fun _ => t)

def pad (s : ℕ) (t : ℂ) (x : Line) : Line :=
  fun i => if i < s then t*x i else 0

def trim (t : ℂ) (x : Line) : Line := fun i => t*x i

lemma Reads.chain {m n l : ℕ} {f g : Line→Line}
    (h : Reads m n f) (hh : Reads n l g) : Reads m l (g ∘ f) :=
  fun x y hx => hh _ _ (h x y hx)

lemma reads_pad (s n : ℕ) (t : ℂ) : Reads s n (pad s t) := by
  intro x y hx i _
  by_cases h : i < s
  · simp only [pad, ite_eq_left h]
    rw [hx i h]
  · simp [pad, h]

lemma reads_trim (n v : ℕ) (t : ℂ) (hp : v ≤ n) : Reads n v (trim t) :=
  fun _ _ h i hi => congr_arg (t*·) (h i (hi.trans_le hp))

lemma additive_trim (n : ℕ) (t : ℂ) : AdditiveOn n (trim t) :=
  fun x y i _ => mul_add t (x i) (y i)

lemma pad_neg (s : ℕ) (t : ℂ) : pad s (-t) = minusFn (pad s t) := by
  ext x i
  by_cases i < s <;> simp [pad,minusFn, *]

lemma trim_neg (t : ℂ) : trim (-t) = minusFn (trim t) := by
  ext x i
  simp [trim,minusFn]

lemma broader_pad {u a : Zone} {r : Reel} (h : u.wide ≤ a.wide) (t : ℂ)
    (hh : Spill r u (a.slim u.wide) (fun x i => t*x i)) :
    Spill r u a (pad u.wide t) := by
  constructor
  · intro x i hi
    by_cases hq : i<u.wide
    · simp only [pad,ite_eq_left hq]
      exact hh.adds x i hq
    · simp only [pad,ite_eq_right hq,add_zero]
      change r.go x (a.lo+i)=_
      exact hh.keeps x _ (by simp [Zone.has,Zone.slim,hq])
  · intro x i hi
    exact hh.keeps x i fun hg => hi (slim_has a h hg)

lemma broader_trim {u a : Zone} {r : Reel} (t : ℂ)
    (hh : Spill r (a.slim u.wide) u (fun x i => t*x i)) :
    Spill r a u (trim t) := ⟨hh.adds,hh.keeps⟩

section
variable {u a : Zone} (t : ℂ) (h : u.wide ≤ a.wide) (hs : u.Sep a)
include h hs

lemma sound_trail {n : ℕ} (hu : u.Fits n) (ha : a.Fits n) :
    (trail u a t).Sound n :=
  sound_flash (ha.slim h) hu rfl (hs.slim_right h).symm _

lemma sound_slice {n : ℕ} (hu : u.Fits n) (ha : a.Fits n) :
    (slice a u t).Sound n :=
  sound_flash hu (ha.slim h) rfl (hs.slim_right h) _

lemma spill_trail : Spill (trail u a t) u a (pad u.wide t) := by
  unfold trail
  exact broader_pad h _ (spill_flash (u:=a.slim u.wide) (v:=u) rfl (hs.slim_right h).symm
    (fun _ => t))

lemma spill_slice : Spill (slice a u t) a u (trim t) := by
  unfold slice
  exact broader_trim _ (spill_flash (u:=u) (v:=a.slim u.wide) rfl (hs.slim_right h)
    (fun _ => t))

end

def duct (d : ℕ) (r : ℂ) (u a b : Zone) (h : Line) : Reel :=
  cameo (trail u a 1) (eddy d r a b h) (trail u a (-1))
    (eddy d r a b (fun i => -h i))

def well (d : ℕ) (r : ℂ) (u v a b : Zone) (h : Line) : Reel :=
  cameo (duct d r u a b h) (slice b v 1)
    (duct d r u a b (fun i => -h i)) (slice b v (-1))

lemma beats_cameo (a b c d : Reel) :
    (cameo a b c d).beats=a.beats+b.beats+c.beats+d.beats := rfl
lemma beats_duct (d : ℕ) (r : ℂ) (u a b : Zone) (h : Line) :
    (duct d r u a b h).beats=40*d+108 := by
  unfold duct; rw [beats_cameo]; simp_rw [trail,beats_flash,beats_eddy]; omega
lemma beats_well (d : ℕ) (r : ℂ) (u v a b : Zone) (h : Line) :
    (well d r u v a b h).beats=80*d+268 := by
  unfold well; rw [beats_cameo]; simp_rw [beats_duct,slice,beats_flash]; omega

section
variable {d n : ℕ} (r : ℂ) {u a b : Zone} (h : Line)
  (hu : u.wide ≤ a.wide)
  (ha : a.wide=2^d) (hb : b.wide=2^d)
  (hua : u.Sep a) (hab : a.Sep b)

include hu ha hb hua hab

lemma sound_duct (pu : u.Fits n) (pa : a.Fits n) (pb : b.Fits n) :
    (duct d r u a b h).Sound n :=
  sound_cameo _ _ _ _ n (sound_trail _ hu hua pu pa)
    (sound_eddy _ _ ha hb hab pa pb)
    (sound_trail _ hu hua pu pa) (sound_eddy _ _ ha hb hab pa pb)

lemma spill_duct (hr : IsPrimitiveRoot r (2^d)) (hub : u.Sep b) :
    Spill (duct d r u a b h) u b (cyclic (2^d) h ∘ pad u.wide 1) := by
  apply spill_cameo (spill_trail 1 hu hua) (spill_eddy r h ha hb hab hr)
  · rw [← pad_neg]; exact spill_trail _ hu hua
  · rw [← cyclic_neg]; exact spill_eddy r _ ha hb hab hr
  · exact reads_pad _ _ _
  · rw [ha,hb]; exact cyclic_reads _ h
  · rw [hb]; exact cyclic_add _ h
  · exact hub
  · exact hua
  · exact hab

variable {v : Zone} (hv : v.wide ≤ b.wide) (hvb : v.Sep b)
include hv hvb

lemma sound_well (pu : u.Fits n) (pv : v.Fits n) (pa : a.Fits n) (pb : b.Fits n) :
    (well d r u v a b h).Sound n :=
  sound_cameo _ _ _ _ n
    (sound_duct _ _ hu ha hb hua hab pu pa pb) (sound_slice _ hv hvb pv pb)
    (sound_duct _ _ hu ha hb hua hab pu pa pb) (sound_slice _ hv hvb pv pb)

lemma spill_well (hr : IsPrimitiveRoot r (2^d)) (hub : u.Sep b) (huv : u.Sep v) :
    Spill (well d r u v a b h) u v (trim 1 ∘ (cyclic (2^d) h ∘ pad u.wide 1)) := by
  apply spill_cameo (spill_duct _ h hu ha hb hua hab hr hub) (spill_slice 1 hv hvb)
  · have hz : minusFn (cyclic (2^d) h ∘ pad u.wide 1) =
        cyclic (2^d) (fun i => -h i) ∘ pad u.wide 1 := by
      rw [cyclic_neg]
      rfl
    rw [hz]; exact spill_duct _ _ hu ha hb hua hab hr hub
  · rw [← trim_neg]; exact spill_slice _ hv hvb
  · rw [hb]
    exact (reads_pad u.wide _ 1).chain (cyclic_reads _ h)
  · exact reads_trim _ _ _ hv
  · exact additive_trim _ _
  · exact huv
  · exact hub
  · exact hvb.symm

end

-- logical lower Toeplitz between offsets l (source), m (target), in different physical chunks.
def spout (e l m : ℕ) (h : Line) (x : Line) : Line :=
  fun i => ∑ j ∈ range e, rise h (m+i) (l+j)*x j

/-- 2*b slots. k < b for positive or zero displacement. Leave non-required displacements
0 for convenience -- coefficients beyond the supplied span need not be evaluated. -/
def skirt (b e s l m : ℕ) (h : Line) : Line :=
  fun k =>
    if k<b then
      if k < s then rise h (m+k) l else 0
    else
      if 0 < s ∧ 2*b-k<e then rise h m (l+(2*b-k)) else 0

lemma skirt_spec (b e s l m : ℕ) (h : Line) (ha : e ≤ b) (hb : s ≤ b) (i j : ℕ)
    (hi : i < s) (hj : j<e) :
    skirt b e s l m h (predAt (2*b) i j)=rise h (m+i) (l+j) := by
  rcases lt_or_ge i j with hp|hp
  · simp only [predAt,ite_eq_right (show ¬j ≤ i by omega),
      skirt,ite_eq_right (show ¬i+2*b-j<b by omega),ite_eq_left (show 0 < s ∧ 2*b-(i+2*b-j)<e
      from ⟨by omega,by omega⟩)]
    rw [show m+i=i+m by omega, show l+j=i+(l+(2*b-(i+2*b-j))) by omega, rise_both]
  · simp only [predAt,ite_eq_left hp,
      skirt,ite_eq_left (show i-j<b by omega),ite_eq_left (show i-j < s by omega)]
    rw [show m+i=j+(m+(i-j)) by omega, show l+j=j+l by omega, rise_both]

lemma trim_spout (b e s l m : ℕ) (h : Line) (ha : e ≤ b) (hb : s ≤ b)
    (x : Line) (i : ℕ) (hi : i < s) :
    trim 1 (cyclic (2*b) (skirt b e s l m h) (pad e 1 x)) i=spout e l m h x i := by
  unfold trim cyclic spout
  rw [one_mul]
  let f (j : ℕ) := skirt b e s l m h (predAt (2*b) i j)*pad e 1 x j
  change (∑ j ∈ range (2*b), f j)=_
  have H (j : ℕ) : f (e+j)=0 := by simp [f,pad]
  conv_lhs => rw [show 2*b=e+(2*b-e) by omega, sum_range_add]
  simp only [H,sum_const_zero,add_zero]
  refine sum_congr rfl ?_
  intro j hj
  replace hj := mem_range.mp hj
  simp only [f,skirt_spec b e s l m h ha hb i j hi hj,pad,ite_eq_left hj,one_mul]

lemma reads_spout (e l m s : ℕ) (h : Line) : Reads e s (spout e l m h) := by
  intro x y hp i hi
  exact sum_congr rfl fun j hj => congr_arg (_*·) (hp j (mem_range.mp hj))
lemma additive_spout (e l m s : ℕ) (h : Line) :
    AdditiveOn s (spout e l m h) := by
  intro x y i _
  simp [spout,sum_add_distrib,mul_add]
lemma spout_neg (e l m : ℕ) (h : Line) :
    spout e l m (fun i => -h i) = minusFn (spout e l m h) := by
  have H (i j : ℕ) : rise (fun a => -h a) i j = -rise h i j := by
    by_cases j ≤ i <;> simp [rise, *]
  ext x i
  simp [spout,H,minusFn]

def bore (k : ℕ) (r : ℂ) (u v a b : Zone) (l m : ℕ) (h : Line) : Reel :=
  well (k+1) r u v a b (skirt (2^k) u.wide v.wide l m h)

lemma beats_bore (k : ℕ) (r : ℂ) (u v a b : Zone) (l m : ℕ) (h : Line) :
    (bore k r u v a b l m h).beats=80*k+348 := by
  rw [bore,beats_well]; omega

section
variable {k n : ℕ} (r : ℂ) {u v a b : Zone} (l m : ℕ) (h : Line)
  (hu : u.wide ≤ 2^k) (hv : v.wide ≤ 2^k)
  (ha : a.wide=2^(k+1)) (hb : b.wide=2^(k+1))
  (hua : u.Sep a) (hab : a.Sep b) (hvb : v.Sep b)

include hu hv ha hb hua hab hvb

lemma sound_bore (pu : u.Fits n) (pv : v.Fits n) (pa : a.Fits n) (pb : b.Fits n) :
    (bore k r u v a b l m h).Sound n :=
  sound_well r _ (by rw [ha,pow_succ]; omega) ha hb hua hab
    (by rw [hb,pow_succ]; omega) hvb pu pv pa pb

lemma spill_bore (hr : IsPrimitiveRoot r (2^(k+1))) (hub : u.Sep b) (huv : u.Sep v) :
    Spill (bore k r u v a b l m h) u v (spout u.wide l m h) := by
  unfold bore
  refine (spill_well r _ (by rw [ha,pow_succ]; omega) ha hb hua hab
    (by rw [hb,pow_succ]; omega) hvb hr hub huv).congr ?_
  intro x i hi
  simp only [Function.comp_apply,pow_succ']
  exact trim_spout _ _ _ _ _ _ hu hv x i hi

end
end
end PowerSaving.Slant

end OAI
end
end

section
section
namespace OAI

namespace PowerSaving.Slant
open Reel Stroke Zone Spectral Finset
noncomputable section

def strand (a : ℕ → Reel) : ℕ → Reel
  | 0 => wait 0
  | i+1 => (strand a i).stack (a i)

lemma beat_strand {a : ℕ→Reel} (n d : ℕ) (h : ∀ i<n,(a i).beats=d) :
    (strand a n).beats=n*d := by
  induction n with
  | zero => simp [strand,wait]
  | succ n ih =>
    change (strand a n).beats+(a n).beats=_
    rw [ih (by intro i hi; exact h i (by omega)),h n (by omega),add_mul,one_mul]

lemma sound_strand {a : ℕ→Reel} (n m : ℕ) (h : ∀ i<n,(a i).Sound m) :
    (strand a n).Sound m := by
  induction n with
  | zero => exact sound_wait 0 m
  | succ n ih =>
    exact (ih (fun i hi => h i (by omega))).stack (h n (by omega))

def summary (n : ℕ) (f : ℕ → Line → Line) (x : Line) : Line :=
  fun i => ∑ j ∈ range n, f j x i

lemma reads_summary {a b : ℕ} (n : ℕ) (f : ℕ → Line→Line)
    (h : ∀ i<n, Reads a b (f i)) :
    Reads a b (summary n f) :=
  fun x y hx i hi => sum_congr rfl fun j hj => h j (mem_range.mp hj) x y hx i hi

lemma spill_strand {a : ℕ→Reel} (n : ℕ) (u v : Zone) (f : ℕ→Line→Line)
    (h : ∀ i<n, Spill (a i) u v (f i)) (hs : u.Sep v)
    (hr : ∀ i<n, Reads u.wide v.wide (f i)) :
    Spill (strand a n) u v (summary n f) := by
  induction n with
  | zero =>
    constructor
    · intro x i hi; simp [strand,summary]
    · intro x i hi; simp [strand]
  | succ n ih =>
    have hp := ih (fun i hi => h i (by omega)) (fun i hi => hr i (by omega))
    have hh := h n (by omega)
    constructor
    · intro x i hi
      rw [strand,go_stack,hh.adds _ i hi, hr n (by omega) _ _ (hp.preserves hs x) i hi,
        hp.adds x i hi]
      simp [summary,sum_range_succ,add_assoc]
    · intro x i hi
      rw [strand,go_stack,hh.keeps _ i hi,hp.keeps _ i hi]

/-- geometry, p = count*b. -/
def quay (b j : ℕ) : Zone := ⟨j*b,b⟩
def coast (p w : ℕ) : Zone := ⟨p,w⟩
def jetty (p w b s : ℕ) : Zone := ⟨p+s*b,min b (w-s*b)⟩

lemma quay_fits (l b j w : ℕ) (hj : j<l) : (quay b j).Fits (l*b+w) :=
  fits_of _ _ (by
    have h := Nat.mul_le_mul_right b hj
    change j*b+b ≤ _
    change (j+1)*b ≤ _ at h; rw [add_mul,one_mul] at h; omega)

lemma jetty_has (p w b s i : ℕ) (hi : (jetty p w b s).has i) :
    (coast p w).has i := by
  change p+s*b ≤ i ∧ i < p+s*b+min b (w-s*b) at hi
  change p ≤ i ∧ i < p+w
  omega

lemma jetty_fits (p w b s : ℕ) :
    (jetty p w b s).Fits (p+w) :=
  fun i hi => (jetty_has p w b s i hi).2

lemma body_sep (p w : ℕ) : (initial p).Sep (coast p w) :=
  sep_of _ _ (by change 0+p ≤ p; omega)

lemma quay_sep (l w b s j : ℕ) (hj : j<l) :
    (quay b j).Sep (jetty (l*b) w b s) := by
  intro i hi hk
  have h1 : i<l*b := by simpa using quay_fits l b j 0 hj i hi
  have h2 : l*b ≤ i := (jetty_has _ _ _ _ i hk).1
  omega

lemma quay_peek (b j p : ℕ) (x : Line) :
    (quay b j).peek ((initial p).peek x)=(quay b j).peek x := by
  ext i; simp [initial,Zone.peek,drift]

lemma spill_quay {u : Reel} {v : Zone} {p b j : ℕ} {f : Line→Line}
    (h : Spill u (quay b j) v f) :
    Spill u (initial p) v (fun x => f ((quay b j).peek x)) := by
  constructor
  · intro x i hi; rw [h.adds x i hi,quay_peek]
  · exact h.keeps

lemma reads_quay {l b j p : ℕ} {f : Line→Line} (hj : j<l) (h : Reads b p f) :
    Reads (initial (l*b)).wide p (fun x => f ((quay b j).peek x)) := by
  intro x y hx
  apply h
  intro i hi
  apply hx
  exact (by simpa [initial] using
    quay_fits l b j 0 hj _ ((quay b j).inside hi))

-- extend a jetty effect f (given with whole target indexing)
def jet_effect (p w b s : ℕ) (f : Line→Line) (x : Line) : Line :=
  fun i => if (jetty p w b s).has (p+i) then f x i else 0

lemma spill_jet {u : Reel} {v : Zone} {p w b s : ℕ} {f : Line→Line}
    (h : Spill u v (jetty p w b s) (fun x i => f x (s*b+i))) :
    Spill u v (coast p w) (jet_effect p w b s f) := by
  let M := jetty p w b s
  constructor
  · intro x i hi
    change u.go x (p+i) = _ + if M.has (p+i) then _ else _
    by_cases H : M.has (p+i)
    · simp only [ite_eq_left H]
      have hh := h.adds x (p+i-M.lo) (M.enter H)
      change u.go x (M.lo+(p+i-M.lo)) = x (M.lo+(p+i-M.lo))+_ at hh
      rw [M.identify H] at hh
      have hh' : s*b+(p+i-M.lo)=i := by
        have := M.identify H
        change p+s*b+(_-(p+s*b))=_ at this
        change s*b+(_-(p+s*b))=_
        omega
      rw [hh'] at hh
      exact hh
    · simp only [ite_eq_right H,add_zero]
      exact h.keeps x (p+i) H
  · intro x i hi
    exact h.keeps x i fun H => hi (jetty_has _ _ _ _ i H)

lemma reads_jet {p w b s n : ℕ} {f : Line→Line} (h : Reads n w f) :
    Reads n w (jet_effect p w b s f) := by
  intro x y H i hi
  simp only [jet_effect,h x y H i hi]

lemma sum_mult (f : ℕ→ℂ) (l b : ℕ) :
    ∑ j ∈ range (l*b), f j =
    ∑ j ∈ range l, ∑ k ∈ range b, f (j*b+k) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [add_mul,one_mul,sum_range_add,ih,sum_range_succ]

lemma summary_jet (l p w b : ℕ) (hb : 0<b) (hw : w ≤ l*b) (f : Line→Line) :
    ∀ x, ∀ i<w, summary l (fun s => jet_effect p w b s f) x i = f x i := by
  intro x i hi
  let j := i/b
  have hl : j<l := (Nat.div_lt_iff_lt_mul hb).mpr (hi.trans_le hw)
  have hp : i=j*b+i%b := by
    unfold j; rw [mul_comm]; exact (Nat.div_add_mod i b).symm
  have hq : i%b<b := Nat.mod_lt _ hb
  have h (s : ℕ) : (jetty p w b s).has (p+i) ↔ s=j := by
    change (p+s*b ≤ p+i ∧ p+i < p+s*b+min b (w-s*b)) ↔ _
    constructor
    · intro H
      by_contra HH
      rcases lt_or_ge s j with hk|hk
      · have hh := Nat.mul_le_mul_right b hk
        change (s+1)*b ≤ _ at hh; rw [add_mul,one_mul] at hh
        omega
      · have hg := Nat.mul_le_mul_right b (show j+1 ≤ s by omega)
        rw [add_mul,one_mul] at hg
        omega
    · intro H; rw [H]; omega
  unfold summary
  simp [jet_effect,h,hl]

-- A piece effect for a target chunk s, intermediary chunk c and source chunk j.
def wave (p b s c j : ℕ) (h g : Line) : Line → Line :=
  (spout b (c*b) (p+s*b) h) ∘ (spout b (j*b) (c*b) g)

/-- Cross term at (p+i) from updated left half of width p. -/
def surf (p : ℕ) (h g : Line) (x : Line) : Line :=
  fun i => stencil p h (stencil p g x) (p+i)

lemma wave_reads (p b s c j v : ℕ) (h g : Line) :
    Reads b v (wave p b s c j h g) :=
  (reads_spout b (j*b) (c*b) b g).chain (reads_spout b (c*b) (p+s*b) v h)

lemma surf_reads (p w : ℕ) (h g : Line) :
    Reads p w (surf p h g) := by
  intro x y hx i hi
  unfold surf; rw [stencil_congr _ g hx]

lemma wave_sum (l b s : ℕ) (h g x : Line) (i : ℕ) :
    (∑ c ∈ range l, ∑ j ∈ range l, wave (l*b) b s c j h g ((quay b j).peek x) i) =
    surf (l*b) h g x (s*b+i) := by
  simp only [wave, surf, Function.comp_apply, spout,stencil]
  -- expand RHS over corresponding chunks
  rw [sum_mult _ l b]
  have hp (k : ℕ) :
      ∑ j ∈ range (l*b), rise g k j*x j =
      ∑ j ∈ range l, ∑ a ∈ range b, rise g k (j*b+a) * x (j*b+a) := sum_mult ..
  simp only [hp,mul_sum]
  refine sum_congr rfl ?_
  intro c hc
  rw [sum_comm]
  simp only [add_assoc,quay,Zone.peek,drift]

def riprap (a : ℕ → ℕ → ℕ → Reel) (l : ℕ) : Reel :=
  strand (fun s => strand (fun c => strand (fun j => a s c j) l) l) l

lemma beats_riprap (a : ℕ → ℕ → ℕ → Reel) (l n : ℕ)
    (h : ∀ s<l, ∀ c<l, ∀ j<l, (a s c j).beats=n) :
    (riprap a l).beats=l*(l*(l*n)) :=
  beat_strand _ _ fun s hs => beat_strand _ _ fun c hc => beat_strand _ _ (h s hs c hc)

lemma sound_riprap (a : ℕ → ℕ → ℕ → Reel) (l n : ℕ)
    (h : ∀ s<l, ∀ c<l, ∀ j<l, (a s c j).Sound n) :
    (riprap a l).Sound n :=
  sound_strand _ _ fun s hs => sound_strand _ _ fun c hc => sound_strand _ _ (h s hs c hc)

lemma spill_riprap (a : ℕ → ℕ → ℕ → Reel) (l b w : ℕ) (h g : Line)
    (hb : 0<b) (hw : w ≤ l*b)
    (H : ∀ s<l, ∀ c<l, ∀ j<l,
      Spill (a s c j) (quay b j) (jetty (l*b) w b s) (wave (l*b) b s c j h g)) :
    Spill (riprap a l) (initial (l*b)) (coast (l*b) w) (surf (l*b) h g) := by
  let p := l*b
  let W s := jetty p w b s
  let f := surf p h g
  let q s := strand (fun c => strand (fun j => a s c j) l) l
  let T s c j (x : Line) := wave p b s c j h g ((quay b j).peek x)
  have hu (s : ℕ) (hs : s<l) :
      Spill (q s) (initial p) (W s) (fun x i => f x (s*b+i)) := by
    have hS : (initial p).Sep (W s) := fun i hi hg => body_sep p w _ hi (jetty_has _ _ _ _ i hg)
    have ht (c j : ℕ) (hj : j<l) :
        Reads (initial p).wide (W s).wide (T s c j) :=
      reads_quay hj (wave_reads _ _ _ _ _ _ h g)
    have G := spill_strand (a:=fun c => strand (fun j => a s c j) l) l (initial p)
      (W s) (fun c => summary l (T s c))
      (fun c hc => spill_strand l _ _ (T s c) (fun j hj => spill_quay
        (H s hs c hc j hj)) hS (ht c))
      hS (fun c _ => reads_summary l (T s c) (ht c))
    exact G.congr (fun x i _ => wave_sum l b s h g x i)
  have hh := spill_strand l (initial p) (coast p w) (fun s => jet_effect p w b s f)
    (a:=q) (fun s hs => spill_jet (hu s hs)) (body_sep p w)
    (fun _ _ => reads_jet (surf_reads p w h g))
  exact hh.congr (summary_jet l p w b hb hw f)

end
end PowerSaving.Slant

end OAI
end
end

section
section
namespace OAI

namespace PowerSaving.Slant
open Reel Stroke Zone Spectral Finset
noncomputable section

def far (b j : ℕ) := if j<8 then 8*b else 0

def trestle (b j : ℕ) : Zone := ⟨far b j, b⟩
def barrier (b j : ℕ) : Zone := ⟨far b j + b, 2*b⟩
def lockBay (b j : ℕ) : Zone := ⟨far b j + 3*b,2*b⟩

structure Wharf (p : ℕ) (u v z l m : Zone) : Prop where
  fitsU : u.Fits p
  fitsV : v.Fits p
  fitsZ : z.Fits p
  fitsL : l.Fits p
  fitsM : m.Fits p
  uz : u.Sep z
  ul : u.Sep l
  um : u.Sep m
  lm : l.Sep m
  zl : z.Sep l
  zm : z.Sep m
  uv : u.Sep v
  zv : z.Sep v
  vm : v.Sep m

lemma wharf (b j w s : ℕ) (hj : j<16) :
    Wharf (16*b+w) (quay b j) (jetty (16*b) w b s)
      (trestle b j) (barrier b j) (lockBay b j) := by
  let o := far b j
  have h := quay_fits 16 b j w hj
  have ho : o+8*b ≤ 16*b := by unfold o far; split <;> omega
  have bed (v t : ℕ) (hv : o ≤ v) (ht : v+t ≤ o+8*b) :
      (quay b j).Sep ⟨v,t⟩ := by
    rcases lt_or_ge j 8 with g|g
    · apply sep_of
      change j*b+b ≤ v
      have H := Nat.mul_le_mul_right b g
      change (j+1)*b ≤ _ at H; rw [add_mul,one_mul] at H
      simp only [o,far,ite_eq_left g] at hv
      omega
    · apply Zone.Sep.symm; apply sep_of
      change v+t ≤ j*b
      have H := Nat.mul_le_mul_right b g
      simp only [o,far,ite_eq_right (by omega : ¬j<8)] at ht; omega
  change Wharf (16*b+w) _ _ ⟨o,b⟩ ⟨o+b,2*b⟩ ⟨o+3*b,2*b⟩
  refine ⟨h,jetty_fits (16*b) w b s,
    fits_of _ _ (by change o+b ≤ _; omega),fits_of _ _ (by change o+b+2*b ≤ _; omega),
    fits_of _ _ (by change o+3*b+2*b ≤ _; omega),bed _ _ le_rfl (by omega),bed _ _ (by omega)
    (by omega),bed _ _ (by omega) (by omega),
    sep_of _ _ (by change o+b+2*b ≤ o+3*b; omega), sep_of _ _ le_rfl,
    sep_of _ _ (by change o+b ≤ o+3*b; omega),quay_sep 16 w b s j hj, ?_, ?_⟩
  · apply sep_of
    change o+b ≤ 16*b+_
    omega
  · apply Zone.Sep.symm; apply sep_of
    change o+3*b+2*b ≤ 16*b+_
    omega

def cliff (k : ℕ) (r : ℂ) (u v z l m : Zone) (b e y : ℕ) (h g : Line) : Reel :=
  cameo (bore k r u z l m b e g) (bore k r z v l m e y h)
    (bore k r u z l m b e (fun i => -g i)) (bore k r z v l m e y (fun i => -h i))

structure Slips (k : ℕ) (u v z l m : Zone) : Prop where
  uw : u.wide ≤ 2^k
  vw : v.wide ≤ 2^k
  zw : z.wide ≤ 2^k
  lw : l.wide=2^(k+1)
  mw : m.wide=2^(k+1)

lemma slips (k j w s : ℕ) :
    let b := 2^k
    Slips k (quay b j) (jetty (16*b) w b s) (trestle b j)
      (barrier b j) (lockBay b j) := by
  intro b
  refine ⟨le_rfl,min_le_left _ _,le_rfl,(pow_succ' _ _).symm,(pow_succ' _ _).symm⟩

section
variable {u v z l m : Zone} {k n : ℕ} (r : ℂ) (b e y : ℕ) (h g : Line)
  (H : Slips k u v z l m) (hf : Wharf n u v z l m)

include H hf

lemma sound_cliff :
    (cliff k r u v z l m b e y h g).Sound n := by
  have ha (g : Line) := sound_bore r b e g H.uw H.zw H.lw H.mw hf.ul hf.lm hf.zm
    hf.fitsU hf.fitsZ hf.fitsL hf.fitsM
  have hb (g : Line) := sound_bore r e y g H.zw H.vw H.lw H.mw hf.zl hf.lm hf.vm
    hf.fitsZ hf.fitsV hf.fitsL hf.fitsM
  exact sound_cameo _ _ _ _ n (ha _) (hb _) (ha _) (hb _)

lemma spill_cliff (hr : IsPrimitiveRoot r (2^(k+1))) :
    Spill (cliff k r u v z l m b e y h g) u v
      (spout z.wide e y h ∘ spout u.wide b e g) := by
  have ha (g : Line) := spill_bore r b e g H.uw H.zw H.lw H.mw hf.ul hf.lm hf.zm
    hr hf.um hf.uz
  have hb (h : Line) := spill_bore r e y h H.zw H.vw H.lw H.mw hf.zl hf.lm hf.vm
    hr hf.zm hf.zv
  apply spill_cameo (ha g) (hb h)
  · rw [← spout_neg]; exact ha _
  · rw [← spout_neg]; exact hb _
  · exact reads_spout _ b e _ g
  · exact reads_spout _ e y _ h
  · exact additive_spout _ e y _ h
  · exact hf.uv
  · exact hf.uz
  · exact hf.zv

end

def gravel (k : ℕ) (r : ℂ) (w : ℕ) (h g : Line) (s c j : ℕ) : Reel :=
  let b := 2^k
  let p := 16*b
  cliff k r (quay b j) (jetty p w b s) (trestle b j) (barrier b j)
    (lockBay b j) (j*b) (c*b) (p+s*b) h g

def reef (k : ℕ) (r : ℂ) (w : ℕ) (h g : Line) : Reel :=
  riprap (gravel k r w h g) 16

lemma beats_gravel (k : ℕ) (r : ℂ) (w : ℕ) (h g : Line) (s c j : ℕ) :
    (gravel k r w h g s c j).beats=4*(80*k+348) := by
  unfold gravel cliff
  dsimp only
  simp only [beats_cameo,beats_bore]; omega
lemma beats_reef (k : ℕ) (r : ℂ) (w : ℕ) (h g : Line) :
    (reef k r w h g).beats=16*(16*(16*(4*(80*k+348)))) :=
  beats_riprap _ _ _ (fun _ _ _ _ _ _ => beats_gravel k _ _ _ _ _ _ _)

lemma sound_gravel (k : ℕ) (r : ℂ) (w : ℕ) (h g : Line) (s c j : ℕ) (hj : j<16) :
    (gravel k r w h g s c j).Sound (16*2^k+w) :=
  sound_cliff r (j*_ ) (c*_) (16*2^k+s*_) h g (slips k j w s) (wharf (2^k) j w s hj)
lemma sound_reef (k : ℕ) (r : ℂ) (w : ℕ) (h g : Line) :
    (reef k r w h g).Sound (16*2^k+w) :=
  sound_riprap _ _ _ (fun _ _ _ _ j hj => sound_gravel k _ _ _ _ _ _ j hj)

lemma spill_gravel (k : ℕ) (r : ℂ) (w : ℕ) (h g : Line) (s c j : ℕ) (hj : j<16)
    (hr : IsPrimitiveRoot r (2^(k+1))) :
    Spill (gravel k r w h g s c j) (quay (2^k) j)
      (jetty (16*2^k) w (2^k) s) (wave (16*2^k) (2^k) s c j h g) :=
  spill_cliff r (j*2^k) (c*2^k) (16*2^k+s*2^k) h g (slips k j w s)
    (wharf (2^k) j w s hj) hr
lemma spill_reef (k : ℕ) (r : ℂ) (w : ℕ) (h g : Line) (hw : w ≤ 16*2^k)
    (hr : IsPrimitiveRoot r (2^(k+1))) :
    Spill (reef k r w h g) (initial (16*2^k)) (coast (16*2^k) w) (surf (16*2^k) h g) :=
  spill_riprap _ 16 _ w h g (by positivity) hw
    (fun s _ c _ j hj => spill_gravel k r w h g s c j hj hr)

-- b=1 small cross
def speck (p w : ℕ) (h g : Line) (s c j : ℕ) : Reel :=
  if s<w then flash (jetty p w 1 s) (quay 1 j) (fun _ => rise h (p+s) c*rise g c j)
  else wait 26

def sand (p w : ℕ) (h g : Line) : Reel := riprap (speck p w h g) p

lemma beats_speck (p w : ℕ) (h g : Line) (s c j : ℕ) :
    (speck p w h g s c j).beats=26 := by unfold speck; split; exact beats_flash _ _ _; rfl
lemma beats_sand (p w : ℕ) (h g : Line) : (sand p w h g).beats=p*(p*(p*26)) :=
  beats_riprap _ _ _ fun _ _ _ _ _ _ => beats_speck _ _ _ _ _ _ _

lemma quay_jet (p w j s : ℕ) (hj : j<p) :
    (jetty p w 1 s).Sep (quay 1 j) := by
  simpa only [mul_one] using (quay_sep p w 1 s j hj).symm
lemma sound_speck (p w : ℕ) (h g : Line) (s c j : ℕ) (hj : j<p) :
    (speck p w h g s c j).Sound (p+w) := by
  unfold speck; split
  · rename_i hs
    refine sound_flash (jetty_fits p w 1 s) ?_ ?_ (quay_jet p w j s hj) _
    · simpa only [mul_one] using quay_fits p 1 j w hj
    · change min 1 (w-s*1) = 1; omega
  · exact sound_wait 26 _
lemma sound_sand (p w : ℕ) (h g : Line) : (sand p w h g).Sound (p+w) :=
  sound_riprap _ _ _ fun _ _ _ _ j hj => sound_speck _ _ _ _ _ _ j hj

lemma spill_speck (p w : ℕ) (h g : Line) (s c j : ℕ) (hj : j<p) :
    Spill (speck p w h g s c j) (quay 1 j) (jetty p w 1 s) (wave p 1 s c j h g) := by
  unfold speck
  split
  · rename_i hs
    have hh : (jetty p w 1 s).wide = (quay 1 j).wide := by
      change min 1 (w-s*1)=1; omega
    refine (spill_flash hh (quay_jet p w j s hj) _).congr ?_
    intro x i hi
    rw [hh] at hi
    change i<1 at hi
    have h0 : i=0 := by omega
    simp only [wave,Function.comp_apply,h0,spout,sum_range_one,mul_one,add_zero,mul_assoc]
  · rename_i hs
    constructor
    · intro x i hi
      change i < min 1 (w-s*1) at hi; omega
    · intro x i hi; rw [go_wait]
lemma spill_sand (p w : ℕ) (h g : Line) (hw : w ≤ p) :
    Spill (sand p w h g) (initial p) (coast p w) (surf p h g) := by
  have hh s (_ : s<p) c (_ : c<p) j (hj : j<p) :
      Spill (speck p w h g s c j) (quay 1 j) (jetty (p*1) w 1 s) (wave (p*1) 1 s c j h g) :=
    by simpa only [mul_one] using spill_speck p w h g s c j hj
  unfold sand
  simpa only [mul_one] using
    spill_riprap (speck p w h g) p 1 w h g (by omega) (by omega) hh

end
end PowerSaving.Slant

end OAI
end
end

section
section
namespace OAI

/-! Dyadic exact-width layers for lower triangular Toeplitz. -/
namespace PowerSaving.Slant
open Reel Stroke Zone Spectral Finset
noncomputable section

def reachSize (e : ℕ) : ℕ :=
  if e<4 then let p := 2^e; p*(p*(p*26))
  else 16*(16*(16*(4*(80*(e-4)+348))))

def bridgeSpan (e w : ℕ) (h g r : Line) : Reel :=
  if e<4 then sand (2^e) w h g else reef (e-4) (r (e-4+1)) w h g

def Springs (e : ℕ) (r : Line) : Prop :=
  ∀ i ≤ e, IsPrimitiveRoot (r i) (2^i)

lemma beats_span (e w : ℕ) (h g r : Line) :
    (bridgeSpan e w h g r).beats = reachSize e := by
  unfold bridgeSpan reachSize; split
  · exact beats_sand _ _ _ _
  · exact beats_reef _ _ _ _ _

lemma desc_num (e : ℕ) (h : ¬ e<4) : 2^e=16*(2:ℕ)^(e-4) := by
  have hk : (2:ℕ)^e=2^(4+(e-4)) := by rw [show 4+(e-4)=e by omega]
  rw [hk,pow_add]; norm_num

lemma sound_span (e w : ℕ) (h g r : Line) :
    (bridgeSpan e w h g r).Sound (2^e+w) := by
  unfold bridgeSpan
  split
  · exact sound_sand _ _ _ _
  · rename_i hk
    rw [desc_num e hk]
    exact sound_reef _ _ _ _ _

lemma spill_span (e w : ℕ) (h g r : Line) (hw : w ≤ 2^e) (hr : Springs (e+1) r) :
    Spill (bridgeSpan e w h g r) (initial (2^e)) (coast (2^e) w) (surf (2^e) h g) := by
  unfold bridgeSpan; split
  · exact spill_sand (2^e) w h g hw
  · rename_i hk
    rw [desc_num e hk] at *
    exact spill_reef _ _ _ _ _ hw (hr _ (by omega))

lemma reach_le (e : ℕ) :
    reachSize e ≤ 10000000*(e+1) := by
  unfold reachSize; split
  · rename_i h
    interval_cases e <;> norm_num
  · omega

def chorus : ℕ → ℕ
  | 0 => 1
  | e+1 => chorus e + reachSize e

def hoop (e v : ℕ) (h g r : Line) (a b : Reel) : Reel :=
  let n := 2^e
  (parallel (min n v) a b).stack
    (if n<v then bridgeSpan e (v-n) h g r else wait (reachSize e))

def harp (h g r : Line) : ℕ → ℕ → Reel
  | 0,v => swatch v (fun _ => h 0)
  | e+1,v => hoop e v h g r (harp h g r e (min (2^e) v)) (harp h g r e (v-2^e))

lemma beats_hoop (e v : ℕ) (h g r : Line) (a b : Reel) :
    (hoop e v h g r a b).beats=a.beats+reachSize e := by
  unfold hoop; dsimp only
  split
  · exact congr_arg (a.beats+·) (beats_span _ _ _ _ _)
  · rfl

lemma beats_harp (h g r : Line) (e v : ℕ) :
    (harp h g r e v).beats=chorus e := by
  induction e generalizing v with
  | zero => rfl
  | succ e ih =>
    rw [harp,beats_hoop,ih,chorus]

lemma chorus_le (e : ℕ) :
    chorus e ≤ 10000000*(e+1)^2 := by
  induction e with
  | zero => simp [chorus]
  | succ e ih =>
    rw [chorus]
    have := reach_le e
    nlinarith

lemma sound_hoop (e v : ℕ) (h g r : Line) (a b : Reel) (hl : a.beats=b.beats)
    (ha : a.Sound (min (2^e) v)) (hb : b.Sound (v-2^e)) :
    (hoop e v h g r a b).Sound v := by
  have hs := ha.parallel hb hl
  have hp : min (2^e) v + (v-2^e)=v := by omega
  rw [hp] at hs
  unfold hoop; dsimp only
  apply hs.stack
  split
  · have H := sound_span e (v-2^e) h g r
    rwa [show 2^e+(v-2^e)=v by omega] at H
  · exact sound_wait _ _

lemma branch_smaller (e v : ℕ) (hv : v ≤ 2^(e+1)) : v-2^e ≤ 2^e := by
  rw [pow_succ,mul_two] at hv; omega

lemma sound_harp (h g r : Line) (e v : ℕ) (hv : v ≤ 2^e) :
    (harp h g r e v).Sound v := by
  induction e generalizing v with
  | zero => exact sound_swatch _ _
  | succ e ih =>
    rw [harp]
    apply sound_hoop
    · rw [beats_harp,beats_harp]
    · exact ih _ (min_le_left ..)
    · exact ih _ (branch_smaller e v hv)

lemma spill_after (v w : ℕ) (a b c : Reel) (h : Line) (hz : h 0 ≠ 0)
    (ha : a.Sound v) (hl : a.beats=b.beats)
    (fa : Flows a v (stencil v h)) (fb : Flows b w (stencil w h))
    (hh : Spill c (initial v) (coast v w) (surf v h (recoil h))) :
    Flows ((parallel v a b).stack c) (v+w) (stencil (v+w) h) := by
  intro x i hi
  let y := (parallel v a b).go x
  have A (j : ℕ) (hj : j<v) : y j=stencil v h x j :=
    (parallel_left v a b ha x j hj).trans (fa x j hj)
  have H := stencil_congr v (recoil h) (x:=(initial v).peek y) (y:=stencil v h x)
    (fun j hj => by simpa only [initial,Zone.peek,Stroke.drift,zero_add] using A j hj)
  rw [go_stack]
  change c.go y i=_
  rcases lt_or_ge i v with hp|hp
  · have hn : ¬ (coast v w).has i := by
      intro hh
      have gg : v ≤ i := hh.1; omega
    rw [hh.keeps y i hn,A i hp,stencil_left _ _ _ _ _ hp]
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hp
    have hj : j<w := by omega
    have hs := hh.adds y j hj
    change c.go y (v+j) = y (v+j)+stencil _ h _ _ at hs
    rw [hs,H,stencil_right]
    have hz' := stencil_congr v h (x:=stencil v (recoil h) (stencil v h x))
      (y:=x) (recoil_back v h x hz)
    have hh' : y (v+j)=stencil w h (drift v x) j := by
      change drift v ((parallel v a b).go x) j=_
      rw [parallel_right v a b hl, fb (drift v x) j hj]
    rw [hz',hh']
    exact add_comm _ _

lemma flows_hoop (e v : ℕ) (h r : Line) (hz : h 0 ≠ 0)
    (a b : Reel) (hl : a.beats=b.beats) (hv : v ≤ 2^(e+1))
    (ha : a.Sound (min (2^e) v))
    (fa : Flows a (min (2^e) v) (stencil (min (2^e) v) h))
    (fb : Flows b (v-2^e) (stencil (v-2^e) h)) (hr : Springs (e+1) r) :
    Flows (hoop e v h (recoil h) r a b) v (stencil v h) := by
  unfold hoop; dsimp only
  split
  · rename_i hk
    have hg : min (2^e) v=2^e := by omega
    rw [hg] at ha fa ⊢
    have ht := spill_after (2^e) (v-2^e) a b _ h hz ha hl fa fb
      (spill_span e _ h (recoil h) r (branch_smaller e v hv) hr)
    rwa [show 2^e+(v-2^e)=v by omega] at ht
  · have hg : min (2^e) v=v := by omega
    rw [hg] at ha fa ⊢
    intro x i hi
    rw [go_stack, go_wait, parallel_left v a b ha x i hi]
    exact fa x i hi

lemma flows_harp (h r : Line) (e v : ℕ) (hv : v ≤ 2^e) (hz : h 0 ≠ 0)
    (hr : Springs e r) :
    Flows (harp h (recoil h) r e v) v (stencil v h) := by
  induction e generalizing v with
  | zero =>
    intro x i hi
    rw [harp,go_swatch v _ x i hi]
    have h1 : v=1 := by rw [pow_zero] at hv; omega
    simp only [h1, show i=0 by omega, stencil, sum_range_one,rise,le_refl,↓reduceIte,
      Nat.sub_self]
  | succ e ih =>
    rw [harp]
    have g : Springs e r := fun i hi => hr i (by omega)
    apply flows_hoop _ _ _ _ hz _ _ _ hv _ _ _ hr
    · rw [beats_harp,beats_harp]
    · exact sound_harp _ _ _ _ _ (min_le_left ..)
    · exact ih _ (min_le_left ..) g
    · exact ih _ (branch_smaller _ _ hv) g

end
end PowerSaving.Slant

end OAI
end
end

section
section
namespace OAI

/-! Fourier layer word. Correct on each axis at exact width, even when coincident
intermediate wires hold arbitrary data. -/
namespace PowerSaving.Slant
open Reel Stroke Spectral Zone Matrix Finset
noncomputable section

def Creates (p : Reel) (n : ℕ) (M : RootMat n) : Prop :=
  ∀ x, front n (p.go x)=M *ᵥ front n x

lemma Creates.stack {p q : Reel} {n} {M N : RootMat n}
    (h : Creates p n M) (g : Creates q n N) :
    Creates (p.stack q) n (N*M) :=
  fun x => by rw [go_stack,g,h,Matrix.mulVec_mulVec]

lemma creates_swatch (n : ℕ) (f : Line) :
    Creates (swatch n f) n (fade n f) := by
  intro x; ext i
  change (swatch n f).go x i.val = _
  rw [go_swatch n f x _ i.isLt]
  change f i.val*x i.val=∑ j : Fin n, Matrix.diagonal (front n f) i j*front n x j
  simp [ite_mul, diagonal_apply,front]

lemma front_flows {p : Reel} {n : ℕ} {f : Line→Line} (h : Flows p n f) (x : Line) :
    front n (p.go x)=front n (f x) :=
  funext fun i => h x _ i.isLt

def echo (n : ℕ) : Reel := lace n fun i => n-1-i

lemma sound_echo (n : ℕ) : (echo n).Sound n :=
  sound_lace _ _ (fun i hi => by omega)
lemma echo_go (n : ℕ) (i : ℕ) (hi : i<n) (x : Line) :
    (echo n).go x i=x (n-1-i) := go_lace n _ x i hi

def coda (n : ℕ) (u : Reel) : Reel := ((echo n).stack u).stack (echo n)

lemma sound_coda (n : ℕ) (u : Reel) (h : u.Sound n) : (coda n u).Sound n :=
  ((sound_echo n).stack h).stack (sound_echo n)

lemma creep_coda (n : ℕ) (u : Reel) (h : Line) (hh : Flows u n (stencil n h)) :
    Flows (coda n u) n (creep n h) := by
  intro x i hi
  unfold coda
  rw [go_stack,go_stack,echo_go n i hi,hh _ _ (by omega)]
  exact (congrFun (stencil_congr n h (x:=(echo n).go x) (y:=fun j => x (n-1-j))
    (fun j hj => echo_go n j hj x)) _).trans (stencil_reversed n h x i hi)

def voices (n : ℕ) (u : ℂ) (p : Reel) : Reel :=
  ((swatch n (roof u)).stack p).stack (swatch n (gap u))

def repeatV (n : ℕ) (u : ℂ) (p : Reel) : Reel :=
  ((swatch n (gap u)).stack (coda n p)).stack (swatch n (roof u))

def ode (n : ℕ) (u : ℂ) (p : Reel) : Reel :=
  ((repeatV n u p).stack (swatch n (fun i => (cog u i)⁻¹))).stack (voices n u p)

def ballad (n : ℕ) (e : ℕ) (u : ℂ) (r : Line) : Reel :=
  let h := floorH u
  ode n u (harp h (recoil h) r e n)

lemma sound_ode (n : ℕ) (u : ℂ) (p : Reel) (h : p.Sound n) : (ode n u p).Sound n :=
  ((((sound_swatch n _).stack (sound_coda n p h)).stack (sound_swatch n _)).stack
    (sound_swatch n _)).stack (((sound_swatch n _).stack h).stack (sound_swatch n _))

lemma beats_ode (n : ℕ) (u : ℂ) (p : Reel) :
    (ode n u p).beats=2*p.beats+7 := by
  change 1+(1+p.beats+1)+1+1+(1+p.beats+1)=_
  omega

lemma fade_flip (n : ℕ) (d : Line) : (fade n d)ᵀ = fade n d := by
  ext i j
  rcases eq_or_ne i j with rfl|h <;> simp [fade, eq_comm, *]

lemma creates_voices (n : ℕ) (u : ℂ) (p : Reel) (h : Flows p n (stencil n (floorH u))) :
    Creates (voices n u p) n (steps n u) := by
  have hp : Creates p n (stairs n (floorH u)) :=
    fun x => (front_flows h x).trans (front_stencil _ _ x)
  have H := ((creates_swatch n (roof u)).stack hp).stack (creates_swatch n (gap u))
  rw [steps,Matrix.mul_assoc]
  exact H

lemma creates_repeatV (n : ℕ) (u : ℂ) (p : Reel) (h : Flows p n (stencil n (floorH u))) :
    Creates (repeatV n u p) n (steps n u)ᵀ := by
  have hp : Creates (coda n p) n (stairs n (floorH u))ᵀ :=
    fun x => (front_flows (creep_coda n p _ h) x).trans (front_creep _ _ x)
  have H := ((creates_swatch n (gap u)).stack hp).stack (creates_swatch n (roof u))
  rw [steps,transpose_mul,transpose_mul,fade_flip,fade_flip]
  exact H

lemma creates_ode (n : ℕ) (u : ℂ) (p : Reel) (h : Flows p n (stencil n (floorH u)))
    (hu : IsPrimitiveRoot u n) :
    Creates (ode n u p) n (winds n u) := by
  have H := ((creates_repeatV n u p h).stack (creates_swatch n (fun i => (cog u i)⁻¹))).stack
    (creates_voices n u p h)
  rw [winds_reduction n u hu, Matrix.mul_assoc]
  exact H

lemma sound_ballad (n e : ℕ) (u : ℂ) (r : Line) (h : n ≤ 2^e) :
    (ballad n e u r).Sound n :=
  sound_ode n u _ (sound_harp _ _ r e n h)

lemma creates_ballad (n e : ℕ) (u : ℂ) (r : Line) (h : n ≤ 2^e) (hr : Springs e r)
    (hu : IsPrimitiveRoot u n) :
    Creates (ballad n e u r) n (winds n u) :=
  creates_ode _ _ _ (flows_harp _ _ _ _ h (by simp [floorH,gap]) hr) hu

def score (e : ℕ) := 2*chorus e+7

lemma beats_ballad (n e : ℕ) (u : ℂ) (r : Line) :
    (ballad n e u r).beats=score e := by
  unfold ballad
  dsimp only; rw [beats_ode,beats_harp]; rfl

lemma score_le (e : ℕ) : score e ≤ 20000000*(e+1)^2+7 := by
  have := chorus_le e
  unfold score; omega

end
end PowerSaving.Slant

end OAI
end
end

section
section
namespace OAI

/-! Tensor slot multiplication. Natural-number prefix indexing, most
significant radix first. -/
namespace PowerSaving
noncomputable section

namespace Grove
open Slant Stroke Reel Spectral Matrix Finset Binary

abbrev Axes := ℕ → ℕ

/-- volume of the first j axes -/
def extent (r : Axes) : ℕ → ℕ
  | 0 => 1
  | j+1 => extent r j*r j

/-- Hypothesis in uses of a tuple index (omit entirely any singleton axes). -/
def Splits (r : Axes) (l : ℕ) := ∀ t<l, 2 ≤ r t

namespace Splits
variable {r : Axes} {l : ℕ}

lemma cut (h : Splits r l) {j : ℕ} (g : j ≤ l) :
    Splits r j :=
  fun t ht => h t (ht.trans_le g)

lemma here (h : Splits r (l+1)) :
    0 < r l := Nat.lt_of_lt_of_le (by norm_num) (h l (by omega))

lemma extent_pow (h : Splits r l) :
    2^l ≤ extent r l := by
  induction l with
  | zero => rfl
  | succ l ih => exact (pow_succ ..).le.trans (Nat.mul_le_mul
      (ih (h.cut (by omega))) (h l (by omega)))

lemma extent_pos (h : Splits r l) :
    0<extent r l :=
  Nat.lt_of_lt_of_le (by positivity) h.extent_pow

lemma extent_le {j : ℕ} (h : Splits r l) (hj : j≤l) :
    extent r j ≤ extent r l := by
  induction l with
  | zero =>
    obtain rfl : j=0 := by omega
    rfl
  | succ l ih =>
    by_cases hk : j=l+1
    · rw [hk]
    · refine le_trans (ih (h.cut (by omega)) (by omega)) ?_
      exact Nat.le_mul_of_pos_right _ h.here

lemma axes_le (h : Splits r l) :
    l < extent r l :=
  Nat.lt_of_lt_of_le (Nat.lt_two_pow_self) h.extent_pow

lemma tree_bound (h : Splits r l) :
    ∑ j ∈ range (l+1), extent r j < 2*extent r l := by
  induction l with
  | zero => simp [extent]
  | succ l ih =>
    rw [sum_range_succ]
    have hh := ih (h.cut (by omega))
    have hg : 2 * extent r l ≤ extent r (l+1) := by
      rw [extent,mul_comm]
      exact Nat.mul_le_mul_left _ (h l (by omega))
    omega

lemma div_lt (h : Splits r (l+1)) {i} (hi : i<extent r (l+1)) :
    i / r l < extent r l :=
  (Nat.div_lt_iff_lt_mul h.here).mpr hi

lemma mod_lt (h : Splits r (l+1)) (i : ℕ) :
    i%r l < r l := Nat.mod_lt _ h.here

lemma join_lt (_h : Splits r (l+1)) {a b} (ha : a < extent r l) (hb : b < r l) :
    a*r l+b < extent r (l+1) := by
  have hg := Nat.mul_le_mul_right (r l) (show a+1 ≤ extent r l from ha)
  rw [add_mul,one_mul] at hg
  rw [extent]
  omega

end Splits

lemma joined (i r : ℕ) : i/r*r+i%r=i := by rw [mul_comm]; exact Nat.div_add_mod i r
lemma chops (i j r : ℕ) (hj : j < r) :
    (i*r+j)/r=i := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt hj,zero_add]
lemma chips (i j r : ℕ) (hj : j < r) :
    (i*r+j)%r=j := by
  simp [add_comm, Nat.mod_eq_of_lt hj]

/-- natural-address matrices (only read in extent) -/
abbrev Wood := ℕ → ℕ → ℂ

def knot (r : ℕ) (X Y : Wood) : Wood := fun i j =>
  ∑ k ∈ range r, X i k*Y k j

def graft (r : ℕ) (X : Wood) (v : Line) : Line := fun i =>
  ∑ k ∈ range r, X i k*v k

def white : Wood := fun i j => if j=i then 1 else 0

def frame (n : ℕ) (X : Wood) : RootMat n := fun i j => X i.val j.val

lemma front_graft (n : ℕ) (X : Wood) (x : Line) :
    front n (graft n X x) = frame n X *ᵥ front n x := by
  ext i
  exact (Fin.sum_univ_eq_sum_range _ _).symm

lemma graft_knot (r : ℕ) (X Y : Wood) (v : Line) :
    graft r (knot r X Y) v=graft r X (graft r Y v) := by
  ext i
  simp only [graft,knot,mul_sum,sum_mul]
  rw [sum_comm]
  simp only [mul_assoc]

lemma graft_white (r : ℕ) (v : Line) (i : ℕ) (hi : i < r) :
    graft r white v i = v i := by simp [white,graft,ite_mul,hi]

lemma graft_congr (r : ℕ) (X : Wood) (v w : Line) (h : ∀ i < r, v i=w i) :
    graft r X v=graft r X w := by
  ext i
  exact sum_congr rfl fun j hj => by rw [h j (mem_range.mp hj)]

def canopy (r : Axes) (X : ℕ → Wood) : ℕ → Wood
  | 0 => fun _ _ => 1
  | j+1 => fun i k => canopy r X j (i/r j) (k/r j) * X j (i%r j) (k%r j)

lemma canopy_knot (r : Axes) (X Y : ℕ → Wood) (l : ℕ) (h : Splits r l) :
    knot (extent r l) (canopy r X l) (canopy r Y l) =
    canopy r (fun i => knot (r i) (X i) (Y i)) l := by
  induction l with
  | zero => ext i j; simp [knot,extent,canopy]
  | succ l ih =>
    let U := canopy r X l
    let V := canopy r Y l
    rw [funext (show ∀ i, canopy r (fun i => knot (r i) (X i) (Y i)) (l+1) i = _
        from fun i => funext fun k => show canopy _ _ _ i k =
        knot _ U V (i/r l) (k/r l) * _ from by
          rw [ih (h.cut (by omega))]; rfl)]
    ext i j
    simp only [extent, canopy, knot]
    rw [sum_mult]
    simp only [U,V,sum_mul,mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl ?_
    intro a ha
    refine sum_congr rfl ?_
    intro b hb
    rw [chops _ _ _ (mem_range.mp hb),chips _ _ _ (mem_range.mp hb)]
    ring

lemma canopy_white (r : Axes) (l : ℕ) (h : Splits r l) :
    ∀ i<extent r l, ∀ j<extent r l,
      canopy r (fun _ => white) l i j=white i j := by
  induction l with
  | zero =>
    intro i hi j hj
    change i<1 at hi; change j<1 at hj
    have h : i=j := by omega
    simp [h,white,canopy]
  | succ l ih =>
    intro i hi j hj
    simp only [canopy]; rw [ih (h.cut (by omega)) _ (h.div_lt hi) _ (h.div_lt hj)]
    unfold white
    have H : j/r l=i/r l → j%r l=i%r l → j=i := fun H J =>
      (joined j _).symm.trans (by rw [H,J,joined])
    split_ifs <;> simp_all

-- synchronization for a reel at every axis
def leafM (u : Stroke) : Wood :=
  fun i j => if j=u.ix i then u.dye i else 0

def leafC (u : Stroke) : Wood :=
  fun i j =>
    if u.partner i=i then white i j
    else (if j=i then ca else 0)+(if j=u.partner i then cb else 0)

lemma graft_leafM {n : ℕ} {u : Stroke} (h : u.Sound n) (v : Line) :
    ∀ i<n, graft n (leafM u) v i=u.applyM v i := by
  intro i hi; simp [graft,leafM,Stroke.applyM,ite_mul,h.bdix i hi]
lemma graft_leafC {n : ℕ} {u : Stroke} (h : u.Sound n) (v : Line) :
    ∀ i<n, graft n (leafC u) v i=u.applyC v i := by
  intro i hi
  by_cases g : u.partner i=i <;>
    simp [graft,leafC,white,Stroke.applyC,g,ite_mul,h.bdp i hi,hi,add_mul,sum_add_distrib]

def trunk (n : ℕ) (p : Reel) : ℕ → Wood
  | 0 => white
  | t+1 =>
    let u := p.atBeat t
    knot n (leafC u) (knot n (leafM u) (trunk n p t))

lemma graft_trunk (n : ℕ) (p : Reel) (h : p.Sound n) (t : ℕ) (ht : t≤p.beats) (v : Line) :
    ∀ i<n, graft n (trunk n p t) v i=p.reach v t i := by
  induction t with
  | zero => exact graft_white n v
  | succ t ih =>
    let u := p.atBeat t
    let g := graft n (leafM u) (graft n (trunk n p t) v)
    have hh := h t (by omega)
    have hg (i : ℕ) (hi : i<n) : g i=u.applyM (p.reach v t) i := by
      unfold g; rw [graft_leafM hh _ _ hi]; unfold Stroke.applyM
      rw [ih (by omega) _ (hh.bdix i hi)]
    intro i hi
    rw [trunk]
    rw [graft_knot,graft_knot,graft_leafC hh _ i hi]
    change u.applyC g i=u.applyC _ i
    unfold Stroke.applyC; rw [hg i hi,hg _ (hh.bdp i hi)]

def forest (r : Axes) (l : ℕ) (p : ℕ → Reel) (x : Line) : ℕ → Line
  | 0 => x
  | t+1 =>
    let M := canopy r (fun i => leafM ((p i).atBeat t)) l
    let C := canopy r (fun i => leafC ((p i).atBeat t)) l
    graft (extent r l) C (graft (extent r l) M (forest r l p x t))

lemma graft_forest (r : Axes) (l : ℕ) (p : ℕ → Reel) (h : Splits r l)
    (x : Line) (t : ℕ) :
    ∀ i<extent r l, graft (extent r l) (canopy r (fun j => trunk (r j) (p j) t) l) x i =
      forest r l p x t i := by
  induction t with
  | zero =>
    intro i hi
    change graft _ (canopy _ (fun _ => white) _) _ i = _
    rw [show graft _ (canopy _ (fun _ => white) _) _ i = graft (extent r l) white x i from
        sum_congr rfl fun j hj => by rw [canopy_white r l h i hi j (mem_range.mp hj)],
      graft_white _ _ i hi]
    rfl
  | succ t ih =>
    intro i _
    simp only [forest,trunk]
    rw [← canopy_knot _ _ _ _ h,← canopy_knot _ _ _ _ h,graft_knot,graft_knot]
    rw [graft_congr _ _ _ _ ih]

lemma trunk_creates {n : ℕ} {X : Wood} {p : Reel} (h : p.Sound n)
    (g : Creates p n (frame n X)) :
    ∀ i<n, ∀ j<n, trunk n p p.beats i j=X i j := by
  intro i hi j hj
  let v : Line := fun s => if s=j then 1 else 0
  have hh := graft_trunk n p h p.beats le_rfl v i hi
  have hg := congr_fun ((g v).trans (front_graft n X v).symm) (⟨i,hi⟩ : Fin n)
  change p.reach v p.beats i = graft n X v i at hg
  have ev (A : Wood) : graft n A v i=A i j := by simp [v,graft,mul_ite,hj]
  exact ((ev _).symm.trans hh).trans (hg.trans (ev X))

lemma canopy_congr (r : Axes) (l : ℕ) (h : Splits r l)
    (X Y : ℕ →Wood) (g : ∀ j<l, ∀ a < r j, ∀ b < r j, X j a b=Y j a b) :
    ∀ i<extent r l, ∀ j<extent r l,
      canopy r X l i j=canopy r Y l i j := by
  induction l with
  | zero => intros; rfl
  | succ l ih =>
    intro i hi k hk
    simp only [canopy]; rw [ih (h.cut (by omega)) (fun j hj => g j (by omega)) _ (h.div_lt hi) _
      (h.div_lt hk),g l (by omega) _ (h.mod_lt i) _ (h.mod_lt k)]

theorem forest_completes (r : Axes) (l : ℕ) (p : ℕ → Reel) (h : Splits r l) (b : ℕ)
    (hs : ∀ j<l, (p j).Sound (r j)) (hb : ∀ j<l, (p j).beats=b)
    (X : ℕ → Wood) (hx : ∀ j<l, Creates (p j) (r j) (frame (r j) (X j)))
    (x : Line) (i : ℕ) (hi : i<extent r l) :
    forest r l p x b i = graft (extent r l) (canopy r X l) x i := by
  rw [← graft_forest r l p h x b i hi]
  have hh (j : ℕ) (hj : j<l) :
      ∀ a < r j, ∀ c < r j, trunk (r j) (p j) b a c=X j a c := by
    rw [← hb j hj]; exact trunk_creates (hs j hj) (hx j hj)
  refine sum_congr rfl ?_
  intro c hc
  rw [canopy_congr r l h _ X hh i hi c (mem_range.mp hc)]

end Grove
end
end PowerSaving

end OAI
end
end

section
section
namespace OAI

/-! Sector partitions of arbitrary sequences of pair slots. -/
namespace PowerSaving.Grove
open Slant Finset
noncomputable section

/-- helper for Nat ranged permutations -/
structure Reloc (n : ℕ) (q : ℕ → ℕ) : Prop where
  bd : ∀ j<n, q j<n
  inj : ∀ i<n, ∀ j<n, q i=q j → i=j

def seek (n : ℕ) (q : ℕ → ℕ) (i : ℕ) : ℕ := by
  classical
  exact if h : ∃ j : ℕ, j<n ∧ q j=i then Classical.choose h else 0

namespace Reloc
variable {n : ℕ} {q : ℕ→ℕ}

lemma onto (h : Reloc n q) : ∀ j<n, ∃ i<n, q i=j := by
  let f : Fin n → Fin n := fun i => ⟨q i.val,h.bd _ i.isLt⟩
  have g : Function.Injective f := by
    intro i j hij
    exact Fin.ext (h.inj _ i.isLt _ j.isLt (Fin.mk.inj hij))
  intro j hj
  obtain ⟨i,hi⟩ := (Finite.surjective_of_injective g) ⟨j,hj⟩
  exact ⟨i.val,i.isLt,Fin.mk.inj hi⟩

lemma seeks (h : Reloc n q) {i : ℕ} (hi : i<n) :
    seek n q i < n ∧ q (seek n q i) = i := by
  classical
  unfold seek; simp only [dite_eq_left (h.onto i hi)]
  exact Classical.choose_spec (h.onto i hi)

lemma seeks_at (h : Reloc n q) {i : ℕ} (hi : i<n) :
    seek n q (q i) = i :=
  let g := h.seeks (h.bd _ hi); h.inj _ g.1 i hi g.2

lemma sum {A : Type*} [AddCommMonoid A] (h : Reloc n q) (f : ℕ → A) :
    ∑ i ∈ range n, f (q i) = ∑ i ∈ range n, f i :=
  sum_bij (fun i _ => q i) (fun i hi => mem_range.mpr (h.bd i (mem_range.mp hi)))
    (fun a ha b hb hab => h.inj a (mem_range.mp ha) b (mem_range.mp hb) hab)
    (fun i hi => by
      obtain ⟨j,hj,g⟩ := h.onto i (mem_range.mp hi); exact ⟨j,mem_range.mpr hj,g⟩)
    (fun _ _ => rfl)

lemma sow {A : Type*} (h : Reloc n q) (f : ℕ → A) (z : A) :
    Tape.sow n n z (fun i => (q i,f i)) = Tape.tab n (fun i => f (seek n q i)) := by
  apply Tape.ext_look (by simp) z
  intro i hi
  have hi' : i<n := by simpa using hi
  rw [Tape.look_tab, ite_eq_left hi']
  have g := h.seeks hi'
  refine Tape.sow_look_written hi' g.1 g.2 ?_
  intro s hs hk hsi
  have hh := h.inj _ hk _ g.1 (Eq.trans hsi g.2.symm)
  omega

end Reloc

structure Shard where
  start : ℕ
  width : ℕ
  height : ℕ
  seat : ℕ
deriving DecidableEq

namespace Shard

def tip (s : Shard) := s.start+s.width
def addr (s : Shard) := s.start+s.seat

structure Mark (s : Shard) (n l : ℕ) : Prop where
  endsBy : s.tip ≤ n
  size : s.width=2^s.height
  tall : s.height ≤ l
  place : s.seat < s.width

namespace Mark
variable {s : Shard} {n l : ℕ}
lemma small (h : Mark s n l) : s.addr < s.tip :=
  Nat.add_lt_add_left h.place _
lemma positive (h : Mark s n l) : 0 < s.width := by rw [h.size]; positivity
lemma starts (h : Mark s n l) : s.start < s.tip :=
  Nat.lt_add_of_pos_right h.positive
end Mark

def same (s t : Shard) : Prop :=
  s.start=t.start ∧ s.width=t.width ∧ s.height=t.height

def fits (s t : Shard) : Prop :=
  same s t ∨ s.tip ≤ t.start ∨ t.tip ≤ s.start

structure Quilt (n l : ℕ) (f : ℕ → Shard) : Prop where
  mark : ∀ i<n, (f i).Mark n l
  seam : ∀ i<n, ∀ j<n, (f i).fits (f j)
  fiber : ∀ i<n, ∀ j<n, (f i).addr=(f j).addr → i=j

/-- Metadata on packed indices; never computed by inversion, only used for proofs. -/
def patch (n : ℕ) (f : ℕ → Shard) (j : ℕ) :=
  f (seek n (fun i => (f i).addr) j)

namespace Quilt
variable {n l : ℕ} {f : ℕ → Shard}

lemma reloc (h : Quilt n l f) : Reloc n fun i => (f i).addr :=
  ⟨fun i hi => ((h.mark i hi).small).trans_le (h.mark i hi).endsBy,h.fiber⟩

lemma aligns (h : Quilt n l f) {i j : ℕ} (hi : i<n) (hj : j<n)
    (H : (f i).start < (f j).tip) (G : (f j).start < (f i).tip) :
    (f i).same (f j) :=
  (h.seam i hi j hj).resolve_right fun hh => hh.elim (not_le.mpr G) (not_le.mpr H)

lemma matches_of_eq (h : Quilt n l f) {i j : ℕ} (hi : i<n) (hj : j<n)
    (H : (f i).start=(f j).start) :
    (f i).same (f j) :=
  h.aligns hi hj (by rw [H]; exact (h.mark j hj).starts)
    (by rw [← H]; exact (h.mark i hi).starts)

lemma patch_addr (h : Quilt n l f) {i : ℕ} (hi : i<n) :
    (patch n f i).addr=i := (h.reloc.seeks hi).2

lemma patch_mark (h : Quilt n l f) {i : ℕ} (hi : i<n) :
    (patch n f i).Mark n l := h.mark _ (h.reloc.seeks hi).1

lemma patch_at (h : Quilt n l f) {i : ℕ} (hi : i<n) :
    patch n f (f i).addr=f i := by unfold patch; rw [h.reloc.seeks_at hi]

lemma patch_seam (h : Quilt n l f) {i j : ℕ} (hi : i<n) (hj : j<n) :
    (patch n f i).fits (patch n f j) :=
  h.seam _ (h.reloc.seeks hi).1 _ (h.reloc.seeks hj).1

lemma patch_align (h : Quilt n l f) {i j : ℕ} (hi : i<n) (H : (f i).start ≤ j)
    (G : j < (f i).tip) : (patch n f j).same (f i) ∧ (patch n f j).seat=j-(f i).start := by
  have hj : j<n := G.trans_le (h.mark i hi).endsBy
  let F := seek n (fun i => (f i).addr) j
  have hF : F<n := (h.reloc.seeks hj).1
  have h1 : (f F).addr=j := h.patch_addr hj
  have h2 : j<(f F).tip := h1 ▸ (h.mark F hF).small
  have h3 : (f F).start ≤ j := by rw [← h1,addr]; omega
  have hh := h.aligns hF hi (lt_of_le_of_lt h3 G) (lt_of_le_of_lt H h2)
  refine ⟨hh,?_⟩
  have hs := hh.1
  unfold addr at h1
  change (f F).seat = _
  omega
end Quilt

/-- composition of sector metadata under extension of an axis. -/
def fringe (r : ℕ) (s t : Shard) : Shard :=
  ⟨s.start*r + s.width*t.start, s.width*t.width, s.height+t.height,
    s.seat*t.width + t.seat⟩

lemma fr_tip (r : ℕ) (s t : Shard) : (fringe r s t).tip = s.start*r+s.width*t.tip := by
  change _+_+(s.width*t.width)=_+s.width*(t.start+t.width)
  ring

lemma tip_steps (s t : Shard) (r j : ℕ) (h : Mark t r j) :
    (fringe r s t).tip ≤ s.tip*r := by
  rw [fr_tip,show s.tip=s.start+s.width from rfl, add_mul]
  simpa only [mul_comm r] using (Nat.add_le_add_left
    (Nat.mul_le_mul_left s.width h.endsBy) (s.start*r))

lemma Mark.fringe {s t : Shard} {n i r j : ℕ} (h : Mark s n i) (g : Mark t r j) :
    Mark (fringe r s t) (n*r) (i+j) := by
  refine ⟨(tip_steps s t r j g).trans (Nat.mul_le_mul_right r h.endsBy),
    ?_,Nat.add_le_add h.tall g.tall,?_⟩
  · change s.width*t.width=_
    change s.width*t.width=2^(s.height+t.height)
    rw [pow_add,h.size,g.size]
  · change s.seat*t.width + t.seat < s.width*t.width
    calc
      _ < s.seat*t.width+t.width := Nat.add_lt_add_left g.place _
      _ ≤ _ := by simpa only [add_mul,one_mul] using Nat.mul_le_mul_right t.width (show s.seat+1 ≤ s.width from h.place)

lemma fr_same {s t s' t' : Shard} (r : ℕ) (hs : s.same s') (ht : t.same t') :
    (fringe r s t).same (fringe r s' t') := by
  unfold same fringe at *; dsimp
  rw [hs.1,hs.2.1,hs.2.2,ht.1,ht.2.1,ht.2.2]; simp

lemma fr_before {s t s' t' : Shard} (r j : ℕ) (hs : s.tip ≤ s'.start) (hg : Mark t r j) :
    (fringe r s t).tip ≤ (fringe r s' t').start :=
  le_trans ((tip_steps s t r j hg).trans (Nat.mul_le_mul_right r hs)) (Nat.le_add_right ..)

lemma fr_within {s t s' t' : Shard} (r : ℕ) (hs : s.same s') (ht : t.tip ≤ t'.start) :
    (fringe r s t).tip ≤ (fringe r s' t').start := by
  rw [fr_tip]; change _ ≤ s'.start*r + s'.width*t'.start
  rw [hs.1,hs.2.1]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ ht) _

lemma same_sym {s t : Shard} (h : s.same t) : t.same s :=
  ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩

lemma fr_fits {s t s' t' : Shard} (r j : ℕ) (hg : Mark t r j) (hg' : Mark t' r j)
    (hs : s.fits s') (ht : t.fits t') :
    (fringe r s t).fits (fringe r s' t') := by
  rcases hs with H|H|H
  · rcases ht with G|G|G
    · exact Or.inl (fr_same r H G)
    · exact Or.inr (Or.inl (fr_within r H G))
    · exact Or.inr (Or.inr (fr_within r (same_sym H) G))
  · exact Or.inr (Or.inl (fr_before r j H hg))
  · exact Or.inr (Or.inr (fr_before r j H hg'))

lemma fr_unique {s t s' t' : Shard} (r j : ℕ) (hg : Mark t r j) (hg' : Mark t' r j)
    {n i : ℕ} (_ha : Mark s n i) (_ha' : Mark s' n i) (hs : s.fits s') (ht : t.fits t')
    (H : (fringe r s t).start < (fringe r s' t').tip)
    (G : (fringe r s' t').start < (fringe r s t).tip) :
    s.same s' ∧ t.same t' := by
  rcases hs with h|h|h
  · rcases ht with g|g|g
    · exact ⟨h,g⟩
    · exact absurd (fr_within r h g) (not_le.mpr G)
    · exact absurd (fr_within r (same_sym h) g) (not_le.mpr H)
  · exact absurd (fr_before r j h hg) (not_le.mpr G)
  · exact absurd (fr_before r j h hg') (not_le.mpr H)

def attach (r : ℕ) (u v : ℕ → Shard) : ℕ → Shard := fun i =>
  fringe r (u (i/r)) (v (i%r))

lemma Quilt.attach {m n i j : ℕ} {f g : ℕ→Shard} (h : Quilt m i f) (k : Quilt n j g)
    (hn : 0<n) :
    Quilt (m*n) (i+j) (Shard.attach n f g) := by
  have top (s : ℕ) (hs : s < m*n) : s/n < m := (Nat.div_lt_iff_lt_mul hn).mpr hs
  have lo (s : ℕ) : s%n<n := Nat.mod_lt s hn
  have hh (s : ℕ) (hs : s < m*n) :
      (Shard.attach n f g s).Mark (m*n) (i+j) :=
    (h.mark _ (top s hs)).fringe (k.mark _ (lo s))
  refine ⟨hh,?_,?_⟩
  · intro a ha b hb
    exact fr_fits n j (k.mark _ (lo a)) (k.mark _ (lo b))
      (h.seam _ (top a ha) _ (top b hb)) (k.seam _ (lo a) _ (lo b))
  · intro a ha b hb hab
    let T := Shard.attach n f g
    change (T a).addr=(T b).addr at hab
    have h1 : (T a).start < (T b).tip :=
      lt_of_le_of_lt (Nat.le_add_right (T a).start (T a).seat)
        (Eq.subst (motive:=fun z => z < (T b).tip) hab.symm (hh b hb).small)
    have h2 : (T b).start < (T a).tip :=
      lt_of_le_of_lt (Nat.le_add_right (T b).start (T b).seat)
        (Eq.subst (motive:=fun z => z < (T a).tip) hab (hh a ha).small)
    obtain ⟨ht,hg⟩ := fr_unique n j (k.mark _ (lo a)) (k.mark _ (lo b))
      (h.mark _ (top a ha)) (h.mark _ (top b hb)) (h.seam _ (top a ha) _ (top b hb))
      (k.seam _ (lo a) _ (lo b)) h1 h2
    have ht' : (T a).same (T b) := fr_same n ht hg
    unfold addr at hab; rw [ht'.1] at hab
    have H := Nat.add_left_cancel hab
    change (f (a/n)).seat*(g (a%n)).width+(g (a%n)).seat =
      (f (b/n)).seat*(g (b%n)).width+(g (b%n)).seat at H
    have diy (b : ℕ) := (k.mark _ (lo b)).place
    have hD := congr_arg (· / (g (a%n)).width) H
    have hM := congr_arg (· % (g (a%n)).width) H
    rw [chops _ _ _ (diy a),hg.2.1,chops _ _ _ (diy b)] at hD
    rw [chips _ _ _ (diy a),hg.2.1,chips _ _ _ (diy b)] at hM
    have IH := h.fiber _ (top a ha) _ (top b hb) (congr_arg₂ Nat.add ht.1 hD)
    have IL := k.fiber _ (lo a) _ (lo b) (congr_arg₂ Nat.add hg.1 hM)
    exact (joined a n).symm.trans (by rw [IH,IL,joined])

end Shard

/- Shards from a local slot. -/
namespace Hem
open Slant Stroke Shard

variable (u : Stroke)
def crown (i : ℕ) := min i (u.partner i)
def thickness (i : ℕ) := if i=u.partner i then 1 else 2
def up (i : ℕ) := if i=u.partner i then 0 else 1
def trim (i : ℕ) := if i=crown u i then thickness u i else 0
def tier (i : ℕ) := if i=crown u i then 0 else 1
def sums (i : ℕ) := ∑ a ∈ range i, trim u a

def hem (i : ℕ) : Shard :=
  ⟨sums u (crown u i), thickness u i, up u i, tier u i⟩

variable {u}

lemma crown_partner {n i : ℕ} (h : u.Sound n) : crown u (u.partner i)=crown u i := by
  unfold crown; rw [h.pair]; omega

lemma thickness_partner {n i : ℕ} (h : u.Sound n) :
    thickness u (u.partner i)=thickness u i := by
  simp [thickness,h.pair,eq_comm]

lemma crown_closed {n i : ℕ} (h : u.Sound n) : crown u (crown u i)=crown u i := by
  rcases le_or_gt i (u.partner i) with g|g
  · have H : crown u i=i := min_eq_left g; rw [H,H]
  · have H : crown u i=u.partner i := min_eq_right g.le
    exact (congr_arg (crown u) H).trans (crown_partner h)

lemma crown_class {n i j : ℕ} (h : u.Sound n) (g : crown u i=crown u j) :
    j=i ∨ j=u.partner i := by
  rcases min_choice i (u.partner i) with H|H <;> rcases min_choice j (u.partner j) with G|G
  · unfold crown at g; exact Or.inl (by omega)
  · unfold crown at g
    have h' : u.partner j=i := by omega
    exact Or.inr ((h.pair _).symm.trans (congr_arg u.partner h'))
  · unfold crown at g; exact Or.inr (by omega)
  · unfold crown at g
    have h' : u.partner j=u.partner i := by omega
    exact Or.inl ((h.pair _).symm.trans ((congr_arg u.partner h').trans (h.pair i)))

lemma thick_tip {n i : ℕ} (h : u.Sound n) :
    trim u (crown u i)=thickness u i := by
  rw [trim,ite_eq_left (crown_closed h).symm]
  rcases (crown_class h (crown_closed h).symm) with k|k
  · rw [k]
  · rw [k,thickness_partner h]

lemma tier_lt (u : Stroke) (i : ℕ) : tier u i < thickness u i := by
  by_cases h : i=u.partner i
  · simp only [tier,crown,thickness,← h,min_self,↓reduceIte]
    omega
  · unfold tier thickness; split_ifs <;> omega

lemma sum_trim {n : ℕ} (h : u.Sound n) :
    sums u n=n := by
  let H := u.partner
  have step (i : ℕ) : trim u i + trim u (u.partner i) = 2 := by
    unfold trim; rw [thickness_partner h,crown_partner h]
    unfold crown thickness
    split_ifs <;> omega
  have hh : Reloc n H :=
    ⟨h.bdp,fun i _ j _ g => (h.pair i).symm.trans ((congr_arg H g).trans (h.pair j))⟩
  have HG : sums u n+sums u n=n*2 := calc
    _ = sums u n + ∑ j ∈ range n, trim u (H j) := congr_arg (sums u n+·) (hh.sum _).symm
    _ = n*2 := by
      unfold sums; rw [← sum_add_distrib]
      dsimp only [H]; simp [step]
  omega

lemma tip_hem {n i : ℕ} (h : u.Sound n) :
    (hem u i).tip=sums u (crown u i+1) := by
  change sums _ _+_ = ∑ a ∈ _, _
  rw [sum_range_succ,thick_tip h]; rfl

lemma sums_mono (u : Stroke) : Monotone (sums u) := by
  apply monotone_nat_of_le_succ
  intro i; unfold sums; rw [sum_range_succ]; omega

lemma marked {n i : ℕ} (h : u.Sound n) (hi : i<n) : (hem u i).Mark n 1 := by
  refine ⟨?_,?_,?_,tier_lt u i⟩
  · rw [tip_hem h]
    exact le_trans (sums_mono u
      (show crown u i+1≤n from by unfold crown; omega)) (sum_trim h).le
  · change thickness u i=2^up u i; unfold thickness up; split_ifs <;> rfl
  · change up u i ≤ 1; unfold up; split <;> omega

lemma same_class {n i j : ℕ} (h : u.Sound n) (g : crown u i=crown u j) :
    (hem u i).same (hem u j) := by
  rcases crown_class h g with rfl|rfl
  · exact ⟨rfl,rfl,rfl⟩
  · refine ⟨congr_arg (sums u) g, (thickness_partner h).symm,?_⟩
    simp [hem,up,h.pair,eq_comm]

lemma hem_before {n i j : ℕ} (h : u.Sound n) (g : crown u i < crown u j) :
    (hem u i).tip≤(hem u j).start := by
  rw [tip_hem h]; exact sums_mono u g

lemma class_of_start {n i j : ℕ} (h : u.Sound n) (hi : i<n) (hj : j<n)
    (g : (hem u i).start=(hem u j).start) :
    crown u i=crown u j := by
  rcases lt_trichotomy (crown u i) (crown u j) with k|k|k
  · have := (marked h hi).starts; have := hem_before h k; omega
  · exact k
  · have := (marked h hj).starts; have := hem_before h k; omega

lemma tier_partner_ne {n i : ℕ} (h : u.Sound n) (g : u.partner i ≠ i) :
    tier u (u.partner i) ≠ tier u i := by
  unfold tier; rw [crown_partner h]; unfold crown; split_ifs <;> omega

lemma quilt {n : ℕ} (h : u.Sound n) : Quilt n 1 (hem u) := by
  refine ⟨fun _ hi => marked h hi,?_,?_⟩
  · intro i hi j hj
    rcases lt_trichotomy (crown u i) (crown u j) with k|k|k
    · exact Or.inr (Or.inl (hem_before h k))
    · exact Or.inl (same_class h k)
    · exact Or.inr (Or.inr (hem_before h k))
  · intro i hi j hj g
    rcases lt_trichotomy (crown u i) (crown u j) with k|k|k
    · have hh := hem_before h k
      have hu := (marked h hi).small
      unfold addr at hu g; omega
    · unfold addr at g; rw [(same_class h k).1] at g
      have hh : tier u i=tier u j := Nat.add_left_cancel g
      rcases crown_class h k with rfl|rfl
      · rfl
      · by_contra hz; exact (tier_partner_ne h (Ne.symm hz)) hh.symm
    · have hh := hem_before h k
      have hu := (marked h hj).small
      unfold addr at hu g; omega

end Hem

/- Global sectorization. -/
open Shard Hem

def seed : Shard := ⟨0,1,0,0⟩
def mosaic (r : Axes) (u : ℕ → Stroke) : ℕ → ℕ → Shard
  | 0 => fun _ => seed
  | l+1 => attach (r l) (mosaic r u l) (hem (u l))

lemma seed_quilt : Shard.Quilt 1 0 fun _ => seed := by
  refine ⟨fun i _ => ⟨by decide,by decide,le_rfl,by decide⟩,
    fun _ _ _ _ => Or.inl ⟨rfl,rfl,rfl⟩,fun i hi j hj _ => by omega⟩

lemma mosaic_quilt (r : Axes) (l : ℕ) (u : ℕ→Stroke)
    (h : Splits r l) (g : ∀ i<l, (u i).Sound (r i)) :
    Quilt (extent r l) l (mosaic r u l) := by
  induction l with
  | zero => exact seed_quilt
  | succ l ih =>
    exact (ih (h.cut (by omega)) (fun i hi => g i (by omega))).attach
      (Hem.quilt (g l (by omega))) h.here

end
end PowerSaving.Grove

end OAI
end
end

section
section
namespace OAI
/-! CRT permutations. Using the same scaled index for input and output,
and the appropriate primitive root on each axis. -/
namespace PowerSaving.Grove
open Finset Spectral
noncomputable section

structure Isles (r : Axes) (l : ℕ) : Prop where
  good : Splits r l
  apart : ∀ i<l, (r i).Coprime (extent r i)

lemma Isles.cut {r : Axes} {l : ℕ} (h : Isles r l) {i : ℕ} (hi : i ≤ l) :
    Isles r i := ⟨h.good.cut hi,fun j hj => h.apart j (lt_of_lt_of_le hj hi)⟩

lemma Isles.axis_dvd {r : Axes} {l : ℕ} (h : Isles r l) :
    ∀ i<l,r i ∣ extent r l := by
  induction l with
  | zero => intro i hi; omega
  | succ l ih =>
    intro i hi; rw [extent]
    by_cases hz : i=l
    · simp [hz]
    · exact dvd_mul_of_dvd_left (ih (h.cut (by omega)) _ (by omega)) _

def tide (p r a b : ℕ) := (a*r+b*p)%(p*r)

/-- Recursively mixed-radix → one-dimensional index. -/
def ford (r : Axes) : ℕ → ℕ → ℕ
  | 0 => fun _ => 0
  | l+1 => fun i =>
    tide (extent r l) (r l) (ford r l (i/r l)) (i%r l)

def spray (Z : ℂ) (N q : ℕ) := Z^((N/q)*(N/q))

def gale (Z : ℂ) : Wood := fun i j => Z^(i*j)

lemma spray_here (Z : ℂ) (n q : ℕ) (h : 0<q) : spray Z (n*q) q=Z^(n*n) := by
  rw [spray,Nat.mul_div_cancel _ h]

lemma spray_tide {Z : ℂ} {n q : ℕ} (hq : 0<q) (hp : n.Coprime q)
    (h : IsPrimitiveRoot Z (n*q)) :
    IsPrimitiveRoot (Z^(q*q)) n := by
  have hh := h.pow_of_dvd (p:=q) (by omega) (by simp)
  rw [Nat.mul_div_cancel _ hq] at hh
  rw [pow_mul]; exact hh.pow_of_coprime q hp.symm

lemma spray_sec {Z : ℂ} {N p r : ℕ} (hr : r ∣ N) (hh : 0 < r) :
    spray Z (N*p) r=spray (Z^(p*p)) N r := by
  unfold spray
  obtain ⟨d,rfl⟩ := hr
  rw [Nat.mul_assoc,Nat.mul_div_cancel_left _ hh,Nat.mul_div_cancel_left _ hh,← pow_mul]
  ring_nf

lemma spray_axis {Z : ℂ} {r : Axes} {l : ℕ} (h : Isles r l)
    (hh : IsPrimitiveRoot Z (extent r l)) :
    ∀ i<l, IsPrimitiveRoot (spray Z (extent r l) (r i)) (r i) := by
  induction l generalizing Z with
  | zero => intro i hi; omega
  | succ l ih =>
    intro i hi
    have H := h.cut (i:=l) (by omega)
    have HR := h.apart l (by omega)
    by_cases hg : i=l
    · subst i
      rw [extent,spray_here Z _ _ h.good.here]
      have he : IsPrimitiveRoot Z (r l*extent r l) := by rw [mul_comm]; exact hh
      exact spray_tide H.good.extent_pos HR he
    · have hx : i<l := by omega
      have h1 := H.axis_dvd i hx
      have h2 : 0 < r i := lt_of_lt_of_le (by norm_num) (H.good i hx)
      rw [extent,spray_sec h1 h2]
      exact ih H (spray_tide h.good.here HR.symm hh) i hx

lemma gale_mod {Z : ℂ} {n : ℕ} (h : Z^n=1) (i j : ℕ) :
    gale Z (i%n) (j%n)=gale Z i j := by
  unfold gale
  rw [pow_mul,power_mod h i]
  have ht : (Z^i)^n=1 := by rw [← pow_mul,mul_comm,pow_mul,h,one_pow]
  rw [power_mod ht,← pow_mul]

lemma gale_tide {Z : ℂ} {p r : ℕ} (h : Z^(p*r)=1)
    (a b c d : ℕ) :
    gale Z (tide p r a b) (tide p r c d) =
    gale (Z^(r*r)) a c * gale (Z^(p*p)) b d := by
  rw [tide,tide,gale_mod h]; unfold gale
  rw [← pow_mul,← pow_mul,← pow_add]
  rw [show (a*r+b*p)*(c*r+d*p)=r*r*(a*c)+p*p*(b*d)+(p*r)*(a*d+b*c) by ring]
  rw [pow_add,pow_mul Z (p*r),h,one_pow,mul_one]

lemma canopy_gale {Z : ℂ} {r : Axes} {l : ℕ} (h : Isles r l)
    (hh : IsPrimitiveRoot Z (extent r l)) :
    ∀ i<extent r l, ∀ j<extent r l,
    Grove.canopy r (fun x => gale (spray Z (extent r l) (r x))) l i j =
    gale Z (ford r l i) (ford r l j) := by
  induction l generalizing Z with
  | zero => intros; simp [canopy,gale,ford]
  | succ l ih =>
    intro i hi j hj
    have H := h.cut (i:=l) (by omega)
    have HR := h.apart l (by omega)
    have he := spray_tide h.good.here HR.symm hh
    have HG (i : ℕ) (hi : i<l) :
        spray Z (extent r (l+1)) (r i) =
        spray (Z^(r l*r l)) (extent r l) (r i) :=
      spray_sec (H.axis_dvd _ hi) (lt_of_lt_of_le (by norm_num) (H.good i hi))
    have ha := h.good.div_lt hi; have hb := h.good.div_lt hj
    simp only [canopy,ford]
    rw [canopy_congr r l H.good _ (fun i => gale (spray (Z^(r l*r l)) (extent r l) (r i)))
      (by intro i hx a ha b hb; rw [HG i hx]) _ ha _ hb,ih H he _ ha _ hb]
    rw [extent,spray_here Z _ _ h.good.here,gale_tide hh.pow_eq_one]

lemma tide_left {a b c d m n : ℕ} (h : (tide m n a b)=(tide m n c d)) :
    a*n≡c*n [MOD m] := by
  have ht : (a*n+b*m)≡(c*n+d*m) [MOD (m*n)] := h
  have hx := ht.of_dvd (dvd_mul_right m n)
  simpa [Nat.ModEq] using hx

lemma tide_right {a b c d m n : ℕ} (h : (tide m n a b)=(tide m n c d)) :
    b*m ≡ d*m [MOD n] := by
  apply tide_left (b:=a) (d:=c)
  simpa only [tide,add_comm, Nat.mul_comm n m] using h

lemma tide_inj {a b c d m n : ℕ} (h : (tide m n a b)=(tide m n c d))
    (H : m.Coprime n) (ha : a < m) (hc : c < m) (hb : b<n) (hd : d<n) :
    a=c ∧ b=d := by
  have hx := Nat.ModEq.cancel_right_of_coprime H (tide_left h)
  have hy := Nat.ModEq.cancel_right_of_coprime H.symm (tide_right h)
  simp only [Nat.ModEq,Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt hc,Nat.mod_eq_of_lt hd] at hx hy
  exact ⟨hx,hy⟩

theorem ford_rel {r : Axes} {l : ℕ} (h : Isles r l) :
    Reloc (extent r l) (ford r l) := by
  induction l with
  | zero =>
    refine ⟨fun i _ => by simp [ford,extent],fun i hi j hj _ => ?_⟩
    change i<1 at hi; change j<1 at hj; omega
  | succ l ih =>
    have H := h.cut (i:=l) (by omega)
    have he := ih H
    refine ⟨fun i _ => Nat.mod_lt _ h.good.extent_pos,fun i hi j hj ht => ?_⟩
    have ha := h.good.div_lt hi; have hb := h.good.div_lt hj
    obtain ⟨hg,hk⟩ := tide_inj ht (h.apart l (by omega)).symm (he.bd _ ha) (he.bd _ hb)
      (h.good.mod_lt i) (h.good.mod_lt j)
    have hh := he.inj _ ha _ hb hg
    exact (joined i _).symm.trans (by rw [hh,hk,joined])

lemma graft_ford {r : Axes} {l : ℕ} {z : ℂ} (h : Isles r l)
    (hh : IsPrimitiveRoot z (extent r l)) (x : Line) (i : ℕ) (hi : i<extent r l) :
    graft (extent r l) (canopy r (fun i => gale (spray z (extent r l) (r i))) l)
      (fun j => x (ford r l j)) i =
    freq (extent r l) z x (ford r l i) := by
  unfold graft freq
  conv_rhs => rw [← (ford_rel h).sum]
  refine sum_congr rfl ?_
  intro j hj
  rw [canopy_gale h hh _ hi _ (mem_range.mp hj)]; rfl

end
end PowerSaving.Grove

end OAI
end
end

section
section
namespace OAI

/- Prime supply and bounded parameters -/
namespace PowerSaving.Selection
open Finset Real
noncomputable section

def stackN (n : ℕ) := Nat.log 2 (2*n)+1

lemma stack_above (n : ℕ) :
    2*n < 2^stackN n :=
  Nat.lt_pow_succ_log_self Nat.one_lt_two _

lemma stack_pow (n : ℕ) (hn : 0<n) :
    2^stackN n ≤ 4*n := by
  have hh : 2^(Nat.log 2 (2*n)) ≤ 2*n := Nat.pow_log_le_self _ (by omega)
  rw [stackN,pow_succ]; omega

lemma stack_le (n : ℕ) (hn : 0<n) :
    stackN n ≤ 4*n := Nat.lt_two_pow_self.le.trans (stack_pow n hn)

def silo (k : ℕ) := (16*(k+4))^2

lemma silo_big (k : ℕ) : 2 < silo k := by
  have hh : 2 < 16*(k+4) := by omega
  unfold silo; nlinarith [hh]

lemma harvest (k : ℕ) :
    k+2 ≤ Nat.primeCounting (silo k) := by
  let q := silo k
  let t : ℝ := k+4
  let s : ℝ := 16*t
  have hq : (q:ℝ)=s^2 := by dsimp [q,silo,s,t]; push_cast <;> ring
  have ht : 4≤t := by simp [t]
  have hs : 64≤ s := by unfold s; linarith
  have he : 0< s := by linarith
  have hh : 1 < (q:ℝ) := by rw [hq]; nlinarith
  have HL : log (q:ℝ) ≤ 2*s := by
    rw [hq, Real.log_pow]
    norm_num
    have := Real.log_le_sub_one_of_pos he
    linarith
  have hk : log (2:ℝ) ≥ 2/3 := by
    have hh := Real.le_log_one_add_of_nonneg (show (0:ℝ)≤1 by norm_num)
    norm_num at hh ⊢
    exact hh
  have hu : log ((q:ℝ)+1) ≤ 1+2*s := by
    have h1 : (q:ℝ)+1 ≤ 2*q := by linarith
    have hy := Real.log_le_log (by linarith : 0<(q:ℝ)+1) h1
    rw [Real.log_mul (by norm_num) (by linarith)] at hy
    have h2 := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    linarith
  have h3 := Chebyshev.pi_ge q
  have HG : (k:ℝ)+2 ≤ Nat.primeCounting q := by
    refine le_trans ?_ h3
    rw [le_div_iff₀ (Real.log_pos hh)]
    calc
      _ ≤ t * (2*s) := by
        have hg : (k:ℝ)+2 ≤ t := by unfold t; linarith
        gcongr
      _ ≤ s^2*(2/3)-(1+2*s) := by
        have g : s=16*t := rfl
        nlinarith
      _ ≤ _ := by rw [hq] at hu ⊢; gcongr
  exact_mod_cast HG

-- odd primes up to and excluding limit
def Bar (i : ℕ) := Nat.Prime i ∧ i>2
instance (i) : Decidable (Bar i) := inferInstanceAs (Decidable (_ ∧ _))
def bars (p : ℕ) : ℕ := ∑ i ∈ range p, if Bar i then 1 else 0
lemma bars_step (i : ℕ) : bars (i+1)=bars i+(if Bar i then 1 else 0) := sum_range_succ ..
lemma bars_zero : bars 0=0 := by simp [bars]

lemma bars_count (p : ℕ) (hp : 2 ≤ p) :
    bars (p+1)+1 = Nat.primeCounting p := by
  let Q := range (p+1)
  have h (i : ℕ) : (if Bar i then 1 else 0)+(if i=2 then 1 else 0)=
      (if i.Prime then 1 else 0) := by
    by_cases g : i.Prime
    · have ht := g.two_le; simp only [Bar,g,true_and,ite_true, if_true]; split_ifs <;> omega
    · have hh : i≠2 := by intro H; rw [H] at g; exact g Nat.prime_two
      simp [g,hh,Bar]
  have hh1 : ∑ i ∈ Q, (if i=2 then 1 else 0)=1 := by
    have hg : 2<p+1 := by omega
    simp [Q,hg]
  conv_lhs => rhs; rw [← hh1]
  rw [bars]
  dsimp only [Q]
  rw [← sum_add_distrib]
  simp_rw [h]
  rw [← Nat.primesLE_card_eq_primeCounting]
  -- filter
  rw [← sum_filter]
  simp [Nat.primesLE,Nat.primesBelow]

lemma bar_bounds (k : ℕ) :
    k < bars (silo k+1) := by
  have H := bars_count _ (silo_big k).le
  have G := harvest k
  omega

end
end PowerSaving.Selection

end OAI
end
end

section
section
namespace OAI

/- Selection of length. Explicit loops. -/
namespace PowerSaving.Selection
open Grove
noncomputable section

structure Cart where
  l : ℕ
  q : Axes
  vol : ℕ

namespace Cart

def empty : Cart := ⟨0,fun _ => 0,1⟩
def pushQ (x : Cart) (p : ℕ) : Cart :=
  ⟨x.l+1,fun i => if i=x.l then p else x.q i, x.vol*p⟩

structure Square (x : Cart) : Prop where
  agrees : x.vol=extent x.q x.l
  isles : Isles x.q x.l

lemma Square.empty : empty.Square := by
  exact ⟨rfl,fun i hi => by change i<0 at hi; omega,
    fun i hi => by change i<0 at hi; omega⟩

variable {x : Cart}
lemma push_eq (p : ℕ) {i : ℕ} (h : i<x.l) :
    (x.pushQ p).q i=x.q i := ite_eq_right (Nat.ne_of_lt h)

lemma push_ext (p : ℕ) {i : ℕ} (h : i≤x.l) :
    extent (x.pushQ p).q i=extent x.q i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [extent,ih (by omega),extent,push_eq p (by omega)]

lemma at_push (x : Cart) (p : ℕ) :
    (x.pushQ p).q x.l=p := ite_eq_left rfl

lemma Square.pushQ (h : x.Square) {p : ℕ} (hp : p≥2) (hq : p.Coprime x.vol) :
    (x.pushQ p).Square := by
  let y := x.pushQ p
  refine ⟨?_,?_,?_⟩
  · change x.vol*p=extent y.q x.l*y.q x.l
    rw [push_ext _ le_rfl,at_push,h.agrees]
  · intro i hi
    change i<x.l+1 at hi
    by_cases g : i=x.l
    · rw [g,at_push]; exact hp
    · rw [push_eq _ (by omega)]
      exact h.isles.good _ (by omega)
  · intro i hi
    change i<x.l+1 at hi
    by_cases g : i=x.l
    · rw [g,at_push,push_ext _ le_rfl,← h.agrees]; exact hq
    · rw [push_eq _ (by omega),push_ext _ (by omega)]
      exact h.isles.apart i (by omega)

end Cart

open Cart

def reap (N : ℕ) : ℕ → Cart
  | 0 => Cart.empty
  | p+1 =>
    let x := reap N p
    if Bar p ∧ x.vol*p ≤ N then x.pushQ p else x

structure Baler (N p : ℕ) (x : Cart) : Prop where
  square : x.Square
  odd : Odd x.vol
  top : x.vol ≤ N
  count : x.l≤p
  vars : ∀ i<x.l, Bar (x.q i) ∧ x.q i<p
  more : ∀ q, p≤q → Bar q → q.Coprime x.vol
  hit : x.l=bars p ∨ ∃ q<p,N<x.vol*q

namespace Baler
variable {N p : ℕ} {x : Cart}

lemma empty (N : ℕ) (h : 0<N) : Baler N 0 Cart.empty :=
  ⟨.empty,odd_one,h,Nat.le_refl _,fun i hi => by change i<0 at hi; omega,
    fun p _ _ => Nat.coprime_one_right _,Or.inl bars_zero.symm⟩

lemma push (h : Baler N p x) (g : Bar p) (hp : x.vol*p ≤ N) :
    Baler N (p+1) (x.pushQ p) := by
  have ht : p>2 := g.2
  refine ⟨h.square.pushQ ht.le (h.more p le_rfl g),
    h.odd.mul (g.1.odd_of_ne_two (by omega)),hp,
    Nat.add_le_add_right h.count 1,?_,?_,?_⟩
  · intro i hi
    change i<x.l+1 at hi
    by_cases k : i=x.l
    · rw [k,at_push]; exact ⟨g,by omega⟩
    · rw [push_eq _ (by omega)]
      have hf := h.vars i (by omega)
      exact ⟨hf.1,Nat.lt_trans hf.2 (by omega)⟩
  · intro q hq hg
    change q.Coprime (x.vol*p)
    have hh := h.more q (by omega) hg
    apply hh.mul_right
    apply hg.1.coprime_iff_not_dvd.mpr
    intro ht'
    have := Nat.le_of_dvd (by omega : 0<p) ht'
    omega
  · rcases h.hit with hh|⟨q,hq,hg⟩
    · left; rw [bars_step,ite_eq_left g,← hh]; rfl
    · right
      have hh : x.vol*q≤x.vol*p := Nat.mul_le_mul_left _ hq.le
      omega

lemma pass (h : Baler N p x) (g : ¬ (Bar p ∧ x.vol*p≤N)) :
    Baler N (p+1) x := by
  refine ⟨h.square,h.odd,h.top,h.count.trans (Nat.le_succ _),?_,fun q hq hg =>
    h.more q (by omega) hg,?_⟩
  · intro i hi; have H := h.vars i hi
    exact ⟨H.1,H.2.trans (by omega)⟩
  · by_cases H : Bar p
    · exact Or.inr ⟨p,by omega,Nat.lt_of_not_ge fun hx => g ⟨H,hx⟩⟩
    · rw [bars_step,ite_eq_right H,Nat.add_zero]
      exact h.hit.imp id fun ⟨q,hq,hk⟩ => ⟨q,by omega,hk⟩
end Baler

lemma reap_baler (N p : ℕ) (h : 0<N) : Baler N p (reap N p) := by
  induction p with
  | zero => exact Baler.empty _ h
  | succ p ih =>
    simp only [reap]; split
    · rename_i hk; exact ih.push hk.1 hk.2
    · rename_i hg; exact ih.pass hg

def harvestN (n : ℕ) := silo (stackN n)
def bed (n : ℕ) := reap (2*n) (harvestN n+1)

-- choose dyad by doubling until ≥N
def fill (N p : ℕ) : ℕ→ℕ
  | 0 => 1
  | k+1 => let q := fill N p k
           if p*q<N then q*2 else q

namespace Fill

lemma capacity (N p i : ℕ) : fill N p i ≤ 2^i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [fill,pow_succ]; split <;> omega

lemma fills (N p i : ℕ) : N ≤ p*fill N p i ∨ fill N p i=2^i := by
  induction i with
  | zero => exact Or.inr rfl
  | succ i ih =>
    rw [fill,pow_succ]; split
    · rename_i H; right; rw [ih.resolve_left (not_le.mpr H)]
    · rename_i H; exact Or.inl (Nat.le_of_not_lt H)

lemma radius (N p i : ℕ) (hp : p<N) : p*fill N p i < 2*N := by
  induction i with
  | zero => simp only [fill,mul_one]; omega
  | succ i ih =>
    rw [fill]; split
    · rename_i hk; rw [← mul_assoc]; omega
    · exact ih
lemma dyad (N p i : ℕ) : ∃ j,fill N p i=2^j := by
  induction i with
  | zero => exact ⟨0,rfl⟩
  | succ i ih =>
    rw [fill]; split
    · obtain ⟨j,hj⟩ := ih; exact ⟨j+1,by rw [pow_succ,hj]⟩
    · exact ih

end Fill

def bead (n : ℕ) := fill (2*n) (bed n).vol (stackN n)

def barge (n : ℕ) := (bed n).pushQ (bead n)

def orderE (n : ℕ) := Nat.log 2 (2*harvestN n)+2

lemma orderE_big (n : ℕ) :
    2*harvestN n ≤ 2^orderE n :=
  (Nat.lt_pow_succ_log_self (by omega : 1<2) _).le.trans
    (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))

lemma orderE_small (n : ℕ) :
    2^orderE n ≤ 8*harvestN n := by
  have h : 0<harvestN n := lt_trans (by omega) (silo_big _)
  have hh : 2^(Nat.log 2 (2*harvestN n))≤2*harvestN n := Nat.pow_log_le_self _ (by omega)
  unfold orderE; rw [pow_add]
  norm_num at *
  omega

structure Harbor (n : ℕ) (x : Cart) : Prop where
  square : x.Square
  lower : 2*n ≤ x.vol
  upper : x.vol < 4*n
  count : x.l ≤ stackN n
  sizes : ∀ i<x.l,x.q i≤2^orderE n

theorem barge_spec (n : ℕ) (hn : 0<n) :
    Harbor n (barge n) := by
  let K := stackN n
  let X := bed n
  let S := harvestN n
  let R := 2*n
  let f := bead n
  have hK : R<2^K := stack_above _
  have HT : Baler R (S+1) X := reap_baler R (S+1) (by unfold R; omega)
  have hp : X.vol<R := by
    have H := HT.top
    have hg := HT.odd
    obtain ⟨k,hk⟩ := hg; unfold R at *; omega
  have hh : 2^X.l≤X.vol := HT.square.agrees.symm ▸ HT.square.isles.good.extent_pow
  have hx : X.l<K := Nat.lt_of_not_ge fun H =>
    not_lt.mpr (Nat.pow_le_pow_right (by omega : 0<2) H) (hh.trans_lt (hp.trans hK))
  have hV : 1≤X.vol := HT.square.agrees.symm ▸ HT.square.isles.good.extent_pos
  have hf : R ≤ X.vol*f := by
    rcases Fill.fills R X.vol K with h|h
    · exact h
    · change f=2^K at h
      rw [h]; exact hK.le.trans (Nat.le_mul_of_pos_left _ hV)
  have hg : X.vol*f < 4*n := by
    have : X.vol*f < 2*(2*n) := Fill.radius R X.vol K hp
    omega
  have ht : f≥2 := Nat.le_of_not_lt fun H =>
    not_lt.mpr hf (lt_of_le_of_lt (by
      simpa only [mul_one] using Nat.mul_le_mul_left X.vol (show f≤1 by omega)) hp)
  have hu : f ≤ 2*S := by
    have hf' : X.vol*f < 2*R := Fill.radius R X.vol K hp
    rcases HT.hit with h|⟨q,hq,H⟩
    · have hy : K < bars (S+1) := bar_bounds _
      omega
    · have hy : q ≤ S := by omega
      have hb : R<X.vol*S := H.trans_le (Nat.mul_le_mul_left _ hy)
      by_contra hh
      have H1 := Nat.mul_le_mul_left X.vol (show 2*S ≤ f by omega)
      rw [show X.vol*(2*S)=2*(X.vol*S) by ring] at H1
      omega
  have hF : f.Coprime X.vol := by
    obtain ⟨k,hk⟩ := Fill.dyad R X.vol K
    change f=2^k at hk
    rw [hk]
    exact HT.odd.coprime_two_left.pow_left k
  refine ⟨HT.square.pushQ ht hF,hf,hg,hx,?_⟩
  intro i hi
  change i<X.l+1 at hi
  change (pushQ X f).q i ≤ _
  by_cases H : i=X.l
  · rw [H,at_push]; exact hu.trans (orderE_big n)
  · rw [push_eq _ (by omega)]
    have hy : X.q i < S+1 := (HT.vars i (by omega)).2
    exact le_trans (show _≤2*S by omega) (orderE_big n)

-- explicitly chosen root-order depending on size branch
def Ports (n : ℕ) := 2^orderE n ≤ n
instance (n) : Decidable (Ports n) := inferInstanceAs (Decidable (_ ≤ _))
def express (n : ℕ) := (2*n)*(barge n).vol*2^orderE n
def receipt (n : ℕ) := if Ports n then express n else n

theorem receipt_bound (n : ℕ) (hn : 0<n) :
    0 < receipt n ∧ receipt n < 8*n^3 := by
  unfold receipt; split
  · rename_i H
    have hh := barge_spec n hn
    have hx := hh.lower; have hk := hh.upper
    unfold express; unfold Ports at H
    have hg : 0<(barge n).vol := by omega
    refine ⟨by positivity,?_⟩
    calc
      _ ≤ (2*n)*(barge n).vol*n := by gcongr
      _ < (2*n)*(4*n)*n := by gcongr
      _ = 8*n^3 := by ring
  · refine ⟨hn,?_⟩
    have he : 1 ≤ n := hn
    calc
      n ≤ n*n^2 := Nat.le_mul_of_pos_right _ (by positivity)
      _ < 8*n^3 := by
        rw [show n*n^2=n^3 by ring]
        have : 0<n^3 := by positivity
        omega

lemma express_eta (n : ℕ) : 2*n ∣ express n := dvd_mul_of_dvd_left (dvd_mul_right ..) _
lemma express_volume (n : ℕ) : (barge n).vol ∣ express n := dvd_mul_of_dvd_left (dvd_mul_left ..) _
lemma express_halo (n : ℕ) (j : ℕ) (hj : j≤orderE n) : 2^j ∣ express n :=
  dvd_mul_of_dvd_right (pow_dvd_pow _ hj) _
lemma express_I (n : ℕ) : 4 ∣ express n :=
  express_halo n 2 (by unfold orderE; omega)
end
end PowerSaving.Selection

end OAI
end
end

section
section
namespace OAI

/- Broad length selection bench algorithms. -/
namespace PowerSaving.RAM
open Ty Selection Grove
noncomputable section

namespace Bench
variable {ι : Type U} {κ : Type V} {m : Bool} {b : Bench m ι} {q : Bench m κ}
  {N k S : ι→ℕ}

-- check nondivisibility for j = 2 to n-1
def clearP (n : ℕ) : ℕ→ℕ
  | 0 => 1
  | j+1 => if 1<j ∧ n%j=0 then 0 else clearP n j

lemma clearP_eq (n k : ℕ) :
    clearP n k = if ∀ j<k,2 ≤ j → ¬ j ∣ n then 1 else 0 := by
  induction k with
  | zero => simp [clearP]
  | succ k ih =>
    have hh : (∀ j<k+1,2≤j → ¬ j∣n) ↔ ((∀ j<k,2≤j → ¬ j∣n) ∧ ¬ (1<k ∧ n%k=0)) := by
      simp only [Nat.dvd_iff_mod_eq_zero]
      constructor
      · intro h
        exact ⟨fun j hj => h j (by omega),fun ⟨hk,ht⟩ => h k (by omega) hk ht⟩
      · rintro ⟨h,g⟩ j hj ht
        obtain e|e : j<k ∨ j=k := by omega
        · exact h j e ht
        · subst j; exact fun hp => g ⟨ht,hp⟩
    rw [clearP,ih]
    simp_rw [hh]
    split_ifs <;> tauto

lemma Grain.isBar (h : b.Grain S k) (g : Small S k) :
    b.Grain S fun i => if Bar (k i) then 1 else 0 := by
  refine ⟨?_,(Small.const _ 1).mono fun i => by split <;> omega⟩
  let f (i : ι) (j) : T w := clearP (k i) j
  have F := Instant.climbs b k f (t:=w)
  have hu := strideG h f
  have hp := Dry.token b k S f
  have HH := cycleG h g f (Dry.wc 1)
    ((((Grain.wc 1).cmp hu).dry.branch hp
      (((h.transfer F).residue hu).dry.branch (Dry.wc 0) hp)).congr (fun i => by
      by_cases e : 1 < i.j <;> by_cases e' : k i.i % i.j=0 <;>
        simp [f,clearP,e,e']))
  refine ((((Grain.wc 2).cmp h).dry.branch (Dry.wc 0) HH)).congr fun i => ?_
  dsimp only [f]; rw [clearP_eq]
  simp_rw [Bar,Nat.prime_def_lt']
  by_cases e : 2 < k i
  · have H : (∀ j < k i, 2 ≤ j → ¬ j ∣ k i) ↔ (∀ j, 2 ≤ j → j < k i → ¬ j∣k i) :=
      ⟨fun h j hj hg => h j hg hj,fun h j hj hg => h j hg hj⟩
    simp [e,e.le,H]
  · simp [e]

def cartTy := p (p w w) (a w)
def cartT (x : Cart) : T cartTy := ((x.l,x.vol),Tape.tab x.l x.q)

structure Lade (b : Bench m ι) (S : ι→ℕ) (x : ι→Cart) : Prop where
  tape : b.Dry S cartTy fun i => cartT (x i)
  countB : Small b.size fun i => (x i).l
  volume : Small b.size fun i => (x i).vol
  countS : Small S fun i => (x i).l

namespace Lade

variable {x : ι→Cart}
lemma emptyL (b : Bench m ι) (S : ι→ℕ) :
    b.Lade S fun _ => Cart.empty :=
  ⟨((Dry.wc 0).pair (Dry.wc 1)).pair (arrayG (t:=w) (Grain.wc 0) (Small.const _ 0)
     (fun _ => Cart.empty.q) (Dry.wc 0)),Small.const _ 0,Small.const _ 1,Small.const _ 0⟩

lemma dimL (h : b.Lade S x) : b.Grain S fun i => (x i).l :=
  ⟨(Dry.fst (t:=a w) h.tape).fst,h.countB⟩
lemma volL (h : b.Lade S x) : b.Grain S fun i => (x i).vol :=
  ⟨(Dry.fst (t:=a w) h.tape).snd,h.volume⟩
lemma dataL (h : b.Lade S x) :
    b.Dry S (a w) fun i => Tape.tab (x i).l (x i).q :=
  (Dry.snd h.tape)

lemma push (h : b.Lade S x) (g : b.Grain S k) :
    b.Lade S fun i => (x i).pushQ (k i) := by
  let l i := (x i).l
  let e i := l i+1
  have hk := h.dimL.add (Grain.wc 1)
  have hs := h.countS.add (Small.const S 1)
  have F := Instant.scan b e
  have hj := chopG hk
  refine ⟨(hk.dry.pair (h.volL.mul g).dry).pair (arrayG hk hs
    (t:=w) (fun i => ((x i).pushQ (k i)).q)
    (((hj.cmp (h.dimL.transfer F)).dry.branch (g.transfer F).dry
      ((h.dataL.transfer F).look hj.dry)).congr ?_)),hk.small,(h.volL.mul g).small,hs⟩
  intro i
  simp only [Tape.look_tab, Cart.pushQ]
  have HH : i.j < (x i.i).l+1 := i.hj
  by_cases e : i.j < (x i.i).l
  · simp [e,Nat.ne_of_lt e]
  · simp [show i.j=(x i.i).l by omega]
end Lade

lemma reapL (h : b.Grain S N) (hp : ∀ i, 0 < N i) (g : b.Grain S k) (u : Small S k) :
    b.Lade S fun i => reap (N i) (k i) := by
  have hh (i) (j) := reap_baler (N i) j (hp i)
  let R (i : ι) (j) := reap (N i) j
  let f (i : ι) (j) : T cartTy := cartT (R i j)
  have F := Instant.climbs b k f (t:=cartTy)
  have B := (h.transfer F)
  have hj := strideG g f
  let D := b.climbs k cartTy f
  have hy : Small (fun i : During k => S i.i) During.j :=
    (u.reindex _).mono (fun i => i.hj.le)
  have ht : D.Lade (fun i => S i.i) fun i => R i.i i.j :=
    ⟨Dry.token b k S f,hj.small.mono (fun i => (hh _ _).count),
      B.small.mono fun i => (hh _ _).top, hy.mono fun i => (hh _ _).count⟩
  refine ⟨cycleG g u f (Lade.emptyL b S).tape
    ((((hj.isBar hy).dry.branch ht.tape
      ((B.cmp (ht.volL.mul hj)).dry.branch (ht.push hj).tape ht.tape))).congr ?_),
    g.small.mono fun i => (hh _ _).count,h.small.mono fun i => (hh _ _).top,
    u.mono fun i => (hh _ _).count⟩
  intro i
  by_cases e : Bar i.j
  · by_cases H : (reap (N i.i) i.j).vol * i.j ≤ N i.i
    · simp [f,R,reap,e,H,not_lt.mpr H]
    · simp [f,R,reap,e,H,Nat.lt_of_not_ge H]
  · simp [f,R,reap,e]

lemma fillerL (h : b.Grain S N) (g : b.Grain S k) {v : ι→ℕ} (u : b.Grain S v)
    (hh : Small S v) (hk : Small b.size fun i => 2^v i) :
    b.Grain S fun i => fill (N i) (k i) (v i) := by
  let f (i : ι) (j) : T w := fill (N i) (k i) j
  have F := Instant.climbs b v f (t:=w)
  have hg : (b.climbs v w f).Grain (fun i => S i.i) fun i => f i.i i.j :=
    ⟨Dry.token b v S f,(hk.reindex _).mono (fun i => (Fill.capacity _ _ _).trans
      (Nat.pow_le_pow_right (by omega) i.hj.le))⟩
  refine ⟨cycleG u hh f (Dry.wc 1)
    (((((g.transfer F).mul hg).cmp (h.transfer F)).dry.branch hg.dry
      (hg.mul (Grain.wc 2)).dry).congr ?_),hk.mono (fun i => Fill.capacity _ _ _)⟩
  intro i
  by_cases H : k i.i*fill (N i.i) (k i.i) i.j < N i.i <;> simp [f,fill,H]

structure Neaps (b : Bench m ι) (S n : ι→ℕ) : Prop where
  num : b.Nick n
  tidal : b.Nick S
  stack_eq : ∀ i, stackN (n i)=S i
  pos : ∀ i, 0<n i

namespace Neaps
variable {n : ι→ℕ} {f : ι→κ}

lemma transfer {S n : κ→ℕ} (h : q.Neaps S n) (g : b.Instant q f) :
    b.Neaps (fun i => S (f i)) fun i => n (f i) :=
  ⟨h.num.transfer g,h.tidal.transfer g,fun _ => h.stack_eq _,fun _ => h.pos _⟩

lemma stackPow (h : b.Neaps S n) : Small b.size fun i => 2^S i :=
  ((Small.const _ 4).mul h.num.small).mono fun i => h.stack_eq i ▸ stack_pow _ (h.pos _)

lemma siloS (h : b.Neaps S n) : Small S fun i => harvestN (n i) :=
  (((Small.const _ 16).mul ((Small.self S).add (Small.const _ 4))).pow 2).mono
    fun i => by rw [harvestN,silo,h.stack_eq]
lemma siloG (h : b.Neaps S n) : b.Grain S fun i => harvestN (n i) := by
  have hg := (Nick.wc 16).mul (h.tidal.add (Nick.wc 4))
  exact ((hg.mul hg).grain S).congr fun i => by rw [harvestN,silo,h.stack_eq,pow_two]

lemma powOrderS (h : b.Neaps S n) : Small S fun i => 2^orderE (n i) :=
  ((Small.const _ 8).mul h.siloS).mono fun _ => orderE_small _

lemma orderS (h : b.Neaps S n) : Small S fun i => orderE (n i) :=
  h.powOrderS.mono fun _ => Nat.lt_two_pow_self.le
lemma orderG (h : b.Neaps S n) : b.Grain S fun i => orderE (n i) :=
  (((Grain.wc 2).mul h.siloG).logtwo ((Small.const _ 2).mul h.siloS)).add (Grain.wc 2)
lemma powOrderG (h : b.Neaps S n) : b.Grain S fun i => 2^orderE (n i) :=
  h.orderG.twoPow h.orderS (h.powOrderS.trans h.tidal.small)

lemma bedL (h : b.Neaps S n) : b.Lade S fun i => bed (n i) :=
  reapL ((Grain.wc 2).mul (h.num.grain S)) (fun i => by have := h.pos i; omega)
    (h.siloG.add (Grain.wc 1)) (h.siloS.add (Small.const _ 1))

lemma bargeL (h : b.Neaps S n) : b.Lade S fun i => barge (n i) :=
  h.bedL.push ((fillerL ((Grain.wc 2).mul (h.num.grain S)) h.bedL.volL
    (h.tidal.grain S) (Small.self S) h.stackPow).congr fun i => by rw [bead,h.stack_eq])

lemma expressG (h : b.Neaps S n) :
    b.Grain S fun i => express (n i) :=
  (((Grain.wc 2).mul (h.num.grain S)).mul h.bargeL.volL).mul h.powOrderG

lemma portG (h : b.Neaps S n) :
    b.Grain S fun i => if Ports (n i) then 0 else 1 :=
  ((h.num.grain S).cmp h.powOrderG).congr fun i => by
    by_cases hn : n i < 2^orderE (n i)
    · simp [Ports, hn, show ¬2^orderE (n i) ≤ n i from (by omega)]
    · simp [Ports, hn, show 2^orderE (n i) ≤ n i from (by omega)]

lemma receiptG (h : b.Neaps S n) :
    b.Grain S fun i => receipt (n i) :=
  ⟨(h.portG.dry.branch h.expressG.dry (h.num.grain S).dry).congr fun i => by
    by_cases H : Ports (n i) <;> simp [receipt,H],
   ((Small.const _ 8).mul (h.num.small.pow 3)).mono fun i => (receipt_bound _ (h.pos _)).2.le⟩
end Neaps

lemma Nick.stackH (h : b.Nick N) (g : ∀ i, 0<N i) :
    b.Moves N w (fun i => stackN (N i)) ∧
    (b.extend w (fun i => stackN (N i))).Neaps (fun i => stackN (N i)) N := by
  have hk := (Nick.wc 2).mul h
  have hu := ((Small.const _ 4).mul h.small).mono (G:=fun i => stackN (N i))
    (fun i => stack_le _ (g i))
  have hd := Can.wadd hk.logM (Can.wc 1) hu
  exact ⟨Can.weaken hd ⟨2,fun i => by dsimp; omega⟩,
    ⟨h.transfer (Instant.extend b _),⟨cherry b _ (t:=w),hu⟩,fun i => rfl,g⟩⟩

lemma Nick.planOrder (h : b.Nick N) (g : ∀ i,0<N i) :
    ∃ d : ℕ,b.Moves (fun i => N i + (stackN (N i)+2)^d) w fun i => receipt (N i) := by
  obtain ⟨hu,hk⟩ := h.stackH g
  obtain ⟨d,hd⟩ := hk.receiptG.dry
  exact ⟨d,Can.save hu hd⟩
end Bench
end
end PowerSaving.RAM

end OAI
end
end

section
section
namespace OAI

/-! A word whose directional steps will become recursive tensor calls. The frame-path
  bookkeeping suffices to prove it at every amplification. -/
namespace PowerSaving.Binary
open Matrix Finset
noncomputable section

abbrev Sky (α : Type*) (f : ℕ) := (Fin f → Space α)
abbrev Data (α : Type*) (ρ : Type*) (f : ℕ) := ρ → Sky α f → ℂ

section
variable {α ρ : Type*} [Fintype α] [DecidableEq α]

def matAct (f : ℕ) (M : CMat α) (x : Sky α f → ℂ) : Sky α f → ℂ :=
  (digitProd (fun _ : Fin f => M)) *ᵥ x


@[simp] theorem matAct_mul (f : ℕ) (M N : CMat α) (x : Sky α f → ℂ) :
    matAct f M (matAct f N x) = matAct f (M*N) x := by
  rw [matAct,matAct,matAct,mulVec_mulVec,digitProd_mul]

@[simp] theorem matAct_one (f : ℕ) (x : Sky α f → ℂ) :
    matAct f (1 : CMat α) x=x := by rw [matAct,digitProd_one, Matrix.one_mulVec]

def multiAct (f : ℕ) (M : ρ → CMat α) (x : Data α ρ f) : Data α ρ f :=
  fun r => matAct f (M r) (x r)

def roleAct (f : ℕ) [DecidableEq ρ] (r : ρ) (M : CMat α) (x : Data α ρ f) : Data α ρ f :=
  fun j => if j=r then matAct f M (x j) else x j

@[simp] lemma roleAct_mul (f : ℕ) [DecidableEq ρ] (r : ρ) (M N : CMat α)
    (x : Data α ρ f) :
    roleAct f r M (roleAct f r N x) = roleAct f r (M*N) x := by
  funext j; by_cases j=r <;> simp [roleAct, *]

def point (f : ℕ) (g : (ρ→ℂ)→(ρ→ℂ)) (x : Data α ρ f) : Data α ρ f :=
  fun r i => g (fun r => x r i) r

end

section
variable {α ρ : Type*}

inductive Move (α ρ : Type*)
  | localM (g : Matrix ρ ρ ℚ)
  | dir (r : ρ) (z : Space α) (nz : z≠0)
  | shift (r : ρ) (z : Space α)

def toll : Move α ρ → ℕ
  | .dir _ _ _ => 1
  | _ => 0

abbrev PWord (α ρ : Type*) := List (Move α ρ)

def tally (s : PWord α ρ) : ℕ := (s.map toll).sum

theorem tally_append (p q : PWord α ρ) : tally (p++q)= tally p + tally q := by simp [tally]

variable [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ]

def actPoint (g : Matrix ρ ρ ℚ) (x : ρ→ℂ) (r : ρ) := ∑ j, (g r j:ℂ)*x j

def Move.go (f : ℕ) : Move α ρ → Data α ρ f → Data α ρ f
  | .localM M => point f (actPoint M)
  | .dir r z _ => roleAct f r (Binary.dir z)
  | .shift r z => roleAct f r (Binary.shift z)

def walk (f : ℕ) (p : PWord α ρ) (x : Data α ρ f) : Data α ρ f :=
  p.foldl (fun y s => s.go f y) x

theorem walk_append (f : ℕ) (p q : PWord α ρ) (x : Data α ρ f) :
    walk f (p++q) x = walk f q (walk f p x) := by simp [walk]

/-- Frame mass. -/
def mass (s : ρ → Finset α) := ∑ r, (s r).card
def loss (s t : ρ → Finset α) := ∑ r, (s r \ t r).card

def withFrame (A : ρ → OBase α) (s : ρ → Finset α) (f : ℕ) : Data α ρ f → Data α ρ f :=
  multiAct f fun r => frame (A r) (s r)

/-- A point map surrounded by frame changes. The path identity applies to arbitrary
 initial arrays. `losses` accounts for decreases in dimension (shifts free). -/
def Path (A : ρ → OBase α) (s t : ρ → Finset α)
    (g : (ρ→ℂ) → (ρ→ℂ)) (losses : ℕ) : Prop :=
  ∃ p : PWord α ρ,
    tally p + mass s = mass t + 2 * losses ∧
    ∀ (f : ℕ) (x : Data α ρ f),
      walk f p (withFrame A s f x) = withFrame A t f (point f g x)

namespace Path
variable {A : ρ → OBase α} {s t u : ρ → Finset α}

theorem refl : Path A s s id 0 := by
  refine ⟨[], by simp [tally], ?_⟩
  intro f x; rfl

theorem trans {g h i j} (a : Path A s t g i) (b : Path A t u h j) :
    Path A s u (h ∘ g) (i+j) := by
  obtain ⟨p,hp,ap⟩ := a
  obtain ⟨q,hq,aq⟩ := b
  refine ⟨p++q, by rw [tally_append]; omega, ?_⟩
  intro f x
  rw [walk_append, ap, aq]; rfl

/-- Move through a gate. Its nonzero entries must stay within a common frame. -/
theorem gate (g : Matrix ρ ρ ℚ)
    (cond : ∀ i j, g i j ≠ 0 → frame (A i) (s i) = frame (A j) (s j)) :
    Path A s s (actPoint g) 0 := by
  refine ⟨[.localM g], by simp [tally,toll], ?_⟩
  intro f x
  let M (r : ρ) := digitProd (fun _ : Fin f => frame (A r) (s r))
  funext r i
  change ∑ j, (g r j:ℂ)* (∑ a, M j i a * x j a)
    = ∑ a, M r i a * (∑ j, (g r j:ℂ)*x j a)
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro j hj
  by_cases gh : g r j = 0
  · simp [gh]
  · dsimp only [M]
    have eq := cond r j gh
    rw [eq]
    ac_rfl

/-- One new line both upwards and downwards. -/
theorem change_one (s : ρ → Finset α) (r : ρ) (i : α) (hi : i ∉ s r) :
    let t := fun j => if j=r then insert i (s j) else s j
    Path A s t id 0 ∧ Path A t s id 1 := by
  intro t
  let z := (A r).v i
  have hz : dot z z=1 := OBase.self _ _
  have hn : z≠0 := OBase.nz _ _
  have hf : frame (A r) (t r) = delta z * frame (A r) (s r) := by
    dsimp [t]
    rw [ite_eq_left rfl, frame_ins _ _ _ hi]
  have ha (f : ℕ) (x : Data α ρ f) :
      roleAct f r (delta z) (withFrame A s f x) = withFrame A t f x := by
    funext j
    by_cases je : j=r
    · subst j; simp [roleAct, withFrame, multiAct, hf]
    · simp [roleAct, withFrame, multiAct, je,t]
  have hb (f : ℕ) (x : Data α ρ f) :
      roleAct f r (Binary.shift z * delta z) (withFrame A t f x) = withFrame A s f x := by
    rw [← ha, roleAct_mul, mul_assoc, delta_sq z hz, shift_sq]
    funext j; simp [roleAct]
  have hm : mass t = mass s + 1 := by
    unfold mass
    have e (j : ρ) : (t j).card = (s j).card + if j=r then 1 else 0 := by
      by_cases j=r
      next h => subst j; simp [t,hi]
      next h => simp [h,t]
    simp [e, sum_add_distrib]
  -- upward path for sign positive; downward path adds shift. If sign negative reverse.
  obtain he|he := lum_of_unit z hz
  · rw [delta_pos z he] at ha hb
    constructor
    · refine ⟨[.dir r z hn], by simp [tally,toll,hm,Nat.add_comm], ?_⟩
      exact ha
    · refine ⟨[.dir r z hn,.shift r z], by simp [tally,toll,hm]; omega, ?_⟩
      intro f x
      change roleAct f r _ (roleAct f r _ (withFrame A t f x)) = withFrame A s f x
      rw [roleAct_mul]
      apply hb
  · rw [delta_neg z he] at ha hb
    rw [← mul_assoc, shift_sq, one_mul] at hb
    constructor
    · refine ⟨[.dir r z hn,.shift r z], by simp [tally,toll,hm,Nat.add_comm], ?_⟩
      intro f x
      change roleAct f r _ (roleAct f r _ (withFrame A s f x)) = withFrame A t f x
      rw [roleAct_mul]
      apply ha
    · exact ⟨[.dir r z hn], by simp [tally,toll,hm]; omega,hb⟩

/-- Comparable mask sets. -/
private theorem reframe_le (x y : ρ → Finset α) (h : ∀ r, x r ⊆ y r) :
    Path A x y id 0 ∧ Path A y x id (loss y x) := by
  have eqn (s : ρ → Finset α) (hg : ∀ r, s r ⊆ y r) :
      loss y s + mass s = mass y := by
    unfold loss mass
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rw [Finset.card_sdiff_of_subset (hg j)]
    exact Nat.sub_add_cancel (Finset.card_le_card (hg j))
  generalize hw : loss y x = w at *
  induction w using Nat.strong_induction_on generalizing x with
  | h w ih =>
    by_cases hh : ∃ (r:ρ) (i:α), i∈y r ∧ i∉x r
    next hh =>
      obtain ⟨r,i,hi,he⟩ := hh
      let z := fun j => if j=r then insert i (x j) else x j
      have hz : ∀ j, z j ⊆ y j := by
        intro j
        by_cases j=r
        next hh =>
          subst j
          intro k hk
          simp [z] at hk
          obtain rfl | hv := hk
          · exact hi
          · exact h _ hv
        next hh => simpa only [z, ite_eq_right hh] using h j
      have hm : mass z = mass x + 1 := by
        unfold mass
        have e (j : ρ) : (z j).card = (x j).card + if j=r then 1 else 0 := by
          by_cases j=r
          next h => subst j; simp [z,he]
          next h => simp [h,z]
        simp [e, sum_add_distrib]
      have en := eqn z hz
      have ek := eqn x h
      have hw' : loss y z + 1 = w := by omega
      obtain ⟨ha,hb⟩ := ih (loss y z) (by omega) z hz rfl
      obtain ⟨hc,hd⟩ := change_one (A:=A) x r i he
      exact ⟨hc.trans ha, hw' ▸ hb.trans hd⟩
    next hh =>
      have hy : y = x := by
        funext j
        apply Finset.Subset.antisymm _ (h j)
        intro i hi
        by_contra he
        exact hh ⟨j,i,hi,he⟩
      subst x
      simp [loss] at hw
      subst w
      exact ⟨refl,refl⟩

theorem reframe (A : ρ → OBase α) (s t : ρ → Finset α) :
    Path A s t id (loss s t) := by
  let u := fun j => s j ∩ t j
  have ha := (reframe_le (A:=A) u s (fun _ => inter_subset_left)).2
  have hb := (reframe_le (A:=A) u t (fun _ => inter_subset_right)).1
  have eq : loss s u = loss s t := by
    unfold loss u
    simp
  have hh := ha.trans hb
  rw [add_zero, eq] at hh
  exact hh

theorem inc (A : ρ → OBase α) {s t : ρ → Finset α} (h : ∀ r, s r ⊆ t r) :
    Path A s t id 0 := (reframe_le s t h).1

end Path
end
end
end PowerSaving.Binary

end OAI
end
end

section
section
namespace OAI
namespace PowerSaving.Binary
open Matrix Finset
noncomputable section

variable {α : Type*}

abbrev Bits (k : ℕ) := Space (Fin k)

def lbit : Layout F where
  n := 2
  loc := fun i => i.val
  bd := ZMod.val_lt
  inj := by
    intro i j h
    rcases bit_cases i with rfl|rfl <;> rcases bit_cases j with rfl|rfl <;>
      first | rfl | (simp only [ZMod.val_zero,ZMod.val_one] at h; omega)
  onto := by
    intro j; fin_cases j
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩

def shape (X : Layout α) : Layout (Space α) := X.digits lbit

def bits (k : ℕ) : Layout (Bits k) := shape (Layout.std k)

@[simp] theorem bit_len (X : Layout α) : (shape X).n=2^X.n := rfl

@[simp] theorem bits_len (k : ℕ) : (bits k).n=2^k := rfl

theorem bits_loc (k : ℕ) (x : Bits k) :
    (bits k).loc x = ∑ i : Fin k, (x i).val*2^i.val := Layout.digits_code ..

theorem bits_div (k : ℕ) (x : Bits k) (i : Fin k) :
    ((bits k).loc x / 2^i.val)%2 = (x i).val := Layout.digits_entry ..

theorem bits_lit (k : ℕ) : (bits k).loc (fun _ => 1)+1=2^k := by
  rw [bits_loc]
  simp only [ZMod.val_one]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_succ, pow_succ]
    simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ, ← mul_assoc, ← sum_mul]
    omega

-- Amplification axes. First come all m groups whose f-bit digit is indexed by one of α.
-- These are followed by r spectator axes.
abbrev Layers (α : Type*) (r f : ℕ) := (α × Fin f) ⊕ Fin r
def stick (X : Layout α) (r f : ℕ) : Layout (Layers α r f) :=
  (X.pair (Layout.std f)).cat (Layout.std r)

abbrev Grid (α : Type*) (r f : ℕ) := Bits r × Sky α f

def rows (α : Type*) (f : ℕ) : Sky α f ≃ (α → Bits f) where
  toFun x i j := x j i
  invFun x i j := x j i
  left_inv _ := rfl
  right_inv _ := rfl

/-- Slow spectator, then column positions in α each with an f-bit digit. -/
def bodyOrder (X : Layout α) (f : ℕ) : Layout (Sky α f) :=
  (X.digits (bits f)).comap (rows α f)

def book (X : Layout α) (r f : ℕ) : Layout (Grid α r f) :=
  (bits r).pair (bodyOrder X f)

@[simp] theorem stick_len (X : Layout α) (r f) :
    (stick X r f).n=X.n*f+r := rfl

@[simp] theorem book_len (X : Layout α) (r f) :
    (book X r f).n = 2^(X.n*f+r) := by
  change 2^r*(2^f)^X.n=_
  rw [pow_add,Nat.mul_comm X.n, pow_mul,mul_comm]

def build (α : Type*) (r f : ℕ) : Grid α r f ≃ Space (Layers α r f) where
  toFun x
    | .inl (i,j) => x.2 j i
    | .inr i => x.1 i
  invFun x := (fun i => x (.inr i), fun j i => x (.inl (i,j)))
  left_inv _ := rfl
  right_inv x := by ext (⟨i,j⟩|i) <;> rfl

theorem book_code {α : Type*} [Fintype α] (X : Layout α)
    (r f : ℕ) (x : Grid α r f) :
    (shape (stick X r f)).loc (build α r f x) = (book X r f).loc x := by
  unfold shape
  rw [Layout.digits_code,Fintype.sum_sum_type,Fintype.sum_prod_type]
  change
    (∑ i : α, ∑ j : Fin f, (x.2 j i).val * 2^(X.loc i*f+j.val)) +
    (∑ j : Fin r, (x.1 j).val * 2^(X.n*f+j.val)) =
     (bits r).loc x.1*(2^f)^X.n+(X.digits (bits f)).loc (fun i j => x.2 j i)
  rw [bits_loc,Layout.digits_code]
  simp_rw [bits_loc]
  simp only [pow_add,sum_mul]
  -- compare sums
  rw [Nat.add_comm]
  have h (a b : ℕ) : (2:ℕ)^(a*b)=(2^b)^a := by rw [Nat.mul_comm, pow_mul]
  simp_rw [h]
  simp only [mul_assoc, bits_len, mul_left_comm, mul_comm]

def normIndex (X : Layout α) {k} (h : X.n=k) : α ≃ Fin k :=
  X.index.trans (finCongr h)

lemma normIndex_val (X : Layout α) {k} (h : X.n=k) (i : α) :
    ((normIndex X h) i).val=X.loc i := rfl

lemma normal_code {α : Type*} [Fintype α] (X : Layout α) {k}
    (h : X.n=k) (x : Space α) :
    (bits k).loc ((Layout.permFn (normIndex X h) F) x) = (shape X).loc x := by
  rw [bits_loc]
  unfold shape
  rw [Layout.digits_code,← Equiv.sum_comp (normIndex X h)]
  apply sum_congr rfl
  intro j hj
  change (x ((normIndex X h).symm _)).val * _ = (x j).val * _
  simp only [Equiv.symm_apply_apply,normIndex_val]
  rfl

def serial (X : Layout α) (r f : ℕ) {k} (h : X.n*f+r=k) :
    Grid α r f ≃ Bits k :=
  (build α r f).trans (Layout.permFn (normIndex (stick X r f) h) F)

lemma serial_code {α : Type*} [Fintype α] (X : Layout α) (r f) {k}
    (h : X.n*f+r=k) (x : Grid α r f) :
    (bits k).loc (serial X r f h x) = (book X r f).loc x := by
  exact (normal_code (stick X r f) h (build α r f x)).trans (book_code X r f x)

theorem kernel_permute {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (x y : Space α) :
    kernel β (Layout.permFn e F x) (Layout.permFn e F y) = kernel α x y := by
  change (∏ j, littleC (x (e.symm j)) (y (e.symm j)))=_
  rw [← Equiv.prod_comp e]
  simp [kernel]

lemma kernel_build {α : Type*} [Fintype α] (r f : ℕ)
    (x y : Grid α r f) :
    kernel (Layers α r f) (build α r f x) (build α r f y) =
    kernel (Fin r) x.1 y.1 * digitProd (fun _ : Fin f => kernel α) x.2 y.2 := by
  unfold kernel
  simp only [digitProd_apply, Fintype.prod_sum_type,Fintype.prod_prod_type]
  change (∏ i : α, ∏ j : Fin f, littleC _ _)*(∏ i : Fin r, littleC _ _) = _
  rw [mul_comm, prod_comm]
  rfl

lemma kernel_serial {α : Type*} [Fintype α] (X : Layout α) (r f) {k}
    (h : X.n*f+r=k) (x y : Grid α r f) :
    kernel (Fin k) (serial X r f h x) (serial X r f h y) =
    kernel (Fin r) x.1 y.1 * digitProd (fun _ : Fin f => kernel α) x.2 y.2 :=
  (kernel_permute _ _ _).trans (kernel_build r f x y)

-- actValue convenience: kernel axes matrix times input
def ripple (k : ℕ) (x : Bits k → ℂ) := kernel (Fin k) *ᵥ x

def chords {α : Type*} (r f : ℕ) (x : Grid α r f → ℂ) : Grid α r f → ℂ :=
  fun i => ripple r (fun j => x (j,i.2)) i.1

lemma ripple_grid {α : Type*} [Fintype α] [DecidableEq α]
    (X : Layout α) (r f) {k} (h : X.n*f+r=k)
    (x : Bits k → ℂ) (i : Grid α r f) :
    let e := serial X r f h
    ripple k x (e i) =
    matAct f (kernel α) (fun j => chords r f (x ∘ e) (i.1,j)) i.2 := by
  intro e
  change (∑ j, kernel (Fin k) _ j*x j)=
    ∑ j, _ * ∑ l, kernel (Fin r) i.1 l*x (e (l,j))
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp_rw [show ∀ j, kernel (Fin k) (e i) (e j)=_ from kernel_serial X r f h i]
  simp only [mul_sum]
  rw [sum_comm]; apply sum_congr rfl; intro a ha
  apply sum_congr rfl; intro b hb
  dsimp; ac_rfl

end
end PowerSaving.Binary

end OAI
end
end

section
section
namespace OAI

namespace PowerSaving.Binary
open Finset Matrix
noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
theorem choose_pivot {z : Space α} (hz : z≠0) : ∃ i, z i=1 := by
  by_contra! h
  exact hz (funext fun i => (bit_cases _).resolve_right (h i))

abbrev Minus {α : Type*} (i : α) := {j : α // j ≠ i}

def peel (i : α) (z : Space α) : Space α ≃ Space (Minus i) × F where
  toFun x := (fun j => x j.1 + z j.1*x i, x i)
  invFun q j := if h : j=i then q.2 else q.1 ⟨j,h⟩ + z j*q.2
  left_inv x := by ext j; by_cases j=i <;> simp [*,add_assoc]
  right_inv q := by
    apply Prod.ext
    · funext j; simp [j.property,add_assoc]
    · simp

omit [Fintype α] in
theorem peel_shift (i : α) (z : Space α) (hz : z i=1) (x : Space α) :
    peel i z (x+z) = ((peel i z x).1,(peel i z x).2+1) := by
  apply Prod.ext
  · ext j
    change x _ + z _ + z _ * (x i + z i) = _
    rw [hz, _root_.mul_add, mul_one]
    dsimp [peel]
    simp [add_comm, add_left_comm]
    simp [← add_assoc]
  · change x i + z i = x i + 1
    rw [hz]

theorem bit_flip (x y : F) : x+1=y ↔ x≠y := by
  rcases bit_cases x with rfl|rfl <;> rcases bit_cases y with rfl|rfl <;> decide

theorem peel_dir (i : α) (z : Space α) (hz : z i=1)
    (x y : Space α) :
    dir z x y = (if (peel i z x).1 = (peel i z y).1 then (1:ℂ) else 0) *
      littleC ((peel i z x).2) ((peel i z y).2) := by
  have ha : x=y ↔ (peel i z x).1 = (peel i z y).1 ∧
      (peel i z x).2 = (peel i z y).2 :=
    (peel i z).injective.eq_iff.symm.trans Prod.ext_iff
  have hb : x+z=y ↔ (peel i z x).1 = (peel i z y).1 ∧
      (peel i z x).2 ≠ (peel i z y).2 := by
    rw [← (peel i z).injective.eq_iff, peel_shift _ _ hz, Prod.ext_iff]
    exact and_congr_right (fun _ => bit_flip _ _)
  simp only [dir,Matrix.add_apply,Matrix.smul_apply,one_apply,shift,ha,hb,littleC, smul_eq_mul]
  by_cases h : (peel i z x).1 = (peel i z y).1 <;>
    by_cases h' : (peel i z x).2 = (peel i z y).2 <;> simp [h,h']

def skySplit (i : α) (z : Space α) (f : ℕ) :
    Sky α f ≃ Sky (Minus i) f × Bits f where
  toFun x := (fun k => (peel i z (x k)).1, fun k => (peel i z (x k)).2)
  invFun x k := (peel i z).symm (x.1 k,x.2 k)
  left_inv x := by simp
  right_inv x := by apply Prod.ext <;> funext k <;> simp

def peelBook (i : α) (z : Space α) (r f : ℕ) :
    Grid α r f ≃ Grid (Minus i) r f × Bits f where
  toFun x := ((x.1,(skySplit i z f x.2).1),(skySplit i z f x.2).2)
  invFun p := (p.1.1,(skySplit i z f).symm (p.1.2,p.2))
  left_inv x := by simp
  right_inv p := by simp

theorem product_dir (i : α) (z : Space α) (hz : z i=1) (f : ℕ)
    (x y : Sky α f) :
    let e := skySplit i z f
    digitProd (fun _ : Fin f => dir z) x y =
    if (e x).1=(e y).1 then kernel (Fin f) (e x).2 (e y).2 else 0 := by
  intro e
  rw [digitProd_apply]
  simp_rw [peel_dir i z hz]
  rw [prod_mul_distrib]
  -- delta compares functions Fin f → Space ...
  change (∏ k:Fin f, (if (e x).1 k=(e y).1 k then (1:ℂ) else 0))*kernel (Fin f) (e x).2 (e y).2 = _
  rw [prod_delta (κ:=fun _ : Fin f => Space (Minus i))]
  split <;> simp_all

lemma act_dir (i : α) (z : Space α) (hz : z i=1) (f : ℕ)
    (x : Sky α f → ℂ) (j : Sky α f) :
    let e := skySplit i z f
    matAct f (dir z) x j = ripple f (fun k => x (e.symm ((e j).1,k))) (e j).2 := by
  intro e
  change ∑ y, digitProd (fun _ => dir z) j y * x y =
    ∑ k, kernel (Fin f) _ k * x _
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have h (k : Sky (Minus i) f × Bits f) :
      digitProd (fun _ : Fin f => dir z) j (e.symm k) =
        if k.1=(e j).1 then kernel (Fin f) (e j).2 k.2 else 0 := by
    rw [product_dir i z hz]
    change (if _ = (e (e.symm k)).1 then kernel _ _ (e (e.symm k)).2 else 0)=_
    rw [e.apply_symm_apply]
    congr 1
    all_goals apply propext eq_comm
  rw [sum_eq_single (e j).1]
  · simp_rw [h] <;> simp
  · intro l _ hl
    apply sum_eq_zero; intro k hk
    rw [h,ite_eq_right]; simp; exact hl
  · simp

lemma peel_act (i : α) (z : Space α) (hz : z i=1)
    (r f : ℕ) (x : Grid α r f → ℂ) (j : Grid α r f) :
    let e := peelBook i z r f
    matAct f (dir z) (fun k => x (j.1,k)) j.2 =
    ripple f (fun k => x (e.symm ((e j).1,k))) (e j).2 := by
  exact act_dir i z hz f (fun k => x (j.1,k)) j.2

lemma act_shift (z : Space α) (f : ℕ) (x : Sky α f→ℂ)
    (j : Sky α f) :
    matAct f (shift z) x j=x (fun k => j k+z) := by
  change ∑ i, digitProd (fun _ : Fin f => shift z) j i * x i = _
  have h (i : Sky α f) : digitProd (fun _ : Fin f => shift z) j i =
      if (fun k => j k+z)=i then 1 else 0 := prod_delta (κ:=fun _ : Fin f => Space α) _ _
  simp_rw [h]
  simp [ite_mul]

lemma card_minus (i : α) :
    Fintype.card (Minus i) + 1 = Fintype.card α := by
  simp [Minus, Fintype.card_subtype_compl]
  have h : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨i⟩
  omega

end
end PowerSaving.Binary

end OAI
end
end

section
section
namespace OAI

/-! Transposed column address trick: a table of the addition of two f-bit digit
 vectors. We will be able to charge construction of the *whole* table. -/

namespace PowerSaving.RAM
open Binary Ty Finset
noncomputable section

def xorOrd (k : ℕ) : Layout (Bits k × Bits k) := (bits k).pair (bits k)

def xorTab (k : ℕ) : Tape ℕ := (xorOrd k).tape (fun i => (bits k).loc (i.1+i.2))

private lemma digit_prefix (z p : ℕ) (hp : p>0) :
    z % (p*2) = z%p + (z/p%2)*p := by
  have h : (z/p/2)*(p*2) + ((z/p%2)*p+z%p) = z := by
    calc
      _ = ((2*(z/p/2)+z/p%2)*p) + z%p := by ring
      _ = z := by rw [Nat.div_add_mod, mul_comm, Nat.div_add_mod]
  have hd : (z/p%2)*p+z%p < p*2 := by
    rw [mul_comm p]
    exact Layout.lt_join (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ hp)
  exact (congr_arg (· % (p*2)) h).symm.trans ((Layout.mod_join hd).trans (add_comm ..))

private lemma digit_plus (k : ℕ) (x y : Bits k) (j : ℕ) (hj : j<k) :
    let b := (bits k).loc
    b (x+y) / 2^j % 2 =
      ((b x / 2^j) + (b y / 2^j))%2 := by
  intro b
  let i : Fin k := ⟨j,hj⟩
  have h (v : Bits k) : b v / 2^j % 2 = (v i).val := bits_div k v i
  rw [Nat.add_mod,h,h,h]
  exact ZMod.val_add _ _

namespace Can
variable {ι : Type U} {m : Bool} {s : Ty} {x : ι→T s} {B f : ι→ℕ}

/-- Assume the input environment supplies arguments to this subcalculation at O(1) cost. -/
private theorem xor_value (v : ∀ i, Bits (f i) × Bits (f i))
    (hf : Can m B s w x f (fun _ => 0))
    (ha : Can m B s w x (fun i => (bits (f i)).loc (v i).1) (fun _ => 0))
    (hb : Can m B s w x (fun i => (bits (f i)).loc (v i).2) (fun _ => 0))
    (hB : Small B f) (hd : Small B fun i => 2^f i) :
    Can m B s w x (fun i => (bits (f i)).loc ((v i).1+(v i).2)) f := by
  let X := fun i => (bits (f i)).loc ((v i).1+(v i).2)
  let a1 i := (bits (f i)).loc (v i).1
  let a2 i := (bits (f i)).loc (v i).2
  let g := fun (i : ι) (j : ℕ) => (2^j,X i % 2^j)
  let Y := p w w
  let T₀ := p s (p w Y)
  let env (d : During f) : T T₀ := (x d.i,d.j,g d.i d.j)
  let B' (d : During f) := B d.i
  let E (d : During f) := 2^d.j
  have hv (w : ∀ i, Bits (f i)) :
      Small B fun i => (bits (f i)).loc (w i) :=
    Small.loc (x:=w) (L:=fun i => bits (f i)) hd
  have sE : Small B' E :=
    (hd.reindex (During.i (n:=f))).mono (fun d => Nat.pow_le_pow_right (by omega) d.hj.le)
  have sr : Small B' (fun d : During f => (g d.i d.j).2) :=
    ((hv (fun i => (v i).1+(v i).2)).reindex (During.i (n:=f))).mod
  have step : Can m B' T₀ Y env (fun d => g d.i (d.j+1)) (fun _ => 0) := by
    have cg : Can m B' T₀ Y env (fun d => g d.i d.j) (fun _ => 0) := Can.snd Can.second
    have ce : Can m B' T₀ w env E (fun _ => 0) := cg.fst
    have cs2 : Can m B' T₀ w env (fun d => 2) (fun _ => 0) := Can.wc _
    have sa : Small B' fun d : During f => a1 d.i := (hv (fun i => (v i).1)).reindex During.i
    have sb : Small B' fun d : During f => a2 d.i := (hv (fun i => (v i).2)).reindex During.i
    have ca : Can m B' T₀ w env (fun d => a1 d.i) (fun _ => 0) :=
      Can.first.then_do (ha.reindex During.i)
    have cb : Can m B' T₀ w env (fun d => a2 d.i) (fun _ => 0) :=
      Can.first.then_do (hb.reindex During.i)
    have cp := (ca.dvdW ce sa).plus (cb.dvdW ce sb) sa.div sb.div
    have sx := (sa.div (Q:=E)).add (sb.div (Q:=E))
    have cy := (cp.modW cs2 sx).times ce sx.mod sE
    have cq := (cg.snd).plus cy sr ((sx.mod (Q:=fun _ => 2)).mul sE)
    refine ((ce.times cs2 sE (Small.const ..)).pair cq).cong (fun _ => rfl) ?_
    intro d
    apply Prod.ext
    · exact (pow_succ ..).symm
    · change X d.i % 2^d.j + _ = X d.i % 2^(d.j+1)
      rw [pow_succ,digit_prefix (X d.i) (2^d.j) (by positivity)]
      have h := digit_plus _ (v d.i).1 (v d.i).2 d.j d.hj
      congr 1
      exact congr_arg (· * 2^d.j) h.symm
  have c0 : Can m B s Y x (fun i => g i 0) (fun _ => 0) := by
    simp only [g,pow_zero,Nat.mod_one]
    exact (Can.wc _).pair (Can.wc _)
  have hh := Can.loop (t:=Y) (v:=g) (uB:=fun _ _ => 0) hf c0 step hB
  have he (i) : (g i (f i)).2=X i := Nat.mod_eq_of_lt ((bits (f i)).bd _)
  simpa [he,X] using hh.snd

theorem xor_prepare (hf : Can m B s w x f (fun _ => 0))
    (hg : Can m B s w x (fun i => 2^f i) (fun _ => 0))
    (hB : Small B f) (hd : Small B fun i => 2^f i) :
    Can m B s (a w) x (fun i => xorTab (f i)) (fun i => (2^f i)^3) := by
  let V i := (bits (f i)).n
  let D i := xorOrd (f i)
  have sn : Small B fun i => (D i).n := hd.mul hd
  have hn : Can m B s w x (fun i => (D i).n) (fun _ => 0) := hg.times hg hd hd
  let I i := Bits (f i) × Bits (f i)
  let BB (d : Σ i, I i) := B d.1
  let VV (d : Σ i, I i) : T (p s w) := (x d.1,(D d.1).loc d.2)
  have hh : Can m BB (p s w) w VV (fun d : Σ i, I i =>
      (bits (f d.1)).loc (d.2.1+d.2.2)) (fun d => f d.1) := by
    have hv : Can m BB (p s w) w VV
      (fun d => V d.1) (fun _ => 0) :=
      Can.first.then_do (hg.reindex (Sigma.fst (β:=I)))
    have hBB := sn.reindex (Sigma.fst (β:=I))
    let X (d : Σ i, I i) := bits (f d.1)
    apply xor_value (f:=fun d : Σ i, I i => f d.1) _
        (Can.first.then_do (hf.reindex (Sigma.fst (β:=I)))) _ _
        (hB.reindex Sigma.fst) (hd.reindex Sigma.fst)
    · exact Can.addr_high (u:=fun d : Σ i, I i => d.2) (L:=X) (R:=X)
        Can.second hv hBB
    · exact Can.addr_low (u:=fun d : Σ i, I i => d.2) (L:=X) (R:=X)
        Can.second hv hBB
  have ht := Can.layout (t:=w) (P:=f) (L:=D) (α:=I)
    (v:=fun (i : ι) j => (bits (f i)).loc (j.1+j.2)) hn hh sn
  refine ht.mono (fun i => ?_)
  change 0+2^f i * 2^f i + _* f i ≤ _
  have he : f i < 2^f i := Nat.lt_two_pow_self
  change 0+2^f i * 2^f i + 2^f i * 2^f i * f i ≤ _
  have h := Nat.mul_le_mul_left (2^f i * 2^f i) he
  simpa [pow_succ,Nat.mul_add,add_comm] using h

theorem xor_lookup {W : ι → ℕ}
    (v : ∀ i, Bits (f i) × Bits (f i))
    (ht : Can m B s (a w) x (fun i => xorTab (f i)) W)
    (ha : Can m B s w x (fun i => (bits (f i)).loc (v i).1) W)
    (hb : Can m B s w x (fun i => (bits (f i)).loc (v i).2) W)
    (hn : Can m B s w x (fun i => 2^f i) W)
    (hd : Small B fun i => 2^f i) :
    Can m B s w x (fun i => (bits (f i)).loc ((v i).1+(v i).2)) W :=
  Can.fetch (t:=w) (L:=fun i => xorOrd (f i)) (i:=v)
    (v:=fun i j => (bits (f i)).loc (j.1+j.2)) ht
    (Can.addr_join (u:=v) (L:=fun i => bits (f i)) (R:=fun i => bits (f i))
    ha hb hn hd hd)

end Can
end
end PowerSaving.RAM

end OAI
end
end

section
section
namespace OAI

/-! Constant (i.e. independent of f) work for transposed-column addresses. The number
of bits per COLUMN is fixed. Groups of f bits have prepared powers and XOR table. -/
namespace PowerSaving.RAM
open Binary Ty Finset
noncomputable section

variable {ι : Type U}

/-- "Ready", i.e. can be computed in constant work, not free. -/
abbrev Has (m : Bool) (B : ι → ℕ) (s t : Ty) (x : ι → T s) (y : ι → T t) : Prop :=
  Can m B s t x y (fun _ => 0)
abbrev Knows (m : Bool) (B : ι → ℕ) (s : Ty) (x : ι → T s) (y : ι → ℕ) : Prop :=
  Has m B s w x y

/-- Particular indexing programs are proved uniformly over all f through this *finite*
  syntax interface. -/
structure Gear (m : Bool) (B f : ι → ℕ) (s : Ty) (x : ι → T s) : Prop where
  power : Knows m B s x (fun i => 2^f i)
  given : Knows m B s x f
  table : Has m B s (a w) x (fun i => xorTab (f i))
  bound : Small B fun i => 2^f i

namespace Gear
variable {m : Bool} {B f : ι → ℕ} {s t : Ty} {x : ι → T s}
variable (g : Gear m B f s x)
include g

lemma descend {κ : Type V} (j : κ → ι) (y : κ → T t)
    (h : Has m (fun k => B (j k)) t s y (fun k => x (j k))) :
    Gear m (fun k => B (j k)) (fun k => f (j k)) t y :=
  ⟨h.then_do (g.power.reindex j),h.then_do (g.given.reindex j),
    h.then_do (g.table.reindex j), g.bound.reindex j⟩

variable {α : Type*} [Fintype α] [DecidableEq α]

-- size of fixed body (layout on α is fixed)
omit [Fintype α] [DecidableEq α] in
lemma body_size (X : Layout α) :
    Knows m B s x (fun i => (bodyOrder X (f i)).n) :=
  g.power.wpow_fixed X.n g.bound
omit [Fintype α] [DecidableEq α] in
lemma body_small (X : Layout α) :
    Small B fun i => (bodyOrder X (f i)).n :=
  g.bound.pow X.n

omit [Fintype α] [DecidableEq α] in
lemma grid_size (X : Layout α) (r : ℕ) :
    Knows m B s x (fun i => (book X r (f i)).n) :=
  Can.times (Can.wc (2^r)) (g.body_size X) (Small.const ..) (g.body_small X)

omit [Fintype α] [DecidableEq α] in
lemma grid_small (X : Layout α) (r : ℕ) :
    Small B fun i => (book X r (f i)).n :=
  (Small.const B (2^r)).mul (g.body_small X)

omit [Fintype α] [DecidableEq α] in
lemma body_get (X : Layout α) (v : ∀ i, Sky α (f i)) (j : α)
    (h : Knows m B s x fun i => (bodyOrder X (f i)).loc (v i)) :
    Knows m B s x (fun i => (bits (f i)).loc (fun l => v i l j)) := by
  have hb := h.dvdW (g.power.wpow_fixed (X.loc j) g.bound)
    (Small.loc (x:=v) (L:=fun i => bodyOrder X (f i)) (g.body_small X))
  have hu : Small B (fun i => (bodyOrder X (f i)).loc (v i) / (2^f i)^X.loc j) :=
    (Small.loc (x:=v) (L:=fun i => bodyOrder X (f i)) (g.body_small X)).div
  refine (hb.modW g.power hu).cong (fun _ => rfl) ?_
  intro i
  exact Layout.digits_entry X (bits (f i)) (rows α _ (v i)) j

omit [DecidableEq α] in
lemma body_set (X : Layout α) (v : ∀ i, Sky α (f i))
    (h : ∀ j : α, Knows m B s x fun i => (bits (f i)).loc (fun l => v i l j)) :
    Knows m B s x (fun i => (bodyOrder X (f i)).loc (v i)) := by
  have hf (j : α) : Small B fun i => (bits (f i)).loc (fun l => v i l j) :=
    Small.loc (x:=fun i l => v i l j) (L:=fun i => bits (f i)) g.bound
  have hh := Can.sum_wconst (fun j => (h j).times
    (g.power.wpow_fixed (X.loc j) g.bound)
    (hf j) (g.bound.pow (X.loc j))) (fun j => (hf j).mul (g.bound.pow _))
  refine hh.cong (fun _ => rfl) ?_
  intro i
  exact (Layout.digits_code X (bits (f i)) (fun j l => v i l j)).symm

variable (X : Layout α) (r : ℕ)

omit [Fintype α] [DecidableEq α] in
lemma grid_fetch {v : ∀ i, Grid α r (f i)}
    (h : Knows m B s x fun i => (book X r (f i)).loc (v i)) :
    Knows m B s x (fun i => (bits r).loc (v i).1) ∧
    Knows m B s x (fun i => (bodyOrder X (f i)).loc (v i).2) :=
  ⟨Can.addr_high (L:=fun _ => bits r) (R:=fun i => bodyOrder X (f i)) (u:=v)
      h (g.body_size X) (g.grid_small X r),
   Can.addr_low (L:=fun _ => bits r) (R:=fun i => bodyOrder X (f i)) (u:=v)
      h (g.body_size X) (g.grid_small X r)⟩

omit [Fintype α] [DecidableEq α] in
lemma grid_combine {v : ∀ i, Grid α r (f i)}
    (a : Knows m B s x (fun i => (bits r).loc (v i).1))
    (b : Knows m B s x (fun i => (bodyOrder X (f i)).loc (v i).2)) :
    Knows m B s x (fun i => (book X r (f i)).loc (v i)) :=
  Can.addr_join (L:=fun _ => bits r) (R:=fun i => bodyOrder X (f i)) (u:=v)
    a b (g.body_size X) (Small.const B (2^r)) (g.body_small X)

lemma addr_xor (v : ∀ i, Bits (f i) × Bits (f i))
    (h : Knows m B s x (fun i => (bits (f i)).loc (v i).1))
    (k : Knows m B s x (fun i => (bits (f i)).loc (v i).2)) :
    Knows m B s x (fun i => (bits (f i)).loc ((v i).1+(v i).2)) :=
  Can.xor_lookup v g.table h k g.power g.bound

omit [DecidableEq α] in
/-- Address translated by z (across f columns). -/
lemma shifted (z : Space α) (v : ∀ i, Grid α r (f i))
    (h : Knows m B s x (fun i => (book X r (f i)).loc (v i))) :
    Knows m B s x (fun i => (book X r (f i)).loc ((v i).1,
      fun j => (v i).2 j + z)) := by
  obtain ⟨hg, hh⟩ := g.grid_fetch X r (v:=v) h
  let K (i : ι) : Grid α r (f i) := ((v i).1, fun j => (v i).2 j + z)
  apply g.grid_combine X r (v:=K) hg (g.body_set X (fun i => (K i).2) _)
  intro j
  have hv := g.body_get X (fun i => (v i).2) j hh
  rcases bit_cases (z j) with hj|hj
  · refine hv.cong (fun _ => rfl) (fun i => ?_)
    simp [K,hj]
  · let q i : Bits (f i) × Bits (f i) := (fun l => (v i).2 l j, fun _ => 1)
    have hf : Knows m B s x (fun i => (bits (f i)).loc (q i).2) :=
      (g.power.minus (Can.wc 1) g.bound).cong (fun _ => rfl) (fun i => by
        change 2^f i-1=(bits _).loc (fun _ => 1)
        rw [← bits_lit]
        simp)
    refine (g.addr_xor q hv hf).cong (fun _ => rfl) (fun i => ?_)
    apply congr_arg (bits (f i)).loc
    ext k; simp [q,K,hj]

/-- Program can go back and forth between grid and (fiber,within-fiber). -/
lemma from_grid (j : α) (X' : Layout (Minus j)) (z : Space α)
    (v : ∀ i, Grid α r (f i))
    (h : Knows m B s x (fun i => (book X r (f i)).loc (v i))) :
    let u i := peelBook j z r (f i) (v i)
    Knows m B s x (fun i => (book X' r (f i)).loc (u i).1) ∧
    Knows m B s x (fun i => (bits (f i)).loc (u i).2) := by
  intro u
  obtain ⟨hg, hh⟩ := g.grid_fetch X r (v:=v) h
  have ht (l : α) := g.body_get X (fun i => (v i).2) l hh
  refine ⟨g.grid_combine X' r (v:=fun i => (u i).1) hg
    (g.body_set X' (fun i => (u i).1.2) ?_), ht j⟩
  intro l
  rcases bit_cases (z l.val) with hl|hl
  · refine (ht l.val).cong (fun _ => rfl) (fun i => ?_)
    simp [u,peelBook,skySplit,peel,hl]
  · let q (i : ι) : Bits (f i) × Bits (f i) :=
      (fun k => (v i).2 k l.val, fun k => (v i).2 k j)
    refine (g.addr_xor q (ht l.val) (ht j)).cong (fun _ => rfl) (fun i => ?_)
    apply congr_arg (bits (f i)).loc
    ext k
    simp [u,q,peelBook,skySplit,peel,hl]

lemma to_grid (j : α) (X' : Layout (Minus j)) (z : Space α)
    (u : ∀ i, Grid (Minus j) r (f i) × Bits (f i))
    (h : Knows m B s x (fun i => (book X' r (f i)).loc (u i).1))
    (k : Knows m B s x (fun i => (bits (f i)).loc (u i).2)) :
    let v i := (peelBook j z r (f i)).symm (u i)
    Knows m B s x (fun i => (book X r (f i)).loc (v i)) := by
  intro v
  obtain ⟨hg, hh⟩ := g.grid_fetch X' r (v:=fun i => (u i).1) h
  refine g.grid_combine X r (v:=v) hg (g.body_set X (fun i => (v i).2) ?_)
  intro l
  by_cases hl : l=j
  · subst l; simpa [v,peelBook,skySplit,peel]
  · let t : Minus j := ⟨l,hl⟩
    have ht := g.body_get X' (fun i => (u i).1.2) t hh
    rcases bit_cases (z l) with he|he
    · refine ht.cong (fun _ => rfl) (fun i => ?_)
      simp [v,t,peelBook,skySplit,peel,hl,he]
    · let q (i : ι) : Bits (f i) × Bits (f i) :=
        (fun k => (u i).1.2 k t, (u i).2)
      refine (g.addr_xor q ht k).cong (fun _ => rfl) (fun i => ?_)
      apply congr_arg (bits (f i)).loc; ext b
      simp [v,t,q,peelBook,skySplit,peel,hl,he]

end Gear
end
end PowerSaving.RAM

end OAI
end
end

section
section
namespace OAI

/-! Using a finite certificate. Amplified role arrays with leftover bits. -/
namespace PowerSaving.RAM
open Ty Binary Finset
noncomputable section

abbrev Beach (α ρ : Type*) (r f : ℕ) := ρ × Grid α r f
abbrev Grain (α ρ : Type*) (r f : ℕ) := Beach α ρ r f → ℂ

def fleet {α ρ : Type*} (X : Layout α) (R : Layout ρ) (r f : ℕ) :=
  R.pair (book X r f)

section
variable {α ρ : Type*} [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ]

def ferry (r f : ℕ) (u : Move α ρ) (v : Grain α ρ r f) : Grain α ρ r f :=
  fun x => u.go f (fun i j => v (i,x.2.1,j)) x.1 x.2.2

/-- Total certificate action. -/
def coastline (r f : ℕ) (p : PWord α ρ) (v : Grain α ρ r f) : Grain α ρ r f :=
  fun x => walk f p (fun i j => v (i,x.2.1,j)) x.1 x.2.2

theorem coast_cons (r f : ℕ) (u : Move α ρ) (p : PWord α ρ) (v : Grain α ρ r f) :
    coastline r f (u::p) v = coastline r f p (ferry r f u v) := rfl

end

variable {ι : Type U}

/-- Gear and ready input full role tape. -/
structure Rig {α ρ : Type*} (m : Bool) (B f : ι → ℕ) (s : Ty) (x : ι → T s)
    (cl : Paint) (X : Layout α) (R : Layout ρ) (r : ℕ) (v : ∀ i, Grain α ρ r (f i)) : Prop where
  gear : Gear m B f s x
  imag : Has m B s sc x fun _ => Complex.I
  items : Has m B s (a (c cl)) x fun i => (fleet X R r (f i)).tape (v i)

namespace Rig
variable {α ρ : Type*} [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ]
variable {m : Bool} {B f : ι → ℕ} {s t : Ty} {x : ι → T s}
    {cl : Paint} {X : Layout α} {R : Layout ρ} {r : ℕ} {v : ∀ i, Grain α ρ r (f i)}
variable (h : Rig m B f s x cl X R r v)
include h

omit [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ] in
lemma gather {κ : Type V} (j : κ → ι) (y : κ → T t)
    (g : Has m (fun k => B (j k)) t s y (fun k => x (j k))) :
    Rig m (fun k => B (j k)) (fun k => f (j k)) t y cl X R r (fun k => v (j k)) :=
  ⟨h.gear.descend j y g,
    g.then_do (h.imag.reindex j), g.then_do (h.items.reindex j)⟩

omit [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ] in
lemma large : Small B fun i => (fleet X R r (f i)).n :=
  (Small.const B R.n).mul (h.gear.grid_small X r)

omit [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ] in
lemma size : Knows m B s x fun i => (fleet X R r (f i)).n :=
  (Can.wc R.n).times (h.gear.grid_size X r) (Small.const B R.n) (h.gear.grid_small X r)

omit [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ] in
lemma addrs (u : ∀ i, Beach α ρ r (f i))
    (hg : Knows m B s x fun i => (fleet X R r (f i)).loc (u i)) :
    Knows m B s x (fun i => R.loc (u i).1) ∧
      Knows m B s x (fun i => (book X r (f i)).loc (u i).2) :=
  ⟨Can.addr_high (u:=u) (L:=fun _ => R) (R:=fun i => book X r (f i)) hg
    (h.gear.grid_size X r) h.large,
   Can.addr_low (u:=u) (L:=fun _ => R) (R:=fun i => book X r (f i)) hg
    (h.gear.grid_size X r) h.large⟩

omit [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ] in
lemma read (u : ∀ i, Beach α ρ r (f i)) (ha : Knows m B s x fun i => R.loc (u i).1)
    (hb : Knows m B s x fun i => (book X r (f i)).loc (u i).2) :
    Has m B s (c cl) x (fun i => v i (u i)) :=
  Can.fetch (t:=c cl) (L:=fun i => fleet X R r (f i)) (v:=v) (i:=u)
    h.items
    (Can.addr_join (L:=fun _ => R) (R:=fun i => book X r (f i)) (u:=u) ha hb
      (h.gear.grid_size X r) (Small.const B R.n) (h.gear.grid_small X r))

omit [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ] in
lemma chart (v : ∀ i, Grain α ρ r (f i))
    (g : Has m (fun i : Σ i, Beach α ρ r (f i) => B i.1) (p s w) (c cl)
      (fun d => (x d.1,(fleet X R r (f d.1)).loc d.2)) (fun d => v d.1 d.2)) :
    Can m B s (a (c cl)) x (fun i => (fleet X R r (f i)).tape (v i))
      (fun i => (fleet X R r (f i)).n) := by
  have ht := Can.layout (t:=c cl) (P:=fun _ => 0)
    (L:=fun i => fleet X R r (f i)) (v:=v) h.size g h.large
  simpa only [Nat.zero_add,Nat.mul_zero,Nat.add_zero] using ht

lemma ferry_point (M : Matrix ρ ρ ℚ) (q : ∀ i, Beach α ρ r (f i))
    (g : Knows m B s x fun i => (fleet X R r (f i)).loc (q i)) :
    Has m B s (c cl) x fun i => ferry r (f i) (.localM M) (v i) (q i) := by
  obtain ⟨hl,hk⟩ := h.addrs q g
  -- fixed number of roles; can load each in each iteration
  let z (j : ρ) i := (M (q i).1 j : ℂ) * v i (j,(q i).2)
  change Can m B s (c cl) x (fun i => ∑ j, z j i) _
  apply Can.sum_cconst
  intro j
  have hx : Has m B s sc x (fun i => (M (q i).1 j : ℂ)) := by
    apply Can.cases_code (q:=fun i => (q i).1) R hl
    intro l
    convert (Can.rat (B:=fun i : {i // (q i).1=l} => B i.1) (s:=s)
      (x:=fun i => x i.1) (m:=m) (W:=fun _ => 0) (M l j)) using 1
    all_goals try with_reducible_and_instances rfl
    funext i; rw [i.2]
  exact hx.mul (h.read (fun i => (j,(q i).2)) (Can.wc (R.loc j)) hk)

lemma ferry_shift (l : ρ) (z : Space α) (q : ∀ i, Beach α ρ r (f i))
    (g : Knows m B s x fun i => (fleet X R r (f i)).loc (q i)) :
    Has m B s (c cl) x fun i => ferry r (f i) (.shift l z) (v i) (q i) := by
  obtain ⟨hl,hk⟩ := h.addrs q g
  have hb := h.read q hl hk
  let t i : Beach α ρ r (f i) := ((q i).1,(q i).2.1,fun j => (q i).2.2 j+z)
  have hh := h.read t hl (h.gear.shifted X r z _ hk)
  apply Can.cases_code (q:=fun i => (q i).1) R hl
  intro p
  by_cases he : p=l
  · refine (hh.reindex (fun i : {i // (q i).1=p} => i.1)).cong (fun _ => rfl)
      (fun i => ?_)
    simp [t,ferry,Move.go,roleAct,i.2,he,act_shift]
  · refine (hb.reindex (fun i : {i // (q i).1=p} => i.1)).cong (fun _ => rfl)
      (fun i => ?_)
    simp [ferry,Move.go,roleAct,i.2,he]
    exact congr_arg (fun p => v i.val (p,(q i.val).2)) i.2

lemma point_cost (M : Matrix ρ ρ ℚ) :
    Can m B s (a (c cl)) x
      (fun i => (fleet X R r (f i)).tape (ferry r (f i) (.localM M) (v i)))
      (fun i => (fleet X R r (f i)).n) := by
  refine h.chart _ ?_
  let S := Σ i, Beach α ρ r (f i)
  have hg := h.gather (fun d : S => d.1)
    (fun d => ((x d.1, (fleet X R r (f d.1)).loc d.2):T (p s w))) (t:=p s w) Can.first
  exact hg.ferry_point M (fun d => d.2) Can.second

lemma shift_cost (l : ρ) (z : Space α) :
    Can m B s (a (c cl)) x
      (fun i => (fleet X R r (f i)).tape (ferry r (f i) (.shift l z) (v i)))
      (fun i => (fleet X R r (f i)).n) := by
  refine h.chart _ ?_
  let S := Σ i, Beach α ρ r (f i)
  have hg := h.gather (fun d : S => d.1)
    (fun d => ((x d.1, (fleet X R r (f d.1)).loc d.2):T (p s w))) (t:=p s w) Can.first
  exact hg.ferry_shift l z (fun d => d.2) Can.second

omit [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ] in
/-- Fixed scalar matrices of C etc. -/
lemma little (i j : F) :
    Has m B s sc x fun _ => littleC i j := by
  have h2 : Has m B s sc x (fun _ => (2:ℂ)) := by
    simpa using Can.cNat (m:=m) (B:=B) (W:=fun _ => 0) (s:=s) (x:=x) 2
  have hh := h2.inv (by simp)
  unfold littleC ca cb
  split
  · simp only [div_eq_mul_inv]; exact (Can.one.add h.imag).mul hh
  · simp only [div_eq_mul_inv]; exact (Can.one.sub h.imag).mul hh

omit [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ] in
lemma leftOvers (a b : Bits r) :
    Has m B s sc x fun _ => kernel (Fin r) a b :=
  Can.prod_cconst (v:=fun i _ => littleC (a i) (b i)) (fun _ => h.little _ _)

omit [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ] in
/-- r remaining bits before main work. -/
lemma dots_cost :
    Can m B s (a (c cl)) x
      (fun i => (fleet X R r (f i)).tape (fun d =>
        chords r (f i) (fun j => v i (d.1,j)) d.2))
      (fun i => (fleet X R r (f i)).n) := by
  refine h.chart _ ?_
  let S := Σ i, Beach α ρ r (f i)
  let env (d : S) : T (p s w) := (x d.1,(fleet X R r (f d.1)).loc d.2)
  let hc := h.gather (fun d : S => d.1) env (t:=p s w) Can.first
  obtain ⟨ha,hb⟩ := hc.addrs (fun d => d.2) Can.second
  obtain ⟨hl,hk⟩ := hc.gear.grid_fetch X r (v:=fun d => d.2.2) hb
  let B1 (d:S) := B d.1
  change Can m B1 (p s w) (c cl) env
    (fun d => ∑ j, kernel (Fin r) d.2.2.1 j * v d.1 (d.2.1,j,d.2.2.2)) _
  apply Can.sum_cconst
  intro j
  let u (d : S) : Beach α ρ r (f d.1) := (d.2.1,j,d.2.2.2)
  have hv := hc.read u ha
    (hc.gear.grid_combine X r (v:=fun d => (u d).2)
      (Can.wc ((bits r).loc j)) hk)
  have he : Has m B1 (p s w) sc env
      (fun d => kernel (Fin r) d.2.2.1 j) := by
    apply Can.cases_code (q:=fun d => d.2.2.1) (bits r) hl
    intro l
    exact ((hc.leftOvers l j).reindex (fun d : {d:S // d.2.2.1=l} => d.1)).cong
      (fun _ => rfl) (fun i => by rw [i.2])
  exact he.mul hv

end Rig
end
end PowerSaving.RAM

end OAI
end
end

section
section
namespace OAI
namespace PowerSaving.RAM
open Binary Matrix Ty Finset
noncomputable section

/-- An instance of the simultaneous kernel program. -/
abbrev Sim (ρ : Type*) (k : ℕ) := ρ × Bits k
def sim {ρ : Type*} (R : Layout ρ) (k : ℕ) := R.pair (bits k)

abbrev bundle := fun cl => a (c cl)
abbrev simIn := fun cl => p w (p sc (bundle cl))
abbrev hatch := fun cl => some (simIn cl,bundle cl)

def whole {ρ : Type*} (k : ℕ) (v : Sim ρ k → ℂ) : Sim ρ k → ℂ :=
  fun (l,i) => ripple k (fun j => v (l,j)) i

def loaded {ρ : Type*} (cl : Paint) (R : Layout ρ) (k : ℕ) (v : Sim ρ k → ℂ) :
    T (simIn cl) :=
  (k,Complex.I,(sim R k).tape v)

-- cut t groups of R.n fibers from the peeled coordinates
def cut {β ρ} (r f t : ℕ) (X : Layout β) (R : Layout ρ)
    (h : t*R.n = (book X r f).n) :
    (Fin t × ρ) ≃ Grid β r f :=
  let L := (Layout.std t).pair R
  (L.index.trans (finCongr h)).trans (book X r f).index.symm

lemma cut_eq {β ρ} (r f t) (X : Layout β) (R : Layout ρ) h
    (z : Fin t × ρ) :
    (book X r f).loc (cut r f t X R h z) = z.1.val * R.n + R.loc z.2 :=
  Layout.loc_atFin _ _

lemma uncut_eq {β ρ} (r f t) (X : Layout β) (R : Layout ρ) h
    (q : Grid β r f) :
    let v := (cut r f t X R h).symm q
    (book X r f).loc q = v.1.val*R.n+R.loc v.2 := by
  intro v
  have hh := cut_eq r f t X R h v
  simpa only [v,Equiv.apply_symm_apply] using hh

section
variable {α ρ : Type*} [Fintype α] [DecidableEq α]

/-- Source data for one recursive call (one batch). -/
def fill (l : ρ) (j : α) (z : Space α) {r f t : ℕ} (X : Layout (Minus j))
    (R : Layout ρ) (h : t*R.n=(book X r f).n)
    (v : Grain α ρ r f) (b : Fin t) : Sim ρ f → ℂ :=
  fun (k,i) => v (l,(peelBook j z r f).symm
    ((cut r f t X R h) (b,k),i))

/-- Collection of returned answers. -/
def yieldTape (l : ρ) (j : α) (z : Space α) {r f t} (X : Layout (Minus j))
    (R : Layout ρ) (h : t*R.n=(book X r f).n) (v : Grain α ρ r f) : Tape (Tape ℂ) :=
  (Layout.std t).tape fun b =>
    (sim R f).tape (whole f (fill l j z X R h v b))

-- proof calculation for one direction
lemma fill_result [Fintype ρ] [DecidableEq ρ] (l : ρ) (j : α) (z : Space α)
    (hz : z j=1) (hn : z≠0) {r f t} (X : Layout (Minus j)) (R : Layout ρ) h
    (v : Grain α ρ r f) (a : Grid α r f) :
    let q := peelBook j z r f a
    let w := (cut r f t X R h).symm q.1
    ferry r f (.dir l z hn) v (l,a) = whole f (fill l j z X R h v w.1) (w.2,q.2) := by
  intro q w
  unfold ferry Move.go roleAct
  simp only [ite_true, if_true]
  have H := peel_act j z hz r f (fun p => v (l,p)) a
  refine H.trans ?_
  unfold whole fill
  simp only [q,w,Prod.mk.eta,Equiv.apply_symm_apply]

end

section
variable {α ρ : Type*} [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ]
variable {ι : Type U}
variable {m : Bool} {B f n : ι → ℕ} {s : Ty} {x : ι → T s}
    {cl : Paint} {X : Layout α} {R : Layout ρ} {r : ℕ} {v : ∀ i, Grain α ρ r (f i)}

namespace Rig
variable (h : Rig m B f s x cl X R r v)
include h

omit [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ] in
lemma simSmall : Small B fun i => (sim R (f i)).n :=
  (Small.const B R.n).mul h.gear.bound

omit [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ] in
lemma simSize : Knows m B s x fun i => (sim R (f i)).n :=
  Can.times (Can.wc R.n) h.gear.power (Small.const B R.n) h.gear.bound

variable (l : ρ) (j : α) (z : Space α) (X' : Layout (Minus j))
variable (hg : ∀ i, n i*R.n = (book X' r (f i)).n)
include hg

omit [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ] in
lemma batchSmall (hr : 0<R.n) :
    Small B n :=
  (h.gear.grid_small X' r).mono (fun i => by
    rw [← hg]
    exact Nat.le_mul_of_pos_right _ hr)

omit [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ] in
lemma batchSize (hr : 0<R.n) :
    Knows m B s x n :=
  ((h.gear.grid_size X' r).dvdW (Can.wc R.n) (h.gear.grid_small X' r)).cong
    (fun _ => rfl) (fun i => by rw [← hg]; exact Nat.mul_div_cancel _ hr)

omit [Fintype ρ] [DecidableEq ρ] in
lemma fill_read (a : ∀ i, Sim ρ (f i)) (b : ∀ i, Fin (n i))
    (hd : Knows m B s x fun i => (sim R (f i)).loc (a i))
    (ha : Knows m B s x fun i => (b i).val) :
    Has m B s (c cl) x fun i => fill l j z X' R (hg i) (v i) (b i) (a i) := by
  let L i := bits (f i)
  have hu := Can.addr_high (u:=a) (L:=fun _ => R) (R:=L) hd h.gear.power h.simSmall
  have hw := Can.addr_low (u:=a) (L:=fun _ => R) (R:=L) hd h.gear.power h.simSmall
  have hr : 0<R.n := lt_of_le_of_lt (Nat.zero_le _) (R.bd l)
  let C i := cut r (f i) (n i) X' R (hg i)
  let K i : Grid (Minus j) r (f i) × Bits (f i) :=
    (C i (b i,(a i).1),(a i).2)
  have hs := Can.addr_join (L:=fun i => Layout.std (n i)) (R:=fun _ => R)
    (u:=fun i => (b i,(a i).1)) ha hu (Can.wc R.n)
    (h.batchSmall j X' hg hr) (Small.const B R.n)
  have hm : Knows m B s x fun i => (book X' r (f i)).loc (K i).1 :=
    hs.cong (fun _ => rfl) (fun i => (cut_eq r (f i) (n i) X' R _ _).symm)
  have hk := h.gear.to_grid X r j X' z K hm hw
  exact h.read (fun i => (l,(peelBook j z r (f i)).symm (K i))) (Can.wc (R.loc l)) hk

omit [Fintype ρ] [DecidableEq ρ] in
omit [Fintype ρ] [DecidableEq ρ] in
lemma fill_ready (b : ∀ i, Fin (n i))
    (ha : Knows m B s x fun i => (b i).val) :
    Can m B s (simIn cl) x
      (fun i => loaded cl R (f i) (fill l j z X' R (hg i) (v i) (b i)))
      (fun i => (sim R (f i)).n) := by
  let W i := (sim R (f i)).n
  let V (i : ι) := fill l j z X' R (hg i) (v i) (b i)
  have hd : Can m B s (bundle cl) x (fun i => (sim R (f i)).tape (V i)) W := by
    let S := Σ i, Sim ρ (f i)
    let env (d : S) : T (p s w) := (x d.1,(sim R (f d.1)).loc d.2)
    have G := h.gather (fun d : S => d.1) env (t:=p s w) Can.first
    have hh := G.fill_read l j z X' (n:=fun d=>n d.1) (fun d => hg d.1)
      (fun d => d.2) (fun d => b d.1) Can.second
      (Can.first.then_do (ha.reindex (Sigma.fst (β:=fun i => Sim ρ (f i)))))
    have ht := Can.layout (t:=c cl) (P:=fun _ => 0)
      (L:=fun i => sim R (f i)) (v:=V) h.simSize hh h.simSmall
    simpa [W] using ht
  exact (h.gear.given.mono (fun i => Nat.zero_le (W i))).pair
    ((h.imag.mono (fun i => Nat.zero_le (W i))).pair hd)

-- compute a directional outcome from the packed answers (and from unchanged roles)
lemma direction_get (hn : z≠0) (hz : z j=1)
    (H : Has m B s (Ty.a (bundle cl)) x fun i => yieldTape l j z X' R (hg i) (v i))
    (a : ∀ i, Beach α ρ r (f i)) (ha : Knows m B s x fun i => (fleet X R r (f i)).loc (a i)) :
    Has m B s (c cl) x fun i => ferry r (f i) (.dir l z hn) (v i) (a i) := by
  obtain ⟨hx,hy⟩ := h.addrs a ha
  let C i := cut r (f i) (n i) X' R (hg i)
  let K i := peelBook j z r (f i) (a i).2
  let Q i := (C i).symm (K i).1
  let Y i := ((Layout.std (n i)).pair R).loc (Q i)
  obtain ⟨hd,he⟩ := h.gear.from_grid X r j X' z (fun i => (a i).2) hy
  have hY : Knows m B s x Y :=
    hd.cong (fun _ => rfl) (fun i => uncut_eq r (f i) (n i) X' R _ (K i).1)
  have ls : Small B fun i => n i * R.n :=
    (h.gear.grid_small X' r).mono (fun i => le_of_eq (hg i))
  have hA := Can.addr_high (L:=fun i => Layout.std (n i)) (R:=fun _ => R)
    (u:=Q) hY (Can.wc R.n) ls
  have hB := Can.addr_low (L:=fun i => Layout.std (n i)) (R:=fun _ => R)
    (u:=Q) hY (Can.wc R.n) ls
  let F i b := fill l j z X' R (hg i) (v i) b
  have hD := Can.fetch (t:=bundle cl) (L:=fun i => Layout.std (n i))
    (i:=fun i => (Q i).1) (v:=fun i b => (sim R (f i)).tape (whole (f i) (F i b))) H hA
  have hh := Can.fetch (t:=c cl) (L:=fun i => sim R (f i))
    (i:=fun i => ((Q i).2,(K i).2)) (v:=fun i => whole (f i) (F i (Q i).1))
    hD (Can.addr_join (L:=fun _ => R) (R:=fun i => bits (f i)) (u:=fun i => ((Q i).2,(K i).2))
      hB he h.gear.power (Small.const B R.n) h.gear.bound)
  apply Can.cases_code (q:=fun i => (a i).1) R hx
  intro r'
  by_cases hL : r'=l
  · refine (hh.reindex (fun i : {i // (a i).1=r'} => i.val)).cong (fun _ => rfl)
      (fun i => ?_)
    have ht := fill_result l j z hz hn (t:=n i.val)
      X' R (hg i.val) (v i.val) (a i.val).2
    have hC : (l,(a i.val).2) = (a i.val) := Prod.ext (i.property.trans hL).symm rfl
    exact ht.symm.trans (congr_arg _ hC)
  · refine ((h.read a hx hy).reindex (fun i : {i // (a i).1=r'} => i.val)).cong
      (fun _ => rfl) (fun i => ?_)
    have H : (a i.val).1≠l := fun hh => hL (i.property.symm.trans hh)
    simp only [ferry,Move.go,roleAct, H,ite_false, if_false, Prod.mk.eta]

end Rig
end
end
end PowerSaving.RAM

end OAI
end
end

section
section
namespace OAI
namespace PowerSaving.RAM
open Binary Matrix Ty Finset
noncomputable section

variable {α ρ : Type*} [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ]
variable {ι : Type U}

/-- Contract assumed on external calls *inside* the open body proof only. -/
def Contract (cl : Paint) (b : Bank (hatch cl) ι) (f T : ι → ℕ) (R : Layout ρ) :=
  ∀ i v, (b.use i (loaded cl R (f i) v)).OK ((sim R (f i)).tape (whole (f i) v))
             (T i) (b.ext i)

variable {m : Bool} {f n τ : ι → ℕ} {s : Ty} {x : ι → T s}
    {cl : Paint} {X : Layout α} {R : Layout ρ} {r : ℕ} {v : ∀ i, Grain α ρ r (f i)}
    {b : Bank (hatch cl) ι}

namespace Rig
variable (h : Rig m b.B f s x cl X R r v)
include h

lemma open_dir (hk : Contract cl b f τ R)
    (hg : ∀ i, n i*(sim R (f i)).n=(book X r (f i)).n)
    (l : ρ) (z : Space α) (hz : z≠0) :
    Able m b s (bundle cl) x
      (fun i => (fleet X R r (f i)).tape (ferry r (f i) (.dir l z hz) (v i)))
      (fun i => (fleet X R r (f i)).n) (fun i => n i*τ i) := by
  obtain ⟨j,hj⟩ := choose_pivot hz
  let X' := Layout.someLayout (Minus j)
  have he (i) : n i * R.n=(book X' r (f i)).n := by
    have hy : X'.n+1=X.n := by
      rw [← Layout.card X',← Layout.card X]; exact card_minus j
    have hz := hg i
    change n i*(R.n*2^f i) = 2^r*(2^f i)^X.n at hz
    change n i * R.n = 2^r*(2^f i)^X'.n
    rw [← hy,pow_succ, ← mul_assoc, ← mul_assoc] at hz
    exact Nat.eq_of_mul_eq_mul_right (by positivity) hz
  let w i := (fleet X R r (f i)).n
  let y i := yieldTape l j z X' R (he i) (v i)
  let sz i := (sim R (f i)).n
  let Tt := a (bundle cl)
  have hl : 0 < R.n := lt_of_le_of_lt (Nat.zero_le _) (R.bd l)
  have hy : Able m b s Tt x y w (fun i => n i*τ i) := by
    let arg (i) (k : Fin (n i)) := fill l j z X' R (he i) (v i) k
    let g (i) (k : Fin (n i)) := (sim R (f i)).tape (whole (f i) (arg i k))
    let I (i : ι) := Fin (n i)
    let E0 (d : Σ i, I i) := (x d.1,(d.2:ℕ))
    have hs : Able m (b.comap (Sigma.fst (β:=I))) (p s Ty.w) (bundle cl)
        E0 (fun d => g d.1 d.2) (fun d => sz d.1) (fun d => τ d.1) := by
      have HH := h.gather (Sigma.fst (β:=I)) E0 (t:=p s Ty.w) Can.first
      have Hp := HH.fill_ready l j z X' (n:=fun d=> n d.1) (fun d => he d.1)
        (fun d : Σ i,I i => d.2) Can.second
      have Hq : Able m (b.comap (Sigma.fst (β:=I))) (p s Ty.w) (simIn cl) E0
          (fun d => loaded cl R (f d.1) (arg d.1 d.2))
          (fun d => sz d.1) (fun _ => 0) := Able.of_can Hp
      have HG := Hq.comp (Able.use_call (ι:=Σ i,I i) (s:=simIn cl) (t:=bundle cl) (m:=m) (b:=b.comap (Sigma.fst (β:=I))) (Z:=fun d => τ d.1) (y:=fun d => g d.1 d.2)
        (fun d => hk d.1 (arg d.1 d.2)))
      simpa [Nat.zero_add] using HG
    have HT : Able m b s Ty.w x n (fun _=>0) (fun _=>0) :=
      Able.of_can (h.batchSize j X' he hl)
    have HH := Able.layout (L:=fun i => Layout.std (n i)) (v:=g) (t:=bundle cl)
      (P:=sz) (H:=τ) HT hs (h.batchSmall j X' he hl)
    refine HH.weaken ⟨2,fun i => ?_⟩ ?_
    · change 0+n i+n i*sz i+1 ≤ _
      have hj := hg i
      have hsz : sz i>0 := Nat.mul_pos hl (by change 0<2^(f i); positivity)
      have hy : n i*sz i ≤ w i :=
        calc
          _ = (book X r (f i)).n := hj
          _ ≤ R.n*(book X r (f i)).n := Nat.le_mul_of_pos_left _ hl
          _ = _ := rfl
      have gr : n i ≤ n i*sz i := Nat.le_mul_of_pos_right _ hsz
      omega
    · intro i; change 0+n i*τ i ≤ n i*τ i; omega
  let K := fun i => ferry r (f i) (.dir l z hz) (v i)
  have hh :
      Can m b.B (p s Tt) (bundle cl)
        (fun i => (x i,y i)) (fun i => (fleet X R r (f i)).tape (K i)) w := by
    let s' := p s Tt
    let env i : T s' := (x i,y i)
    have h' : Rig m b.B f s' env cl X R r v := h.gather id env Can.first
    refine h'.chart _ ?_
    let I (i : ι) := Beach α ρ r (f i)
    let u (d : Σ i, I i) : T (p s' Ty.w) := (env d.1,(fleet X R r (f d.1)).loc d.2)
    have HG := h'.gather (Sigma.fst (β:=I)) u (t:=p s' Ty.w) Can.first
    exact HG.direction_get l j z X' (n:=fun d => n d.1) (fun d => he d.1) hz hj
      (Can.snd Can.first) (fun d => d.2) Can.second
  exact hy.save_keep (Able.of_can hh)

lemma open_move (hk : Contract cl b f τ R)
    (hg : ∀ i, n i*(sim R (f i)).n=(book X r (f i)).n)
    (z : Move α ρ) :
    Able m b s (bundle cl) x
      (fun i => (fleet X R r (f i)).tape (ferry r (f i) z (v i)))
      (fun i => (fleet X R r (f i)).n) (fun i => toll z * n i * τ i) := by
  cases z with
  | localM M =>
    simpa [toll,Nat.zero_mul] using
      (show Able _ b _ _ _ _ _ _ from Able.of_can (b:=b) (h.point_cost M))
  | shift r z =>
    simpa [toll,Nat.zero_mul] using
      (show Able _ b _ _ _ _ _ _ from Able.of_can (b:=b) (h.shift_cost r z))
  | dir l z hz => simpa [toll,one_mul] using h.open_dir hk hg l z hz

lemma sweep (hk : Contract cl b f τ R)
    (hg : ∀ i, n i*(sim R (f i)).n=(book X r (f i)).n)
    (P : PWord α ρ) :
    Able m b s (bundle cl) x
      (fun i => (fleet X R r (f i)).tape (coastline r (f i) P (v i)))
      (fun i => (fleet X R r (f i)).n) (fun i => tally P * n i * τ i) := by
  induction P generalizing s v with
  | nil =>
    have ht := h.items.mono (W':=fun i => (fleet X R r (f i)).n) (fun _ => Nat.zero_le _)
    have hz := Able.of_can (b:=b) ht
    -- coast nil
    have hg (i j) : coastline r (f i) [] (v i) j=v i j := rfl
    simp only [tally,List.map_nil,List.sum_nil, Nat.zero_mul]
    exact hz
  | cons g pth ih =>
    let v' i := ferry r (f i) g (v i)
    let env i : T (Ty.p s (bundle cl)) := (x i,(fleet X R r (f i)).tape (v' i))
    have hk := h.gather id env (t:=Ty.p s (bundle cl)) Can.first
    have hl : Rig m b.B f (Ty.p s (bundle cl)) env cl X R r v' :=
      ⟨hk.gear,hk.imag,Can.second⟩
    have hh := ih hl
    have H := (h.open_move (b:=b) (τ:=τ) (by assumption) hg g).save_keep hh
    simpa only [coast_cons,tally,List.map_cons,List.sum_cons,_root_.add_mul] using H

end Rig
end
end PowerSaving.RAM

end OAI
end
end

section
section
namespace OAI
namespace PowerSaving.RAM
open Binary Ty Matrix Finset
noncomputable section

variable {α ρ : Type*} [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ]

section

variable (X : Layout α) (R : Layout ρ) (r f k : ℕ)
    (h : X.n*f+r=k)

def ebb (v : Sim ρ k → ℂ) : Grain α ρ r f :=
  fun j => v (j.1,serial X r f h j.2)
-- R not included in def

omit [DecidableEq α] [Fintype ρ] [DecidableEq ρ] in
lemma ebb_eq (v : Sim ρ k→ℂ) :
    (fleet X R r f).tape (ebb X r f k h v) = (sim R k).tape v := by
  refine Layout.verify (sim R k) _ 0 _ ?_ ?_
  · change R.n*(book X r f).n=R.n*(bits k).n
    rw [book_len, bits_len,h]
  · rintro ⟨a,j⟩
    obtain ⟨w,hw⟩ := (serial X r f h).surjective j
    subst j
    have hd : (sim R k).loc (a,serial X r f h w) = (fleet X R r f).loc (a,w) := by
      simp only [sim,fleet,Layout.pair_loc,book_len,serial_code, h,bits_len]
    rw [hd]
    apply Layout.read _ _ (a,w) _

lemma amplifies (p : PWord α ρ)
    (hp : ∀ v, walk f p v = multiAct f (fun _ => kernel α) v)
    (v : Sim ρ k → ℂ) :
    let e := ebb X r f k h v
    let z : Grain α ρ r f := fun i => chords r f (fun j => e (i.1,j)) i.2
    coastline r f p z = ebb X r f k h (whole k v) := by
  intro e z
  funext i
  unfold coastline
  rw [hp]
  exact (ripple_grid X r f h (fun j => v (i.1,j)) i.2).symm

end

section
variable {ι : Type U} {m : Bool}
    {k f n τ : ι → ℕ} {cl : Paint} {b : Bank (hatch cl) ι}
    {v : ∀ i, Sim ρ (k i)→ℂ}

/-- Body proof with fixed r. B need only dominate 2^k polynomially. -/
lemma amplify (m : Bool) (b : Bank (hatch cl) ι) (v : ∀ i, Sim ρ (k i) → ℂ)
    (X : Layout α) (R : Layout ρ) (r : ℕ)
    (hr : 3 ≤ X.n) (hq : ∀ i, X.n*f i+r=k i) (hd : r < X.n)
    (hc : ∀ i, n i*(sim R (f i)).n=2^k i)
    (hk : Contract cl b f τ R)
    (hB : Small b.B (fun i => 2^k i))
    (p : PWord α ρ) (hp : ∀ f v, walk f p v = multiAct f (fun _ => kernel α) v) :
    Able m b (simIn cl) (bundle cl) (fun i => loaded cl R (k i) (v i))
      (fun i => (sim R (k i)).tape (whole (k i) (v i)))
      (fun i => 2^k i) (fun i => tally p*n i*τ i) := by
  let W i := 2^k i
  let s := simIn cl
  let e (i : ι) := ebb X r (f i) (k i) (hq i) (v i)
  let z (i : ι) : Grain α ρ r (f i) :=
    fun j => chords r (f i) (fun l => e i (j.1,l)) j.2
  let sz i := (fleet X R r (f i)).n
  have hsz : Dom W sz := by
    refine ⟨R.n+1, fun i => ?_⟩
    unfold W sz fleet
    rw [Layout.pair_len, book_len,hq]
    simp only [mul_add,add_mul,mul_one,one_mul]
    gcongr <;> simp
  have hn (i : ι) : 0 < W i := pow_pos (by decide) _
  have hf (i) : f i ≤ k i := by
    have g := hq i
    have h := Nat.le_mul_of_pos_left (f i) (show 0 < X.n by omega)
    omega
  have hy (i) : k i ≤ W i := Nat.lt_two_pow_self.le
  have sd := hB.mono hy
  have sq := sd.mono hf
  let p2 i := 2^f i
  have hm : Small b.B p2 :=
    hB.mono (fun i => Nat.pow_le_pow_right (by omega) (hf i))
  have hcube (i) : p2 i ^ 3 ≤ W i := by
    unfold p2 W
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by omega)
    have hh : 3*f i ≤ X.n*f i := Nat.mul_le_mul_right _ hr
    have hg := hq i
    rw [mul_comm]
    omega
  let env (i : ι) := loaded cl R (k i) (v i)
  -- construct fields (f,p2)
  have hmf : Can m b.B s Ty.w env f W := by
    have ht : Can m b.B s Ty.w env k W := Can.first
    refine (ht.dvdW (Can.wc X.n) sd).cong (fun _ => rfl) ?_
    intro i
    rw [← hq,mul_comm X.n]
    exact Layout.div_join hd
  have hmp : Can m b.B s (Ty.p Ty.w Ty.w) env (fun i => (f i,p2 i)) W :=
    hmf.pair (hmf.wTwo sq hm (Dom.of_le (fun i => (hf i).trans (hy i))))
  let T1 := Ty.p s (Ty.p Ty.w Ty.w)
  let Y (i : ι) : T T1 := (env i,f i,p2 i)
  have hmx : Can m b.B T1 (Ty.a Ty.w) Y (fun i => xorTab (f i)) W :=
    (Can.xor_prepare (m:=m) (f:=f) (B:=b.B) (s:=T1) (x:=Y)
      (Can.fst Can.second) (Can.snd Can.second) sq hm).mono hcube
  let T2 := Ty.p T1 (Ty.a Ty.w)
  let Y' (i : ι) : T T2 := (Y i,xorTab (f i))
  have hG : Rig m b.B f T2 Y' cl X R r e := by
    have H : Has m b.B T2 s Y' env := Can.fst Can.first
    refine ⟨⟨?_,?_,Can.second,hm⟩,?_,?_⟩
    · exact Can.snd (Can.snd Can.first)
    · exact Can.fst (Can.snd Can.first)
    · exact H.snd.fst
    · exact H.snd.snd.cong (fun _ => rfl) (fun i => (ebb_eq ..).symm)
  have HH : Can m b.B T2 (bundle cl) Y' (fun i => (fleet X R r (f i)).tape (z i)) W :=
    hG.dots_cost.weaken hsz
  let pre (i) := (fleet X R r (f i)).tape (z i)
  let T3 := Ty.p T2 (bundle cl)
  let A (i) : T T3 := (Y' i,pre i)
  have Hg := hG.gather id A (t:=T3) Can.first
  have G : Rig m b.B f T3 A cl X R r z := ⟨Hg.gear,Hg.imag,Can.second⟩
  have Hy := G.sweep hk (n:=n)
    (fun i => by rw [book_len,hq]; exact hc i) p
  have heq (i) : coastline r (f i) p (z i) = ebb X r (f i) (k i) (hq i) (whole (k i) (v i)) :=
    amplifies X r (f i) (k i) (hq i) p (hp _) (v i)
  have ha (i) : (fleet X R r (f i)).tape (coastline r (f i) p (z i)) =
      (sim R (k i)).tape (whole (k i) (v i)) := by
    rw [heq]; exact ebb_eq ..
  have Ho := (Hy.weaken hsz (fun _ => le_rfl)).cong (fun _ => rfl) ha
  have Hx := (Able.of_can (b:=b) hmp).save_keep
    ((Able.of_can (b:=b) hmx).save_keep ((Able.of_can (b:=b) HH).save_keep Ho))
  simpa only [Nat.zero_add] using Hx

end
end
end PowerSaving.RAM

end OAI
end
end

section
section
namespace OAI
namespace PowerSaving.RAM
open Ty Binary Matrix Finset
noncomputable section

variable {ι : Type U} {m : Bool}

namespace Able
variable {r : Port} {b : Bank r ι} {s t : Ty} {x : ι → T s} {y : ι → T t}
  {W Z n : ι → ℕ}

/-- With a closed-code test. -/
lemma branch (h : Can m b.B s w x n W) (P : ι → Prop) (hp : ∀ i, n i=0 ↔ P i)
    (g : Able m (b.comap (fun i : {i // P i} => i.1)) s t
      (fun i => x i.1) (fun i => y i.1) (fun i => W i.1) (fun i => Z i.1))
    (k : Able m (b.comap (fun i : {i // ¬P i} => i.1)) s t
      (fun i => x i.1) (fun i => y i.1) (fun i => W i.1) (fun i => Z i.1)) :
    Able m b s t x y W Z := by
  let f (i : {i // n i=0}) : {i // P i} := ⟨i.1,(hp i.1).1 i.2⟩
  let j (i : {i // n i≠0}) : {i // ¬P i} :=
    ⟨i.1,(fun h => i.property ((hp i.1).2 h))⟩
  have H := Able.ifz (b:=b) (x:=x) (y:=y) (W:=W) (Z:=Z) (of_can h)
    (show Able m (b.comap (fun i : {i // n i=0} => i.1)) s t
      (fun i => x i.1) (fun i => y i.1) (fun i => W i.1) (fun i => Z i.1)
      from g.reindex f)
    (show Able m (b.comap (fun i : {i // n i≠0} => i.1)) s t
      (fun i => x i.1) (fun i => y i.1) (fun i => W i.1) (fun i => Z i.1)
      from k.reindex j)
  exact H.weaken ((Dom.self W).add (Dom.self W)) (fun i => by simp)

private def defaultProg (m : Bool) (s : Ty) : (t : Ty) → Prog m s t
  | .w => .atom (.lit 0)
  | .c f => .atom (.cz f)
  | .p v u => .fork (defaultProg m s v) (defaultProg m s u)
  | .a v => .tab (.atom (.lit 0)) (.comp (.atom .fst) (defaultProg m s v))

/-- Dispatch according to a bounded integer. -/
lemma dispatch (d : ℕ) (h : Can m b.B s w x n W)
    (hd : ∀ i, n i<d)
    (g : ∀ k<d, Able m (b.comap (fun i : {i // n i=k} => i.1)) s t
      (fun i => x i.1) (fun i => y i.1) (fun i => W i.1) (fun i => Z i.1)) :
    Able m b s t x y W Z := by
  have H (e : ℕ) (he : e≤d) :
      Able m (b.comap (fun i : {i // n i<e} => i.1)) s t
        (fun i => x i.1) (fun i => y i.1) (fun i => W i.1) (fun i => Z i.1) := by
    induction e with
    | zero =>
      refine ⟨.importClosed (defaultProg _ _ _),0,0,?_⟩
      rintro ⟨i,hi⟩
      exact (Nat.not_lt_zero _ hi).elim
    | succ e ih =>
      let G := {i // n i<e+1}
      let P (i : G) : Prop := n i.1=e
      refine Able.branch (n:=fun i : G => if n i.1=e then 0 else 1)
        ((h.reindex (fun i : G => i.1)).eqbit (Can.wc e)) P
        (by intro i; unfold P; split <;> simp_all) ?_ ?_
      · let f (i : {i:G // P i}) : {i // n i=e} := ⟨i.1.1,i.2⟩
        exact (g e (by omega)).reindex f
      · let f (i : {i:G // ¬P i}) : {i // n i<e} :=
          ⟨i.1.1,by have h : n i.1.1≠e := i.2; have := i.1.2; omega⟩
        exact (ih (by omega)).reindex f
  exact (H d le_rfl).reindex (fun i => ⟨i,hd i⟩)

end Able

section Base
variable {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
variable {B W : ι → ℕ}

-- Handles small tensor orders. all logical coordinates are fixed-size in this lemma.
lemma fixed_order (m : Bool) (B W : ι → ℕ) (cl : Paint) (k : ℕ) (R : Layout ρ)
    (v : ι→ Sim ρ k→ℂ) :
    Can m B (simIn cl) (bundle cl) (fun i => loaded cl R k (v i))
      (fun i => (sim R k).tape (whole k (v i))) W := by
  let L := sim R k
  let S (i : ι) := Sim ρ k
  let E1 i := loaded cl R k (v i)
  let E (d : Σ i, S i) : T (p (simIn cl) w) := (E1 d.1,L.loc d.2)
  let B1 (d : Σ i,S i) := B d.1
  let G (i) := whole k (v i)
  have h : Has m B1 (p (simIn cl) w) (c cl) E (fun d => G d.1 d.2) := by
    refine Can.cases_code (q:=Sigma.snd (β:=S)) L Can.second ?_
    intro l
    let K := {d : Σ i,S i // d.2=l}
    let B2 (d : K) := B d.1.1
    let E2 (d : K) := E d.1
    have Ha : Has m B2 (p (simIn cl) w) sc E2 (fun _ => Complex.I) :=
      Can.fst (Can.snd Can.first)
    have Hi (i j : F) :
        Has m B2 (p (simIn cl) w) sc E2 (fun _ => littleC i j) := by
      have h2 : Has m B2 (p (simIn cl) w) sc E2 (fun _ => (2:ℂ)) := by
        simpa using Can.cNat (m:=m) (s:=p (simIn cl) w) (B:=B2) (W:=fun _ => 0) (x:=E2) 2
      have hh := h2.inv (by simp)
      unfold littleC ca cb
      split
      · simp only [div_eq_mul_inv]; exact (Can.one.add Ha).mul hh
      · simp only [div_eq_mul_inv]; exact (Can.one.sub Ha).mul hh
    have hh (z : Bits k) :
        Has m B2 (p (simIn cl) w) (c cl) E2 (fun d => kernel (Fin k) l.2 z * v d.1.1 (l.1,z)) := by
      have hk := Can.fetch (α:=fun (_:K) => Sim ρ k) (i:=fun _ => (l.1,z))
        (t:=c cl) (m:=m) (x:=E2) (W:=fun _ => 0) (v:=fun d => v d.1.1)
        (B:=B2) (L:=fun _ => L) (s:=p (simIn cl) w)
        (Can.snd (Can.snd Can.first)) (Can.wc _)
      exact (Can.prod_cconst (v:=fun i _ => littleC (l.2 i) (z i))
        (fun i => Hi _ _)).mul hk
    refine (Can.sum_cconst hh).cong (fun _ => rfl) (fun i => ?_)
    exact congr_arg (G i.1.1) i.2.symm
  have H := Can.layout (L:=fun (_:ι) => L) (v:=G) (x:=E1) (P:=fun _ => 0)
    (W:=fun _ => 0) (α:=S) (t:=c cl) (m:=m) (B:=B) (s:=simIn cl)
    (Can.wc L.n) h (Small.const ..)
  exact H.weaken (Dom.const W (0+L.n+L.n*0))

lemma almost_fixed (m : Bool) (B W : ι → ℕ) (cl : Paint)
    (k : ι → ℕ) (K : ℕ) (hk : ∀ i,k i=K)
    (R : Layout ρ) (v : ∀ i, Sim ρ (k i)→ℂ) :
    Can m B (simIn cl) (bundle cl) (fun i => loaded cl R (k i) (v i))
      (fun i => (sim R (k i)).tape (whole (k i) (v i))) W := by
  have hg := funext hk
  subst k
  exact fixed_order m B W cl K R v

end Base
end
end PowerSaving.RAM

end OAI
end
end

section
section
namespace OAI

namespace PowerSaving.RAM
open Binary Matrix Ty Finset
noncomputable section

def threshold (u a : ℕ) := u*(a+1)
def batches (u a k : ℕ) := 2^(k-k/u-a)

def allot (u a D : ℕ) (k : ℕ) : ℕ :=
  if h : k/u<k ∧ threshold u a ≤ k then
    2^k + D*batches u a k*allot u a D (k/u)
  else 2^k
termination_by k

lemma down_lt {u k} (hu : 3≤u) {a} (hk : threshold u a ≤ k) :
    k/u<k := by
  unfold threshold at hk
  have hk' : k>0 := by
    have h : 0 < u*(a+1) := by positivity
    exact h.trans_le hk
  exact Nat.div_lt_self hk' (by omega)

lemma rounds_eq (u a k) (hu : 3≤u) (hk : threshold u a ≤ k) :
    batches u a k * (2^a*2^(k/u))=2^k := by
  have hh : a+1≤k/u := (Nat.le_div_iff_mul_le (by omega)).2 (by
    simpa [threshold,mul_comm] using hk)
  have hl : k/u*2≤k := calc
    _ ≤ k/u*u := Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := Nat.div_mul_le_self _ _
  unfold batches
  rw [← pow_add, ← pow_add]
  congr; omega

variable {α ρ : Type*} [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ]

/-- Parameters included in the open-code guarantee. -/
structure Desc (cl : Paint) (u a : ℕ) (R : Layout ρ) where
  k : ℕ
  v : Sim ρ k → ℂ
  use : Handler (hatch cl)
  tau : ℕ
  peak : ℕ
  works : threshold u a ≤ k →
    ∀ (v : Sim ρ (k/u)→ℂ), (use (loaded cl R (k/u) v)).OK
      ((sim R (k/u)).tape (whole (k/u) v)) tau peak

def funds {ρ} (cl : Paint) (u a : ℕ) (R : Layout ρ) :
    Bank (hatch cl) (Desc cl u a R) := ⟨fun i => 2^i.k, Desc.peak, Desc.use⟩

def charging {cl u a R} (D : ℕ) (i : Desc cl u a (R:Layout ρ)) :=
  if threshold u a ≤ i.k then D*batches u a i.k*i.tau else 0

lemma rec_body (cl : Paint) (m : Bool) (X : Layout α) (R : Layout ρ) (u a : ℕ)
    (hX : X.n=u) (hu : 3≤u) (hR : R.n=2^a) (p : PWord α ρ)
    (hp : ∀ f v, walk f p v = multiAct f (fun _ => kernel α) v) :
    let B := funds cl u a R
    Able m B (simIn cl) (bundle cl) (fun i => loaded cl R i.k i.v)
      (fun i => (sim R i.k).tape (whole i.k i.v)) B.B (charging (tally p)) := by
  intro B
  let Y := Desc cl u a R
  let K := threshold u a
  let x (i : Y) := loaded cl R i.k i.v
  have hx : Can m B.B (simIn cl) w x (fun i => i.k) B.B := Can.first
  apply Able.branch (hx.wlt (Can.wc K)) (fun i => K ≤ i.k)
    (fun i => by split <;> omega)
  -- big k. split according to r
  · let G := {i : Y // K ≤ i.k}
    let g (i : G) := i.1.k%u
    have hd (i : G) : g i<u := Nat.mod_lt _ (by omega)
    have hw : Small (fun i : G => B.B i.1) g :=
      (Small.const _ u).mono (fun i => (hd i).le)
    apply Able.dispatch (n:=g) u ((hx.reindex (fun i : G => i.1)).wmod (Can.wc u) hw) hd
    intro r hr
    let L := {i : G // g i=r}
    let l (i : L) : Y := i.1.1
    let T0 := B.comap l
    let k (i : L) := (l i).k
    let f (i : L) := k i/u
    let n (i : L) := batches u a (k i)
    have HH (i : L) : threshold u a ≤ k i := i.1.2
    have HK : Contract cl T0 f (fun i => (l i).tau) R :=
      fun i => (l i).works (HH i)
    have H := amplify (k:=k) (f:=f) (n:=n) m T0 (fun i => (l i).v)
      X R r (by omega) (fun i => by
        have h := Nat.div_add_mod (k i) u
        have hj : k i%u=r := i.2
        rw [hX,← hj]; exact h
        ) (by omega)
      (fun i => by
        change batches u a (k i)*(R.n*2^(k i/u))=2^k i
        rw [hR]
        exact rounds_eq u a _ hu (HH i)) HK (Small.self _) p hp
    exact H.mono (fun _ => le_rfl) (fun i => by
      change _ ≤ charging (tally p) (l i)
      have hi : threshold u a ≤ (l i).k := HH i
      rw [charging, ite_eq_left hi])
  · let L := {i : Y // ¬ K ≤ i.k}
    have hl (i : L) : i.1.k<K := Nat.lt_of_not_ge i.2
    apply Able.dispatch K (hx.reindex (fun i : L => i.1)) hl
    intro j hj
    let T0 := {i : L // i.1.k=j}
    let l (i : T0) := i.1.1
    let Q := B.comap l
    have H := almost_fixed m (fun i => Q.B i) (fun i => Q.B i) cl
      (fun i => (l i).k) j (fun i => i.2) R (fun i => (l i).v)
    exact (Able.of_can (b:=Q) H).mono (fun _ => le_rfl) (fun _ => Nat.zero_le _)

/-- Recursion closed. -/
theorem recurse_run (cl : Paint) (m : Bool) (X : Layout α) (R : Layout ρ) (u a : ℕ)
    (hX : X.n=u) (hu : 3≤u) (hR : R.n=2^a) (p : PWord α ρ)
    (hp : ∀ f v, walk f p v = multiAct f (fun _ => kernel α) v) {ι : Type*}
    (k : ι→ℕ) (v : ∀ i,Sim ρ (k i)→ℂ) :
    Can m (fun i => 2^k i) (simIn cl) (bundle cl) (fun i => loaded cl R (k i) (v i))
      (fun i => (sim R (k i)).tape (whole (k i) (v i)))
      (fun i => allot u a (tally p) (k i)) := by
  obtain ⟨body,C,d,hc⟩ := rec_body cl m X R u a hX hu hR p hp
  let D := tally p
  let maxwork (k : ℕ) := allot u a D k
  let c := 3*C+3
  let base : Prog m (simIn cl) (bundle cl) := .comp (.atom .snd) (.atom .snd)
  let fn := depthRun (base.run ()) body.run
  let P k := (2^k+2)^(d+1)
  have h (n : ℕ) (j : ℕ) (hj : j<n) (v : Sim ρ j → ℂ) :
      (fn n (loaded cl R j v)).OK ((sim R j).tape (whole j v)) (c*maxwork j) (max (P j) n) := by
    induction n generalizing j with
    | zero => omega
    | succ n ih =>
      let peak := max (P j) (n+1)
      let tau := c*maxwork (j/u)
      have pp (h : threshold u a ≤ j) (v : Sim ρ (j/u)→ℂ) :
          (fn n (loaded cl R (j/u) v)).OK ((sim R (j/u)).tape (whole (j/u) v)) tau peak := by
        have hi := down_lt hu h
        have he := ih (j/u) (by omega) v
        apply he.mono le_rfl
        have hh : 2^(j/u) ≤ 2^j := Nat.pow_le_pow_right (by omega) hi.le
        exact max_le_max (by unfold P; gcongr) (by omega)
      let i : Desc cl u a R := ⟨j,v,fn n,tau,peak,pp⟩
      have ht := hc i
      have H := ht.pay (t:=1) (z:=n+1) (le_trans
        (le_max_right (P j) (n+1))
        (show peak ≤ (funds cl u a R).cap d i from le_max_right _ _))
      -- step.run definition
      apply H.mono
      · change C*(2^j+1)+charging D i +1 ≤ c*allot u a D j
        have hh : 1 ≤ 2^j := Nat.one_le_pow j 2 (by omega)
        have hs : C*(2^j+1)+1 ≤ c*2^j := calc
          C*(2^j+1)+1 ≤ C*(2^j+2^j)+2^j := by gcongr
          _ ≤ _ := by
            dsimp [c]
            simp only [_root_.mul_add, _root_.add_mul]
            nlinarith
        unfold charging
        by_cases ha : threshold u a≤j
        · have hd : threshold u a ≤ i.k := ha
          rw [allot, dite_eq_left ⟨down_lt hu ha,ha⟩, ite_eq_left hd]
          change C*(2^j+1)+D*batches u a j*(c*allot u a D (j/u))+1 ≤ _
          have he : D*batches u a j*(c*allot u a D (j/u))
              = c*(D*batches u a j*allot u a D (j/u)) := by ring
          rw [he, _root_.mul_add c]; omega
        · have hd : ¬threshold u a ≤ i.k := ha
          rw [allot, dite_eq_right (fun hp => ha hp.2), ite_eq_right hd, Nat.add_zero]
          exact hs
      · change max _ peak ≤ peak
        apply max_le _ le_rfl
        exact (Small.pow_mono_degree (2^j) (show d≤d+1 by omega)).trans
          (le_max_left _ _)
  let W i := maxwork (k i)
  let B i := 2^k i
  let x i := loaded cl R (k i) (v i)
  let X1 i : Ty.T (Ty.p w (simIn cl)) := (k i+1,x i)
  have L : Can m B (Ty.p w (simIn cl)) (bundle cl)
      X1 (fun i => (sim R (k i)).tape (whole (k i) (v i))) W := by
    refine ⟨.descend base body,c+1,d+1,fun i => ?_⟩
    have hh := h (k i+1) (k i) (by omega) (v i)
    have hg : k i+1 ≤ P (k i) :=
      calc
        _ ≤ 2^(k i) := Nat.lt_two_pow_self
        _ ≤ (2^k i + 2)^1 := by simp
        _ ≤ _ := Small.pow_mono_degree _ (by omega)
    have H := hh.pay (t:=1) (z:=k i+1) (le_max_right ..)
    apply H.mono
    · change c*W i+1 ≤ _
      simp [_root_.add_mul, _root_.mul_add]
      omega
    · exact max_le (le_max_left ..) (hg.trans (le_max_left ..))
  have hsmall : Small B k :=
    (Small.self B).mono (fun i => Nat.lt_two_pow_self.le)
  have HE : Can m B (simIn cl) (Ty.p w (simIn cl)) x X1 W := by
    exact ((show Can m B (simIn cl) w x k W from Can.first).plus (Can.wc 1) hsmall (Small.const ..)).pair Can.id
  exact HE.then_do L

end
end PowerSaving.RAM

end OAI
end
end

section
section
namespace OAI

namespace PowerSaving.Cluster
open Finset Binary
/-! Binary network with 32 coordinates. Triple indicators omit two fixed pivots.
Unused ordered side pairs can also have storage assigned. -/

abbrev H := Fin 32
abbrev J := Fin 3
abbrev Blocks := J → H
abbrev Mask := Finset Blocks
def freeSet : Finset H := univ \ {0,1}
def tripSet := freeSet.powersetCard 3
abbrev Trip := ↑tripSet

lemma piv : (0:H) ≠ 1 := by decide

lemma trip_card (x : Trip) : x.val.card = 3 :=
  (Finset.mem_powersetCard.mp x.property).2

lemma trip_sub (x : Trip) : x.val ⊆ freeSet :=
  (Finset.mem_powersetCard.mp x.property).1

lemma num_trip : Fintype.card Trip = 4060 := by
  rw [Fintype.card_coe tripSet, tripSet, Finset.card_powersetCard]
  have hf : freeSet.card = 30 := by
    rw [freeSet, card_sdiff_of_subset (subset_univ _)]
    simp
  rw [hf, Nat.choose_eq_descFactorial_div_factorial]
  decide

def meet (x y : Trip) := (x.val ∩ y.val).card
def neighbor (x y : Trip) := meet x y = 0 ∨ meet x y = 2
instance (x y : Trip) : Decidable (neighbor x y) := by unfold neighbor; infer_instance

lemma meet_self (x : Trip) : meet x x=3 := by simp [meet, trip_card]
lemma meet_le (x y : Trip) (h : x≠y) : meet x y ≤ 2 := by
  unfold meet
  have hi := card_le_card (inter_subset_left (s₁:=x.val) (s₂:=y.val))
  by_contra he
  have hh : (x.val ∩ y.val).card = 3 := by have := trip_card x; omega
  have hx : x.val ∩ y.val = x.val :=
    eq_of_subset_of_card_le inter_subset_left (by simp [hh,trip_card])
  have hy : x.val ∩ y.val = y.val :=
    eq_of_subset_of_card_le inter_subset_right (by simp [hh,trip_card])
  exact h (Subtype.ext (hx.symm.trans hy))

def tip (x : Trip) : Space H := fun i => if i∈x.val then 1 else 0

/-- Also useful for scalar rows. -/
theorem meet_ind {R : Type*} [Semiring R] (x y : Trip) :
    ∑ i : H, ((if i ∈ x.val then (1:R) else 0)*(if i ∈ y.val then 1 else 0))
    = (meet x y:R) := by
  calc
    _ = ∑ i ∈ (univ:Finset H), (if i∈x.val∩y.val then (1:R) else 0) := by
      apply sum_congr rfl
      intro i hi
      by_cases hx : i∈x.val <;> by_cases hy : i∈y.val <;> simp [*]
    _ = ∑ i ∈ x.val∩y.val, (1:R) := by
      rw [← sum_filter]
      apply sum_congr _ (fun _ _ => rfl)
      ext; simp
    _ = _ := by simp [meet]

@[simp] theorem tip_unit (x : Trip) : dot (tip x) (tip x)=1 := by
  unfold dot tip
  rw [meet_ind, meet_self]
  decide

@[simp] theorem tip_zero (x : Trip) : tip x 0 = 0 := by
  have h : 0∉x.val := by intro hh; have := trip_sub x hh; simp [freeSet] at this
  simp [tip,h]
@[simp] theorem tip_one (x : Trip) : tip x 1 = 0 := by
  have h : 1∉x.val := by intro hh; have := trip_sub x hh; simp [freeSet] at this
  simp [tip,h]

theorem tip_orth (x y : Trip) (h : neighbor x y) :
    dot (tip x) (tip y)=0 := by
  unfold dot tip
  rw [meet_ind]
  obtain he|he := h <;> rw [he] <;> decide

def tripBase (x : Trip) : OBase H :=
  OBase.adapt (OBase.canonical H) 0 (tip x) (tip_unit x)
    (by simp [OBase.canonical])

@[simp] theorem tripBase_main (x : Trip) : (tripBase x).v 0 = tip x :=
  OBase.adapt_pivot _ _ _ _ _
@[simp] theorem tripBase_unused (x : Trip) : (tripBase x).v 1 = eu 1 :=
  OBase.adapt_other _ _ _ _ piv _ _ (by simp [OBase.canonical])

def pairBase (x y : Trip) : OBase H :=
  if h : neighbor x y then
    OBase.adapt (tripBase x) 1 (tip y) (tip_unit y) (by simp)
  else OBase.canonical H

@[simp] lemma pairBase_left (x y : Trip) (h : neighbor x y) :
    (pairBase x y).v 0 = tip x := by
  unfold pairBase; rw [dite_eq_left h]
  rw [OBase.adapt_other, tripBase_main]
  · exact piv.symm
  · simp [dot_symm (tip y), tip_orth x y h]

@[simp] lemma pairBase_right (x y : Trip) (h : neighbor x y) :
    (pairBase x y).v 1 = tip y := by
  unfold pairBase; rw [dite_eq_left h,OBase.adapt_pivot]

section Masks

/-- Rectangles: free past if e=true, fixed zero otherwise; select S in the current axis;
 future fixed zero. -/
def sets (j : J) (e : Bool) (s : Finset H) (i : J) : Finset H :=
  if i=j then s else if i<j ∧ e=true then univ else {0}

def rect (j : J) (e : Bool) (s : Finset H) : Mask :=
  Fintype.piFinset (sets j e s)

def future (j : J) (x : Blocks) := ∀ i : J, j < i → x i=0
def previous (j : J) (x : Blocks) := ∀ i : J, i<j → x i=0

lemma mem_rect (j : J) (e : Bool) (s : Finset H) (x) :
    x ∈ rect j e s ↔ future j x ∧ (e=false → previous j x) ∧ x j∈s := by
  rw [rect, Fintype.mem_piFinset]
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun hg i hi => ?_, by simpa [sets] using h j⟩
    · simpa [sets, ne_of_gt hi, not_lt.mpr hi.le] using h i
    · simpa [sets, hg, ne_of_lt hi] using h i
  · rintro ⟨hf,hg,hs⟩ i
    unfold sets
    rcases lt_trichotomy i j with h|h|h
    · cases e
      · simp [ne_of_lt h, hg rfl i h]
      · simp [ne_of_lt h,h]
    · subst i; simp [hs]
    · simp [ne_of_gt h, not_lt.mpr h.le, hf i h]

-- Label abbreviations (at fixed j)
def big (j : J) : Mask := rect j true univ
def belt (j : J) : Mask := big j \ rect j false univ
def xstart (j : J) (slot : H) : Mask := rect j true {slot}
def ystart (j : J) (slot : H) : Mask := xstart j slot \ rect j false {slot}
/-- Big minus P tensor the complement of the slot. -/
def xstep (j : J) (slot : H) : Mask := big j \ rect j false (univ \ {slot})
def ystep (j : J) (slot : H) : Mask := big j \ rect j false {slot}

theorem in_big (j : J) (x) : x ∈ big j ↔ future j x := by simp [big, mem_rect]
theorem in_belt (j : J) (x) : x ∈ belt j ↔ future j x ∧ ¬previous j x := by
  simp [belt, in_big, mem_rect]; tauto
theorem in_xstart (j : J) (slot : H) (x) :
    x∈xstart j slot ↔ future j x ∧ x j=slot := by simp [xstart,mem_rect]
theorem in_ystart (j : J) (slot : H) (x) :
    x∈ystart j slot ↔ future j x ∧ ¬previous j x ∧ x j=slot := by
  simp [ystart,in_xstart,mem_rect]; tauto
theorem in_xstep (j : J) (slot : H) (x) :
    x∈xstep j slot ↔ future j x ∧ (¬previous j x ∨ x j=slot) := by
  simp [xstep, in_big,mem_rect]; tauto
theorem in_ystep (j : J) (slot : H) (x) :
    x∈ystep j slot ↔ future j x ∧ (¬previous j x ∨ x j≠slot) := by
  simp [ystep, in_big,mem_rect]; tauto

lemma rect_le_big (j : J) (e : Bool) (s : Finset H) :
    rect j e s ⊆ big j :=
  fun k h => (in_big j k).2 ((mem_rect ..).1 h).1

lemma belt_drop (j : J) :
    (big j \ belt j).card = 32 := by
  have hs := rect_le_big j false univ
  have eq : big j \ belt j = rect j false univ := by
    ext k
    simp only [belt, mem_sdiff]
    have h : k ∈ rect j false univ → k∈big j := fun hh => hs hh
    tauto
  rw [eq, rect, Fintype.card_piFinset]
  rw [Finset.prod_eq_single j]
  · simp [sets]
  all_goals
    first | intro i _ hi; simp [sets, hi] | simp

/-- Compare frames by comparing the current base projectors. -/
lemma rect_proj {b d : J → OBase H} {j : J} {s t : Finset H}
    (hi : ∀ i, i ≠ j → b i = d i)
    (hh : (b j).mat s = (d j).mat t) (e : Bool) :
    (OBase.tensor b).mat (rect j e s) = (OBase.tensor d).mat (rect j e t) := by
  unfold rect
  rw [OBase.mat_rect,OBase.mat_rect]
  apply congrArg (fun f : J → Matrix H H F => digitProd f)
  funext k
  by_cases h : k=j
  · subst k; simpa [sets] using hh
  · simp [sets, h, hi k h]

lemma singleton_proj {b d : OBase H} {i k : H} (h : b.v i=d.v k) :
    b.mat {i}=d.mat {k} := by
  ext j l
  simp [OBase.mat, h]

lemma big_proj {b d : J → OBase H} {j : J} (hi : ∀ i, i ≠ j → b i = d i) :
    (OBase.tensor b).mat (big j) = (OBase.tensor d).mat (big j) :=
  rect_proj hi (by simp) _

lemma belt_proj {b d : J → OBase H} {j : J} (hi : ∀ i, i ≠ j → b i = d i) :
    (OBase.tensor b).mat (belt j) = (OBase.tensor d).mat (belt j) := by
  unfold belt
  rw [OBase.mat_sub _ _ _ (rect_le_big ..), OBase.mat_sub _ _ _ (rect_le_big ..),
    big_proj hi, rect_proj (s:=univ) (t:=univ) hi (by simp)]

lemma ystart_proj {b d : J → OBase H} {j : J} (hi : ∀ i, i ≠ j → b i = d i)
    {e f : H} (hh : (b j).v e=(d j).v f) :
    (OBase.tensor b).mat (ystart j e) = (OBase.tensor d).mat (ystart j f) := by
  have hs (e : H) : rect j false {e} ⊆ rect j true {e} := by
    intro k hk
    simp only [mem_rect] at *
    exact ⟨hk.1,(by simp),hk.2.2⟩
  have ht := rect_proj hi (singleton_proj hh)
  unfold ystart xstart
  rw [OBase.mat_sub _ _ _ (hs e), OBase.mat_sub _ _ _ (hs f), ht, ht]

lemma xstep_proj {b d : J → OBase H} {j : J} (hi : ∀ i, i ≠ j → b i = d i)
    {e f : H} (hh : (b j).v e=(d j).v f) :
    (OBase.tensor b).mat (xstep j e) = (OBase.tensor d).mat (xstep j f) := by
  unfold xstep
  rw [OBase.mat_sub _ _ _ (rect_le_big ..), OBase.mat_sub _ _ _ (rect_le_big ..), big_proj hi]
  congr 1
  apply rect_proj hi
  rw [OBase.mat_sub _ _ _ (subset_univ _), OBase.mat_sub _ _ _ (subset_univ _),
    singleton_proj hh]; simp

lemma ystep_proj {b d : J → OBase H} {j : J} (hi : ∀ i, i ≠ j → b i = d i)
    {e f : H} (hh : (b j).v e=(d j).v f) :
    (OBase.tensor b).mat (ystep j e) = (OBase.tensor d).mat (ystep j f) := by
  unfold ystep
  rw [OBase.mat_sub _ _ _ (rect_le_big ..), OBase.mat_sub _ _ _ (rect_le_big ..),
     big_proj hi, rect_proj hi (singleton_proj hh)]

end Masks

end PowerSaving.Cluster

end OAI
end
end

section
section
namespace OAI

/-! Scalar portion of one invocation. -/
namespace PowerSaving.Cluster
open Finset Binary Matrix
noncomputable section

abbrev Center := Unit ⊕ H
abbrev Side := Trip × Trip  -- ordered X trip, Y trip, including inactive pairs
abbrev Aux := Side ⊕ Center
abbrev XY := Trip ⊕ Trip
abbrev Box := XY ⊕ Aux
instance boxDec : DecidableEq Box := inferInstance

abbrev bx (i : Trip) : Box := .inl (.inl i)
abbrev byy (i : Trip) : Box := .inl (.inr i)
abbrev bs (s : Side) : Box := .inr (.inl s)

def vlocal : Matrix Side Trip ℚ := fun a b =>
  if (neighbor a.1 a.2 ∧ a.1 = b) then 1 else 0

def wgt (a b : Trip) : ℚ := ((meet a b:ℚ)-1)/2

def jlocal : Matrix Trip Side ℚ := fun a b =>
  if (neighbor b.1 b.2 ∧ a = b.2) then -wgt b.1 b.2 else 0

def glocal : Matrix Center Trip ℚ
  | .inl (), _ => 1
  | .inr i, b => if i∈b.val then 1 else 0

def rlocal (b : Trip) : Center → ℚ
  | .inl () => -1/2
  | .inr i => (if i∈b.val then 1 else 0)/2

abbrev rmat : Matrix Trip Center ℚ := Matrix.of rlocal

theorem rg_entry (x y : Trip) :
    (rmat * glocal) x y = wgt y x := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [rlocal, rmat, Matrix.of_apply, glocal, Finset.univ_unique,
    Finset.sum_singleton]
  unfold wgt
  rw [← meet_ind (R:=ℚ) y x]
  have ht (i : H) :
      ((if i∈x.val then (1:ℚ) else 0)/2)*(if i∈y.val then 1 else 0)
      = ((if i∈y.val then 1 else 0)*(if i∈x.val then 1 else 0))/2 := by ring
  simp_rw [ht]
  rw [← Finset.sum_div]
  ring

theorem jv_entry (x y : Trip) :
    (jlocal * vlocal) x y = if neighbor y x then -wgt y x else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (y,x)]
  · by_cases h : neighbor y x <;> simp [jlocal, vlocal,h]
  · intro b _ hb
    by_cases h : x=b.2
    · have hh : b.1 ≠ y := fun g => hb (Prod.ext g h.symm)
      simp [vlocal, hh]
    · simp [jlocal, h]
  · simp

/-- Crucial projection identity. -/
theorem rg_jv : rmat * glocal + jlocal * vlocal = 1 := by
  ext x y
  rw [Matrix.add_apply, rg_entry, jv_entry, one_apply]
  by_cases h : x=y
  · subst y
    norm_num [wgt, neighbor,meet_self]
  · rw [ite_eq_right h]
    split
    next hh => ring
    next hh =>
      have hj := meet_le y x (Ne.symm h)
      unfold neighbor at hh
      have eq : meet y x=1 := by omega
      simp [wgt,eq]

abbrev Q := Matrix Box Box ℚ

def takeAux (M : Matrix Aux XY ℚ) : Q := fromBlocks 0 0 M 0
def giveAux (M : Matrix XY Aux ℚ) : Q := fromBlocks 0 M 0 0

def eV : Q := takeAux (fromBlocks vlocal 0 0 0)
def eG : Q := takeAux (fromBlocks 0 0 glocal 0)
def eJ : Q := giveAux (fromBlocks 0 0 jlocal 0)
def eR : Q := giveAux (fromBlocks 0 0 0 rmat)

def eXY : Q := fromBlocks (fromBlocks 0 0 1 0 : Matrix XY XY ℚ) 0 0 0

theorem zero_VV : eV*eV=0 := by
  simp [eV, takeAux, fromBlocks_multiply]
theorem zero_GG : eG*eG=0 := by
  simp [eG, takeAux, fromBlocks_multiply]
theorem zero_JJ : eJ*eJ=0 := by
  simp [eJ, giveAux, fromBlocks_multiply]
theorem zero_RR : eR*eR=0 := by
  simp [eR, giveAux, fromBlocks_multiply]
theorem zero_XX : eXY*eXY=0 := by
  simp [eXY, fromBlocks_multiply]

/-- Multiplier from the eight rows (chronologically right to left). -/
def net : Q :=
  (((1-eV)*(1-eG))*((1+eJ)*(1+eR))) * (((1+eG)*(1+eV))*((1-eR)*(1-eJ)))

private theorem rect_commute {X Y : Q} (a : X*X=0) (b : Y*Y=0) (h : X*Y=0) :
    ((1-X)*(1+Y))*((1+X)*(1-Y))= 1+ Y*X := by
  simp only [_root_.add_mul, _root_.mul_add, _root_.sub_mul, _root_.mul_sub, one_mul, mul_one, h,b,a,zero_mul,mul_zero]
  abel

theorem net_eq : net = 1 + eXY := by
  let A := eG+eV
  let B := eJ+eR
  have ha : ((1-eV)*(1-eG):Q)=1-A := by
    have hh : eV*eG=0 := by simp [eV,eG,takeAux,fromBlocks_multiply]
    dsimp [A]
    simp [_root_.sub_mul,_root_.mul_sub,hh]; abel
  have hb : ((1+eJ)*(1+eR):Q)=1+B := by
    have hh : eJ*eR=0 := by simp [eR,eJ,giveAux,fromBlocks_multiply]
    dsimp [B]
    simp [_root_.add_mul,_root_.mul_add,hh]; abel
  have hc : ((1+eG)*(1+eV):Q)=1+A := by
    have hh : eG*eV=0 := by simp [eV,eG,takeAux,fromBlocks_multiply]
    dsimp [A]
    simp [_root_.add_mul,_root_.mul_add,hh]; abel
  have hd : ((1-eR)*(1-eJ):Q)=1-B := by
    have hh : eR*eJ=0 := by simp [eR,eJ,giveAux,fromBlocks_multiply]
    dsimp [B]
    simp [_root_.sub_mul,_root_.mul_sub,hh]; abel
  have ae : A = takeAux (fromBlocks vlocal 0 glocal 0) := by
    simp only [A, takeAux, eG,eV]; simp [fromBlocks_add]
  have be : B = giveAux (fromBlocks 0 0 jlocal rmat) := by
    simp only [B, giveAux, eJ,eR]; simp [fromBlocks_add]
  have h0 : A*A=0 := by rw [ae]; simp [takeAux,fromBlocks_multiply]
  have h1 : B*B=0 := by rw [be]; simp [giveAux,fromBlocks_multiply]
  -- A*B: B outputs only Y, ignored
  have hh : A*B=0 := by rw [ae,be]; simp [giveAux,takeAux,fromBlocks_multiply]
  have hj : B*A=eXY := by
    rw [ae,be]
    simp [giveAux,takeAux,fromBlocks_multiply, eXY, ← rg_jv, add_comm]
  rw [net,ha,hb,hc,hd,rect_commute h0 h1 hh,hj]

/-- Inverse partner. -/
theorem inv_one_add {X : Q} (hh : X*X=0) : (1+X)*(1-X)=1 := by
  simp [_root_.mul_sub, _root_.add_mul, hh]
theorem inv_one_sub {X : Q} (hh : X*X=0) : (1-X)*(1+X)=1 := by
  simp [_root_.mul_add, _root_.sub_mul, hh]

end
end PowerSaving.Cluster

end OAI
end
end

section
section
namespace OAI
namespace PowerSaving.Cluster
open Matrix Binary Finset

-- Throughout one invocation a product basis for each physical wire.
abbrev BoxBasis := Box → OBase Blocks
abbrev StartAxes := J → OBase H

def basisBox (j : J) (F : StartAxes) : BoxBasis
  | .inl (.inl i) | .inl (.inr i) => OBase.tensor (Function.update F j (tripBase i))
  | .inr (.inl s) => OBase.tensor (Function.update F j (pairBase s.1 s.2))
  | .inr (.inr _) => OBase.tensor (Function.update F j (OBase.canonical H))

abbrev Lab := Box → Mask
def stamp (x y s c d : Mask) : Lab
  | .inl (.inl _) => x
  | .inl (.inr _) => y
  | .inr (.inl p) => if neighbor p.1 p.2 then s else d
  | .inr (.inr _) => c

lemma stamp_mono {x₁ y₁ s₁ c₁ d₁ x₂ y₂ s₂ c₂ d₂ : Mask}
    (hx : x₁ ⊆ x₂) (hy : y₁ ⊆ y₂) (hs : s₁ ⊆ s₂)
    (hc : c₁ ⊆ c₂) (hd : d₁ ⊆ d₂) :
    ∀ r, stamp x₁ y₁ s₁ c₁ d₁ r ⊆ stamp x₂ y₂ s₂ c₂ d₂ r := by
  rintro ((x|y)|(s|c))
  · exact hx
  · exact hy
  · by_cases h : neighbor s.1 s.2
    · simpa only [stamp, ite_eq_left h] using hs
    · simpa only [stamp, ite_eq_right h] using hd
  · exact hc

def bp (j : J) := stamp (xstart j 0) (ystart j 0) ∅ ∅ ∅
def b0 (j : J) := stamp (xstart j 0) (ystart j 0) (ystart j 1) ∅ ∅
def b1 (j : J) := stamp (xstart j 0) (belt j) (ystart j 1) (belt j) ∅
def b2 (j : J) := stamp (xstep j 0) (belt j) (xstep j 0) (belt j) ∅
def b3 (j : J) := stamp (big j) (belt j) (xstep j 0) (big j) ∅
def b4 (j : J) := stamp (big j) (belt j) (xstep j 0) (belt j) ∅
def b5 (j : J) := stamp (big j) (ystep j 0) (ystep j 1) (belt j) ∅
def b6 (j : J) := stamp (big j) (ystep j 0) (ystep j 1) (big j) ∅
def b7 (j : J) := stamp (big j) (ystep j 0) (big j) (big j) ∅
def bend (j : J) := stamp (big j) (ystep j 0) univ univ univ

lemma inc_bp_b0 (j : J) : ∀ r, bp j r ⊆ b0 j r := by
  apply stamp_mono <;> first | exact fun _ h => h | simp


lemma inc_b0_b1 (j : J) : ∀ r, b0 j r ⊆ b1 j r := by
  apply stamp_mono <;> first | exact fun _ h => h | (try simp (config := { failIfUnchanged := false }))
  · intro k hk
    rw [in_belt]
    rw [in_ystart] at hk
    tauto

lemma inc_b1_b2 (j : J) : ∀ r, b1 j r ⊆ b2 j r := by
  apply stamp_mono <;> first | exact fun _ h => h | (try simp (config := { failIfUnchanged := false }))
  · intro k hk
    rw [in_xstep]
    rw [in_xstart] at hk
    tauto
  · intro k hk
    rw [in_xstep]
    rw [in_ystart] at hk
    tauto

lemma inc_b2_b3 (j : J) : ∀ r, b2 j r ⊆ b3 j r := by
  apply stamp_mono <;> first | exact fun _ h => h | (try simp (config := { failIfUnchanged := false }))
  · intro k hk
    rw [in_big]
    rw [in_xstep] at hk
    tauto
  · intro k hk
    rw [in_big]
    rw [in_belt] at hk
    tauto

lemma loss34 (j : J) :
    loss (b3 j) (b4 j)=33*32 := by
  -- exactly centers
  unfold loss
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [b3,b4,stamp,belt_drop]

lemma inc_b4_b5 (j : J) : ∀ r, b4 j r ⊆ b5 j r := by
  apply stamp_mono <;> first | exact fun _ h => h | (try simp (config := { failIfUnchanged := false }))
  · intro k hk
    rw [in_ystep]
    rw [in_belt] at hk
    tauto
  · intro k hk
    rw [in_ystep]
    rw [in_xstep] at hk
    -- if slot=0 then slot≠1
    obtain ⟨hf,h|h⟩ := hk
    · tauto
    · exact ⟨hf, Or.inr (by rw [h]; exact piv)⟩

lemma inc_b5_b6 (j : J) : ∀ r, b5 j r ⊆ b6 j r := by
  apply stamp_mono <;> first | exact fun _ h => h | (try simp (config := { failIfUnchanged := false }))
  · intro k hk
    rw [in_big]
    rw [in_belt] at hk
    tauto

lemma inc_b6_b7 (j : J) : ∀ r, b6 j r ⊆ b7 j r := by
  apply stamp_mono <;> first | exact fun _ h => h | (try simp (config := { failIfUnchanged := false }))
  · intro k hk
    rw [in_big]
    rw [in_ystep] at hk
    tauto

lemma inc_b7_bend (j : J) : ∀ r, b7 j r ⊆ bend j r := by
  apply stamp_mono <;> first | exact fun _ h => h | simp


/-- A support condition checks the Gate/projection interaction. -/
def syncBox (j : J) (F : StartAxes) (L : Lab) (Q : Matrix Box Box ℚ) :=
  ∀ i k, Q i k ≠ 0 →
    ((basisBox j F i).mat (L i)) = ((basisBox j F k).mat (L k))

lemma upd_same (j : J) (F : StartAxes) (u v : OBase H) :
    ∀ k, k ≠ j → Function.update F j u k = Function.update F j v k := by
  intro k h; simp [Function.update_of_ne h]

lemma sync_J (j : J) (F : StartAxes) (L : Lab)
    (h : ∀ a : Side, neighbor a.1 a.2 →
      (basisBox j F (byy a.2)).mat (L (byy a.2)) =
      (basisBox j F (bs a)).mat (L (bs a))) :
    syncBox j F L eJ := by
  rintro ((x|y)|(s|c)) ((x'|y')|(s'|c')) hh <;>
    simp only [eJ, giveAux, Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
               Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,
               Matrix.zero_apply, ne_eq, not_true] at hh
  unfold jlocal at hh
  split at hh
  next he =>
    have eq := he.2
    subst y
    exact h s' he.1
  next he => contradiction

lemma sync_R (j : J) (F : StartAxes) {x s c d}
    (hc : c=belt j) : syncBox j F (stamp x (belt j) s c d) eR := by
  subst c
  rintro ((x|y)|(s|c)) ((x'|y')|(s'|c')) hh <;>
    simp only [eR, giveAux, Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
               Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,
               Matrix.zero_apply, ne_eq, not_true] at hh
  apply belt_proj
  exact upd_same j F _ _  -- match?

lemma sync_V (j : J) (F : StartAxes) (L : Lab)
    (h : ∀ a : Side, neighbor a.1 a.2 →
      (basisBox j F (bs a)).mat (L (bs a)) =
      (basisBox j F (bx a.1)).mat (L (bx a.1))) :
    syncBox j F L eV := by
  rintro ((x|y)|(s|c)) ((x'|y')|(s'|c')) hh <;>
    simp only [eV,takeAux, Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
               Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,
               Matrix.zero_apply, ne_eq, not_true] at hh
  unfold vlocal at hh
  split at hh
  next he =>
    have eq := he.2
    subst x'
    exact h s he.1
  next he => contradiction

lemma sync_G (j : J) (F : StartAxes) {s y c d}
    (hc : c=big j) : syncBox j F (stamp (big j) y s c d) eG := by
  subst c
  rintro ((x|y)|(s|c)) ((x'|y')|(s'|c')) hh <;>
    simp only [eG,takeAux, Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
               Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,
               Matrix.zero_apply, ne_eq, not_true] at hh
  apply big_proj; exact upd_same j F _ _

lemma sync0 (j : J) (F : StartAxes) : syncBox j F (b0 j) eJ := by
  apply sync_J
  intro p h
  simp only [b0,  stamp, ite_eq_left h, basisBox]
  apply ystart_proj (upd_same j F _ _)
  simp [h]
lemma sync1 (j : J) (F : StartAxes) : syncBox j F (b1 j) eR :=
  sync_R j F rfl
lemma sync2 (j : J) (F : StartAxes) : syncBox j F (b2 j) eV := by
  apply sync_V
  intro p h
  simp only [b2, stamp,ite_eq_left h,basisBox]
  apply xstep_proj (upd_same j F _ _)
  simp [h]
lemma sync3 (j : J) (F : StartAxes) : syncBox j F (b3 j) eG :=
  sync_G j F rfl
lemma sync4 (j : J) (F : StartAxes) : syncBox j F (b4 j) eR :=
  sync_R j F rfl
lemma sync5 (j : J) (F : StartAxes) : syncBox j F (b5 j) eJ := by
  apply sync_J
  intro p h
  simp only [b5, stamp,ite_eq_left h,basisBox]
  apply ystep_proj (upd_same j F _ _)
  simp [h]
lemma sync6 (j : J) (F : StartAxes) : syncBox j F (b6 j) eG :=
  sync_G j F rfl
lemma sync7 (j : J) (F : StartAxes) : syncBox j F (b7 j) eV := by
  apply sync_V
  intro p h
  simp only [b7, stamp,ite_eq_left h,basisBox]
  exact big_proj (upd_same j F _ _)

end PowerSaving.Cluster

end OAI
end
end

section
section
namespace OAI

namespace PowerSaving.Cluster
open Matrix Binary Finset
noncomputable section

/-- Conveniently prove the shear and inverse-transpose shear together. -/
def DPath (j : J) (F : StartAxes) (s t : Lab) (M : Q) (d : ℕ) : Prop :=
  let A := basisBox j F
  ∃ N : Q, M * N = 1 ∧ Path A s t (actPoint M) d ∧ Path A s t (actPoint Nᵀ) d

lemma rat_if (P : Prop) [Decidable P] :
    (((if P then 1 else 0):ℚ):ℂ) = if P then 1 else 0 := by split <;> simp_all

lemma ap_one : actPoint (1:Q) = id := by
  funext x i
  unfold actPoint
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [one_apply,Ne.symm h]
  · simp
lemma ap_mul (M N : Q) :
    actPoint (M*N) = actPoint M ∘ actPoint N := by
  funext x i
  simp only [actPoint, Function.comp_apply, Matrix.mul_apply, Rat.cast_sum, Rat.cast_mul,
    sum_mul,mul_sum,_root_.mul_assoc]
  rw [sum_comm]

namespace DPath
variable {j : J} {F : StartAxes} {s t u : Lab} {M N : Q} {d e : ℕ}

lemma of_id (h : Path (basisBox j F) s t id d) : DPath j F s t 1 d := by
  refine ⟨1,mul_one _,?_,?_⟩ <;> simpa [ap_one]

lemma trans (a : DPath j F s t M d) (b : DPath j F t u N e) :
    DPath j F s u (N*M) (d+e) := by
  obtain ⟨x,hx,hm,hn⟩ := a
  obtain ⟨y,hy,hl,hk⟩ := b
  refine ⟨x*y,?_,?_,?_⟩
  · rwa [Matrix.mul_assoc, ← Matrix.mul_assoc M, hx, one_mul]
  · rw [ap_mul]
    exact hm.trans hl
  · rw [transpose_mul, ap_mul]
    exact hn.trans hk

lemma paired (h : M*M=0) (g : syncBox j F s M) :
    DPath j F s s (1+M) 0 ∧ DPath j F s s (1-M) 0 := by
  have cond (i k) (h : M i k≠0) :
      frame (basisBox j F i) (s i) = frame (basisBox j F k) (s k) :=
    frame_congr _ _ _ _ (g i k h)
  constructor
  · refine ⟨1-M,inv_one_add h,Path.gate _ ?_,Path.gate _ ?_⟩
    · intro i k h
      by_cases hik : i=k
      · subst k; rfl
      · apply cond i k; simpa [one_apply,hik] using h
    · intro i k h
      by_cases hik : k=i
      · subst k; rfl
      · exact (cond k i (by simpa [one_apply,hik] using h)).symm
  · refine ⟨1+M,inv_one_sub h,Path.gate _ ?_,Path.gate _ ?_⟩
    · intro i k h
      by_cases hik : i=k
      · subst k; rfl
      · apply cond i k; simpa [one_apply,hik] using h
    · intro i k h
      by_cases hik : k=i
      · subst k; rfl
      · exact (cond k i (by simpa [one_apply,hik] using h)).symm

lemma rise (g : ∀ i, s i ⊆ t i) : DPath j F s t 1 0 :=
  of_id (Path.inc _ g)

end DPath

theorem invocation_path (j : J) (F : StartAxes) :
    DPath j F (bp j) (bend j) (1+eXY) (33*32) := by
  have h0 := DPath.paired zero_JJ (sync0 j F) |>.2
  have h1 := DPath.paired zero_RR (sync1 j F) |>.2
  have h2 := DPath.paired zero_VV (sync2 j F) |>.1
  have h3 := DPath.paired zero_GG (sync3 j F) |>.1
  have h4 := DPath.paired zero_RR (sync4 j F) |>.1
  have h5 := DPath.paired zero_JJ (sync5 j F) |>.1
  have h6 := DPath.paired zero_GG (sync6 j F) |>.2
  have h7 := DPath.paired zero_VV (sync7 j F) |>.2
  have rise : ∀ {u v : Lab}, (∀ i, u i ⊆ v i) → DPath j F u v 1 0 := fun h => DPath.rise h
  have down : DPath j F (b3 j) (b4 j) 1 (33*32) := by
    rw [← loss34 j]; exact DPath.of_id (Path.reframe ..)
  have H0 := (rise (inc_bp_b0 j)).trans h0
  have H1 := H0.trans (rise (inc_b0_b1 j)) |>.trans h1
  have H2 := H1.trans (rise (inc_b1_b2 j)) |>.trans h2
  have H3 := H2.trans (rise (inc_b2_b3 j)) |>.trans h3
  have H4 := H3.trans down |>.trans h4
  have H5 := H4.trans (rise (inc_b4_b5 j)) |>.trans h5
  have H6 := H5.trans (rise (inc_b5_b6 j)) |>.trans h6
  have H7 := H6.trans (rise (inc_b6_b7 j)) |>.trans h7
  have Hl := H7.trans (rise (inc_b7_bend j))
  rw [← net_eq, net]
  simpa only [← Matrix.mul_assoc,mul_one,one_mul,Nat.zero_add,Nat.add_zero] using Hl

/-- Induced logical actions. -/
def forward (x : Box→ℂ) : Box→ℂ
  | .inl (.inr i) => x (byy i) + x (bx i)
  | r => x r

def backward (x : Box→ℂ) : Box→ℂ
  | .inl (.inl i) => x (bx i) - x (byy i)
  | r => x r

lemma ap_add (M N : Q) (x : Box→ℂ) (r : Box) :
    actPoint (M+N) x r = actPoint M x r + actPoint N x r := by
  simp [actPoint, _root_.add_mul,sum_add_distrib]
lemma ap_sub (M N : Q) (x : Box→ℂ) (r : Box) :
    actPoint (M-N) x r = actPoint M x r - actPoint N x r := by
  simp [actPoint, _root_.sub_mul,sum_sub_distrib]

lemma ap_f : actPoint (1+eXY)=forward := by
  funext x i
  rw [ap_add, ap_one]
  rcases i with ((i|i)|(i|i)) <;>
    simp [actPoint, Fintype.sum_sum_type, eXY, one_apply, rat_if, ite_mul, forward]

lemma ap_b : actPoint (1-eXY)ᵀ=backward := by
  funext x i
  rw [transpose_sub, transpose_one, ap_sub, ap_one]
  rcases i with ((i|i)|(i|i)) <;>
    simp [actPoint, Fintype.sum_sum_type, eXY, one_apply, rat_if, ite_mul, backward]

theorem invocation (j : J) (F : StartAxes) :
    Path (basisBox j F) (bp j) (bend j) forward (33*32) ∧
    Path (basisBox j F) (bp j) (bend j) backward (33*32) := by
  obtain ⟨N, hN, H, G⟩ := invocation_path j F
  have h : N=1-eXY := by
    calc
      N = ((1-eXY)*(1+eXY))*N := by rw [inv_one_sub zero_XX, one_mul]
      _ = _ := by rw [Matrix.mul_assoc,hN,mul_one]
  subst N
  exact ⟨ap_f ▸ H,ap_b ▸ G⟩
end
end PowerSaving.Cluster

end OAI
end
end

section
section
namespace OAI
namespace PowerSaving.Binary
open Matrix Finset
noncomputable section
variable {α ρ σ : Type*} [Fintype α] [DecidableEq α]
  [Fintype ρ] [DecidableEq ρ] [Fintype σ] [DecidableEq σ]

/-- Portion of sigma occupied by the smaller network. -/
def covered (e : ρ ↪ σ) := univ.map e

omit [DecidableEq ρ] [Fintype σ] [DecidableEq σ] in
theorem cover_iff (e : ρ ↪ σ) (i : σ) : i ∈ covered e ↔ ∃ j, e j=i := by simp [covered]

private def src (e : ρ ↪ σ) {i : σ} (h : i∈covered e) : ρ :=
  Classical.choose ((cover_iff ..).mp h)

omit [DecidableEq ρ] [Fintype σ] [DecidableEq σ] in
private theorem src_spec (e : ρ ↪ σ) {i : σ} (h : i∈covered e) :
    e (src e h) = i := Classical.choose_spec ((cover_iff e i).mp h)

omit [DecidableEq ρ] [Fintype σ] [DecidableEq σ] in
private theorem src_self (e : ρ ↪ σ) (i : ρ) (h : e i ∈ covered e) :
    src e h = i := e.injective (src_spec e h)

def wide (e : ρ ↪ σ) (M : Matrix ρ ρ ℚ) : Matrix σ σ ℚ :=
  fun i j => if h : i∈covered e then if h' : j∈covered e then M (src e h) (src e h') else 0
    else if i=j then 1 else 0

omit [DecidableEq ρ] [Fintype σ] in
theorem wide_both (e : ρ ↪ σ) (M : Matrix ρ ρ ℚ) (i j : ρ) :
    wide e M (e i) (e j)=M i j := by simp [wide,src_self,covered]

omit [DecidableEq ρ] in
theorem wide_in (e : ρ ↪ σ) (M : Matrix ρ ρ ℚ) (i : ρ) (x : σ→ℂ) :
    actPoint (wide e M) x (e i) = actPoint M (x ∘ e) i := by
  unfold actPoint
  rw [← Finset.sum_add_sum_compl (covered e)]
  have hz : ∑ j ∈ (covered e)ᶜ, (wide e M (e i) j : ℂ) * x j = 0 := by
    apply sum_eq_zero
    intro j hj
    replace hj := mem_compl.mp hj
    have h : e i ∈ covered e := by simp [covered]
    simp [wide,h,hj]
  rw [hz, add_zero, covered, sum_map]
  simp [wide_both]

omit [DecidableEq ρ] in
theorem wide_out (e : ρ ↪ σ) (M : Matrix ρ ρ ℚ) (x : σ→ℂ) {i : σ} (h : i ∉ covered e) :
    actPoint (wide e M) x i = x i := by
  unfold actPoint
  rw [Finset.sum_eq_single i]
  · simp [wide,h]
  · intro j _ g; simp [wide,h, Ne.symm g]
  · simp

def Move.over (e : ρ ↪ σ) : Move α ρ → Move α σ
  | .localM M => .localM (wide e M)
  | .dir r z nz => .dir (e r) z nz
  | .shift r z => .shift (e r) z

theorem go_over (e : ρ ↪ σ) (m : Move α ρ) (f : ℕ) (x : Data α σ f) :
    (m.over e |>.go f x) ∘ e = m.go f (x ∘ e) := by
  funext i
  cases m with
  | localM M =>
    funext j; exact wide_in e M i _
  | dir => simp [Move.over,Move.go, Function.comp, roleAct]
  | shift => simp [Move.over,Move.go, Function.comp, roleAct]

omit [DecidableEq ρ] in
theorem go_out (e : ρ ↪ σ) (m : Move α ρ) (f : ℕ)
    (x : Data α σ f) {i : σ} (h : i ∉ covered e) :
    ((m.over e).go f x) i = x i := by
  have hh (j : ρ) : i ≠ e j := fun g => h ((cover_iff ..).2 ⟨j,g.symm⟩)
  cases m with
  | localM M => funext j; exact wide_out e M _ h
  | dir => simp [Move.over,Move.go,roleAct, hh]
  | shift => simp [Move.over,Move.go,roleAct, hh]

theorem walk_over (e : ρ ↪ σ) (p : PWord α ρ) (f : ℕ) (x : Data α σ f) :
    walk f (p.map (Move.over e)) x ∘ e = walk f p (x ∘ e) := by
  induction p generalizing x with
  | nil => rfl
  | cons m p ih =>
    change walk _ _ _ ∘ e = walk f p (m.go f (x∘e))
    rw [← go_over]
    exact ih _

omit [DecidableEq ρ] in
theorem walk_out (e : ρ ↪ σ) (p : PWord α ρ) (f : ℕ) (x : Data α σ f)
    {i : σ} (h : i ∉ covered e) :
    walk f (p.map (Move.over e)) x i = x i := by
  induction p generalizing x with
  | nil => rfl
  | cons m p ih =>
    exact (ih _).trans (go_out e m f _ h)

namespace Path

theorem lift (e : ρ ↪ σ) (A : σ → OBase α) {s t : σ → Finset α}
    {g : (σ→ℂ) → (σ→ℂ)} {h : (ρ→ℂ) → (ρ→ℂ)} {d : ℕ}
    (q : Path (A ∘ e) (s ∘ e) (t ∘ e) h d)
    (hin : ∀ x, (g x) ∘ e = h (x ∘ e)) (hout : ∀ x i, i∉covered e → g x i=x i)
    (he : ∀ i, i∉covered e → s i = t i) :
    Path A s t g d := by
  obtain ⟨p,hp,ha⟩ := q
  refine ⟨p.map (Move.over e),?_,?_⟩
  · have hm (s : σ → Finset α) :
        mass s = mass (s ∘ e) + ∑ i ∈ (covered e)ᶜ, (s i).card := by
      unfold mass
      nth_rw 1 [← Finset.sum_add_sum_compl (covered e)]
      rw [covered, sum_map]
      rfl
    have hh : ∑ i ∈ (covered e)ᶜ, (s i).card = ∑ i ∈ (covered e)ᶜ, (t i).card := by
      apply sum_congr rfl; intro i hi; rw [he i (mem_compl.mp hi)]
    rw [hm,hm,hh]
    have ht : toll ∘ (Move.over (α:=α) e) = toll := funext (fun i => by cases i <;> rfl)
    have hz : tally (p.map (Move.over e)) = tally p := by simp [tally,ht]
    rw [hz]; omega
  · intro f x
    have frame_cont (s : σ → Finset α) (x : Data α σ f) :
        withFrame A s f x ∘ e = withFrame (A∘e) (s∘e) f (x∘e) := rfl
    have point_cont :
        point f g x ∘ e = point f h (x ∘ e) := by
      funext i j
      exact congr_fun (hin _) i
    funext i
    by_cases hm : i∈covered e
    · obtain ⟨j,rfl⟩ := (cover_iff ..).mp hm
      exact congr_fun (show walk f _ _ ∘ e = withFrame A t f _ ∘ e by
        rw [walk_over,frame_cont, ha,frame_cont,point_cont]) j
    · rw [walk_out e p _ _ hm]
      unfold withFrame multiAct
      simp only [he i hm]
      apply congrArg
      funext j
      exact (hout (fun r => x r j) i hm).symm

section Parallel

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Compose paths on disjoint sets of roles. -/
theorem parallel (e : J → ρ ↪ σ)
    (dis : ∀ i j, i ≠ j → ∀ r ∈ covered (e i), r ∉ covered (e j))
    (A : σ → OBase α) {s t : σ → Finset α} {d : J → ℕ}
    {g : (σ→ℂ)→(σ→ℂ)} {h : J → (ρ→ℂ) → (ρ→ℂ)}
    (q : ∀ i, Path (A ∘ e i) (s ∘ e i) (t ∘ e i) (h i) (d i))
    (hin : ∀ i x, (g x) ∘ e i = h i (x ∘ e i))
    (hout : ∀ x r, (∀ i, r∉covered (e i)) → g x r=x r)
    (he : ∀ r, (∀ i, r∉covered (e i)) → s r=t r) :
    Path A s t g (∑ i, d i) := by
  let u (j : Finset J) := j.biUnion fun i => covered (e i)
  let l (j : Finset J) (r : σ) := if r∈u j then t r else s r
  let k (j : Finset J) (x : σ→ℂ) (r : σ) := if r∈u j then g x r else x r
  have hh (j : Finset J) : Path A s (l j) (k j) (∑ i ∈ j, d i) := by
    induction j using Finset.induction with
    | empty =>
      simp only [k,l,u,biUnion_empty,notMem_empty,ite_false, if_false,sum_empty]
      exact Path.refl
    | insert i j hi ih =>
      have hiu (r) (hr : r∈covered (e i)) : r ∉ u j := by
        intro hg
        obtain ⟨w,hw,he'⟩ := mem_biUnion.mp hg
        have hw' : i ≠ w := fun hh => hi (hh ▸ hw)
        exact dis _ _ hw' r hr he'
      have hui (r) : r∈u (insert i j) ↔ r∈covered (e i) ∨ r∈u j := by
        simp [u]
      let fn (x : σ→ℂ) (r : σ) := if r∈covered (e i) then g x r else x r
      have compi (x) : fn x ∘ e i = h i (x∘e i) := by
        rw [← hin]
        funext j; simp [fn,covered]
      have gg : Path A (l j) (l (insert i j)) fn (d i) := by
        apply Path.lift (e i) A (h:=h i) _ compi
        · intro x l hl; simp [fn,hl]
        · intro r hr; simp [l,hui,hr]
        · have eq1 : l j ∘ e i = s ∘ e i := by
            funext r
            have h : e i r ∈ covered (e i) := by simp [covered]
            simp [l, hiu _ h]
          have eq2 : l (insert i j) ∘ e i = t ∘ e i := by
            funext r
            have h : e i r ∈ covered (e i) := by simp [covered]
            simp [l,hui,h]
          rw [eq1,eq2]; apply q
      have cmp : fn ∘ k j = k (insert i j) := by
        funext x r
        by_cases hqr : r ∈ covered (e i)
        · obtain ⟨r,rfl⟩ := (cover_iff ..).mp hqr
          change fn (k j x) _ = _
          have eq : k j x ∘ e i = x ∘ e i := by
            funext r
            have h : e i r ∈ covered (e i) := by simp [covered]
            simp [k,hiu _ h]
          have H := congr_fun (show fn (k j x) ∘ e i = g x ∘ e i by rw [compi,eq,hin]) r
          exact H.trans (by simp [k,hui,hqr])
        · simp [Function.comp,k,fn,hui,hqr]
      rw [sum_insert hi,add_comm]
      rw [← cmp]
      exact ih.trans gg
  have ha (r) : r∉u univ ↔ ∀ i, r∉covered (e i) := by simp [u]
  have eq1 : l univ = t := by
    funext r; by_cases h : r∈u univ
    · simp [l,h]
    · simp [l,h,he r ((ha r).1 h)]
  have eq2 : k univ = g := by
    funext x r; by_cases h : r∈u univ
    · simp [k,h]
    · simp [k,h,hout x r ((ha r).1 h)]
  have H := hh univ
  rwa [eq1,eq2] at H

end Parallel
end Path
end
end PowerSaving.Binary

end OAI
end
end

section
section
namespace OAI

namespace PowerSaving.Cluster
open Binary Finset Matrix

abbrev Key := J → Trip
abbrev Other (j : J) := {i : J // i≠j} → Trip
abbrev Across := Key ⊕ Key
abbrev AllAux := Σ j:J, Other j × Aux

def nrRoles : ℕ := 2*4060^3 + 3*4060^2*(4060^2+33)
def tower : ℕ := 2^50
def mcol : ℕ := 32^3
def bankSave : ℕ := 2*4060^2*(4060 - 3*32*33)

abbrev Spare := Fin (tower - nrRoles)
abbrev Role := Across ⊕ (AllAux ⊕ Spare)
instance keyDec : DecidableEq Key := inferInstance
instance otherDec (j : J) : DecidableEq (Other j) := inferInstance
instance auxDec : DecidableEq AllAux := inferInstance
instance roleDec : DecidableEq Role := inferInstance
instance keyType : Fintype Key := inferInstance
instance otherType (j : J) : Fintype (Other j) := inferInstance
instance auxType : Fintype AllAux := inferInstance
instance roleType : Fintype Role := inferInstance

abbrev gx (d : Key) : Role := .inl (.inl d)
abbrev gy (d : Key) : Role := .inl (.inr d)
abbrev gu (j : J) (o : Other j) (a : Aux) : Role := .inr (.inl ⟨j,o,a⟩)

lemma card_key : Fintype.card Key = 4060^3 := by
  change Fintype.card (J → Trip) = _
  rw [ Fintype.card_fun,num_trip]; simp
lemma card_other (j : J) : Fintype.card (Other j)=4060^2 := by
  change Fintype.card ({i : J // i ≠ j} → Trip) = _
  rw [Fintype.card_fun,num_trip]
  have hh : Fintype.card {i : J // i≠j}=2 := by
    fin_cases j <;> decide
  rw [hh]
lemma card_aux : Fintype.card Aux=4060^2+33 := by
  change Fintype.card ((Trip × Trip) ⊕ (Unit ⊕ H)) = _
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_prod,num_trip]
  simp [H]
lemma card_block : Fintype.card Blocks = mcol := by simp [Blocks, H, J, mcol]
lemma card_allAux : Fintype.card AllAux = 3*4060^2*(4060^2+33) := by
  change Fintype.card (Σ j, Other j × Aux) = _
  rw [Fintype.card_sigma]
  simp_rw [Fintype.card_prod,card_aux,card_other]
  simp [J]
lemma card_role : Fintype.card Role = tower := by
  change Fintype.card ((Key ⊕ Key) ⊕ (AllAux ⊕ Fin (tower - nrRoles))) = _
  simp only [Fintype.card_sum, card_key, card_allAux, Fintype.card_fin]
  norm_num [tower,nrRoles]

def locate (j : J) (o : Other j) (t : Trip) (i : J) : Trip :=
  if h : i=j then t else o ⟨i,h⟩

def omitJ (j : J) (d : Key) : Other j := fun i => d i
@[simp] lemma locate_self (j : J) (o : Other j) (t) : locate j o t j = t := by
  simp [locate]
@[simp] lemma omit_locate (j : J) (o : Other j) (t) : omitJ j (locate j o t) = o := by
  funext i; simp [omitJ, locate, i.property]
@[simp] lemma locate_omit (j : J) (d : Key) : locate j (omitJ j d) (d j) = d := by
  funext i; by_cases i=j <;> simp [locate, omitJ, *]
lemma loc_inj {j : J} {p q : Other j} {i k} (h : locate j p i = locate j q k) :
    p=q ∧ i=k := by
  constructor
  · simpa using congr_arg (omitJ j) h
  · simpa using congr_fun h j

def world (j : J) (p : Other j) : Box → Role
  | .inl (.inl i) => gx (locate j p i)
  | .inl (.inr i) => gy (locate j p i)
  | .inr a => gu j p a

lemma world_inj (j : J) (p q : Other j) (x y : Box) (h : world j p x = world j q y) :
    p=q ∧ x=y := by
  rcases x with ((x|x)|x) <;> rcases y with ((y|y)|y) <;>
    simp only [world, gx, gy, gu, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq] at *
  all_goals first | exact loc_inj h | contradiction | simpa using h

def position (j : J) (p : Other j) : Box ↪ Role :=
  ⟨world j p,fun {_ _} h => (world_inj _ _ _ _ _ h).2⟩

lemma pos_dis (j : J) (p q : Other j) (h : p≠q) (r : Role)
    : r ∈ covered (position j p) → r ∉ covered (position j q) := by
  simp only [cover_iff, not_exists]
  rintro ⟨u, hu⟩ v hv
  exact h (world_inj j p q u v (hu.trans hv.symm)).1

/-- Global basis and its restriction. -/
def axes (j : J) (d : Other j) : StartAxes := fun i =>
  if h : i=j then OBase.canonical H else tripBase (d ⟨i,h⟩)

def bases : Role → OBase Blocks
  | .inl (.inl d) | .inl (.inr d) => OBase.tensor fun i => tripBase (d i)
  | .inr (.inl ⟨j,d,a⟩) => basisBox j (axes j d) (.inr a)
  | .inr (.inr _) => OBase.canonical Blocks

lemma bases_local (j : J) (d : Other j) :
    bases ∘ position j d = basisBox j (axes j d) := by
  have h (i : Trip) :
      (fun l => tripBase (locate j d i l)) = Function.update (axes j d) j (tripBase i) := by
    funext l; by_cases l=j <;> simp [locate, axes, Function.update, *]
  funext z
  rcases z with ((t|t)|a)
  · exact congr_arg OBase.tensor (h t)
  · exact congr_arg OBase.tensor (h t)
  · rfl

-- Border X has t free axes; Y the same mask with zero address removed.
def region (t : ℕ) : Mask := univ.filter fun x => ∀ i:J, t ≤ i.val → x i=0
def pole : Blocks := fun _ => 0
def rim (t : ℕ) : Mask := region t \ {pole}
def border (t : ℕ) : Role → Mask
  | .inl (.inl _) => region t
  | .inl (.inr _) => rim t
  | .inr (.inl ⟨j,_,_⟩) => if j.val<t then univ else ∅
  | .inr (.inr _) => ∅

lemma in_reg (x) (t : ℕ) : x∈region t ↔ (∀ i:J, t ≤ i.val → x i=0) := by simp [region]

lemma region_begin (j : J) : region j.val = xstart j 0 := by
  ext x
  rw [in_xstart,in_reg]
  constructor
  · intro h; exact ⟨fun i hi => h _ (by exact hi.le),h j le_rfl⟩
  · rintro ⟨h,g⟩ i hi
    rcases eq_or_lt_of_le hi with he|he
    · have eq : j=i := Fin.ext he; subst i; exact g
    · exact h i he
lemma region_end (j : J) : region (j.val+1) = big j := by
  ext x; rw [in_big,in_reg]; rfl

lemma rim_begin (j : J) : rim j.val = ystart j 0 := by
  ext x
  simp only [rim,region_begin,mem_sdiff,mem_singleton,in_ystart,in_xstart]
  constructor
  · rintro ⟨⟨f,g⟩,h⟩; refine ⟨f,?_,g⟩
    intro hi; apply h; funext i
    rcases lt_trichotomy i j with hx|hx|hx
    · apply hi i hx
    · subst i; exact g
    · apply f i hx
  · rintro ⟨f,h,g⟩; refine ⟨⟨f,g⟩,?_⟩
    intro hh; subst x; exact h (fun _ _ => rfl)
lemma rim_end (j : J) : rim (j.val+1) = ystep j 0 := by
  ext x
  simp only [rim,region_end,mem_sdiff,mem_singleton,in_ystep,in_big]
  constructor
  · rintro ⟨f,h⟩; refine ⟨f,?_⟩
    by_contra! hg
    apply h; funext i
    rcases lt_trichotomy i j with hx|hx|hx
    · apply hg.1 i hx
    · subst i; exact hg.2
    · apply f i hx
  · rintro ⟨f,h⟩; refine ⟨f,?_⟩
    intro hh
    subst x
    obtain h|h:=h
    · exact h (fun _ _ => rfl)
    · exact h rfl

lemma border_bp (j : J) (p : Other j) :
    border j.val ∘ position j p = bp j := by
  funext x
  rcases x with ((x|y)|(s|c))
  · exact region_begin j
  · exact rim_begin j
  · change border j.val (world j p (.inr (.inl s))) = _
    simp [border, world, bp, stamp, gu]
  · change border j.val (world j p (.inr (.inr c))) = _
    simp [border, world, bp, stamp, gu]
lemma border_end (j : J) (p : Other j) :
    border (j.val+1) ∘ position j p = bend j := by
  funext x
  rcases x with ((x|y)|(s|c))
  · exact region_end j
  · exact rim_end j
  · change border (j.val + 1) (world j p (.inr (.inl s))) = _
    simp [border, world, bend, stamp, gu]
  · change border (j.val + 1) (world j p (.inr (.inr c))) = _
    simp [border, world, bend, stamp, gu]

noncomputable section

def stageOp (rev : Bool) (x : Role→ℂ) : Role→ℂ
  | .inl (.inl i) => if rev then x (gx i)-x (gy i) else x (gx i)
  | .inl (.inr i) => if rev then x (gy i) else x (gy i)+x (gx i)
  | .inr a => x (.inr a)

def stageLoss := 4060^2*(33*32)

lemma stage (rev : Bool) (j : J) :
    Path bases (border j.val) (border (j.val+1)) (stageOp rev) stageLoss := by
  let d : Other j → ℕ := fun _ => 33*32
  have hd : stageLoss=∑ i, d i := by
    dsimp only [d]
    rw [sum_const,card_univ,card_other]
    simp [stageLoss]
  rw [hd]
  let h := fun _ : Other j => if rev then backward else forward
  apply Path.parallel (position j) (pos_dis j) bases (h:=h)
  · intro i
    rw [bases_local,border_bp,border_end]
    cases rev
    · exact (invocation j (axes j i)).1
    · exact (invocation j (axes j i)).2
  · intro i x
    funext r
    rcases r with ((r|r)|(r|r)) <;> cases rev <;> rfl
  · rintro x ((k|k)|r) hr
    · exfalso; specialize hr (omitJ j k); apply hr; rw [cover_iff]; exact ⟨bx (k j), congr_arg gx (locate_omit ..)⟩
    · exfalso; specialize hr (omitJ j k); apply hr; rw [cover_iff]; exact ⟨byy (k j), congr_arg gy (locate_omit ..)⟩
    · rfl
  · rintro ((k|k)|(⟨i,p,a⟩|r)) hr
    · exfalso; specialize hr (omitJ j k); apply hr; rw [cover_iff]; exact ⟨bx (k j), congr_arg gx (locate_omit ..)⟩
    · exfalso; specialize hr (omitJ j k); apply hr; rw [cover_iff]; exact ⟨byy (k j), congr_arg gy (locate_omit ..)⟩
    · by_cases ig : i=j
      · subst i; exfalso; specialize hr p; apply hr; rw [cover_iff]; exact ⟨.inr a,rfl⟩
      · change (if i.val < j.val then univ else ∅) =
          (if i.val < j.val + 1 then univ else ∅)
        have h : i.val≠j.val := fun h => ig (Fin.ext h)
        simp only [show (i.val < j.val+1) ↔ (i.val < j.val) from (by omega)]
    · rfl

end
end PowerSaving.Cluster

end OAI
end
end

section
section
namespace OAI

namespace PowerSaving.Binary
open Finset Matrix
noncomputable section

theorem shift_zero {α : Type*} [Fintype α] [DecidableEq α] :
    shift (0 : Space α) = 1 := by ext i j; simp [shift,one_apply]

/-- Terminal exceptional ratio. -/
theorem terminal_calc {α : Type*} [Fintype α] [DecidableEq α]
    (A : OBase α) (p : α) :
    kernel α * frame A {p} = shift (A.v p) * frame A (univ \ {p}) := by
  have hi : frame A {p} = delta (A.v p) := by
    simpa using frame_ins A ∅ p (by simp)
  let s := univ \ ({p}:Finset α)
  have hs : insert p s = univ := by ext i; by_cases i=p <;> simp [s, *]
  have hk : kernel α = delta (A.v p) * frame A s := by
    have h := frame_ins A s p (by simp [s])
    rwa [hs, frame_univ] at h
  rw [hi,hk,mul_assoc,← delta_comm,← mul_assoc,delta_sq _ (A.self _)]

theorem translateAll {α ρ : Type*} [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ]
    (z : ρ → Space α) :
    ∃ p : PWord α ρ, tally p=0 ∧ ∀ f x,
      walk f p x = multiAct f (fun i => shift (z i)) x := by
  have hh (s : Finset ρ) :
      ∃ p : PWord α ρ, tally p=0 ∧ ∀ f x,
        walk f p x = multiAct f (fun i => if i∈s then shift (z i) else 1) x := by
    induction s using Finset.induction with
    | empty =>
      exact ⟨[],rfl, by intro f x; funext j; simp [walk,multiAct]⟩
    | insert i s h ih =>
      obtain ⟨p,hp,hm⟩ := ih
      refine ⟨p++[.shift i (z i)],by rw [tally_append,hp]; rfl,?_⟩
      intro f x
      rw [walk_append, hm]
      funext j; by_cases e : j=i
      · subst j; simp [walk,multiAct,Move.go,roleAct,h]
      · simp [walk,multiAct,Move.go,roleAct,e]
  obtain ⟨p,hp,h⟩ := hh univ
  exact ⟨p,hp,by simpa using h⟩

theorem framed_surj {α ρ : Type*} [Fintype α] [DecidableEq α]
    [Fintype ρ] [DecidableEq ρ] (A : ρ → OBase α) (s : ρ→Finset α)
    (f : ℕ) : Function.Surjective (withFrame A s f) := by
  intro x
  refine ⟨multiAct f (fun r => unframe (A r) (s r)) x, ?_⟩
  funext r; simp [withFrame,multiAct,unframe_right]

end
end PowerSaving.Binary

namespace PowerSaving.Cluster
open Finset Binary Matrix
noncomputable section

def sink : Role → Mask
  | .inl (.inr _) => univ \ {pole}
  | _ => univ

lemma region_zero : region 0 = {pole} := by
  ext k
  simp [region,pole,funext_iff]

lemma region_full : region 3 = univ := by
  ext k
  simp only [mem_univ,in_reg, iff_true]
  intro i hi
  exact (Nat.not_lt.mpr hi i.isLt).elim
lemma border_inx (k : Key) : border 0 (gx k)={pole} := region_zero
lemma border_iny (k : Key) : border 0 (gy k)=∅ := by
  change rim 0=∅
  simp [rim,region_zero]
lemma border_inr (r : AllAux ⊕ Spare) : border 0 (.inr r)=∅ := by
  rcases r with ⟨j,v,a⟩|r <;> simp [border]
lemma border_le_sink (r : Role) : border 3 r ⊆ sink r := by
  rcases r with ((k|k)|(⟨j,v,a⟩|r)) <;> simp [border,region_full,sink,rim]

def exchange (x : Role→ℂ) : Role→ℂ
  | .inl (.inl k) => -x (gy k)
  | .inl (.inr k) => x (gx k)
  | r => x r

lemma all_stages : Path bases (border 0) sink exchange (3*stageLoss) := by
  have h := ((stage false 0).trans (stage true 1)).trans (stage false 2)
  change Path _ (border 0) (border 3)
    (stageOp false ∘ stageOp true ∘ stageOp false) ((stageLoss+stageLoss)+stageLoss) at h
  have g := h.trans (Path.inc bases border_le_sink)
  have he : id ∘ (stageOp false ∘ stageOp true ∘ stageOp false) = exchange := by
    funext x r
    rcases r with (k|k)|r <;> simp [Function.comp_apply, stageOp,exchange,gx,gy]
  rw [he, show stageLoss+stageLoss+stageLoss+0=3*stageLoss by omega] at g
  exact g

private lemma mass_groups {K R α : Type*} [Fintype K] [Fintype R]
    (s : ((K ⊕ K) ⊕ R) → Finset α) (l k : ℕ) (hc : Fintype.card ((K ⊕ K) ⊕ R)=l)
    (hd : Fintype.card K=k) (x y z : ℕ)
    (hx : ∀ i : K, (s (.inl (.inl i))).card=x)
    (hy : ∀ i : K, (s (.inl (.inr i))).card=y)
    (hz : ∀ i : R, (s (.inr i)).card=z) :
    mass s = k*x + k*y + (l-(k+k))*z := by
  unfold mass
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp_rw [hx,hy,hz]
  simp only [sum_const,card_univ, hd, nsmul_eq_mul]
  simp only [Fintype.card_sum, hd] at hc
  simp [← hc]

lemma mass_border : mass (border 0) = 4060^3 := by
  have hx (i : Key) : (border 0 (gx i)).card=1 := Eq.trans
    (congrArg Finset.card (border_inx i)) (card_singleton _)
  have hy (i : Key) : (border 0 (gy i)).card=0 :=
    congrArg Finset.card (border_iny i)
  have hz (i : AllAux ⊕ Spare) : (border 0 (.inr i)).card=0 :=
    congrArg Finset.card (border_inr i)
  exact (mass_groups (K:=Key) (R:=AllAux ⊕ Spare)
    (border 0) tower (4060^3) card_role card_key 1 0 0 hx hy hz).trans (by simp)

lemma mass_sink : mass sink + 4060^3 = tower*mcol := by
  have hh : (univ \ ({pole}:Finset Blocks)).card = mcol-1 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,card_block,card_singleton]
  have hu : (univ:Finset Blocks).card=mcol := card_univ.trans card_block
  have hd := mass_groups (K:=Key) (R:=AllAux ⊕ Spare) sink tower (4060^3)
    card_role card_key mcol (mcol-1) mcol (fun _ => hu) (fun _ => hh) (fun _ => hu)
  simp only [hd]; norm_num [tower,mcol]

def correction : Role → Space Blocks
  | .inl (.inr k) => (bases (gy k)).v pole
  | _ => 0

def recover (x : Role→ℂ) : Role→ℂ
  | .inl (.inl k) => x (gy k)
  | .inl (.inr k) => -x (gx k)
  | r => x r

-- monomial point move witnessing recovery
def pull : Role → Role
  | .inl (.inl k) => gy k
  | .inl (.inr k) => gx k
  | r => r
def flipSign : Role → ℚ
  | .inl (.inr _) => -1
  | _ => 1
def recoverM : Matrix Role Role ℚ := fun i j =>
  if j=pull i then flipSign i else 0

lemma recover_eq : actPoint recoverM = recover := by
  funext x r
  unfold actPoint
  rw [sum_eq_single (pull r)]
  · rcases r with (k|k)|r <;> simp [recoverM,pull,recover,flipSign]
  · intro i _ hi; simp [recoverM,hi]
  · simp

theorem netEffect (f : ℕ) (x : Data Blocks Role f) :
    point f recover
      (multiAct f (fun r => shift (correction r))
        (withFrame bases sink f (point f exchange x))) =
    multiAct f (fun _ => kernel Blocks) (withFrame bases (border 0) f x) := by
  have hneg (x : Sky Blocks f→ℂ) : matAct f (kernel Blocks) (-x) =
      -(matAct f (kernel Blocks) x) := by rw [matAct, Matrix.mulVec_neg]; rfl
  funext r
  rcases r with (k|k)|r
  · change matAct f (shift (correction (gy k))) (matAct f (frame (bases (gy k)) _) (x (gx k))) =
      matAct f (kernel Blocks) (matAct f (frame (bases (gx k)) (border 0 (gx k))) (x (gx k)))
    rw [matAct_mul,matAct_mul,border_inx,terminal_calc]
    rfl
  · change -(matAct f (shift (0:Space Blocks))
      (matAct f (frame (bases (gx k)) univ) (-(x (gy k))))) =
      matAct f _ (matAct f (frame (bases (gy k)) (border 0 (gy k))) (x (gy k)))
    rw [border_iny,shift_zero,frame_zero,matAct_one,matAct_one,frame_univ,hneg,neg_neg]
  · change matAct f (shift (0:Space Blocks))
      (matAct f (frame (bases (.inr r)) univ) (x (.inr r))) =
      matAct f _ (matAct f (frame (bases (.inr r)) (border 0 (.inr r))) (x (.inr r)))
    rw [border_inr,shift_zero,frame_zero,matAct_one,matAct_one,frame_univ]

def nMoves : ℕ := tower*mcol-bankSave

private lemma c_tally (a b c : ℕ) (h : a + b = c + 2*(3*stageLoss))
  (g : b=4060^3) (k : c+4060^3=tower*mcol) : (a+0)+0=nMoves := by
  unfold nMoves; norm_num [tower,mcol,bankSave,stageLoss] at *; omega

/-- Finite certificate. No operation count for point work here: the word and matrices
  in the point moves have fixed size. It holds on arbitrary values in *all* roles,
  for any f columns of bits. -/
theorem certificate :
    ∃ p : PWord Blocks Role,
    tally p = nMoves ∧
      ∀ f (x : Data Blocks Role f), walk f p x = multiAct f (fun _ => kernel Blocks) x := by
  obtain ⟨p,hp,he⟩ := all_stages
  obtain ⟨q,hq,hf⟩ := translateAll correction
  refine ⟨(p++q)++[.localM recoverM],?_,?_⟩
  · rw [tally_append,tally_append,hq]
    change (_+0)+0=nMoves
    exact c_tally (tally p) _ _ hp mass_border mass_sink
  · intro f x
    rw [walk_append, walk_append, hf]
    obtain ⟨y,rfl⟩ := framed_surj bases (border 0) f x
    rw [he]
    simp only [walk, List.foldl_cons, List.foldl_nil, Move.go, recover_eq]
    exact netEffect f y
end
end PowerSaving.Cluster

end OAI
end
end

section
section
namespace OAI
namespace PowerSaving
open Real Filter Asymptotics
noncomputable section
namespace RAM

/-- Work bound for the flat recursion. k=0 treated with k+1 in the conclusion. -/
theorem allot_bound (u a D : ℕ) (hu : 3≤u) (z : ℝ) (hz : 0≤z)
    (hD : (D:ℝ)/(2:ℝ)^a < (u:ℝ)^z) :
    ∃ C : ℝ, 1≤C ∧ ∀ k : ℕ,
      (allot u a D k : ℝ) ≤ C*(2:ℝ)^k*((k:ℝ)+1)^z := by
  let Q := (2:ℝ)^a
  let s := (D:ℝ)/Q
  let t := (u:ℝ)^z
  have ht : 0<t-s := sub_pos.mpr hD
  let C := 1+(t-s)⁻¹
  have hc : 1≤C := by unfold C; simp [ht.le]
  have hg : 1 ≤ C*(t-s) := by unfold C; rw [add_mul, inv_mul_cancel₀ ht.ne']; linarith
  have hQ : 0<Q := by positivity
  have H (k : ℕ) (hk : 0<k) :
      (allot u a D k : ℝ) ≤ C*(2:ℝ)^k*(k:ℝ)^z := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      have hk' : 1 ≤ (k:ℝ) := Nat.one_le_cast.mpr hk
      have hgk : 1≤(k:ℝ)^z := Real.one_le_rpow hk' hz
      rw [allot]
      split
      next h =>
        let f : ℕ := k/u
        have hf : 1 ≤ f := by
          have h := h.2
          unfold threshold at h
          apply (Nat.le_div_iff_mul_le (by omega)).2
          calc
            _ ≤ u*(a+1) := by simp [mul_add]
            _ ≤ _ := h
        let b := (batches u a k:ℝ)
        let x := (2:ℝ)^k
        let y := (2:ℝ)^f
        have he : x=b*(Q*y) := by
          dsimp only [x,b,y,Q,f]
          exact_mod_cast (rounds_eq u a k hu h.2).symm
        have hf' : 1 ≤ (f:ℝ) := Nat.one_le_cast.mpr hf
        have hy : 1 ≤ (f:ℝ)^z := Real.one_le_rpow hf' hz
        have hw : t*(f:ℝ)^z ≤ (k:ℝ)^z := by
          unfold t
          rw [← Real.mul_rpow (by positivity) (by positivity)]
          apply Real.rpow_le_rpow (by positivity) _ hz
          exact_mod_cast Nat.mul_div_le k u
        have hs : 1+C*s*(f:ℝ)^z ≤ C*(k:ℝ)^z := calc
          _ ≤ C*(t-s)*(f:ℝ)^z + C*s*(f:ℝ)^z := by gcongr; nlinarith [hg,hy]
          _ = C*(t*(f:ℝ)^z) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hw (by positivity)
        push_cast
        change x + D*b* (allot u a D f:ℝ) ≤ C*x*(k:ℝ)^z
        calc
          _ ≤ x + D*b*(C*y*(f:ℝ)^z) := by
            apply add_le_add_right
            apply mul_le_mul_of_nonneg_left (ih f h.1 hf)
            positivity
          _ = x*(1+C*s*(f:ℝ)^z) := by rw [he]; unfold s; field
          _ ≤ x*(C*(k:ℝ)^z) := mul_le_mul_of_nonneg_left hs (by positivity)
          _ = _ := by ring
      next =>
        push_cast
        calc
          _ = 1*(2:ℝ)^k*1 := by simp
          _ ≤ _ := by gcongr
  refine ⟨C,hc,fun k => ?_⟩
  by_cases he : k=0
  · subst k; simpa [allot]
  · apply (H k (Nat.pos_of_ne_zero he)).trans
    gcongr
    first | exact hz | simp

end RAM

def alpha : ℝ := 1-2/(10:ℝ)^11

theorem alpha_pos : 0<alpha := by norm_num [alpha]
theorem alpha_lt : alpha < 1 := by norm_num [alpha]

open Cluster

lemma network_rate : (nMoves:ℝ)/(2:ℝ)^50 < (mcol:ℝ)^alpha := by
  let h : ℝ := 2/(10:ℝ)^11
  let M : ℝ := (mcol:ℝ)
  change _ < M^alpha
  have hm : 0<M := by norm_num [M,mcol]
  have he : Real.log M ≤ 16 := by
    rw [show M = (2:ℝ)^(15:ℕ) from (by norm_num [M,mcol]), Real.log_pow]
    have hh := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    norm_num at *
    linarith
  have ht : M^alpha = M*Real.exp (-(Real.log M)*h) := by
    rw [Real.rpow_def_of_pos hm]
    unfold alpha
    change Real.exp (Real.log M * (1-h))=_
    rw [show Real.log M*(1-h)=Real.log M + -(Real.log M)*h from by ring, Real.exp_add,Real.exp_log hm]
  rw [ht]
  calc
    _ < M*(1-16*h) := by
      norm_num [nMoves, tower, bankSave, mcol, M, h]
    _ ≤ M*((-(Real.log M)*h)+1) := by
      apply mul_le_mul_of_nonneg_left _ hm.le
      dsimp only [h]
      linarith
    _ ≤ _ := by gcongr; apply Real.add_one_le_exp

/-- Natural envelopes using a ceiling for real powers. -/
def hills (k : ℕ) := Nat.ceil (((k:ℝ)+1)^alpha)

lemma hills_pos (k : ℕ) : 1≤hills k := by
  exact Nat.one_le_ceil_iff.mpr (by positivity)

lemma hills_mono {a b : ℕ} (h : a≤b) : hills a ≤ hills b := by
  unfold hills
  have := alpha_pos
  gcongr

lemma hills_le (k : ℕ) : hills k ≤ k+1 := by
  have hk : 1≤(k:ℝ)+1 := by simp
  apply Nat.ceil_le.mpr
  simpa using Real.rpow_le_rpow_of_exponent_le hk alpha_lt.le

lemma hills_real (k : ℕ) : (hills k:ℝ) ≤ 2*((k:ℝ)+1)^alpha := by
  have h := Real.one_le_rpow (show 1≤(k:ℝ)+1 by simp) alpha_pos.le
  have hh : (hills k:ℝ) < ((k:ℝ)+1)^alpha+1 :=
    Nat.ceil_lt_add_one (by positivity)
  linarith

lemma total_hills : ∃ c : ℕ, ∀ k : ℕ,
    RAM.allot mcol 50 nMoves k + 1 ≤ c*(2^k*hills k + 1) := by
  obtain ⟨C,hC,h⟩ := RAM.allot_bound mcol 50 nMoves (by norm_num [mcol]) alpha alpha_pos.le network_rate
  obtain ⟨c,hc⟩ := exists_nat_ge C
  have ht : 1 ≤ c := Nat.one_le_cast.mp (hC.trans hc)
  refine ⟨c,fun k => ?_⟩
  specialize h k
  have hg : (RAM.allot mcol 50 nMoves k : ℝ) ≤ c*((2:ℝ)^k*(hills k:ℝ)) := by
    rw [← mul_assoc]
    refine h.trans ?_
    have hh : ((k:ℝ)+1)^alpha ≤ (hills k:ℝ) := Nat.le_ceil _
    gcongr
  have he : RAM.allot mcol 50 nMoves k ≤ c*(2^k*hills k) := by exact_mod_cast hg
  rw [mul_add,mul_one]
  omega
end
end PowerSaving

end OAI
end
end

section
section
namespace OAI

/-! Kernel power algorithm in exact RAM model. -/
namespace PowerSaving.RAM
open Binary Matrix Ty Finset Cluster
noncomputable section

theorem hills_all (cl : Paint) (m : Bool) {ι : Type U} (k : ι→ℕ)
    (v : ∀ i, Sim Role (k i)→ℂ) :
    let R := Layout.someLayout Role
    Can m (fun i => 2^k i) (simIn cl) (bundle cl) (fun i => loaded cl R (k i) (v i))
      (fun i => (sim R (k i)).tape (whole (k i) (v i)))
      (fun i => 2^k i*hills (k i)) := by
  intro R
  let X := Layout.someLayout Blocks
  have hr : R.n=2^50 := R.card.symm.trans card_role
  have hx : X.n=mcol := X.card.symm.trans card_block
  obtain ⟨p,hp,hw⟩ := certificate
  have h := recurse_run cl m X R mcol 50 hx (by norm_num [mcol]) hr p hw k v
  rw [hp] at h
  obtain ⟨c,hc⟩ := total_hills
  exact h.weaken ⟨c,fun i => hc (k i)⟩

def givenBits (cl : Paint) (k : ℕ) (v : Bits k→ℂ) : T (simIn cl) :=
  (k,Complex.I,(bits k).tape v)

private theorem hills_project {ρ : Type*} (cl : Paint) (m : Bool) {ι : Type U}
    (k : ι → ℕ) (v : ∀ i, Bits (k i) → ℂ) (R : Layout ρ) (l : ρ)
    (h : Can m (fun i => 2^k i) (simIn cl) (bundle cl)
      (fun i => loaded cl R (k i) (fun j => v i j.2))
      (fun i => (sim R (k i)).tape (whole (k i) (fun j => v i j.2)))
      (fun i => 2^k i*hills (k i))) :
    Can m (fun i => 2^k i) (simIn cl) (bundle cl)
      (fun i => givenBits cl (k i) (v i)) (fun i => (bits (k i)).tape (ripple (k i) (v i)))
      (fun i => 2^k i*hills (k i)) := by
  let B i := 2^k i
  let W i := 2^k i*hills (k i)
  let x i := givenBits cl (k i) (v i)
  let L i := bits (k i)
  let M i := sim R (k i)
  let E (i) (j : Sim ρ (k i)) := v i j.2
  have hd : Dom W B := Dom.of_le (fun i => Nat.le_mul_of_pos_right _ (hills_pos _))
  have he : Dom W (fun i => (M i).n) := by
    refine hd.trans ?_
    refine ⟨R.n+1,fun i => ?_⟩
    change R.n*B i+1 ≤ _
    simp only [mul_add,add_mul,mul_one,one_mul]
    gcongr <;> simp
  have HX : Has m B (simIn cl) (bundle cl) x fun i => (L i).tape (v i) :=
    Can.second.snd
  have hl : Knows m B (simIn cl) x fun i => (L i).n := HX.len (Small.self B)
  have hh : Can m B (simIn cl) (bundle cl) x (fun i => (M i).tape (E i)) W := by
    let Q := Σ i, Sim ρ (k i)
    have hb : Small B fun i => (M i).n :=
      (Small.const B R.n).mul (Small.self B)
    have ht : Has m (fun d : Q => B d.1) (p (simIn cl) w) (c cl)
        (fun d => (x d.1,(M d.1).loc d.2)) (fun d => E d.1 d.2) := by
      let σ := Sigma.fst (β:=fun i => Sim ρ (k i))
      exact Can.fetch (t:=c cl) (L:=fun i => L i.1) (v:=fun i => v i.1)
        (i:=fun i : Q => i.2.2)
        (Can.first.then_do (HX.reindex σ)) (Can.addr_low
          (L:=fun _ => R) (R:=fun i : Q => L i.1) (u:=fun d : Q => d.2)
          Can.second (Can.then_do (Can.first (s:=simIn cl) (t:=w) (v:=fun d : Q => (x d.1,(M d.1).loc d.2))) (hl.reindex σ)) (hb.reindex σ))
    have H := Can.layout (L:=M) (t:=c cl) (P:=fun _ => 0) (v:=E)
      ((Can.wc R.n).times hl (Small.const B R.n) (Small.self B)) ht hb
    simp only [Nat.mul_zero,Nat.zero_add,Nat.add_zero] at H
    exact H.weaken he
  have hk : Can m B (simIn cl) (bundle cl) x
      (fun i => (M i).tape (whole (k i) (E i))) W := by
    refine Can.then_do ?_ h
    exact Can.pair Can.first ((Can.second.fst).pair hh)
  -- locally keep x as well to supply size
  let Y i := whole (k i) (E i)
  let s := p (simIn cl) (bundle cl)
  let env (i : ι) : T s := (x i,(M i).tape (Y i))
  refine Can.bind hk (g:=?_)
  change Can m B s (bundle cl) env _ W
  have hl' := Can.then_do (show Has m B s (simIn cl) env x from Can.first) hl
  let σ := Sigma.fst (β:=fun i => Bits (k i))
  have ht : Has m (fun d : Σ i, Bits (k i) => B d.1) (p s w) (c cl)
      (fun d => (env d.1,(L d.1).loc d.2)) (fun d => ripple _ (v d.1) d.2) := by
    exact Can.fetch (i:=fun d : Σ i,Bits (k i) => (l,d.2)) (L:=fun i => M i.1)
      (v:=fun i => Y i.1) (t:=c cl)
      (Can.first.snd) (Can.addr_join (u:=fun d : Σ i,Bits (k i) => (l,d.2)) (L:=fun _=> R)
        (R:=fun d : Σ i,Bits (k i) => L d.1) (Can.wc (R.loc l)) Can.second (Can.then_do (Can.first (s:=s) (t:=w) (v:=fun d : Σ i,Bits (k i) => (env d.1,(L d.1).loc d.2))) (hl'.reindex σ))
        (Small.const (fun d : Σ i,Bits (k i) => B d.1) R.n) ((Small.self B).reindex σ))
  have H := Can.layout (L:=L) (t:=c cl) (P:=fun _ => 0)
    (v:=fun i => ripple (k i) (v i)) hl' ht (Small.self B)
  simp only [Nat.mul_zero,Nat.zero_add,Nat.add_zero] at H
  exact H.weaken hd

theorem hills_program (cl : Paint) (m : Bool) {ι : Type U} (k : ι→ℕ)
    (v : ∀ i, Bits (k i) → ℂ) :
    Can m (fun i => 2^k i) (simIn cl) (bundle cl)
      (fun i => givenBits cl (k i) (v i)) (fun i => (bits (k i)).tape (ripple (k i) (v i)))
      (fun i => 2^k i*hills (k i)) := by
  have ht := hills_all cl m k (fun i (j : Sim Role (k i)) => v i j.2)
  have H : Nonempty Role :=
    Fintype.card_pos_iff.mp (by rw [card_role]; unfold tower; positivity)
  obtain ⟨l⟩ := H
  exact hills_project cl m k v (Layout.someLayout Role) l ht

end
end PowerSaving.RAM

end OAI
end
end

section
section
namespace OAI

namespace PowerSaving.RAM
open Ty
noncomputable section


namespace Bench
variable {m : Bool} {ι : Type U} {κ : Type V} {b : Bench m ι} {q : Bench m κ}

lemma restricted (b : Bench m ι) (p : ι→Prop) :
    (b.scrutin p).Feeds b Subtype.val := Feeds.along b _

/-- Branches tested by integer registers. -/
def Study (b : Bench m ι) (P : ι→Prop) : Prop :=
  ∃ x : ι→ℕ, b.Digit x ∧ ∀ i, P i ↔ x i ≠ 0

namespace Study

variable {P Q : ι→Prop}

lemma equiv (h : b.Study P) (g : ∀ i, P i ↔ Q i) :
    b.Study Q :=
  let ⟨x,hx,k⟩ := h
  ⟨x,hx,fun i => (g i).symm.trans (k i)⟩

lemma lt {x y} (h : b.Digit x) (g : b.Digit y) :
    b.Study (fun i => x i < y i) :=
  ⟨_,h.isLess g, fun i => by split <;> simp [*]⟩

lemma neg (h : b.Study P) :
    b.Study (fun i => ¬ P i) := by
  obtain ⟨x,hx,k⟩ := h
  refine (lt hx (Digit.wc 1)).equiv ?_
  intro i; rw [k]; omega

lemma le {x y} (h : b.Digit x) (g : b.Digit y) :
    b.Study (fun i => x i ≤ y i) :=
  ((lt g h).neg).equiv (fun i => by simp)

lemma both (h : b.Study P) (g : b.Study Q) :
    b.Study (fun i => P i ∧ Q i) := by
  obtain ⟨x,hx,k⟩ := h
  obtain ⟨y,hy,j⟩ := g
  refine ⟨_,hx.mul hy,fun i => ?_⟩
  simp [k,j,not_or]

lemma eq {x y} (h : b.Digit x) (g : b.Digit y) :
    b.Study (fun i => x i=y i) :=
  ((le h g).both (le g h)).equiv (fun i => by omega)

end Study

theorem chooseM {t : Ty} {y : ι→T t} {P}
    (h : b.Study P)
    (a : (b.scrutin P).Makes t (fun i => y i.val))
    (c : (b.scrutin (fun i => ¬P i)).Makes t (fun i => y i.val)) :
    b.Makes t y := by
  obtain ⟨x,hx,g⟩ := h
  refine PolyCan.testz hx.run ?_ ?_
  · exact PolyCan.reindex c (fun i : {i // x i = 0} => ⟨i.val,by
      rw [g]; exact not_not_intro i.property⟩)
  · exact PolyCan.reindex a (fun i : {i // x i ≠ 0} => ⟨i.val,(g _).mpr i.property⟩)

theorem branchM {t : Ty} {P : ι→Prop} [DecidablePred P] {x y : ι→T t}
    (h : b.Study P)
    (a : (b.scrutin P).Makes t (fun i => x i.val))
    (c : (b.scrutin (fun i => ¬ P i)).Makes t (fun i => y i.val)) :
    b.Makes t (fun i => if P i then x i else y i) :=
  chooseM h (a.congr (fun i => (ite_eq_left i.property).symm))
    (c.congr (fun i => (ite_eq_right i.property).symm))

theorem splice {F : ι→ℕ} {P : ι→Prop}
    (h : Small (b.scrutin P).size (fun i => F i.val))
    (g : Small (b.scrutin (fun i => ¬ P i)).size (fun i => F i.val)) :
    Small b.size F := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := g
  refine ⟨x+y,fun i => ?_⟩
  by_cases hi : P i
  · exact (hx ⟨i,hi⟩).trans (Small.pow_mono_degree (b.size i) (by omega))
  · exact (hy ⟨i,hi⟩).trans (Small.pow_mono_degree (b.size i) (by omega))

lemma chooseN {x : ι→ℕ} {P} (h : b.Study P)
    (a : (b.scrutin P).Digit (fun i => x i.val))
    (c : (b.scrutin (fun i => ¬P i)).Digit (fun i => x i.val)) :
    b.Digit x := ⟨chooseM h a.run c.run,splice a.small c.small⟩

lemma branchN {P : ι→Prop} [DecidablePred P] {x y : ι→ℕ}
    (h : b.Study P)
    (a : (b.scrutin P).Digit (fun i => x i.val))
    (c : (b.scrutin (fun i => ¬ P i)).Digit (fun i => y i.val)) :
    b.Digit (fun i => if P i then x i else y i) :=
  chooseN h (a.congr (fun i => (ite_eq_left i.property).symm)) (c.congr
    (fun i => (ite_eq_right i.property).symm))

lemma iteN {P : ι→Prop} [DecidablePred P] {x y : ι→ℕ}
    (h : b.Study P) (a : b.Digit x) (c : b.Digit y) :
    b.Digit (fun i => if P i then x i else y i) :=
  branchN h (draw (restricted ..) a) (draw (restricted ..) c)

end Bench
end
end PowerSaving.RAM

end OAI
end
end

section
section
namespace OAI

namespace PowerSaving.RAM
open Ty Finset
noncomputable section


namespace Bench
variable {m : Bool} {ι : Type U} {κ : Type V} {b : Bench m ι}
  {n : ι→ℕ} {t : Ty}

lemma inspect (b : Bench m ι) (n : ι→ℕ) (x : ι→ℕ→T t) :
    (b.climbs n t x).Feeds (b.scan n) id :=
  Feeds.select (Feeds.climbs b n x)
    ((toppings (b.along During.i) (t:=p w t) (fun d : During n => (d.j,x d.i d.j))).fst)

lemma Digit.two (h : b.Digit n) (hz : Small b.size (fun i => 2^n i)) :
    b.Digit (fun i => 2^n i) := by
  let x := fun (_ : ι) j => (2:ℕ)^j
  let P := b.climbs n w x
  have hh : P.Digit (fun i => x i.i i.j) := by
    refine ⟨stepsum (t:=w) b n x,(hz.reindex During.i).mono ?_⟩
    intro j
    exact Nat.pow_le_pow_right (by omega) j.hj.le
  have hk : P.Digit (fun i => x i.i (i.j+1)) :=
    (hh.mul (Digit.wc 2)).congr (fun i => by simp [x,pow_succ])
  exact ⟨loop (t:=w) h x ((Makes.wc 1).congr fun _ => by simp [x]) hk.run,hz⟩

namespace Makes

lemma casting (h : b.Digit n) : b.Makes sc (fun i => (n i:ℂ)) := by
  let x := fun (_ : ι) (j : ℕ) => (j:ℂ)
  exact loop (t:=sc) h x
    (zero.congr (fun _ => by simp [x]))
    (((stepsum (t:=sc) b n x).add one).congr (fun _ => by simp only [x,Nat.cast_add,Nat.cast_one]))

lemma expZ (h : b.Digit n) {u : ι→ℂ} (g : b.Makes sc u) :
    b.Makes sc fun i => (u i)^n i := by
  let x := fun i (j : ℕ) => (u i)^j
  let P := b.climbs n sc x
  have hu : P.Makes sc fun j => u j.i := pull (Feeds.climbs (t:=sc) b n x) g
  exact loop (t:=sc) h x (one.congr (fun _ => by simp [x]))
    (((stepsum (t:=sc) b n x).mul hu).congr (fun _ => by simp [x,pow_succ]))

lemma gridSum (h : b.Digit n) (x : ι→ℕ→ℂ)
    (g : (b.scan n).Makes sc fun i => x i.i i.j) :
    b.Makes sc (fun i => ∑ j ∈ range (n i), x i j) := by
  let y := fun i k => ∑ j ∈ range k, x i j
  have hx : (b.climbs n sc y).Makes sc fun i => x i.i i.j :=
    pull (inspect (t:=sc) b n y) g
  exact loop (t:=sc) h y (zero.congr fun _ => by simp [y])
    (((stepsum (t:=sc) b n y).add hx).congr (fun _ => by simp [y,sum_range_succ]))

lemma gridProd (h : b.Digit n) (x : ι→ℕ→ℂ)
    (g : (b.scan n).Makes sc fun i => x i.i i.j) :
    b.Makes sc (fun i => ∏ j ∈ range (n i), x i j) := by
  let y := fun i k => ∏ j ∈ range k, x i j
  have hx : (b.climbs n sc y).Makes sc fun i => x i.i i.j :=
    pull (inspect (t:=sc) b n y) g
  exact loop (t:=sc) h y (one.congr fun _ => by simp [y])
    (((stepsum (t:=sc) b n y).mul hx).congr (fun _ => by simp [y,prod_range_succ]))

lemma pick (x : ι→ℕ→T t)
    (h : b.Makes (a t) (fun i => Tape.tab (n i) (x i)))
    {k} (g : b.Makes w k) (hk : ∀ i, k i<n i) :
    b.Makes t (fun i => x i (k i)) :=
  (h.look g).congr (fun i => by rw [Tape.look_tab,ite_eq_left (hk i)])

end Makes
end Bench

end
end PowerSaving.RAM

end OAI
end
end

section
section
namespace OAI

namespace PowerSaving.RAM
open Ty Finset Complex
noncomputable section


namespace Bench
variable {m : Bool} {ι : Type U} {κ : Type V} {b : Bench m ι} {q : Bench m κ}

structure Hue (b : Bench m ι) (f : ι→ℂ) : Prop where
  bright : b.Makes sc f
  dull : b.Makes sc (fun i => starRingEnd ℂ (f i))

namespace Hue
variable {f g : ι→ℂ}

lemma congr (h : b.Hue f) (k : ∀ i, f i=g i) : b.Hue g := by rwa [← funext k]

lemma transfer {p : ι→κ} {f : κ→ℂ} (h : q.Hue f) (g : b.Feeds q p) :
    b.Hue (fun i => f (p i)) := ⟨pull g h.bright,pull g h.dull⟩

lemma zero : b.Hue (fun _ => 0) :=
  ⟨Makes.zero,Makes.zero.congr (fun _ => by simp)⟩

lemma one : b.Hue (fun _ => 1) :=
  ⟨Makes.one,Makes.one.congr (fun _ => by simp)⟩

lemma neg (h : b.Hue f) : b.Hue (fun i => -(f i)) :=
  ⟨h.bright.neg,h.dull.neg.congr (fun _ => by simp)⟩

lemma add (h : b.Hue f) (k : b.Hue g) : b.Hue (fun i => f i + g i) :=
  ⟨h.bright.add k.bright,(h.dull.add k.dull).congr (fun _ => by simp)⟩

lemma sub (h : b.Hue f) (k : b.Hue g) : b.Hue (fun i => f i - g i) :=
  ⟨h.bright.sub k.bright,(h.dull.sub k.dull).congr (fun _ => by simp)⟩

lemma mul (h : b.Hue f) (k : b.Hue g) : b.Hue (fun i => f i*g i) :=
  ⟨h.bright.mul k.bright,(h.dull.mul k.dull).congr (fun _ => by simp)⟩

lemma inv (h : b.Hue f) (k : ∀ i, f i ≠ 0) : b.Hue (fun i => (f i)⁻¹) :=
  ⟨h.bright.inv k,(h.dull.inv (by intro i; simpa using k i)).congr (fun _ => by simp)⟩

lemma div (h : b.Hue f) (k : b.Hue g) (hg : ∀ i, g i≠0) :
    b.Hue fun i => f i / g i :=
  (h.mul (k.inv hg)).congr (fun _ => (div_eq_mul_inv _ _).symm)

lemma flip (h : b.Hue f) :
    b.Hue (fun i => starRingEnd ℂ (f i)) :=
  ⟨h.dull,h.bright.congr (fun i => by simp)⟩

lemma letterI (h : b.Makes sc fun _ => I) :
    b.Hue (fun _ => I) := ⟨h,h.neg.congr (fun _ => by simp)⟩

lemma casting {n} (h : b.Digit n) : b.Hue (fun i => (n i:ℂ)) :=
  ⟨Makes.casting h,(Makes.casting h).congr fun _ => by simp⟩

lemma numeral (n : ℕ) : b.Hue (fun _ => (n:ℂ)) := casting (Digit.wc n)

lemma of_root {n : ι→ℕ} (h : b.Makes sc f) (hn : ∀ i, 0<n i)
    (hf : ∀ i, f i ^ n i = 1) : b.Hue f := by
  have hh : ∀ i, f i ≠ 0 := by
    intro i hg
    have hk := hf i
    rw [hg,zero_pow (by have := hn i; omega)] at hk
    exact zero_ne_one hk
  exact ⟨h,(h.inv hh).congr (fun i => (Spectral.conj_of_root (hn i) (hf i)).symm)⟩

lemma exponent (h : b.Hue f) {n} (g : b.Digit n) :
    b.Hue (fun i => f i ^ n i) :=
  ⟨Makes.expZ g h.bright,(Makes.expZ g h.dull).congr fun _ => by simp⟩

lemma fork {P : ι→Prop} [DecidablePred P] (hp : b.Study P)
    (a : (b.scrutin P).Hue (fun i => f i.val))
    (c : (b.scrutin (fun i => ¬P i)).Hue (fun i => g i.val)) :
    b.Hue fun i => if P i then f i else g i :=
  ⟨branchM hp a.bright c.bright,
    (branchM (x:=fun i => starRingEnd ℂ (f i)) (y:=fun i => starRingEnd ℂ (g i)) hp
      a.dull c.dull).congr (fun i => by by_cases hi : P i <;> simp [hi])⟩

variable {n : ι→ℕ}
lemma sum (h : b.Digit n) (x : ι → Line)
    (g : (b.scan n).Hue (fun i => x i.i i.j)) :
    b.Hue (fun i => ∑ j ∈ range (n i), x i j) :=
  ⟨Makes.gridSum h x g.bright,
    (Makes.gridSum h (fun i j => starRingEnd ℂ (x i j)) g.dull).congr
      (fun _ => by simp)⟩

lemma prod (h : b.Digit n) (x : ι → Line)
    (g : (b.scan n).Hue (fun i => x i.i i.j)) :
    b.Hue (fun i => ∏ j ∈ range (n i), x i j) :=
  ⟨Makes.gridProd h x g.bright,
    (Makes.gridProd h (fun i j => starRingEnd ℂ (x i j)) g.dull).congr
      (fun _ => by simp)⟩

end Hue

/- easier lift over a scan on coordinates. -/
def carried (p : ι→κ) (n : κ→ℕ) (i : During fun j => n (p j)) :
    During n := ⟨p i.i,i.j,i.hj⟩

lemma Feeds.carry {p : ι→κ} (h : b.Feeds q p) (n : κ→ℕ) :
    (b.scan (fun i => n (p i))).Feeds (q.scan n) (carried p n) := by
  have E := (Feeds.scan b fun i => n (p i)).next h
  exact Feeds.select E (toppings (t:=w) _ During.j)

def Fabric (b : Bench m ι) (n : ι→ℕ) (x : ι → Line) : Prop :=
  (b.scan n).Hue (fun i => x i.i i.j)

namespace Fabric
variable {n : ι→ℕ} {x y : ι → Line}

lemma bright (h : b.Fabric n x) : (b.scan n).Makes sc (fun i => x i.i i.j) :=
  Hue.bright h
lemma dull (h : b.Fabric n x) :
    (b.scan n).Makes sc (fun i => starRingEnd ℂ (x i.i i.j)) := Hue.dull h

lemma pick (h : b.Fabric n x) {k} (hk : b.Makes w k) (H : ∀ i,k i < n i) :
    b.Hue (fun i => x i (k i)) :=
  Hue.transfer h (show b.Feeds (b.scan n) (fun i => ⟨i,k i,H i⟩) from
    ⟨(prepares b).pair hk,Small.self _⟩)

lemma transfer {n : κ→ℕ} {x : κ→Line} (h : q.Fabric n x) {f} (g : b.Feeds q f) :
    b.Fabric (fun i => n (f i)) (fun i => x (f i)) :=
  Hue.transfer h (g.carry n)

lemma one : b.Fabric n (fun _ _ => 1) := Hue.one
lemma flat {f} (h : b.Hue f) : b.Fabric n (fun i _ => f i) :=
  h.transfer (Feeds.scan b n)
lemma neg (h : b.Fabric n x) : b.Fabric n (fun i j => -x i j) := Hue.neg h
lemma add (h : b.Fabric n x) (g : b.Fabric n y) :
    b.Fabric n (fun i j => x i j+y i j) := Hue.add h g
lemma sub (h : b.Fabric n x) (g : b.Fabric n y) :
    b.Fabric n (fun i j => x i j-y i j) := Hue.sub h g
lemma mul (h : b.Fabric n x) (g : b.Fabric n y) :
    b.Fabric n (fun i j => x i j*y i j) := Hue.mul h g
lemma inv (h : b.Fabric n x) (k : ∀ i, ∀ j<n i, x i j ≠ 0) :
    b.Fabric n (fun i j => (x i j)⁻¹) := Hue.inv h (fun i => k i.i i.j i.hj)
lemma flip (h : b.Fabric n x) :
    b.Fabric n (fun i j => starRingEnd ℂ (x i j)) := Hue.flip h

lemma supply (h : b.Fabric n x) (hk : b.Digit n) :
    b.Makes (a (p sc sc)) (fun i => Tape.tab (n i) fun j => (x i j,starRingEnd ℂ (x i j))) :=
  tab hk _ (h.bright.pair h.dull)

lemma recover (h : b.Makes (a (p sc sc))
    (fun i => Tape.tab (n i) fun j => (x i j,starRingEnd ℂ (x i j)))) :
    b.Fabric n x := by
  let y := fun (d : During n) (i : ℕ) => (x d.i i,starRingEnd ℂ (x d.i i))
  have K := Makes.pick (b:=b.scan n) (n:=fun d => n d.i) (t:=p sc sc) y
    (pull (Feeds.scan b n) h) (toppings (t:=w) _ During.j) During.hj
  exact ⟨K.fst,K.snd⟩

end Fabric
end Bench
end
end PowerSaving.RAM

end OAI
end
end

section
section
namespace OAI

namespace PowerSaving.RAM

open Ty Slant Slant.Stroke
noncomputable section

abbrev arrowTy := p w (p sc w)
abbrev stripeTy := a arrowTy
abbrev filmTy := a stripeTy

def emboss (s : Stroke) (i : ℕ) : T arrowTy :=
  (s.ix i,s.dye i,s.partner i)

def stripe (n : ℕ) (s : Stroke) : T stripeTy :=
  Tape.tab n (emboss s)

def film (n : ℕ) (r : Reel) : T filmTy :=
  Tape.tab r.beats fun i => stripe n (r.atBeat i)

namespace Bench

variable {m : Bool} {ι : Type U} {κ : Type V} {b : Bench m ι} {q : Bench m κ}

structure Band (b : Bench m ι) (n : ι→ℕ) (s : ι→Stroke) : Prop where
  good : ∀ i, (s i).Sound (n i)
  width : b.Digit n
  sheet : b.Makes stripeTy (fun i => stripe (n i) (s i))

namespace Band
variable {n e i : ι→ℕ} {s t : ι→Stroke}

lemma transfer {f : ι→κ} {n : κ→ℕ} {s : κ→Stroke} (h : q.Band n s) (g : b.Feeds q f) :
    b.Band (fun i => n (f i)) (fun i => s (f i)) :=
  ⟨fun i => h.good (f i),draw g h.width,pull g h.sheet⟩

lemma showOne (h : b.Band n s) (hk : b.Makes w i) (hI : ∀ j, i j<n j) :
    b.Makes arrowTy (fun j => emboss (s j) (i j)) :=
  Makes.pick (t:=arrowTy) (n:=n) (fun j => emboss (s j)) h.sheet hk hI

lemma fresh (h : b.Digit n) (g : ∀ i,(s i).Sound (n i))
    (a : (b.scan n).Makes arrowTy (fun j => emboss (s j.i) j.j)) :
    b.Band n s :=
  ⟨g,h,Bench.tab (t:=arrowTy) h _ a⟩

lemma noOrder (h : b.Digit n) :
    b.Band n (fun _ => Stroke.unmark) := by
  have hx := (slot h).run
  exact fresh h (fun i => Stroke.sound_unmark _) (hx.pair (Makes.one.pair hx))

lemma plain (h : b.Digit n) {l : ι→ℕ→ℕ} {u : ι→Line} (g : ∀ i, ∀ j<n i,l i j<n i)
    (hi : (b.scan n).Makes w (fun j => l j.i j.j))
    (hf : (b.scan n).Makes sc (fun j => u j.i j.j)) :
    b.Band n (fun i => Stroke.plain (n i) (l i) (u i)) := by
  refine fresh h (fun i => Stroke.plain_sound _ _ _ (g i))
    ((hi.pair (hf.pair (slot h).run)).congr ?_)
  intro d
  simp [emboss,Stroke.plain,d.hj]

lemma besideLeft {x} (h : b.Band n s) (hx : b.Digit x)
    (ha : ∀ i, x i<n i) :
    b.Makes arrowTy (fun i => emboss (Stroke.beside (n i) (s i) (t i)) (x i)) :=
  (h.showOne hx.run ha).congr (fun i => by simp [emboss,Stroke.beside,ha i])

lemma besideRight {x} (H : b.Digit n) (hx : b.Digit x) (h : b.Band e t)
    (hp : ∀ i,n i ≤ x i) (hk : ∀ i, x i-n i<e i) :
    b.Makes arrowTy (fun i => emboss (Stroke.beside (n i) (s i) (t i)) (x i)) := by
  have hd := h.showOne (hx.sub H).run hk
  have ha : b.Digit fun j => (t j).ix (x j-n j) :=
    ⟨hd.fst,h.width.small.mono (fun j => ((h.good j).bdix _ (hk j)).le)⟩
  have hb : b.Digit fun j => (t j).partner (x j-n j) :=
    ⟨hd.snd.snd,h.width.small.mono (fun j => ((h.good j).bdp _ (hk j)).le)⟩
  refine ((H.add ha).run.pair (hd.snd.fst.pair (H.add hb).run)).congr ?_
  intro d
  simp [emboss,Stroke.beside,Nat.not_lt.mpr (hp d)]

lemma beside (h : b.Band n s) (g : b.Band e t) :
    b.Band (fun i => n i+e i) (fun i => Stroke.beside (n i) (s i) (t i)) := by
  let W i := n i+e i
  have H : b.Digit W := h.width.add g.width
  refine fresh H (fun i => (h.good i).beside (g.good i)) ?_
  let M := b.scan W
  have hv := Feeds.scan b W
  have hx : M.Digit During.j := slot H
  let Q (d : During W) := d.j<n d.i
  have hs : M.Study Q := Study.lt hx (draw hv h.width)
  refine chooseM hs ?_ ?_
  · have hu := restricted M Q
    have Hw := (h.transfer hv).transfer hu
    exact besideLeft (t:=fun i => t i.val.i) Hw (draw hu hx) (fun i => i.property)
  · have hz := restricted M (fun i => ¬ Q i)
    have hf := (g.transfer hv).transfer hz
    refine besideRight (s:=fun i => s i.val.i) (draw hz (draw hv h.width)) (draw hz hx)
      hf (fun i => Nat.le_of_not_gt i.property) ?_
    intro j
    have h1 : j.val.j < n j.val.i + e j.val.i := j.val.hj
    have h2 : ¬ j.val.j<n j.val.i := j.property
    omega

lemma wider (h : b.Band n s) (k : b.Digit e) (hv : ∀ i,n i ≤ e i) :
    b.Band e s := by
  refine fresh k (fun i => (h.good i).wider (hv i)) ?_
  let P (d : During e) := d.j<n d.i
  have F := Feeds.scan b e
  have hd := h.transfer F
  have hj := slot k
  have hh : (b.scan e).Study P := Study.lt hj hd.width
  refine chooseM hh ?_ ?_
  · have G := restricted (b.scan e) P
    exact (hd.transfer G).showOne (draw G hj).run (fun i => i.property)
  · have G := restricted (b.scan e) (fun i => ¬P i)
    have hg := (draw G hj).run
    refine (hg.pair (Makes.one.pair hg)).congr ?_
    intro j
    have h1 : n j.val.i ≤ j.val.j := Nat.le_of_not_gt j.property
    simp [emboss,(h.good j.val.i).awayix _ h1,(h.good j.val.i).awayd _ h1,
      (h.good j.val.i).awayp _ h1]

end Band
end Bench
end
end PowerSaving.RAM

end OAI
end
end

section
section
namespace OAI

namespace PowerSaving.RAM
open Ty Slant Slant.Stroke
noncomputable section

namespace Bench
variable {m : Bool} {ι : Type U} {κ : Type V} {b : Bench m ι} {q : Bench m κ}

def tickCount {ι : Type*} (r : ι→Reel) := fun i => (r i).beats

structure Engrave (b : Bench m ι) (n : ι→ℕ) (r : ι→Reel) : Prop where
  sound : ∀ i,(r i).Sound (n i)
  count : b.Digit (tickCount r)
  width : b.Digit n
  layers : b.Makes filmTy (fun i => film (n i) (r i))

namespace Engrave
variable {n e : ι→ℕ} {r u : ι→Reel}

lemma transfer {f : ι→κ} {n : κ→ℕ} {s : κ→Reel} (h : q.Engrave n s) (g : b.Feeds q f) :
    b.Engrave (fun i => n (f i)) (fun i => s (f i)) :=
  ⟨fun i => h.sound (f i),draw g h.count,draw g h.width,pull g h.layers⟩

lemma plate (h : b.Engrave n r) (t : ι→ℕ) (ht : b.Makes w t) (hz : ∀ i,t i < tickCount r i) :
    b.Band n fun i => (r i).atBeat (t i) :=
  ⟨fun i => h.sound i (t i) (hz i),h.width,Makes.pick (t:=stripeTy) (n:=tickCount r)
    (fun i j => stripe (n i) ((r i).atBeat j)) h.layers ht hz⟩

lemma full (h : ∀ i,(r i).Sound (n i)) (hk : b.Digit (tickCount r)) (hw : b.Digit n)
    (hh : (b.scan (tickCount r)).Makes stripeTy fun d => stripe (n d.i) ((r d.i).atBeat d.j)) :
    b.Engrave n r := ⟨h,hk,hw, Bench.tab (t:=stripeTy) hk _ hh⟩

lemma single {p : ι→Stroke} (h : b.Band n p) :
    b.Engrave n (fun i => Reel.tick (p i)) :=
  full (fun i => Reel.sound_tick (h.good i)) (Digit.wc 1)
    h.width (pull (Feeds.scan b (fun _ => 1)) h.sheet)

lemma rest (h : b.Digit n) {e} (hh : b.Digit e) :
    b.Engrave n (fun i => Reel.wait (e i)) :=
  full (fun _ => Reel.sound_wait _ _) hh h (pull (Feeds.scan b e) (Band.noOrder h).sheet)

lemma stack (h : b.Engrave n r) (g : b.Engrave n u) :
    b.Engrave n (fun i => (r i).stack (u i)) := by
  let M i := (r i).beats+(u i).beats
  have hm : b.Digit M := h.count.add g.count
  refine full (fun i => (h.sound i).stack (g.sound i)) hm h.width ?_
  let P := b.scan M
  have F := Feeds.scan b M
  let Q (d : During M) := d.j<(r d.i).beats
  have hp : P.Digit During.j := slot hm
  have hq := h.transfer F
  have hr : P.Study Q := Study.lt hp hq.count
  refine chooseM hr ?_ ?_
  · have H := restricted P Q
    refine ((hq.transfer H).plate _ (draw H hp).run (fun i => i.property)).sheet.congr ?_
    intro j
    simp [Reel.stack, show j.val.j<(r j.val.i).beats from j.property]
  · have G := restricted P (fun i => ¬Q i)
    have hh := (g.transfer F).transfer G
    have hk := (draw G hp).sub (draw G hq.count)
    have hx : ∀ i : {j // ¬ Q j}, i.val.j-(r i.val.i).beats < (u i.val.i).beats := by
      intro i
      have hg : i.val.j<(r i.val.i).beats+(u i.val.i).beats := i.val.hj
      have hh : ¬ i.val.j<(r i.val.i).beats := i.property
      omega
    refine (hh.plate _ hk.run hx).sheet.congr ?_
    intro j; simp [Reel.stack,tickCount,show ¬ j.val.j<(r j.val.i).beats from j.property]

lemma parallel (h : b.Engrave n r) (g : b.Engrave e u) (hk : ∀ i,(r i).beats=(u i).beats) :
    b.Engrave (fun i => n i+e i) (fun i => Reel.parallel (n i) (r i) (u i)) := by
  refine full (fun i => (h.sound i).parallel (g.sound i) (hk i)) h.count
    (h.width.add g.width) ?_
  have F := Feeds.scan b (tickCount r)
  have hi := (slot h.count).run
  have hs := (h.transfer F).plate During.j hi During.hj
  have hv : ∀ d : During (tickCount r), d.j<(u d.i).beats := by
    intro j; rw [← hk]
    exact j.hj
  exact (hs.beside ((g.transfer F).plate During.j hi hv)).sheet

lemma wider (h : b.Engrave n r) (k : b.Digit e) (hI : ∀ i,n i ≤ e i) :
    b.Engrave e r := by
  refine full (fun i => (h.sound i).wider (hI i)) h.count k ?_
  have F := Feeds.scan b (tickCount r)
  exact (((h.transfer F).plate During.j (slot h.count).run During.hj).wider (draw F k)
    (fun i => hI _)).sheet

lemma mount (h : b.Engrave n r) (k : b.Digit e) :
    b.Engrave (fun i => e i+n i) (fun i => Reel.atBase (e i) (r i)) :=
  (rest k h.count).parallel h (fun _ => rfl)

lemma switch {P : ι→Prop} (hp : b.Study P)
    (h : (b.scrutin P).Engrave (fun i => n i.val) (fun i => r i.val))
    (hh : (b.scrutin (fun i => ¬ P i)).Engrave (fun i => n i.val) (fun i => r i.val)) :
    b.Engrave n r :=
  ⟨fun i => by
    by_cases hi : P i
    · exact h.sound ⟨i,hi⟩
    · exact hh.sound ⟨i,hi⟩,
    chooseN hp h.count hh.count,chooseN hp h.width hh.width,chooseM hp h.layers hh.layers⟩

lemma congr (h : b.Engrave n r) (g : ∀ i,n i=e i) (k : ∀ i,r i=u i) :
    b.Engrave e u := by rwa [← funext g,← funext k]

lemma fork {P : ι→Prop} [DecidablePred P] (hp : b.Study P)
    (h : (b.scrutin P).Engrave (fun i => n i.val) (fun i => r i.val))
    (hh : (b.scrutin (fun i => ¬P i)).Engrave (fun i => n i.val) (fun i => u i.val)) :
    b.Engrave n (fun i => if P i then r i else u i) :=
  switch hp (h.congr (fun _ => rfl) (fun i => (ite_eq_left i.property).symm))
    (hh.congr (fun _ => rfl) (fun i => (ite_eq_right i.property).symm))

lemma plain (l : ι→ℕ→ℕ) (x : ι→Line) (h : b.Digit n)
    (ha : ∀ i, ∀ j<n i,l i j<n i)
    (g : (b.scan n).Makes w (fun i => l i.i i.j)) (k : b.Fabric n x) :
    b.Engrave n (fun i => Reel.tick (Stroke.plain (n i) (l i) (x i))) :=
  single (Band.plain h ha g k.bright)

lemma swatch (h : b.Digit n) (x : ι→Line) (k : b.Fabric n x) :
    b.Engrave n (fun i => Reel.swatch (n i) (x i)) :=
  plain _ _ h (fun _ _ hi => hi) (slot h).run k

lemma lace (l : ι→ℕ→ℕ) (h : b.Digit n)
    (ha : ∀ i, ∀ j<n i,l i j<n i)
    (g : (b.scan n).Makes w (fun i => l i.i i.j)) :
    b.Engrave n (fun i => Reel.lace (n i) (l i)) :=
  plain _ _ h ha g Fabric.one
end Engrave
end Bench
end
end PowerSaving.RAM

end OAI
end
end

section
section
namespace OAI

/-! Prefix computation and tensor gather. -/
namespace PowerSaving.Grove
open Slant Finset
noncomputable section

/-- Run state updates in order, with natural prefix addressing.
For step: parameters (axis, old prefix, extension digit, previous state). -/
def climb {α : Type*} (r : Axes) (x : α)
    (step : ℕ → ℕ → ℕ → α → α) : ℕ → ℕ → α
  | 0 => fun _ => x
  | l+1 => fun i => step l (i/r l) (i%r l) (climb r x step l (i/r l))

def survey (r : Axes) (u : ℕ → Stroke) : ℕ → ℕ → ℕ × ℂ :=
  climb r (0,1) fun i _ a s => (s.1*r i+(u i).ix a,s.2*(u i).dye a)

lemma survey_lt (r : Axes) (l : ℕ) (u : ℕ → Stroke) (h : Splits r l)
    (g : ∀ i<l, (u i).Sound (r i)) :
    ∀ j<extent r l, (survey r u l j).1<extent r l := by
  induction l with
  | zero => intro i hi; change 0<1; omega
  | succ l ih =>
    intro j hj
    exact h.join_lt (ih (h.cut (by omega)) (fun i hi => g i (by omega)) _
      (h.div_lt hj)) ((g l (by omega)).bdix _ (h.mod_lt j))

lemma canopy_survey (r : Axes) (l : ℕ) (u : ℕ → Stroke) (h : Splits r l)
    (g : ∀ i<l, (u i).Sound (r i)) :
    ∀ i<extent r l, ∀ j<extent r l,
      canopy r (fun t => leafM (u t)) l i j =
      if j=(survey r u l i).1 then (survey r u l i).2 else 0 := by
  induction l with
  | zero =>
    intro i hi j hj
    change j<1 at hj
    have h : j=0 := by omega
    simp [survey,climb,h,canopy]
  | succ l ih =>
    intro i hi j hj
    let v := survey r u l (i/r l)
    let b := (u l).ix (i%r l)
    have hb : b < r l := (g l (by omega)).bdix _ (h.mod_lt i)
    have H : j=v.1*r l+b ↔ j/r l=v.1 ∧ j%r l=b := by
      constructor
      · intro h; rw [h,chops _ _ _ hb,chips _ _ _ hb]; exact ⟨rfl,rfl⟩
      · rintro ⟨A,B⟩; rw [← A,← B]; exact (joined ..).symm
    change canopy r _ l _ _ * leafM (u l) _ _ =
      if j=v.1*r l+b then v.2 * (u l).dye (i%r l) else 0
    rw [ih (h.cut (by omega)) (fun i hi => g i (by omega)) _ (h.div_lt hi) _
      (h.div_lt hj)]
    change (if j/r l=v.1 then v.2 else 0) *
      (if j%r l=b then _ else 0) = if j=v.1*r l+b then _ else _
    by_cases A : j/r l=v.1 <;> by_cases B : j%r l=b <;> simp [H,A,B]

theorem graft_survey (r : Axes) (l : ℕ) (u : ℕ → Stroke) (h : Splits r l)
    (g : ∀ i<l, (u i).Sound (r i)) (x : Line) (j : ℕ) (hj : j<extent r l) :
    graft (extent r l) (canopy r (fun t => leafM (u t)) l) x j =
    (survey r u l j).2 * x (survey r u l j).1 := by
  let t := survey r u l j
  have ht := survey_lt r l u h g j hj
  change ∑ i ∈ range _, _ = t.2*x t.1
  rw [sum_eq_single t.1]
  · rw [canopy_survey r l u h g j hj _ ht, ite_eq_left rfl]
  · intro b hb hg
    rw [canopy_survey r l u h g j hj _ (mem_range.mp hb), ite_eq_right hg, zero_mul]
  · intro hh; exact absurd (mem_range.mpr ht) hh

end
end PowerSaving.Grove

end OAI
end
end

section
section
namespace OAI

namespace PowerSaving.RAM
open Ty Finset Grove Slant
noncomputable section
namespace Bench
variable {m : Bool} {ι : Type U} {κ : Type V}

structure Fen (b : Bench m ι) (l : ι→ℕ) (r : ι→Axes) : Prop where
  high : b.Nick l
  good : ∀ i,Splits (r i) (l i)
  span : Small b.size fun i => extent (r i) (l i)
  part : (b.scan l).Nick fun d => r d.i d.j

abbrev routes {ι : Type*} (l : ι→ℕ) (r : ι→Axes) (d : During l) :=
  extent (r d.i) (d.j+1)

abbrev Forks (l : ι→ℕ) (r : ι→Axes) := During (routes l r)

variable {l : ι→ℕ} {r : ι→Axes}

namespace Forks
def tUp (d : Forks l r) := d.j/r d.i.i d.i.j
def tOff (d : Forks l r) := d.j%r d.i.i d.i.j
end Forks

variable {b : Bench m ι} {q : Bench m κ}
open Forks

namespace Fen

lemma transfer {l : κ→ℕ} {r : κ→Axes} (h : q.Fen l r) {f} (g : b.Instant q f) :
    b.Fen (fun i => l (f i)) (fun i => r (f i)) := by
  let L i := l (f i)
  have F := Instant.scan b L
  let p : During L→During l := fun i => ⟨f i.i,i.j,i.hj⟩
  have G : (b.scan L).Instant (q.scan l) p :=
    Instant.select (F.next g) (chop (h.high.transfer g)).close
  exact ⟨h.high.transfer g,fun i => h.good _,(h.span.reindex f).trans g.covers,
    h.part.transfer G⟩

lemma shrunk (h : b.Fen l r) (d : During l) :
    Splits (r d.i) (d.j+1) := (h.good d.i).cut d.hj

lemma midst (h : b.Fen l r) :
    Small (fun d : During l => b.size d.i) fun d => extent (r d.i) d.j :=
  (h.span.reindex During.i).mono fun i => (h.good _).extent_le i.hj.le

lemma smaller (h : b.Fen l r) (d : Forks l r) :
    tUp d<extent (r d.i.i) d.i.j := (h.shrunk _).div_lt d.hj
lemma lower (h : b.Fen l r) (d : Forks l r) :
    tOff d < r d.i.i d.i.j := (h.shrunk _).mod_lt _

/-- Step bench. Indexed by the 'combined' new prefix; on tray are ambient-axis bench,
then decoded old prefix, offset, and previous state. -/
def stalk (b : Bench m ι) (l : ι→ℕ) (r : ι→Axes) (s : Ty) (S : ι → ℕ → ℕ → T s) :
    Bench m (Forks l r) :=
  ((b.scan l).along During.i).extend (p w (p w s))
    (fun i => (tUp i,tOff i,S i.i.i i.i.j (tUp i)))

lemma stalkFeeds (b : Bench m ι) (l : ι→ℕ) (r : ι→Axes) (s : Ty) (S : ι → ℕ → ℕ → T s) :
    (stalk b l r s S).Instant (b.scan l) During.i :=
  (Instant.extend ((b.scan l).along During.i) (t:=p w (p w s)) _).next
    (Instant.along (b.scan l) During.i)

variable {s : Ty}

lemma stalkReads (h : b.Fen l r) (S : ι → ℕ → ℕ → T s) :
    let B := stalk b l r s S
    B.Nick tUp ∧ B.Nick tOff ∧ B.Moves (fun _ => 0) s (fun i => S i.i.i i.i.j (tUp i)) := by
  intro B
  have H : B.Moves (fun _ => 0) (p w (p w s))
      (fun d => (tUp d,tOff d,S d.i.i d.i.j (tUp d))) :=
    cherry ((b.scan l).along During.i) (t:=p w (p w s)) _
  exact ⟨⟨H.fst,(h.midst.reindex During.i).mono fun d => (h.smaller _).le⟩,
    ⟨H.snd.fst,(h.part.small.reindex During.i).mono fun d => (h.lower _).le⟩,H.snd.snd⟩

/-- Linear array work traversal theorem (using table of active prefixes each level). -/
theorem visit (h : b.Fen l r) (S : ι → ℕ → ℕ → T s)
    (hS : b.Moves (fun _ => 0) s fun i => S i 0 0)
    (hs : (stalk b l r s S).Moves (fun _ => 0) s fun d => S d.i.i (d.i.j+1) d.j) :
    b.Moves (fun i => extent (r i) (l i)) (a s) fun i =>
      Tape.tab (extent (r i) (l i)) (S i (l i)) := by
  let M (i : ι) (j : ℕ) := Tape.tab (extent (r i) j) (S i j)
  let D := b.climbs l (a s) M
  let X := D.scan (routes l r)
  have F := Instant.climbs b l M (t:=a s)
  have hi := stride h.high M (t:=a s)
  have V : D.Instant (b.scan l) id := Instant.select F hi.close
  have T := Instant.scan D (routes l r)
  have hm := tokenNow b l M (t:=a s)
  have hg : D.Nick (routes l r) := by
    have hq : D.Nick fun i => extent (r i.i) i.j := ⟨hm.len h.midst,h.midst⟩
    exact hq.mul (h.part.transfer V)
  have hh : X.Instant (stalk b l r s S) id := by
    let K := stalk b l r s S
    have hk : X.Instant ((b.scan l).along During.i) (fun d : Forks l r => d) :=
      let U := T.next V; ⟨U.prep,U.covers⟩
    have ha := chop hg
    have hb := (h.part.transfer V).transfer T
    have hc := ha.div hb; have hd := ha.residue hb
    refine hk.supply (t:=p w (p w s)) (x:=fun d : Forks l r => (tUp d,tOff d,S d.i.i d.i.j (tUp d))) ?_
    have he := Moves.pick (b:=X) (t:=s) (n:=fun i => extent (r i.i.i) i.i.j)
      (fun i j => S i.i.i i.i.j j) (hm.transfer T) hc.close h.smaller -- typo
    exact hc.close.pair (hd.close.pair he)
  have step :
      D.Moves (routes l r) (a s) fun i => M i.i (i.j+1) :=
    arrayNow hg (fun d j => S d.i (d.j+1) j) (hs.transfer hh)
  have hB : b.Moves (fun _ => 0) (a s) fun i => M i 0 := by
    let n (_ : ι) := 1
    have hb := hS.transfer (Instant.scan b n)
    have he (d : During n) : S d.i 0 0=S d.i 0 d.j := by
      have hj : d.j<1 := d.hj
      rw [show d.j=0 by omega]
    exact (arrayNow (Nick.wc 1) _ (hb.congr he)).weaken (Dom.const _ _)
  refine (repeatM (t:=a s) h.high M (u:=fun i j => extent (r i) (j+1)) hB step).weaken ?_
  refine ⟨4,fun i => ?_⟩
  have h1 := (h.good i).axes_le
  have h2 := (h.good i).tree_bound
  rw [sum_range_succ'] at h2
  dsimp only
  omega

end Fen
end Bench
end
end PowerSaving.RAM

end OAI
end
end

section
section
namespace OAI

/-! Local packing tables, printed in local polynomial time. -/
namespace PowerSaving.RAM
open Ty Finset
open Grove Shard Slant Hem
noncomputable section

abbrev chipTy := p w (p w (p w w)) -- start width height seat
abbrev sapTy := p w sc -- lookup and dye
abbrev blossomTy := p sapTy chipTy
abbrev leafTy := a blossomTy
abbrev treeTy := a leafTy

def chip (s : Shard) : T chipTy := (s.start,s.width,s.height,s.seat)

def blossom (u : Stroke) (i : ℕ) : T blossomTy :=
  ((u.ix i,u.dye i),chip (hem u i))

def leavesT (n : ℕ) (u : Stroke) : T leafTy := Tape.tab n (blossom u)
def treeT (n : ℕ) (u : Reel) : T treeTy := Tape.tab u.beats fun i => leavesT n (u.atBeat i)

namespace Bench
variable {m : Bool} {ι : Type U} {κ : Type V} {b : Bench m ι} {q : Bench m κ}

variable {s : ι → Stroke} {n x : ι→ℕ}
namespace Band

lemma partD (h : b.Band n s) (hx : b.Digit x) (hi : ∀ i, x i<n i) :
    b.Digit fun i => (s i).partner (x i) :=
  ⟨(h.showOne hx.run hi).snd.snd,h.width.small.mono fun i => ((h.good i).bdp _ (hi i)).le⟩

lemma crownD (h : b.Band n s) (hx : b.Digit x) (hi : ∀ i, x i<n i) :
    b.Digit fun i => crown (s i) (x i) :=
  hx.minimum (h.partD hx hi)

-- if exact operations
lemma trial (hx : b.Digit n) (hy : b.Digit x) {y z : ι→ℕ} (h : b.Digit y) (g : b.Digit z) :
    b.Digit (fun i => if n i=x i then y i else z i) := by
  let P i := n i=x i
  have hh : b.Study P := Study.eq hx hy
  exact branchN hh (draw (restricted b P) h) (draw (restricted b (fun i => ¬ P i)) g)

lemma thickD (h : b.Band n s) (hx : b.Digit x) (hi : ∀ i, x i<n i) :
    b.Digit fun i => thickness (s i) (x i) :=
  trial hx (h.partD hx hi) (Digit.wc 1) (Digit.wc 2)

lemma trimD (h : b.Band n s) (hx : b.Digit x) (hi : ∀ i, x i<n i) :
    b.Digit fun i => trim (s i) (x i) :=
  trial hx (h.crownD hx hi) (h.thickD hx hi) (Digit.wc 0)

lemma sumsD (h : b.Band n s) (hx : b.Digit x) (hi : ∀ i, x i<n i) :
    b.Digit fun i => sums (s i) (x i) := by
  let S i j := sums (s i) j
  let B := b.climbs x w S
  have sm (i : ι) (j : ℕ) (hj : j≤n i) : S i j≤n i :=
    (sums_mono _ hj).trans (sum_trim (h.good i)).le
  have H : B.Digit fun i => S i.i i.j :=
    ⟨stepsum b x (t:=w) S,(h.width.small.reindex During.i).mono
      fun i => sm _ _ (i.hj.trans (hi _)).le⟩
  have F := Feeds.climbs b x (t:=w) S
  have K := (h.transfer F).trimD (stepi (t:=w) hx S) (fun i => i.hj.trans (hi _))
  refine ⟨loop (t:=w) hx S ((Makes.wc 0).congr fun i => by simp [S,sums]) ((H.add K).congr ?_).run,
    h.width.small.mono fun i => sm _ _ (hi _).le⟩
  intro i; simp [S,sums,sum_range_succ]

lemma blossomD (h : b.Band n s) (hx : b.Digit x) (hi : ∀ i, x i<n i) :
    b.Makes blossomTy fun i => blossom (s i) (x i) := by
  have hc := h.crownD hx hi
  have ht : ∀ i, crown (s i) (x i)<n i :=
    fun i => Nat.lt_of_le_of_lt (min_le_left ..) (hi i)
  have hu := trial hx (h.partD hx hi) (Digit.wc 0) (Digit.wc 1)
  have hk := trial hx hc (Digit.wc 0) (Digit.wc 1)
  have hg := (h.sumsD hc ht).run.pair ((h.thickD hx hi).run.pair (hu.run.pair hk.run))
  have hh := h.showOne hx.run hi
  exact (hh.fst.pair hh.snd.fst).pair hg

lemma leavesD (h : b.Band n s) : b.Makes leafTy fun i => leavesT (n i) (s i) :=
  tab (t:=blossomTy) h.width _
    ((h.transfer (Feeds.scan b _)).blossomD (slot h.width) During.hj)

end Band

lemma Engrave.tree {u : ι → Reel} (h : b.Engrave n u) :
    b.Makes treeTy fun i => treeT (n i) (u i) :=
  tab (t:=leafTy) h.count _
    (((h.transfer (Feeds.scan b _)).plate _ (slot h.count).run During.hj).leavesD)

-- use in array work
structure Spring (b : Bench m ι) (n : ι→ℕ) (s : ι→Stroke) : Prop where
  good : ∀ i, (s i).Sound (n i)
  tree : b.Moves (fun _ => 0) leafTy fun i => leavesT (n i) (s i)

namespace Spring

lemma transfer {n : κ→ℕ} {s : κ→Stroke} (h : q.Spring n s) {f} (g : b.Instant q f) :
    b.Spring (fun i => n (f i)) (fun i => s (f i)) :=
  ⟨fun _ => h.good _,h.tree.transfer g⟩

lemma read (h : b.Spring n s) (hx : b.Nick x) (hi : ∀ i, x i < n i) :
    b.Moves (fun _ => 0) blossomTy fun i => blossom (s i) (x i) :=
  Moves.pick (n:=n) (t:=blossomTy) _ h.tree hx.close hi
end Spring

structure Bough (b : Bench m ι) (l : ι→ℕ) (r : ι→Axes) (u : ι→ℕ→Stroke) : Prop where
  fen : b.Fen l r
  leaf : (b.scan l).Spring (fun i => r i.i i.j) (fun i => u i.i i.j)

namespace Bough
variable {l : ι→ℕ} {r : ι→Axes} {u : ι→ℕ→Stroke}

lemma good (h : b.Bough l r u) (i : ι) (j : ℕ) (hj : j<l i) :
    (u i j).Sound (r i j) :=
  h.leaf.good ⟨i,j,hj⟩

lemma transfer {l : κ→ℕ} {r : κ→Axes} {u : κ→ℕ→Stroke} (h : q.Bough l r u) {f}
    (g : b.Instant q f) :
    b.Bough (fun i => l (f i)) (fun i => r (f i)) (fun i => u (f i)) := by
  let L i := l (f i)
  have F := Instant.scan b L
  let p : During L→During l := fun i => ⟨f i.i,i.j,i.hj⟩
  have H := h.fen.transfer g
  have G : (b.scan L).Instant (q.scan l) p :=
    Instant.select (F.next g) (chop H.high).close
  exact ⟨H,h.leaf.transfer G⟩
end Bough
end Bench
end
end PowerSaving.RAM

end OAI
end
end

section
section
namespace OAI

/-! Compile synchronized gather slot, and synchronized sector packing metadata. -/
namespace PowerSaving.RAM
open Ty Grove
noncomputable section


namespace Bench
open Forks Slant Shard
variable {m : Bool} {ι : Type U} {κ : Type V} {b : Bench m ι} {q : Bench m κ}
  {n : ι→ℕ} {Y : ι→Shard}

-- all chip fields within budget
structure Kit (b : Bench m ι) (Y : ι→Shard) : Prop where
  starts : b.Nick fun i => (Y i).start
  widths : b.Nick fun i => (Y i).width
  tall : b.Nick fun i => (Y i).height
  seat : b.Nick fun i => (Y i).seat

namespace Kit

lemma lend (h : b.Kit Y) : b.Moves (fun _ => 0) chipTy fun i => chip (Y i) :=
  h.starts.close.pair (h.widths.close.pair (h.tall.close.pair h.seat.close))

lemma addr (h : b.Kit Y) : b.Nick fun i => (Y i).addr := h.starts.add h.seat

lemma grab {l : ι→ℕ} (h : Small b.size n) (hh : ∀ i,(Y i).Mark (n i) (l i))
    (hg : b.Moves (fun _ => 0) chipTy fun i => chip (Y i)) : b.Kit Y := by
  have H (i : ι) := (hh i).endsBy
  have hx (i : ι) : (Y i).width ≤ n i :=
    le_trans (Nat.le_add_left (Y i).width (Y i).start) (H i)
  have hb (i : ι) : (Y i).height < (Y i).width := (hh i).size.symm ▸ Nat.lt_two_pow_self
  exact ⟨⟨hg.fst,h.mono fun i => ((hh i).starts.le.trans (H i))⟩,
    ⟨hg.snd.fst,h.mono hx⟩,
    ⟨hg.snd.snd.fst,h.mono fun i => (hb i).le.trans (hx i)⟩,
    ⟨hg.snd.snd.snd,h.mono fun i => (hh i).place.le.trans (hx i)⟩⟩

lemma roll {Z : ι→Shard} (h : b.Kit Y) (g : b.Kit Z) (hh : b.Nick n) :
    b.Kit fun i => fringe (n i) (Y i) (Z i) :=
  ⟨(h.starts.mul hh).add (h.widths.mul g.starts), h.widths.mul g.widths,
    h.tall.add g.tall,(h.seat.mul g.widths).add g.seat⟩

lemma seedKit (b : Bench m ι) : b.Kit fun _ => seed :=
  ⟨Nick.wc _, Nick.wc _, Nick.wc _, Nick.wc _⟩
end Kit

variable {l : ι→ℕ} {r : ι→Axes} {u : ι → ℕ → Stroke}
namespace Bough

theorem prospect (h : b.Bough l r u) :
    b.Moves (fun i => extent (r i) (l i)) (a sapTy) fun i =>
      Tape.tab (extent (r i) (l i)) (survey (r i) (u i) (l i)) := by
  let S i := survey (r i) (u i)
  have hF := h.fen
  refine hF.visit (s:=sapTy) S ((Moves.wc 0).pair Moves.one) ?_
  let D := Fen.stalk b l r sapTy S
  have F := Fen.stalkFeeds b l r sapTy S
  have hH := hF.stalkReads (s:=sapTy) S
  let g := h.leaf.transfer F
  have hk := g.read hH.2.1 hF.lower
  have ha : D.Nick fun i => (S i.i.i i.i.j (tUp i)).1 := by
    refine ⟨hH.2.2.fst,(hF.midst.reindex During.i).mono ?_⟩
    intro i
    have hm := hF.shrunk i.i
    exact (survey_lt _ _ _ (hm.cut (by omega))
      (fun j hj => h.good i.i.i j (hj.trans i.i.hj)) _ (hF.smaller i)).le
  have hR := hF.part.transfer F
  have hc : D.Nick fun i => (u i.i.i i.i.j).ix (tOff i) :=
    ⟨hk.fst.fst,hR.small.mono fun i => ((g.good i).bdix _ (hF.lower i)).le⟩
  exact ((ha.mul hR).add hc).close.pair (hH.2.2.snd.mul hk.fst.snd)

theorem bedding (h : b.Bough l r u) :
    b.Moves (fun i => extent (r i) (l i)) (a chipTy) fun i =>
      Tape.tab (extent (r i) (l i)) fun j => chip (mosaic (r i) (u i) (l i) j) := by
  let S i j k := chip (mosaic (r i) (u i) j k)
  have hF := h.fen
  refine hF.visit (s:=chipTy) S (Kit.seedKit b).lend ?_
  let D := Fen.stalk b l r chipTy S
  have F := Fen.stalkFeeds b l r chipTy S
  have hH := hF.stalkReads (s:=chipTy) S
  let g := h.leaf.transfer F
  have hk := g.read hH.2.1 hF.lower
  have hR := hF.part.transfer F
  have hY : D.Kit (fun i => Hem.hem (u i.i.i i.i.j) (tOff i)) :=
    Kit.grab hR.small (fun i => Hem.marked (g.good i) (hF.lower i)) hk.snd
  have hX : D.Kit fun i => mosaic (r i.i.i) (u i.i.i) i.i.j (tUp i) := by
    refine Kit.grab (l:=fun i => i.i.j) (hF.midst.reindex During.i) ?_ hH.2.2
    intro d
    exact (mosaic_quilt _ _ _ ((hF.shrunk _).cut (by omega))
      (fun j hj => h.good d.i.i j (hj.trans d.i.hj))).mark _ (hF.smaller d)
  exact (hX.roll hY hR).lend

/-- Apply synchronized scaled-lookup slot to a vector. -/
theorem glean (h : b.Bough l r u) (cl : Paint) (x : ι → Line)
    (hx : b.Moves (fun _ => 0) (a (c cl)) fun i => Tape.tab (extent (r i) (l i)) (x i)) :
    b.Moves (fun i => extent (r i) (l i)) (a (c cl)) fun i =>
      Tape.tab (extent (r i) (l i)) (graft (extent (r i) (l i))
        (canopy (r i) (fun j => leafM (u i j)) (l i)) (x i)) := by
  let n i := extent (r i) (l i)
  let S i := survey (r i) (u i) (l i)
  let D := b.extend (a sapTy) (fun i => Tape.tab (n i) (S i))
  have hn : b.Nick n := ⟨hx.len h.fen.span,h.fen.span⟩
  have F := Instant.extend b (fun i => Tape.tab (n i) (S i)) (t:=a sapTy)
  have G := Instant.scan D n
  have hg := hn.transfer F
  refine caseM h.prospect (arrayNow hg _ ?_)
  have hp : D.Moves (fun _ => 0) (a sapTy) fun i => Tape.tab (n i) (S i) :=
    cherry b _
  have HH := Moves.pick (b:=D.scan n) (t:=sapTy) (n:=fun i => n i.i) (fun i => S i.i)
    (hp.transfer G) (chop hg).close During.hj
  have hd (i : During n) : (S i.i i.j).1<n i.i :=
    survey_lt _ _ _ (h.fen.good _) (h.good _) _ i.hj
  have hX := Moves.pick (b:=D.scan n) (t:=c cl) (n:=fun i => n i.i) (fun i => x i.i)
    (hx.transfer (G.next F)) HH.fst hd
  exact (HH.snd.mul hX).congr (fun i =>
    (graft_survey _ _ _ (h.fen.good i.i) (h.good _) _ _ i.hj).symm)

end Bough
end Bench

end
end PowerSaving.RAM

end OAI
end
end

section
section
namespace OAI
/-!
Shard effect = binary kernel applied in contiguous sectors.
-/
namespace PowerSaving.Grove
open Slant Shard Hem Binary Finset Matrix
noncomputable section

/-- natural address binary kernel -/
def fleck (i j : ℕ) : ℂ := if i=j then ca else cb
def prism : ℕ → Wood
  | 0 => fun _ _ => 1
  | k+1 => fun i j => prism k (i/2) (j/2) * fleck (i%2) (j%2)
def gleam (k : ℕ) (x : Line) : Line := graft (2^k) (prism k) x

lemma bits_next (k : ℕ) (x : Bits (k+1)) :
    (bits (k+1)).loc x = (bits k).loc (fun i => x i.succ)*2+(x 0).val := by
  rw [bits_loc,bits_loc,Fin.sum_univ_succ]
  simp [pow_succ,sum_mul,mul_assoc,Nat.add_comm]

lemma prism_loc (k : ℕ) (x y : Bits k) :
    prism k ((bits k).loc x) ((bits k).loc y) = kernel (Fin k) x y := by
  induction k with
  | zero => simp [prism,kernel]
  | succ k ih =>
    simp only [prism,bits_next]
    have hx : (x 0).val < 2 := ZMod.val_lt _
    have hy : (y 0).val < 2 := ZMod.val_lt _
    rw [chops _ _ 2 hx,chips _ _ 2 hx,chops _ _ 2 hy,chips _ _ 2 hy,ih]
    simp only [kernel,digitProd_apply,Fin.prod_univ_succ]
    have h (i j : F) : fleck i.val j.val=littleC i j := by
      have hone : (1:F).val=1 := ZMod.val_one ..
      rcases bit_cases i with rfl|rfl <;> rcases bit_cases j with rfl|rfl <;> simp [littleC,fleck,hone]
    rw [h]; ring

lemma sum_bits_addr (k : ℕ) (f : Line) :
    ∑ i ∈ range (2^k), f i = ∑ x : Bits k, f ((bits k).loc x) := by
  rw [← Fin.sum_univ_eq_sum_range f (2^k)]
  exact (Equiv.sum_comp (bits k).index (fun i => f i.val)).symm

lemma gleam_loc (k : ℕ) (v : Line) (x : Bits k) :
    gleam k v ((bits k).loc x) =
    ripple k (fun j => v ((bits k).loc j)) x := by
  unfold gleam graft; rw [sum_bits_addr]
  simp_rw [prism_loc k]
  rfl

def gleans (f g : Shard) : ℂ :=
  if f.start=g.start then prism f.height f.seat g.seat else 0

lemma leaf_gleans {n : ℕ} {u : Stroke} (h : u.Sound n) (i j : ℕ) (hi : i<n) (hj : j<n) :
    leafC u i j=gleans (hem u i) (hem u j) := by
  let s := hem u
  change _=gleans (s i) (s j)
  by_cases g : (s i).start=(s j).start
  · rw [gleans,ite_eq_left g]
    have hh := crown_class h (class_of_start h hi hj g)
    by_cases H : u.partner i=i
    · have e : j=i := hh.elim id (·.trans H); subst j
      have hu : (s i).height=0 := by simp [s,hem,up,H]
      rw [hu]
      simp [leafC,H,prism,white]
    · have hu : (s i).height=1 := by simp [s,hem,up,Ne.symm H]
      have ht (i : ℕ) : (s i).seat < 2 := by
        change tier u i<2; unfold tier; split <;> omega
      rw [hu]
      simp only [leafC,H,↓reduceIte,prism,Nat.mod_eq_of_lt (ht _),one_mul]
      rcases hh with e|e
      · subst j; simp [fleck, Ne.symm H]
      · subst j
        have HG : (s i).seat ≠ (s (u.partner i)).seat := Ne.symm (tier_partner_ne h H)
        simp [fleck, H, HG]
  · rw [gleans,ite_eq_right g]
    have G : j ≠ i := fun k => g (by rw [k])
    have H : j ≠ u.partner i := fun k => g (by
      rw [k]; exact (same_class h (crown_partner h).symm).1)
    unfold leafC white; split <;> simp

/-- The `prism` multiplies under shard composition. Need low-word append
of only two choices (0 or 1 low bits). -/
lemma prism_fringe {n l m : ℕ} {u x v y : Shard}
    (_hl : u.Mark n l) (_hl' : v.Mark n l) (hn : x.Mark m 1) (hn' : y.Mark m 1)
    (hs : x.same y) :
    prism (fringe m u x).height (fringe m u x).seat (fringe m v y).seat =
    prism u.height u.seat v.seat * prism x.height x.seat y.seat := by
  have hh := hn.tall
  have h := hn.size
  have k := hn.place; have k' := hn'.place
  have hxy := hs.2.1
  change prism (u.height+x.height) (u.seat*x.width+x.seat) (v.seat*y.width+y.seat)=_
  rcases Nat.eq_zero_or_pos x.height with g|g
  · rw [g] at h ⊢
    have ht : x.width=1 := h
    have ht' : y.width=1 := hxy ▸ ht
    have hx : x.seat=0 := by omega
    have hy : y.seat=0 := by omega
    simp [ht,ht',hx,hy,prism]
  · have hg : x.height=1 := by omega
    rw [hg] at h ⊢
    have ht : x.width=2 := h
    have ht' : y.width=2 := hxy ▸ ht
    rw [ht,ht']; rw [ht] at k; rw [ht'] at k'
    simp only [prism,chops _ _ _ k,chops _ _ _ k',chips _ _ _ k,chips _ _ _ k',
      Nat.mod_eq_of_lt k,Nat.mod_eq_of_lt k',one_mul]

lemma gleans_fringe (m n l : ℕ) {f g : ℕ → Shard} (h : Quilt n l f)
    (k : Quilt m 1 g) (i j a b : ℕ) (hi : i<n) (hj : j<n) (ha : a < m) (hb : b < m) :
    gleans (fringe m (f i) (g a)) (fringe m (f j) (g b)) =
    gleans (f i) (f j) * gleans (g a) (g b) := by
  let u := fringe m (f i) (g a)
  let v := fringe m (f j) (g b)
  have h1 : u.Mark (n*m) (l+1) := (h.mark i hi).fringe (k.mark a ha)
  have h2 : v.Mark (n*m) (l+1) := (h.mark j hj).fringe (k.mark b hb)
  have iffStart : u.start=v.start ↔
      (f i).start=(f j).start ∧ (g a).start=(g b).start := by
    constructor
    · intro H
      have hu := fr_unique _ _ (k.mark a ha) (k.mark b hb) (h.mark i hi) (h.mark j hj)
        (h.seam i hi j hj) (k.seam a ha b hb)
        (show u.start < v.tip from H ▸ h2.starts)
        (show v.start < u.tip from H.symm ▸ h1.starts)
      exact ⟨hu.1.1,hu.2.1⟩
    · rintro ⟨A,B⟩
      exact (fr_same m (h.matches_of_eq hi hj A) (k.matches_of_eq ha hb B)).1
  change gleans u v=_
  simp only [gleans]
  simp only [iffStart]
  by_cases H : (g a).start=(g b).start
  · have g' := k.matches_of_eq ha hb H
    by_cases G : (f i).start=(f j).start
    · simp only [G,H,true_and,↓reduceIte]
      exact prism_fringe (h.mark i hi) (h.mark j hj) (k.mark a ha) (k.mark b hb) g'
    · simp [H,G]
  · simp [H]

lemma canopy_gleans (r : Axes) (l : ℕ) (u : ℕ→Stroke)
    (h : Splits r l) (g : ∀ i<l, (u i).Sound (r i)) :
    ∀ i<extent r l, ∀ j<extent r l,
    canopy r (fun i => leafC (u i)) l i j =
    gleans (mosaic r u l i) (mosaic r u l j) := by
  induction l with
  | zero => intros; simp [mosaic,gleans,canopy,prism,seed]
  | succ l ih =>
    intro i hi j hj
    simp only [canopy,mosaic,Shard.attach]
    have hl := h.cut (j:=l) (by omega)
    have hh (t : ℕ) (ht : t<l) := g t (lt_trans ht (by omega : l<l+1))
    have g' := g l (by omega)
    rw [ih hl hh _ (h.div_lt hi) _ (h.div_lt hj),
      leaf_gleans g' _ _ (h.mod_lt i) (h.mod_lt j),
      gleans_fringe _ _ l (mosaic_quilt _ _ _ hl hh) (Hem.quilt g') _ _ _ _
        (h.div_lt hi) (h.div_lt hj) (h.mod_lt i) (h.mod_lt j)]

-- operation in packed addresses
def stow (n : ℕ) (f : ℕ → Shard) (x : Line) : Line :=
  fun j => x (seek n (fun i => (f i).addr) j)

def slit (n : ℕ) (f : ℕ → Shard) (x : Line) (s : ℕ) : Line :=
  fun j => stow n f x (s+j)

/-- local output from packed data at a sector address. -/
def glimpse (n : ℕ) (f : ℕ → Shard) (x : Line) (j : ℕ) : Line :=
  gleam (patch n f j).height (slit n f x j)

lemma sum_zone {A : Type*} [AddCommMonoid A] (n i m : ℕ) (h : i+m≤n) (f : ℕ→A)
    (g : ∀ j<n, f j ≠ 0 → i≤j ∧ j < i+m) :
    ∑ j ∈ range n, f j = ∑ j ∈ range m, f (i+j) := by
  classical
  have h1 : ∑ j ∈ range (i+m), f j = ∑ j ∈ range n, f j :=
    sum_subset (range_mono h)
      (fun j hj hi => Classical.byContradiction fun H =>
        hi (mem_range.mpr (g j (mem_range.mp hj) H).2))
  have h2 : ∑ j ∈ range i, f j = 0 :=
    sum_eq_zero fun j hj => Classical.byContradiction fun H => by
      have hh := mem_range.mp hj
      have ht := (g j (by omega) H).1
      omega
  rw [← h1,sum_range_add,h2,zero_add]

lemma graft_glimpse (r : Axes) (l : ℕ) (u : ℕ→Stroke)
    (h : Splits r l) (g : ∀ i<l, (u i).Sound (r i)) (x : Line)
    (i : ℕ) (hi : i<extent r l) :
    let f := mosaic r u l
    graft (extent r l) (canopy r (fun i => leafC (u i)) l) x i =
    glimpse (extent r l) f x (f i).start (f i).seat := by
  intro f
  let n := extent r l
  let s := f i
  have hh := mosaic_quilt r l u h g
  have hH : Quilt n l f := hh
  have hs : s.Mark n l := hH.mark i hi
  let pay (j : ℕ) := gleans s (patch n f j)*stow n f x j
  have he :
      graft n (canopy r (fun i => leafC (u i)) l) x i = ∑ j ∈ range n, pay j := by
    rw [← hH.reloc.sum]
    refine sum_congr rfl ?_
    intro j hj
    have hj := mem_range.mp hj
    rw [canopy_gleans _ _ _ h g _ hi _ hj]
    simp only [pay,f,s,stow] -- want f folded
    change _=gleans s (patch n f (f j).addr)*x (seek n (fun j => (f j).addr) (f j).addr)
    rw [hH.patch_at hj, hH.reloc.seeks_at hj]
  have sx (j : ℕ) (hj : j < s.width) :
      (patch n f (s.start+j)).same s ∧ (patch n f (s.start+j)).seat=j :=
    let H := hH.patch_align hi (Nat.le_add_right (s.start) j) (Nat.add_lt_add_left hj s.start)
    ⟨H.1,H.2.trans (Nat.add_sub_cancel_left ..)⟩
  have sz := sx 0 hs.positive
  rw [Nat.add_zero] at sz
  have ht (j : ℕ) (hj : j<n) (gp : pay j ≠ 0) :
      s.start ≤ j ∧ j < s.start+s.width := by
    let H := hH.patch_seam (i:=(f i).addr) (j:=j) (hH.reloc.bd i hi) hj
    have J : s.fits (patch n f j) := by simpa only [hH.patch_at hi] using H
    let p := patch n f j
    have hg : s.start=p.start := by
      by_contra hx
      have : pay j = 0 := by change gleans s p*_=0; simp [gleans,hx]
      exact gp this
    have hp : p.Mark n l := hH.patch_mark hj
    have hp' : p.addr=j := hH.patch_addr hj
    rcases J with T|T|T
    · have H := T.2.1
      have h3 := hp.place
      rw [← hp',hg]; unfold addr
      change s.width=p.width at H
      omega
    · have hf : s.tip ≤ p.start := T
      have := hs.starts; omega
    · have hf : p.tip ≤ s.start := T
      have := hp.starts; omega
  change graft n _ _ _ = glimpse n f x s.start s.seat
  rw [he,sum_zone n s.start s.width hs.endsBy pay ht,glimpse,gleam,graft,sz.1.2.2,← hs.size]
  refine sum_congr rfl ?_
  intro j hj
  have hj := mem_range.mp hj
  have H := sx j hj
  change gleans s (patch n f (s.start+j))*_ =_
  rw [gleans,ite_eq_left H.1.1.symm,H.2]; rfl

-- sector start width sums (need cost bound on packed call).
def seatfare (n : ℕ) (f : ℕ→Shard) (j : ℕ) :=
  if (patch n f j).seat=0 then (patch n f j).width else 0

lemma fare_sum (n l : ℕ) (f : ℕ → Shard) (h : Quilt n l f) :
    ∑ j ∈ range n, seatfare n f j = n := by
  let p := patch n f
  let cnt (i : ℕ) := ∑ j ∈ range n, if (p j).start=i then 1 else 0
  have hh (i : ℕ) (hi : i<n) : cnt i=seatfare n f i := by
    let s := p i
    let q := seek n (fun i => (f i).addr)
    have hq : ∀ i<n, q i<n := fun i hi => (h.reloc.seeks hi).1
    have hs : s.Mark n l := h.patch_mark hi
    have hS : s.addr=i := h.patch_addr hi
    change cnt _ = if s.seat=0 then s.width else 0
    unfold cnt; split
    · rename_i H
      have hg : s.start=i := by unfold addr at hS; omega
      rw [sum_zone n i s.width]
      · have he (j : ℕ) (hj : j ∈ range s.width) :
            (if (p (i+j)).start=i then 1 else 0)=1 := by
          have ht : i+j < s.tip := by rw [← hg]; exact Nat.add_lt_add_left (mem_range.mp hj) _
          have hu := h.patch_align (hq i hi)
            (show s.start ≤ i+j from by omega) ht
          exact ite_eq_left (hu.1.1.trans hg)
        rw [sum_congr rfl he]
        simp
      · rw [← hg]; exact hs.endsBy
      · intro j hj hj'
        have he : (p j).start=i := by split at hj' <;> first | assumption | omega
        have hx := h.patch_addr hj
        change (p j).addr=j at hx
        have hy := h.patch_mark hj
        have hu : (p j).same s :=
          h.matches_of_eq (hq j hj) (hq i hi) (he.trans hg.symm)
        have hw := hu.2.1
        have hc : (p j).seat < (p j).width := hy.place
        unfold addr at hx; omega
    · rename_i H
      refine sum_eq_zero ?_
      intro j hj
      have hj := mem_range.mp hj
      refine ite_eq_right ?_
      intro hG
      have ht : i < (p j).tip := hG ▸ (h.patch_mark hj).starts
      have hu := h.patch_align (hq j hj)
        (show (p j).start ≤ i from hG.le) ht
      apply H
      change (patch n f i).seat=0
      rw [hu.2]
      change i-(p j).start=0; omega
  rw [show (∑ j ∈ range n, seatfare n f j)=∑ j ∈ range n, cnt j from
    sum_congr rfl fun i hi => (hh i (mem_range.mp hi)).symm]
  unfold cnt; rw [sum_comm]
  have HG (j : ℕ) (hj : j ∈ range n) :
      (∑ i ∈ range n, if (p j).start=i then 1 else 0) = 1 := by
    have h' := h.patch_mark (mem_range.mp hj)
    have hm : (p j).start<n := h'.starts.trans_le h'.endsBy
    simp [hm]
  rw [sum_congr rfl HG]
  simp

end
end PowerSaving.Grove

end OAI
end
end

section
section
namespace OAI

/-! Sector algorithm. -/
namespace PowerSaving.RAM
open Ty Finset Grove Shard Binary
noncomputable section


-- prepare data structure pack (stamped fields plus x entries). Also need original chips tape.
def upholstery (n : ℕ) (f : ℕ→Shard) :=
  Tape.tab n fun i => chip (f i)

abbrev ragTy (cl : Paint) := p chipTy (c cl)

def rag (n : ℕ) (f : ℕ→Shard) (x : Line) (j : ℕ) :=
  (chip (patch n f j),stow n f x j)

def rolls (n : ℕ) (f : ℕ→Shard) (x : Line) (j : ℕ) :=
  if (patch n f j).seat=0 then Tape.tab (patch n f j).width (glimpse n f x j)
  else Tape.tab 0 (fun _ => (0:ℂ))

namespace Bench
variable {m : Bool} {ι : Type U} {κ : Type V} {b : Bench m ι} {q : Bench m κ}
  {cl : Paint} {k l n : ι → ℕ} {x : ι→Line} {f : ι → ℕ→Shard}

-- cost-sensitive use of binary kernel, when input generated within budget
theorem gleamT (hw : ∀ i,n i=2^k i) (hg : ∀ i,k i≤l i) (hn : b.Nick n) (hk : b.Nick k)
    (hI : b.Moves (fun _ => 0) sc fun _ => Complex.I)
    (hx : b.Moves n (a (c cl)) fun i => Tape.tab (n i) (x i)) :
    b.Moves (fun i => n i*hills (l i)) (a (c cl)) fun i =>
      Tape.tab (n i) (gleam (k i) (x i)) := by
  let W i := n i*hills (l i)
  let v i (d : Bits (k i)) := x i ((bits (k i)).loc d)
  have ht : Dom W n := Dom.of_le (fun i => Nat.le_mul_of_pos_right _ (hills_pos _))
  have hx' : b.Moves W (a (c cl)) fun i => (bits (k i)).tape (v i) := by
    refine (hx.weaken ht).congr ?_
    intro i
    refine Layout.verify _ _ 0 (v i) (hw i) ?_
    intro d; rw [Tape.look_tab, hw,ite_eq_left (show (bits (k i)).loc d < 2^k i from (bits _).bd d)]
  have hi := hills_program cl m k v
  have he : b.Moves W (a (c cl)) fun i => (bits (k i)).tape (ripple (k i) (v i)) := by
    have hu : Small b.size (fun i => 2^k i) := hn.small.mono fun i => (hw i).ge
    have hj : ∀ i, 2^k i*hills (k i) ≤ W i := fun i => Nat.mul_le_mul (by rw [hw])
      (hills_mono (hg i))
    exact Can.then_do ((hk.close.ease W).pair ((hI.ease W).pair hx')) ((hi.ambient hu).mono hj)
  refine he.congr ?_
  intro i; symm
  apply Layout.verify _ _ 0 (ripple (k i) (v i)) (hw i)
  intro d
  rw [Tape.look_tab, hw,ite_eq_left (show (bits (k i)).loc d < 2^k i from (bits _).bd d)]
  exact gleam_loc _ _ d

structure Matting (b : Bench m ι) (n l : ι→ℕ) (f : ι → ℕ→Shard) : Prop where
  length : b.Nick n
  shape : ∀ i, Quilt (n i) (l i) (f i)
  cover : b.Moves (fun _ => 0) (a chipTy) fun i => upholstery (n i) (f i)

namespace Matting
variable {j : ι→ℕ}

lemma transfer {n l : κ→ℕ} {f : κ→ℕ→Shard} (h : q.Matting n l f) {p}
    (g : b.Instant q p) :
    b.Matting (fun i => n (p i)) (fun i => l (p i)) (fun i => f (p i)) :=
  ⟨h.length.transfer g,fun _ => h.shape _,h.cover.transfer g⟩

lemma kitOf (h : b.Matting n l f) (hj : b.Nick j) (hg : ∀ i,j i<n i) :
    b.Kit fun i => f i (j i) :=
  Kit.grab h.length.small (fun i => (h.shape i).mark _ (hg i))
    (Moves.pick (n:=n) (t:=chipTy) _ h.cover hj.close hg)

/-- pack via linear scatter, along with all sector tags -/
lemma packT (h : b.Matting n l f)
    (hx : b.Moves (fun _ => 0) (a (c cl)) fun i => Tape.tab (n i) (x i)) :
    b.Moves n (a (ragTy cl)) fun i => Tape.tab (n i) (rag (n i) (f i) (x i)) := by
  let Tchip (i : ι) (j : ℕ) : T (ragTy cl) := (chip (f i j),x i j) -- τ?
  have F := Instant.scan b n
  have hh := chop h.length
  have hp := (h.transfer F).kitOf hh During.hj
  have hs : (b.scan n).Moves (fun _ => 0) (c cl) fun i => x i.i i.j :=
    Moves.pick (n:=fun i => n i.i) (t:=c cl) _ (hx.transfer F) hh.close During.hj
  have ht := scatterNow (t:=ragTy cl) h.length
    (fun i j => ((f i j).addr,Tchip i j)) (hp.addr.close.pair (hp.lend.pair hs))
  exact ht.congr (fun i => (h.shape i).reloc.sow (Tchip i) _)

end Matting

variable (cl) in
structure Weft (b : Bench m ι) (n l : ι→ℕ) (f : ι → ℕ→Shard) (x : ι → Line) : Prop where
  mat : b.Matting n l f
  packed : b.Moves (fun _ => 0) (a (ragTy cl)) fun i =>
    Tape.tab (n i) (rag (n i) (f i) (x i))
  unitI : b.Moves (fun _ => 0) sc fun _ => Complex.I

namespace Weft
variable {j : ι→ℕ}

lemma transfer {n l : κ→ℕ} {f : κ→ℕ→Shard} {x : κ→Line}
    (h : q.Weft cl n l f x) {p} (g : b.Instant q p) :
    b.Weft cl (fun i => n (p i)) (fun i => l (p i)) (fun i => f (p i)) (fun i => x (p i)) :=
  ⟨h.mat.transfer g,h.packed.transfer g,h.unitI.transfer g⟩

lemma kitOf (h : b.Weft cl n l f x) (hj : b.Nick j) (hg : ∀ i,j i<n i) :
    b.Kit fun i => patch (n i) (f i) (j i) :=
  Kit.grab h.mat.length.small (fun i => (h.mat.shape i).patch_mark (hg i))
    (Moves.pick (n:=n) (t:=ragTy cl) _ h.packed hj.close hg).fst
lemma stowOf (h : b.Weft cl n l f x) (hj : b.Nick j) (hg : ∀ i,j i<n i) :
    b.Moves (fun _ => 0) (c cl) fun i => stow (n i) (f i) (x i) (j i) :=
  (Moves.pick (n:=n) (t:=ragTy cl) _ h.packed hj.close hg).snd

-- rolls at a sector start.
lemma shine (h : b.Weft cl n l f x) (hj : b.Nick j) (hg : ∀ i,j i<n i)
    (hz : ∀ i,(patch (n i) (f i) (j i)).seat=0) :
    b.Moves (fun i => seatfare (n i) (f i) (j i) * hills (l i)) (a (c cl))
      fun i => rolls (n i) (f i) (x i) (j i) := by
  let B i := patch (n i) (f i) (j i)
  let Q i := (B i).width
  have HK := h.kitOf hj hg
  have he (i : ι) : (B i).Mark (n i) (l i) := (h.mat.shape i).patch_mark (hg i)
  have hh (i : ι) : j i+Q i ≤ n i := by
    have A : (B i).tip ≤ n i := (he i).endsBy
    have hx : (B i).addr=j i := (h.mat.shape i).patch_addr (hg i)
    have hy : (B i).seat=0 := hz i
    unfold tip at A; unfold addr at hx; dsimp only [Q]; omega
  let S i := slit (n i) (f i) (x i) (j i)
  have ht : b.Moves Q (a (c cl)) fun i => Tape.tab (Q i) (S i) := by
    have F := Instant.scan b Q
    have hi := chop HK.widths
    have hw := (hj.transfer F).add hi
    exact arrayNow HK.widths (t:=c cl) S ((h.transfer F).stowOf hw fun i =>
      lt_of_lt_of_le (Nat.add_lt_add_left i.hj _) (hh _))
  simp only [seatfare,rolls,hz,ite_true, if_true]
  exact gleamT (fun i => (he i).size) (fun i => (he i).tall)
    HK.widths HK.tall h.unitI ht

lemma arrays (h : b.Weft cl n l f x) :
    b.Moves (fun i => n i*hills (l i)) (a (a (c cl)))
      fun i => Tape.tab (n i) (rolls (n i) (f i) (x i)) := by
  let W (i : ι) := n i*hills (l i)
  let D := b.scan n
  let C (i : ι) j := seatfare (n i) (f i) j*hills (l i)
  let Y (i : ι) := rolls (n i) (f i) (x i)
  have hn := h.mat.length
  have F := Instant.scan b n
  have hk := h.transfer F
  have hs := chop hn
  have hb := (hk.kitOf hs During.hj).seat
  have ht : D.Moves (fun d => C d.i d.j) (a (c cl)) fun d => Y d.i d.j := by
    let Q (i : During n) := (patch (n i.i) (f i.i) i.j).seat
    refine inspectz (n:=Q) hb ?_ ?_
    · have ha := Instant.along D (Subtype.val (p:=fun i => Q i=0))
      exact (hk.transfer ha).shine (hs.transfer ha) (fun i => i.val.hj)
        (fun i => i.property)
    · let A := {i // Q i ≠ 0}
      let M := D.along (Subtype.val (p:=fun i => Q i≠0))
      have hh := arrayNow (b:=M) (t:=c cl) (Nick.wc 0) (fun _ _ => 0) Moves.zero
      refine (hh.weaken (Dom.const _ _)).congr ?_
      intro i
      have hB : Q i.val ≠ 0 := i.property
      simp only [Q] at hB
      simp only [Y,rolls,hB,↓reduceIte]
  have he := arrayM (t:=a (c cl)) hn Y ht (u:=C)
  refine he.weaken ?_
  refine ⟨3,fun i => ?_⟩
  dsimp only [C]
  rw [← sum_mul, fare_sum _ _ _ (h.mat.shape i)]
  have hm := Nat.le_mul_of_pos_right (n i) (hills_pos (l i))
  omega

lemma woven (h : b.Weft cl n l f x) :
    b.Moves (fun i => n i*hills (l i)) (a (c cl))
      fun i => Tape.tab (n i) fun j =>
        glimpse (n i) (f i) (x i) (f i j).start (f i j).seat := by
  let W i := n i*hills (l i)
  let T i := rolls (n i) (f i) (x i)
  let V i := Tape.tab (n i) (T i)
  let D := b.extend (a (a (c cl))) V
  have F := Instant.extend b (t:=a (a (c cl))) V
  have G := Instant.scan D n
  have HK : Dom W n := Dom.of_le (fun i => Nat.le_mul_of_pos_right _ (hills_pos _))
  let B (d : During n) := f d.i d.j
  have hn := (h.mat.length.transfer F)
  have hh := (h.mat.transfer (G.next F)).kitOf (chop hn) During.hj
  have hg (d : During n) := (h.mat.shape d.i).mark d.j d.hj
  have hm (d : During n) : (B d).start < n d.i := (hg d).starts.trans_le (hg d).endsBy
  have ht := Moves.pick (t:=a (c cl)) (n:=fun d : During n => n d.i) (fun d j => T d.i j)
    ((cherry (W:=fun _ => 0) b (t:=a (a (c cl))) V).transfer G)
    hh.starts.close hm
  have he (d : During n) :
      T d.i (B d).start = Tape.tab (B d).width
        (glimpse (n d.i) (f d.i) (x d.i) (B d).start) := by
    have hM := (h.mat.shape d.i).patch_align d.hj (le_refl (B d).start) (hg d).starts
    have he : (patch (n d.i) (f d.i) (B d).start).seat=0 := hM.2.trans (Nat.sub_self _)
    simp only [T,rolls,he,ite_true, if_true]
    rw [hM.1.2.1]
  have hj := Moves.pick (b:=D.scan n) (n:=fun d => (B d).width) (t:=c cl)
    (fun d => glimpse (n d.i) (f d.i) (x d.i) (B d).start) (ht.congr he) hh.seat.close
    (fun d => (hg d).place)
  exact caseM h.arrays ((arrayNow (t:=c cl) hn (fun i j => glimpse (n i) (f i) (x i) (f i j).start (f i j).seat) hj).weaken HK)

end Weft

lemma Matting.cardT (h : b.Matting n l f)
    (hx : b.Moves (fun _ => 0) (a (c cl)) fun i => Tape.tab (n i) (x i))
    (hI : b.Moves (fun _ => 0) sc fun _ => Complex.I) :
    b.Moves (fun i => n i*hills (l i)) (a (c cl))
      fun i => Tape.tab (n i) fun j =>
        glimpse (n i) (f i) (x i) (f i j).start (f i j).seat := by
  let V i := Tape.tab (n i) (rag (n i) (f i) (x i))
  let D := b.extend (a (ragTy cl)) V
  have F := Instant.extend b (t:=a (ragTy cl)) V
  have hk : D.Weft cl n l f x := ⟨h.transfer F,cherry (t:=a (ragTy cl)) b V,hI.transfer F⟩
  refine caseM ((h.packT hx).weaken (Dom.of_le (fun i =>
    Nat.le_mul_of_pos_right _ (hills_pos _)))) hk.woven

end Bench
end
end PowerSaving.RAM

end OAI
end
end

section
section
namespace OAI

/-! Algorithm for the synchronized forest. -/
namespace PowerSaving.RAM
open Ty Finset Grove Slant
noncomputable section

namespace Bench
variable {m : Bool} {ι : Type U} {κ : Type V} {b : Bench m ι} {q : Bench m κ}
  {cl : Paint} {l d : ι → ℕ} {r : ι→Axes} {u : ι→ℕ→Stroke} {x : ι→Line}

lemma tapeCongr {α : Type*} (n : ℕ) (x y : ℕ → α) (h : ∀ i<n,x i=y i) :
    Tape.tab n x=Tape.tab n y := by
  unfold Tape.tab
  congr 1
  funext i; exact h _ i.isLt

namespace Bough

theorem water (h : b.Bough l r u) (hI : b.Moves (fun _ => 0) sc fun _ => Complex.I)
    (hx : b.Moves (fun _ => 0) (a (c cl)) fun i => Tape.tab (extent (r i) (l i)) (x i)) :
    b.Moves (fun i => extent (r i) (l i)*hills (l i)) (a (c cl)) fun i =>
      Tape.tab (extent (r i) (l i))
        (graft (extent (r i) (l i)) (canopy (r i) (fun j => leafC (u i j)) (l i)) (x i)) := by
  let n i := extent (r i) (l i)
  let V i := mosaic (r i) (u i) (l i)
  let Y i := upholstery (n i) (V i)
  let D := b.extend (a chipTy) Y
  have F := Instant.extend b Y (t:=a chipTy)
  have hn : b.Nick n := ⟨hx.len h.fen.span,h.fen.span⟩
  have he : D.Matting n l V :=
    ⟨hn.transfer F,fun i => mosaic_quilt _ _ _ (h.fen.good i) (h.good i),
      cherry b Y (t:=a chipTy)⟩
  have hd : Dom (fun i => n i*hills (l i)) n :=
    Dom.of_le (fun i => Nat.le_mul_of_pos_right _ (hills_pos _))
  have ht := caseM (h.bedding.weaken hd) (he.cardT (hx.transfer F) (hI.transfer F))
  exact ht.congr fun i => tapeCongr (n i) _ _ fun j hj =>
    (graft_glimpse _ _ _ (h.fen.good i) (h.good i) _ _ hj).symm

theorem swell (h : b.Bough l r u) (hI : b.Moves (fun _ => 0) sc fun _ => Complex.I)
    (hx : b.Moves (fun _ => 0) (a (c cl)) fun i => Tape.tab (extent (r i) (l i)) (x i)) :
    b.Moves (fun i => extent (r i) (l i)*hills (l i)) (a (c cl)) fun i =>
      Tape.tab (extent (r i) (l i))
        (graft (extent (r i) (l i)) (canopy (r i) (fun j => leafC (u i j)) (l i))
          (graft (extent (r i) (l i)) (canopy (r i) (fun j => leafM (u i j)) (l i))
            (x i))) := by
  let n i := extent (r i) (l i)
  let f i := graft (n i) (canopy (r i) (fun j => leafM (u i j)) (l i)) (x i)
  let y i := Tape.tab (n i) (f i)
  let D := b.extend (a (c cl)) y
  have F := Instant.extend b y (t:=a (c cl))
  have ht := (h.transfer F).water (x:=f) (hI.transfer F)
    (cherry b y (t:=a (c cl)))
  exact caseM ((h.glean cl x hx).weaken (Dom.of_le (fun i => Nat.le_mul_of_pos_right _
    (hills_pos _)))) ht
end Bough

/-- Given number of beats and axes, tape of trees (exact-width layer schedules + metadata). -/
structure Thicket (b : Bench m ι) (l d : ι→ℕ) (r : ι→Axes) (u : ι → ℕ → Reel) : Prop where
  fen : b.Fen l r
  beats : b.Nick d
  sounds : ∀ i, ∀ j<l i, (u i j).Sound (r i j)
  length : ∀ i, ∀ j<l i, (u i j).beats=d i
  atlas : b.Moves (fun _ => 0) (a treeTy) fun i =>
    Tape.tab (l i) fun j => treeT (r i j) (u i j)

variable {pV : ι → ℕ → Reel}
namespace Thicket

lemma transfer {l d : κ→ℕ} {r : κ→Axes} {u : κ → ℕ→Reel} (h : q.Thicket l d r u)
    {f} (g : b.Instant q f) :
    b.Thicket (fun i => l (f i)) (fun i => d (f i)) (fun i => r (f i)) (fun i => u (f i)) :=
  ⟨h.fen.transfer g,h.beats.transfer g,fun _ => h.sounds _,fun _ => h.length _,
    h.atlas.transfer g⟩

lemma digitize (h : b.Thicket l d r pV) {t} (ht : b.Nick t) (hk : ∀ i,t i<d i) :
    b.Bough l r (fun i j => (pV i j).atBeat (t i)) := by
  let T i j := treeT (r i j) (pV i j)
  let D := b.scan l
  have F := Instant.scan b l
  have hh (i : During l) : t i.i < (pV i.i i.j).beats := by rw [h.length _ _ i.hj]; exact hk _
  refine ⟨h.fen,fun i => h.sounds i.i i.j i.hj (t i.i) (hh i),?_⟩
  have hx := Moves.pick (t:=treeTy) (n:=fun i : During l => l i.i)
    (fun i => T i.i) (h.atlas.transfer F) (chop h.fen.high).close During.hj
  exact Moves.pick (t:=leafTy) (n:=fun i => (pV i.i i.j).beats) _ hx (ht.transfer F).close hh

/-- Run synchronized transform. Input tape in mixed-radix order, output likewise. -/
theorem conduct (h : b.Thicket l d r pV) (hI : b.Moves (fun _ => 0) sc fun _ => Complex.I)
    (hx : b.Moves (fun _ => 0) (a (c cl)) fun i => Tape.tab (extent (r i) (l i)) (x i)) :
    b.Moves (fun i => d i* (extent (r i) (l i)*hills (l i)))
      (a (c cl)) fun i => Tape.tab (extent (r i) (l i))
        (forest (r i) (l i) (pV i) (x i) (d i)) := by
  let n i := extent (r i) (l i)
  let T i := forest (r i) (l i) (pV i) (x i)
  let A i j := Tape.tab (n i) (T i j)
  have F := Instant.climbs b d (t:=a (c cl)) A
  have ht := (h.transfer F).digitize (stride h.beats (t:=a (c cl)) A) During.hj
  have he := ht.swell (x:=fun i => T i.i i.j) (hI.transfer F) (tokenNow b d (t:=a (c cl)) A)
  have hu := repeatM h.beats A hx he (u:=fun i _ => n i*hills (l i)) (t:=a (c cl))
  refine hu.weaken ?_
  refine ⟨2,fun i => ?_⟩
  have hh := Nat.le_mul_of_pos_right (d i) (Nat.mul_pos (h.fen.good i).extent_pos
    (hills_pos (l i)))
  simp only [sum_const,card_range,smul_eq_mul]
  unfold n
  omega

theorem stream (h : b.Thicket l d r pV) (hI : b.Moves (fun _ => 0) sc fun _ => Complex.I)
    (hx : b.Moves (fun _ => 0) (a (c cl)) fun i => Tape.tab (extent (r i) (l i)) (x i))
    (X : ι→ℕ→Wood) (hg : ∀ i, ∀ j<l i, Creates (pV i j) (r i j) (Grove.frame _ (X i j))) :
    b.Moves (fun i => d i*(extent (r i) (l i)*hills (l i)))
      (a (c cl)) fun i => Tape.tab (extent (r i) (l i))
        (graft (extent (r i) (l i)) (canopy (r i) (X i) (l i)) (x i)) :=
  (h.conduct hI hx).congr fun i =>
    tapeCongr _ _ _ fun j hj => forest_completes (r i) (l i) (pV i) (h.fen.good i)
      (d i) (h.sounds i) (h.length i) (X i) (hg i) (x i) j hj

end Thicket
end Bench
end
end PowerSaving.RAM

end OAI
end
end

section
section
namespace OAI

/-! CRT and tensor schedule. -/
namespace PowerSaving.RAM
open Grove Slant Ty Spectral
noncomputable section

namespace Bench
variable {m : Bool} {ι : Type U} {κ : Type V} {b : Bench m ι} {q : Bench m κ}
  {cl : Paint} {l d : ι→ℕ} {r : ι→Axes} {u : ι→ℕ→Reel} {x : ι→Line}

abbrev dualWord := p w w
def chart (r : Axes) (l : ℕ) (j : ℕ) : T dualWord := (extent r l,ford r l j)

namespace Fen

open Forks

lemma chartT (h : b.Fen l r) (hh : ∀ i, Isles (r i) (l i)) :
    b.Moves (fun i => extent (r i) (l i)) (a dualWord) fun i =>
      Tape.tab (extent (r i) (l i)) (chart (r i) (l i)) := by
  let S i := chart (r i)
  refine h.visit S ((Moves.wc 1).pair (Moves.wc 0)) ?_
  let D := Fen.stalk b l r dualWord S
  have F := Fen.stalkFeeds b l r dualWord S
  have hv := h.stalkReads S
  have hb := h.midst.reindex (During.i (n:=routes l r))
  have ha : D.Nick fun i => extent (r i.i.i) i.i.j :=
    ⟨hv.2.2.fst,hb⟩
  have hk := h.part.transfer F
  have he := ha.mul hk
  have hm : D.Nick fun i => ford (r i.i.i) i.i.j (tUp i) := by
    refine ⟨hv.2.2.snd,hb.mono ?_⟩
    intro i
    exact ((ford_rel ((hh i.i.i).cut i.i.hj.le)).bd _ (h.smaller _)).le
  exact he.close.pair (((hm.mul hk).add (hv.2.1.mul ha)).residue he).close
end Fen

namespace Thicket
variable {z : ι → ℂ}

private lemma via (h : b.Thicket l d r u) (hh : ∀ i, Isles (r i) (l i))
    (hz : ∀ i, IsPrimitiveRoot (z i) (extent (r i) (l i)))
    (hg : ∀ i, ∀ j<l i, Creates (u i j) (r i j)
      (winds _ (spray (z i) (extent (r i) (l i)) (r i j))))
    (hI : b.Moves (fun _ => 0) sc fun _ => Complex.I)
    (hF : b.Moves (fun _ => 0) (a dualWord) fun i =>
      Tape.tab (extent (r i) (l i)) (chart (r i) (l i)))
    (hx : b.Moves (fun _ => 0) (a (c cl)) fun i => Tape.tab (extent (r i) (l i)) (x i)) :
    b.Moves (fun i => (d i+1)*(extent (r i) (l i)*hills (l i))) (a (c cl))
      fun i => Tape.tab (extent (r i) (l i)) (freq (extent (r i) (l i)) (z i) (x i)) := by
  let n i := extent (r i) (l i)
  let W i := (d i+1)*(n i*hills (l i))
  let C i := ford (r i) (l i)
  let y i j := x i (C i j)
  let A i := Tape.tab (n i) (y i)
  let V i := freq (n i) (z i) (x i)
  let Z i := Tape.tab (n i) fun j => V i (C i j)
  let M i := fun j => gale (spray (z i) (n i) (r i j))
  have H : Dom W n := Dom.of_le fun i => le_trans (Nat.le_mul_of_pos_right _
    (hills_pos _)) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hn : b.Nick n := ⟨hx.len h.fen.span,h.fen.span⟩
  have hhC i : Reloc (n i) (C i) := ford_rel (hh i)
  have hp := chop hn
  have F := Instant.scan b n
  have hc := (Moves.pick (t:=dualWord) (n:=fun i : During n => n i.i) _ (hF.transfer F) hp.close During.hj).snd
  have hy : b.Moves W (a (c cl)) A := by
    have hx' := Moves.pick (t:=c cl) (n:=fun i : During n => n i.i)
      (fun i => x i.i) (hx.transfer F) hc (fun i => (hhC i.i).bd _ i.hj)
    exact (arrayNow (t:=c cl) hn y hx').weaken H
  have hz' : b.Moves W (a (c cl)) Z := by
    let D := b.extend (a (c cl)) A
    have G := Instant.extend b A (t:=a (c cl))
    have ht := (h.transfer G).stream (x:=y) (hI.transfer G) (cherry b A (t:=a (c cl))) M hg
    refine caseM hy ((ht.congr ?_).weaken ?_)
    · intro i
      exact tapeCongr (n i) _ _ fun j hj => graft_ford (hh _) (hz _) _ j hj
    · exact Dom.of_le (fun i => Nat.mul_le_mul_right (n i*hills (l i)) (Nat.le_succ (d i)))
  let B := b.extend (a (c cl)) Z
  have G := Instant.extend b (t:=a (c cl)) Z
  have he : B.Nick n := hn.transfer G
  have I1 := Instant.scan B n
  have I2 : (B.scan n).Instant (b.scan n) id :=
    Instant.select (I1.next G) (chop he).close
  have ht := Moves.pick (b:=B.scan n) (t:=c cl) (n:=fun i => n i.i) (fun i j => V i.i (C i.i j))
    ((cherry b Z (W:=fun _=>0) (t:=a (c cl))).transfer I1) (chop he).close During.hj
  have hg' := scatterNow (t:=c cl) he (fun i j => (C i j,V i (C i j))) ((hc.transfer I2).pair ht)
  refine caseM hz' ((hg'.weaken H).congr ?_)
  intro i; rw [(hhC i).sow (fun j => V i (C i j)) _]
  exact tapeCongr (n i) _ _ fun j hj => congr_arg (V i) ((hhC i).seeks hj).2

theorem traverse (h : b.Thicket l d r u) (hh : ∀ i, Isles (r i) (l i))
    (hz : ∀ i, IsPrimitiveRoot (z i) (extent (r i) (l i)))
    (hg : ∀ i, ∀ j<l i, Creates (u i j) (r i j)
      (winds _ (spray (z i) (extent (r i) (l i)) (r i j))))
    (hI : b.Moves (fun _ => 0) sc fun _ => Complex.I)
    (hx : b.Moves (fun _ => 0) (a (c cl)) fun i => Tape.tab (extent (r i) (l i)) (x i)) :
    b.Moves (fun i => (d i+1)*(extent (r i) (l i)*hills (l i))) (a (c cl))
      fun i => Tape.tab (extent (r i) (l i)) (freq (extent (r i) (l i)) (z i) (x i)) := by
  let n i := extent (r i) (l i)
  let A i := Tape.tab (n i) (chart (r i) (l i))
  have F := Instant.extend b A (t:=a dualWord)
  have ht := via (h.transfer F) (z:=z) hh hz hg
    (hI.transfer F) (cherry b A (t:=a dualWord)) (x:=x) (hx.transfer F)
  refine caseM ((h.fen.chartT hh).weaken ?_) ht
  exact Dom.of_le fun i => le_trans (Nat.le_mul_of_pos_right (n i)
    (hills_pos (l i))) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

end Thicket

end Bench
end
end PowerSaving.RAM

end OAI
end
end

section
section
namespace OAI

namespace PowerSaving.RAM
open Ty Slant Slant.Stroke Spectral
noncomputable section

namespace Bench.Engrave

variable {m : Bool} {ι : Type U} {b : Bench m ι}
    {n l k : ι→ℕ}

lemma strand (h : b.Digit n) (hk : b.Digit k) (hl : b.Digit l)
    (r : ι→ℕ→Reel) (H : (b.scan l).Engrave (fun i => n i.i) (fun i => r i.i i.j))
    (g : ∀ i, ∀ j<l i, (r i j).beats=k i) :
    b.Engrave n fun i => Slant.strand (r i) (l i) := by
  let R i j := Slant.strand (r i) j
  have hb (i : ι) (j : ℕ) (hj : j ≤ l i) : (R i j).beats=j*k i :=
    beat_strand j _ (fun t ht => g i t (ht.trans_le hj))
  have hs (i : ι) (j : ℕ) (hj : j ≤ l i) : (R i j).Sound (n i) :=
    sound_strand _ _ fun t ht => H.sound ⟨i,t,ht.trans_le hj⟩
  refine ⟨fun i => hs i _ le_rfl, (hl.mul hk).congr (fun i => (hb i _ le_rfl).symm),h,?_⟩
  let U i j := film (n i) (R i j)
  refine loop (t:=filmTy) hl U ?_ ?_
  · exact (Engrave.rest h (Digit.wc 0)).layers
  · let P := b.climbs l filmTy U
    have F := Feeds.climbs b l U
    have hj := stepi hl U -- specify
    have hg : P.Engrave (fun i => n i.i) (fun i => R i.i i.j) :=
      ⟨fun i => hs i.i i.j i.hj.le, ((hj.mul (draw F hk)).congr (fun i => (hb i.i i.j i.hj.le).symm)),
        draw F h,stepsum b l U⟩
    exact (hg.stack (H.transfer (inspect b l U))).layers

/-- nesting scans for 3 chunk coordinates. -/
abbrev double (b : Bench m ι) (l : ι→ℕ) :=
  (b.scan l).scan fun i => l i.i
abbrev triple (b : Bench m ι) (l : ι→ℕ) :=
  (double b l).scan fun i => l i.i.i

private lemma duoStrand (h : b.Digit n) (hk : b.Digit k) (hl : b.Digit l)
    (r : ι→ℕ→ℕ→Reel)
    (H : (double b l).Engrave (fun i => n i.i.i) (fun i => r i.i.i i.i.j i.j))
    (g : ∀ i, ∀ j<l i, ∀ s<l i, (r i j s).beats=k i) :
    b.Engrave n fun i => Slant.strand (fun j => Slant.strand (r i j) (l i)) (l i) := by
  have F := Feeds.scan b l
  apply strand h (hl.mul hk) hl (fun i j => Slant.strand (r i j) (l i))
  · exact strand (draw F h) (draw F hk) (draw F hl) (fun i => r i.i i.j) H
      (fun i => g i.i i.j i.hj)
  · exact fun i j hj => beat_strand _ _ (g i j hj)

lemma riprap (h : b.Digit n) (hk : b.Digit k) (hl : b.Digit l)
    (r : ι→ℕ→ℕ→ℕ→Reel)
    (H : (triple b l).Engrave (fun i => n i.i.i.i) (fun i => r i.i.i.i i.i.i.j i.i.j i.j))
    (g : ∀ i, ∀ j<l i, ∀ s<l i, ∀ t<l i, (r i j s t).beats=k i) :
    b.Engrave n fun i => Slant.riprap (r i) (l i) := by
  have F := Feeds.scan b l
  exact strand h (hl.mul (hl.mul hk)) hl
    (fun i j => Slant.strand (fun s => Slant.strand (r i j s) (l i)) (l i))
    (duoStrand (draw F h) (draw F hk) (draw F hl) (fun i => r i.i i.j) H
      (fun i => g i.i i.j i.hj)) (fun i j hj =>
      beat_strand _ _ (fun s hs => beat_strand _ _ (g i j hj s hs)))

end Bench.Engrave
end
end PowerSaving.RAM

end OAI
end
end

section
section
namespace OAI

namespace PowerSaving.RAM
open Ty Slant Slant.Stroke Complex
noncomputable section

namespace Bench
variable {m : Bool} {ι : Type U} {κ : Type V} {b : Bench m ι} {q : Bench m κ}

structure Spots (b : Bench m ι) (u : ι→Zone) : Prop where
  low : b.Digit (fun i => (u i).lo)
  wide : b.Digit (fun i => (u i).wide)

namespace Spots
variable {u v : ι→Zone} {n : ι→ℕ}
lemma transfer {f : ι→κ} {x : κ→Zone} (h : q.Spots x) (g : b.Feeds q f) :
    b.Spots (fun i => x (f i)) := ⟨draw g h.low,draw g h.wide⟩
lemma has (h : b.Spots u) {x} (hh : b.Digit x) :
    b.Study (fun i => (u i).has (x i)) :=
  (Study.le h.low hh).both (Study.lt hh (h.low.add h.wide))

lemma overlay (h : b.Spots u) {x} (hh : b.Digit x) {l : ι→Line}
    (g : b.Fabric (fun i => (u i).wide) l) {p} (hk : b.Hue p) :
    b.Hue (fun i => if (u i).has (x i) then l i (x i-(u i).lo) else p i) := by
  let P i := (u i).has (x i)
  have H := h.has hh
  refine Hue.fork H ?_ (hk.transfer (restricted b fun i => ¬P i))
  have M := restricted b P
  have hu (i : {i // P i}) := (u i.val).enter i.property
  exact (g.transfer M).pick (draw M (hh.sub h.low)).run hu

lemma shade (h : b.Spots u) (k : b.Spots v) {l g : ι→Line}
    (hf : b.Fabric (fun i => (u i).wide) l)
    (hg : b.Fabric (fun i => (v i).wide) g) (hn : b.Digit n)
    (ha : ∀ i,(u i).Fits (n i)) (hb : ∀ i,(v i).Fits (n i)) :
    b.Engrave n (fun i => Slant.shade (u i) (v i) (l i) (g i)) := by
  unfold Slant.shade
  refine Engrave.single (Band.fresh hn ?_ ?_)
  · intro i; exact sound_shade (f:=l i) (g:=g i) (ha i) (hb i) 0 (show 0<1 by omega)
  · have H := Feeds.scan b n
    have hx := slot hn
    exact hx.run.pair ((((h.transfer H).overlay hx (hf.transfer H)
      ((k.transfer H).overlay hx (hg.transfer H) Hue.one)).bright).pair hx.run)

lemma finds (h : b.Spots u) (k : b.Spots v) {x} (hh : b.Digit x) :
    b.Digit (fun i => Slant.jumps (u i) (v i) (x i)) :=
  iteN (h.has hh) (k.low.add (hh.sub h.low))
    (iteN (k.has hh) (h.low.add (hh.sub k.low)) hh)

lemma snap (h : b.Spots u) (k : b.Spots v) (hn : b.Digit n)
    (ha : ∀ i,(u i).Fits (n i)) (hb : ∀ i,(v i).Fits (n i))
    (hx : ∀ i,(u i).wide=(v i).wide) (hg : ∀ i,(u i).Sep (v i)) :
    b.Engrave n (fun i => Slant.snap (u i) (v i)) := by
  unfold Slant.snap
  refine Engrave.single (Band.fresh hn ?_ ?_)
  · intro i; exact sound_snap (ha i) (hb i) (hx i) (hg i) 0 (show 0<1 by omega)
  · have H := Feeds.scan b n
    exact (slot hn).run.pair (Makes.one.pair
      (((h.transfer H).finds (k.transfer H) (slot hn)).run))

lemma slim (h : b.Spots u) (k : b.Digit n) :
    b.Spots (fun i => (u i).slim (n i)) := ⟨h.low,k⟩

end Spots

/- Numeric convenience -/
lemma Hue.smallNumeral (b : Bench m ι) (n : ℕ) [Nat.AtLeastTwo n] :
    b.Hue (fun _ => (OfNat.ofNat n:ℂ)) := (Hue.numeral n).congr fun _ => rfl

section
variable {n : ι→ℕ} {u v : ι→Zone} (h : b.Spots u) (k : b.Spots v)
    (hn : b.Digit n)
    (ha : ∀ i,(u i).Fits (n i)) (hb : ∀ i,(v i).Fits (n i))
    (hx : ∀ i,(u i).wide=(v i).wide) (hg : ∀ i,(u i).Sep (v i))
    (hy : b.Hue fun _ => I)

include h k hn ha hb hx hg hy

lemma Spots.hinge :
    b.Engrave n (fun i => Slant.hinge (u i) (v i)) :=
  ((h.shade k Fabric.one (Fabric.flat hy) hn ha hb).stack (h.snap k hn ha hb hx hg)).stack
    (h.shade k (Fabric.flat (Hue.one.sub hy)) (Fabric.flat (Hue.one.add hy)) hn ha hb)

lemma Spots.brick :
    b.Engrave n (fun i => Slant.brick (u i) (v i)) :=
  have H := h.hinge k hn ha hb hx hg hy
  have p := h.shade k (Fabric.flat (Hue.smallNumeral b 3).neg) Fabric.one hn ha hb
  have q := h.shade k (Fabric.flat (Hue.smallNumeral b 2)) Fabric.one hn ha hb
  (((H.stack p).stack H).stack q).stack H

lemma Spots.spark {f : ι→Line}
    (hh : b.Fabric (fun i => (u i).wide) f) (hf : ∀ i, ∀ j<(u i).wide, f i j ≠ 0) :
    b.Engrave n (fun i => Slant.spark (u i) (v i) (f i)) := by
  let F (i : ι) : Line := fun j => 4*f i j/5
  let U i := (u i).wide
  have H : b.Fabric U F :=
    Hue.div ((Hue.smallNumeral (b.scan U) 4).mul hh) (Hue.smallNumeral _ 5)
      (by intro i; norm_num)
  have hx' : ∀ i, ∀ j<U i, F i j≠0 := fun i j hj => by simp [F,hf i j hj]
  have hc6 : b.Hue (fun _ => -1/6) := Hue.one.neg.div (Hue.smallNumeral _ 6) (by
    intro i; norm_num)
  have hc8 : b.Hue (fun _ => -1/8) := Hue.one.neg.div (Hue.smallNumeral _ 8) (by
    intro i; norm_num)
  have hP := h.shade k (H.inv hx') Fabric.one hn ha hb
  have hQ := h.shade k ((Fabric.flat hc8).mul H) (Fabric.flat hc6) hn ha hb
  exact (hP.stack (h.brick k hn ha hb hx hg hy)).stack hQ

lemma Spots.flash {f : ι→Line} (hh : b.Fabric (fun i => (u i).wide) f) :
    b.Engrave n (fun i => Slant.flash (u i) (v i) (f i)) := by
  have hk : b.Fabric (fun i => (u i).wide) (fun i => blaze (f i)) :=
    Fabric.one.add (hh.mul hh.flip)
  exact (h.spark k hn ha hb hx hg hy hk (fun i j _ => blaze_ne _ _)).stack
    (h.spark k hn ha hb hx hg hy (hh.sub hk) (fun i j _ => after_ne _ _))

end

lemma engrave_cameo {n : ι→ℕ} {p u v z : ι→Reel}
    (hp : b.Engrave n p) (hu : b.Engrave n u)
    (hv : b.Engrave n v) (hz : b.Engrave n z) :
    b.Engrave n fun i => cameo (p i) (u i) (v i) (z i) :=
  ((hp.stack hu).stack hv).stack hz

end Bench
end
end PowerSaving.RAM

end OAI
end
end

section
section
namespace OAI

namespace PowerSaving.RAM
open Ty Slant Slant.Stroke Complex
noncomputable section

namespace Bench
variable {m : Bool} {ι : Type U} {κ : Type V} {b : Bench m ι} {q : Bench m κ}

/-- exponent with both it and the power of two available in polynomial resources. -/
structure Arch (b : Bench m ι) (e : ι→ℕ) : Prop where
  ep : b.Digit e
  span : b.Digit (fun i => 2^e i)

namespace Arch
lemma transfer {e : κ→ℕ} (h : q.Arch e) {f : ι→κ} (F : b.Feeds q f) :
    b.Arch (fun i => e (f i)) :=
  ⟨draw F h.ep,draw F h.span⟩
variable {e d : ι→ℕ}

lemma fromSmall (h : b.Digit e) (g : Small b.size (fun i => 2^e i)) :
    b.Arch e := ⟨h,h.two g⟩

lemma below (h : b.Arch e) (hh : b.Digit d) (g : ∀ i,d i ≤ e i) :
    b.Arch d :=
  fromSmall hh (h.span.small.mono fun i => Nat.pow_le_pow_right (by omega) (g i))

lemma succ (h : b.Arch e) :
    b.Arch (fun i => e i+1) :=
  ⟨h.ep.add (Digit.wc 1), (h.span.mul (Digit.wc 2)).congr (fun _ => (pow_succ ..).symm)⟩

lemma sub (h : b.Arch e) (g : b.Digit d) :
    b.Arch (fun i => e i-d i) :=
  h.below (h.ep.sub g) fun _ => Nat.sub_le ..
end Arch

section
variable {u : ι→ℂ} {n : ι→ℕ}

lemma powers_fabric (h : b.Hue u) (ha : b.Digit n) :
    b.Fabric n (fun i j => u i ^ j) :=
  (h.transfer (Feeds.scan b n)).exponent (slot ha)

lemma print_fold (hy : b.Hue fun _ => I) (h : b.Hue u)
    (ha : b.Digit n) :
    b.Engrave (fun i => n i+n i) (fun i => foldPair (n i) (u i)) := by
  let F i := initial (n i); let G i := ending (n i)
  have hf : b.Spots F := ⟨Digit.wc 0,ha⟩
  have hg : b.Spots G := ⟨ha,ha⟩
  have hr i := (half_fits (n i)).1
  have hs i := (half_fits (n i)).2
  exact (hf.shade hg Fabric.one (powers_fabric h ha) (ha.add ha) hr hs).stack
    (hf.hinge hg (ha.add ha) hr hs (fun _ => rfl) (fun _ => half_sep _) hy)

lemma print_deal (h : b.Digit n) :
    b.Engrave (fun i => n i+n i) (fun i => Reel.lace (n i+n i) (deal (n i))) := by
  let W i := n i+n i
  have hh := h.add h
  refine Engrave.lace (fun i => deal (n i)) hh ?_ ?_
  · intro i j hj; unfold deal; split <;> omega
  · have hk := slot hh
    have hn := draw (Feeds.scan b W) h
    exact (iteN (Study.lt hk hn) ((Digit.wc 2).mul hk)
      (((Digit.wc 2).mul (hk.sub hn)).add (Digit.wc 1))).run

lemma print_duo (hy : b.Hue fun _ => I) (h : b.Hue u)
    {p : ι→Reel} (g : b.Engrave n p) :
    b.Engrave (fun i => n i+n i) (fun i => duo (n i) (u i) (p i)) :=
  ((print_deal g.width).stack (g.parallel g (fun _ => rfl))).stack
    (print_fold hy h g.width)

end

variable {e : ι→ℕ} {r : ι→ℂ}

private def towerNote (k i : ℕ) (r : ℂ) := r ^ (2^(k-i):ℕ)

private lemma note_change (r : ℂ) (k i : ℕ) (hi : i<k) :
    towerNote k i r = towerNote k (i+1) r ^ 2 := by
  unfold towerNote
  rw [← pow_mul, show k-i=k-(i+1)+1 by omega, pow_succ]

lemma pulse_duration (h : b.Digit e) (r : ι→ℂ) :
    b.Digit (tickCount fun i => pulse (e i) (r i)) :=
  ((Digit.wc 5).mul h).congr (fun _ => (beats_pulse _ _).symm)

lemma print_pulse (hy : b.Hue fun _ => I) (h : b.Arch e) (g : b.Hue r) :
    b.Engrave (fun i => 2^e i) (fun i => pulse (e i) (r i)) := by
  let u i j := towerNote (e i) j (r i)
  let R i (j : ℕ) := pulse j (u i j)
  let Z i (j : ℕ) := film (2^j) (R i j)
  have hf : b.Makes filmTy (fun i => Z i (e i)) := by
    refine loop (t:=filmTy) h.ep Z ?_ ?_
    · have H := (Engrave.rest (b:=b) (Digit.wc 1) (Digit.wc 0)).layers
      exact H.congr (fun i => by simp only [Z,R,pulse,pow_zero])
    · let P := b.climbs e filmTy Z
      have F := Feeds.climbs b e Z -- specify
      have hw : P.Digit During.j := stepi h.ep Z
      have hs : P.Arch During.j := (h.transfer F).below hw (fun i => i.hj.le)
      let d (i : During e) := u i.i (i.j+1)
      have hd : P.Hue d :=
        (g.transfer F).exponent (((h.transfer F).sub (hw.add (Digit.wc 1))).span)
      let p (i : During e) := R i.i i.j
      have ha : P.Engrave (fun i => 2^i.j) p :=
        ⟨fun i => sound_pulse _ _,pulse_duration hw _,hs.span,stepsum (t:=filmTy) b e Z⟩
      -- add one step; equality only on the requested index range
      refine (print_duo (hy.transfer F) hd ha).layers.congr ?_
      intro i
      simp only [Z,R,p,d,pow_succ (2:ℕ),mul_two]
      rw [pulse]
      have hx : u i.i i.j=u i.i (i.j+1)^2 := note_change _ _ _ i.hj
      rw [hx]
  have H : b.Engrave (fun i => 2^e i) (fun i => R i (e i)) :=
    ⟨fun i => sound_pulse _ _,pulse_duration h.ep _,h.span,hf⟩
  refine H.congr (fun _ => rfl) ?_
  intro i; unfold R u towerNote; simp

lemma print_backPulse (hy : b.Hue fun _ => I) (h : b.Arch e)
    (g : b.Hue r) (hg : ∀ i, r i≠0) :
    b.Engrave (fun i => 2^e i) (fun i => backPulse (e i) (r i)) := by
  have hp := print_pulse hy h (g.inv hg)
  have hh := (Hue.casting h.span).inv (by intro i; exact Nat.cast_ne_zero.mpr (by positivity))
  exact hp.stack (Engrave.swatch h.span _ (Fabric.flat hh))

end Bench
end
end PowerSaving.RAM

end OAI
end
end

section
section
namespace OAI

namespace PowerSaving.RAM
open Ty Slant Slant.Stroke Spectral Complex
noncomputable section

namespace Bench
variable {m : Bool} {ι : Type U} {b : Bench m ι}

lemma Fabric.frequency {u : ι→Line} {n : ι→ℕ} {r : ι→ℂ}
    (h : b.Fabric n u) (g : b.Digit n) (k : b.Hue r) {a} (hk : b.Digit a) :
    b.Hue (fun i => freq (n i) (r i) (u i) (a i)) := by
  have F := Feeds.scan b n
  exact Hue.sum g (fun i j => r i ^ (a i * j) * u i j)
    (((k.transfer F).exponent ((draw F hk).mul (slot g))).mul h)

lemma Fabric.spectrum {u : ι→Line} {n : ι→ℕ} {r : ι→ℂ}
    (h : b.Fabric n u) (g : b.Digit n) (k : b.Hue r) :
    b.Fabric n (fun i => freq (n i) (r i) (u i)) := by
  have F := Feeds.scan b n
  exact (h.transfer F).frequency (draw F g) (k.transfer F) (slot g)

section
variable {u a c : ι→Zone} {n : ι→ℕ} (hv : b.Hue fun _ => I) (hk : b.Digit n)

include hv hk

lemma Spots.trail (h : b.Spots u) (g : b.Spots a) (hg : ∀ i,(u i).wide ≤ (a i).wide)
    (p : ∀ i,(u i).Fits (n i)) (s : ∀ i,(a i).Fits (n i)) (j : ∀ i,(u i).Sep (a i))
    {x : ι→ℂ} (hp : b.Hue x) :
    b.Engrave n (fun i => Slant.trail (u i) (a i) (x i)) :=
  (g.slim h.wide).flash h hk (fun i => (s i).slim (hg i)) p (fun _ => rfl)
    (fun i => ((j i).slim_right (hg i)).symm) hv (Fabric.flat hp)

lemma Spots.slice (h : b.Spots u) (g : b.Spots a) (hg : ∀ i,(u i).wide ≤ (a i).wide)
    (p : ∀ i,(u i).Fits (n i)) (s : ∀ i,(a i).Fits (n i)) (j : ∀ i,(u i).Sep (a i))
    {x : ι→ℂ} (hp : b.Hue x) :
    b.Engrave n (fun i => Slant.slice (a i) (u i) (x i)) :=
  h.flash (g.slim h.wide) hk p (fun i => (s i).slim (hg i)) (fun _ => rfl)
    (fun i => (j i).slim_right (hg i)) hv (Fabric.flat hp)

variable {e : ι→ℕ} {r : ι→ℂ} (ha : b.Spots a) (hc : b.Spots c)
    (he : b.Arch e) (hr : b.Hue r) (hz : ∀ i,r i≠0)
    (ua : ∀ i,(a i).wide=2^e i) (uc : ∀ i,(c i).wide=2^e i)
    (pa : ∀ i,(a i).Fits (n i)) (pc : ∀ i,(c i).Fits (n i)) (ac : ∀ i,(a i).Sep (c i))

include ha hc he hr hz ua uc pa pc ac

lemma Spots.eddy {f : ι→Line} (h : b.Fabric (fun i => 2^e i) f) :
    b.Engrave n (fun i => Slant.eddy (e i) (r i) (a i) (c i) (f i)) := by
  let T i := 2^e i
  have H (v : ι→Zone) (hh : b.Spots v) (tv : ∀ i,(v i).wide=T i)
      (pv : ∀ i,(v i).Fits (n i)) {x : ι→Reel} (p : b.Engrave T x) :
      b.Engrave n (fun i => Reel.atBase (v i).lo (x i)) :=
    (p.mount hh.low).wider hk fun i => by
      rw [← tv]
      exact (pv i).end_le (by rw [tv]; unfold T; positivity)
  have fp := print_pulse hv he hr
  have bp := print_backPulse hv he hr hz
  have fg := h.spectrum he.span hr
  have fg' : b.Fabric (fun i => (c i).wide) (fun i => freq (2^e i) (r i) (f i)) := by
    simp_rw [uc]
    exact fg
  have w := hc.flash ha hk pc pa (fun i => (uc i).trans (ua i).symm)
    (fun i => (ac i).symm) hv fg'
  exact ((((H a ha ua pa fp).stack (H c hc uc pc fp)).stack w).stack
    (H a ha ua pa bp)).stack (H c hc uc pc bp)

variable (hu : b.Spots u) (hg : ∀ i,(u i).wide ≤ (a i).wide)
  (pu : ∀ i,(u i).Fits (n i)) (hup : ∀ i,(u i).Sep (a i))
include hu hg pu hup
lemma Spots.duct {f : ι→Line} (h : b.Fabric (fun i => 2^e i) f) :
    b.Engrave n (fun i => Slant.duct (e i) (r i) (u i) (a i) (c i) (f i)) := by
  exact engrave_cameo (hu.trail hv hk ha hg pu pa hup Hue.one)
    (ha.eddy hv hk hc he hr hz ua uc pa pc ac h)
    (hu.trail hv hk ha hg pu pa hup Hue.one.neg)
    (ha.eddy hv hk hc he hr hz ua uc pa pc ac h.neg)

lemma Spots.well {v : ι→Zone} (hh : b.Spots v) (hy : ∀ i,(v i).wide ≤ (c i).wide)
    (pv : ∀ i,(v i).Fits (n i)) (hp : ∀ i,(v i).Sep (c i)) {f : ι→Line}
    (h : b.Fabric (fun i => 2^e i) f) :
    b.Engrave n (fun i => Slant.well (e i) (r i) (u i) (v i) (a i) (c i) (f i)) :=
  engrave_cameo (ha.duct hv hk hc he hr hz ua uc pa pc ac hu hg pu hup h)
    (hh.slice hv hk hc hy pv pc hp Hue.one)
    (ha.duct hv hk hc he hr hz ua uc pa pc ac hu hg pu hup h.neg)
    (hh.slice hv hk hc hy pv pc hp Hue.one.neg)

end

lemma Fabric.riseEntry {f : ι→Line} {n p q : ι→ℕ}
    (h : b.Fabric n f) (a : b.Digit p) (c : b.Digit q) (hk : ∀ i, p i<n i) :
    b.Hue (fun i => rise (f i) (p i) (q i)) := by
  have H := h.pick (a.sub c).run (fun i => (Nat.sub_le ..).trans_lt (hk i))
  exact Hue.fork (Study.le c a) (H.transfer (restricted ..)) Hue.zero

lemma Fabric.skirtEntry {B u v l e n j : ι→ℕ} {f : ι→Line} (h : b.Digit B)
    (a : b.Digit u) (c : b.Digit v) (d : b.Digit l) (g : b.Digit e)
    (hz : b.Fabric n f)
    (hk : ∀ i, ∀ j<v i, e i+j<n i) (hh : b.Digit j) :
    b.Hue (fun i => skirt (B i) (u i) (v i) (l i) (e i) (f i) (j i)) := by
  let f1 (i : ι) : ℂ := if j i < v i then rise (f i) (e i+j i) (l i) else 0
  have H1 : b.Hue f1 := by
    let P (i : ι) := j i<v i
    have F := restricted b P
    exact Hue.fork (Study.lt hh c) ((hz.transfer F).riseEntry (draw F (g.add hh))
      (draw F d) (fun i => hk _ _ i.property)) Hue.zero
  let w i := 2*B i-j i
  let f2 (i : ι) : ℂ := if 0<v i ∧ w i<u i then rise (f i) (e i) (l i+w i) else 0
  have H2 : b.Hue f2 := by
    let P (i : ι) := 0<v i ∧ w i<u i
    have F := restricted b P
    have hw : b.Digit w := ((Digit.wc 2).mul h).sub hh
    have hp : b.Study P := (Study.lt (Digit.wc 0) c).both (Study.lt hw a)
    exact Hue.fork hp ((hz.transfer F).riseEntry (draw F g)
      (draw F (d.add hw)) (fun i => by simpa only [add_zero] using hk _ 0 i.property.1)) Hue.zero
  exact Hue.fork (Study.lt hh h) (f:=f1) (g:=f2) (H1.transfer (restricted ..))
    (H2.transfer (restricted ..))

lemma Spots.bore {k n : ι→ℕ} {r : ι→ℂ} (hd : b.Arch k) (hr : b.Hue r)
    (hz : ∀ i,r i≠0) (hn : b.Digit n) (hi : b.Hue fun _ => I)
    {u v a c : ι→Zone} (hu : b.Spots u) (hv : b.Spots v) (ha : b.Spots a) (hc : b.Spots c)
    (ua : ∀ i,(a i).wide=2^(k i+1)) (uc : ∀ i,(c i).wide=2^(k i+1))
    (pu : ∀ i,(u i).Fits (n i)) (pv : ∀ i,(v i).Fits (n i))
    (pa : ∀ i,(a i).Fits (n i)) (pc : ∀ i,(c i).Fits (n i))
    (ac : ∀ i,(a i).Sep (c i))
    (hg : ∀ i,(u i).wide ≤ 2^k i) (hh : ∀ i,(v i).wide ≤ 2^k i)
    (hup : ∀ i,(u i).Sep (a i)) (hvc : ∀ i,(v i).Sep (c i)) {l s e : ι→ℕ}
    (hl : b.Digit l) (hs : b.Digit s)
    {f : ι→Line} (h : b.Fabric e f) (hS : ∀ i, ∀ j<(v i).wide, s i+j<e i) :
    b.Engrave n (fun i => Slant.bore (k i) (r i) (u i) (v i) (a i) (c i)
      (l i) (s i) (f i)) := by
  unfold Slant.bore
  refine ha.well hi hn hc hd.succ hr hz ua uc pa pc ac hu
    (fun i => by rw [ua,pow_succ]; have := hg i; omega) pu hup hv
    (fun i => by rw [uc,pow_succ]; have := hh i; omega) pv hvc ?_
  have F := Feeds.scan b fun i => 2^(k i+1)
  exact (h.transfer F).skirtEntry (draw F hd.span) (draw F hu.wide)
    (draw F hv.wide) (draw F hl) (draw F hs) (fun i => hS i.i) (slot hd.succ.span)

end Bench
end
end PowerSaving.RAM

end OAI
end
end

section
section
namespace OAI

namespace PowerSaving.RAM
open Ty Slant Spectral Complex
noncomputable section

namespace Bench
variable {m : Bool} {ι : Type U} {b : Bench m ι}

lemma spot_jetty {p w a s : ι→ℕ} (hp : b.Digit p) (hw : b.Digit w)
    (ha : b.Digit a) (hs : b.Digit s) :
    b.Spots (fun i => jetty (p i) (w i) (a i) (s i)) :=
  have h := hs.mul ha
  ⟨hp.add h,ha.minimum (hw.sub h)⟩

lemma spot_quay {j s : ι→ℕ} (h : b.Digit j) (g : b.Digit s) :
    b.Spots (fun i => quay (s i) (j i)) :=
  ⟨h.mul g,g⟩

section
variable {h g : ι→Line} {e w k : ι→ℕ} {r : ι→ℂ}
    (hh : b.Fabric e h) (hg : b.Fabric e g) (hy : b.Hue fun _ => I) (hw : b.Digit w)

include hh hg hy hw

-- speck s c j for small
lemma carve_speck {p s c j : ι→ℕ} (hp : b.Digit p)
    (hs : b.Digit s) (hc : b.Digit c) (hj : b.Digit j)
    (hb : ∀ i, c i<p i) (hb' : ∀ i, j i<p i) (hE : ∀ i,p i+w i ≤ e i) :
    b.Engrave (fun i => p i+w i) (fun i => speck (p i) (w i) (h i) (g i) (s i) (c i) (j i)) := by
  let P i := s i<w i
  have H : b.Study P := Study.lt hs hw
  unfold speck
  refine Engrave.fork H ?_ (Engrave.rest (draw (restricted ..) (hp.add hw)) (Digit.wc 26))
  have F := restricted b P
  let U i := quay 1 (j i)
  let V i := jetty (p i) (w i) 1 (s i)
  have hU : b.Spots U := spot_quay hj (Digit.wc 1)
  have hV : b.Spots V := spot_jetty hp hw (Digit.wc 1) hs
  have hz (i : {i // P i}) : (V i.val).wide = (U i.val).wide := by
    change min 1 (w i.val - s i.val * 1)=1
    have h0 : s i.val<w i.val := i.property
    omega
  have hU' i : (U i).Fits (p i+w i) := by simpa only [mul_one,U] using
    (quay_fits (p i) 1 (j i) (w i) (hb' i))
  have hy' (i : {i // P i}) : p i.val+s i.val<e i.val :=
    (Nat.add_lt_add_left i.property _).trans_le (hE _)
  have hc' (i : ι) : c i<e i :=
    (hb i).trans_le ((Nat.le_add_right (p i) (w i)).trans (hE i))
  have hl := ((hh.transfer F).riseEntry (draw F (hp.add hs)) (draw F hc) hy').mul
    ((hg.riseEntry hc hj hc').transfer F)
  exact (hV.transfer F).flash (hU.transfer F) (draw F (hp.add hw))
    (fun i => jetty_fits _ _ _ _) (fun i => hU' _) hz (fun i => quay_jet _ _ _ _ (hb' _))
    (hy.transfer F) (Fabric.flat hl)

lemma carve_sand {p : ι→ℕ} (hp : b.Digit p) (hE : ∀ i,p i+w i ≤ e i) :
    b.Engrave (fun i => p i+w i) (fun i => sand (p i) (w i) (h i) (g i)) := by
  refine Engrave.riprap (hp.add hw) (Digit.wc 26) hp (fun i => speck (p i) (w i) (h i) (g i))
    ?_ (fun _ _ _ _ _ _ _ => beats_speck _ _ _ _ _ _ _)
  have A := Feeds.scan b p
  have B := Feeds.scan (b.scan p) fun i => p i.i
  have C := Feeds.scan (Engrave.double b p) fun i => p i.i.i
  have F := (C.next B).next A
  exact carve_speck (hh.transfer F) (hg.transfer F) (hy.transfer F) (draw F hw) (draw F hp)
    (draw (C.next B) (slot hp)) (draw C (slot (draw A hp))) (slot (draw (B.next A) hp))
    (fun i => i.i.hj) (fun i => i.hj) (fun i => hE _)

variable (hk : b.Arch k) (hr : b.Hue r) (hz : ∀ i, r i≠0)
  (hE : ∀ i, 16*2^k i+w i ≤ e i)
include hk hr hz hE

lemma carve_gravel {s c j : ι→ℕ} (hs : b.Digit s) (hc : b.Digit c) (hj : b.Digit j)
    (hb : ∀ i,c i<16) (hb' : ∀ i,j i<16) :
    b.Engrave (fun i => 16*2^k i+w i)
      (fun i => gravel (k i) (r i) (w i) (h i) (g i) (s i) (c i) (j i)) := by
  let B i := 2^k i
  let P i := 16*B i
  let Y i := P i+w i
  let U i := quay (B i) (j i)
  let V i := jetty (P i) (w i) (B i) (s i)
  let Z i := trestle (B i) (j i)
  let K i := barrier (B i) (j i)
  let M i := lockBay (B i) (j i)
  have hP : b.Digit P := (Digit.wc 16).mul hk.span
  have hY := hP.add hw
  have HF : b.Digit fun i => far (B i) (j i) :=
    iteN (Study.lt hj (Digit.wc 8)) ((Digit.wc 8).mul hk.span) (Digit.wc 0)
  have hU : b.Spots U := spot_quay hj hk.span
  have hV : b.Spots V := spot_jetty hP hw hk.span hs
  have hZ : b.Spots Z := ⟨HF,hk.span⟩
  have hK : b.Spots K := ⟨HF.add hk.span,(Digit.wc 2).mul hk.span⟩
  have hM : b.Spots M := ⟨HF.add ((Digit.wc 3).mul hk.span),(Digit.wc 2).mul hk.span⟩
  have A (i : ι) : Wharf (Y i) (U i) (V i) (Z i) (K i) (M i) :=
    wharf _ _ _ _ (hb' i)
  have W (i : ι) : Slips (k i) (U i) (V i) (Z i) (K i) (M i) :=
    slips _ _ _ _
  have ht := hc.mul hk.span
  have hu (i : ι) (d : ℕ) (hd : d < B i) : c i*B i+d<e i := by
    have H := quay_fits 16 (B i) (c i) (w i) (hb i) _ ((quay (B i) (c i)).inside hd)
    exact H.trans_le (hE _)
  have hv (i : ι) (d : ℕ) (hd : d < (V i).wide) : (V i).lo+d<e i :=
    ((A i).fitsV _ ((V i).inside hd)).trans_le (hE _)
  have h1 (x : ι→Line) (hh : b.Fabric e x) :=
    Spots.bore hk hr hz hY hy hU hZ hK hM (fun i => (W i).lw) (fun i => (W i).mw)
      (fun i => (A i).fitsU) (fun i => (A i).fitsZ) (fun i => (A i).fitsL)
      (fun i => (A i).fitsM) (fun i => (A i).lm)
      (fun i => (W i).uw) (fun i => (W i).zw)
      (fun i => (A i).ul) (fun i => (A i).zm) hU.low ht hh hu
  have h2 (x : ι→Line) (hh : b.Fabric e x) :=
    Spots.bore hk hr hz hY hy hZ hV hK hM (fun i => (W i).lw) (fun i => (W i).mw)
      (fun i => (A i).fitsZ) (fun i => (A i).fitsV) (fun i => (A i).fitsL)
      (fun i => (A i).fitsM) (fun i => (A i).lm)
      (fun i => (W i).zw) (fun i => (W i).vw)
      (fun i => (A i).zl) (fun i => (A i).vm) ht hV.low hh hv
  unfold gravel cliff
  exact engrave_cameo (h1 g hg) (h2 h hh) (h1 _ hg.neg) (h2 _ hh.neg)

lemma carve_reef :
    b.Engrave (fun i => 16*2^k i+w i)
      (fun i => reef (k i) (r i) (w i) (h i) (g i)) := by
  let L (_ : ι) := 16
  let S i := 4*(80*k i+348)
  have hS : b.Digit S := (Digit.wc 4).mul (((Digit.wc 80).mul hk.ep).add (Digit.wc 348))
  have hL : b.Digit L := Digit.wc 16
  unfold reef
  refine Engrave.riprap (((Digit.wc 16).mul hk.span).add hw) hS hL
    (fun i => gravel (k i) (r i) (w i) (h i) (g i)) ?_
    (fun _ _ _ _ _ _ _ => beats_gravel _ _ _ _ _ _ _ _)
  have A := Feeds.scan b L
  have B := Feeds.scan (b.scan L) fun i => L i.i
  have C := Feeds.scan (Engrave.double b L) fun i => L i.i.i
  have F := (C.next B).next A
  exact carve_gravel (hh.transfer F) (hg.transfer F) (hy.transfer F) (draw F hw)
    (hk.transfer F) (hr.transfer F) (fun i => hz _) (fun i => hE _)
    (draw (C.next B) (slot hL)) (draw C (slot (draw A hL))) (slot (draw (B.next A) hL))
    (fun i => i.i.hj) (fun i => i.hj)

end
end Bench
end
end PowerSaving.RAM

end OAI
end
end

section
section
namespace OAI

namespace PowerSaving.RAM
open Ty Slant Spectral Complex
noncomputable section

namespace Bench
variable {m : Bool} {ι : Type U} {κ : Type V} {b : Bench m ι} {q : Bench m κ}

lemma reach_digit {e : ι→ℕ} (h : b.Arch e) :
    b.Digit (fun i => reachSize (e i)) := by
  have H := h.span
  have hp := h.ep
  have ha : b.Digit fun _ => 16 := Digit.wc 16
  have hb := (Digit.wc 4).mul (((Digit.wc 80).mul (hp.sub (Digit.wc 4))).add (Digit.wc 348))
  exact iteN (Study.lt hp (Digit.wc 4)) (H.mul (H.mul (H.mul (Digit.wc 26))))
    (ha.mul (ha.mul (ha.mul hb)))

lemma chorus_small {e : ι→ℕ} (h : Small b.size e) :
    Small b.size (fun i => chorus (e i)) :=
  ((Small.const b.size 10000000).mul ((h.add (Small.const _ 1)).pow 2)).mono
    fun _ => chorus_le _

lemma chorus_digit {e : ι→ℕ} (h : b.Arch e) :
    b.Digit (fun i => chorus (e i)) := by
  let f (_ : ι) (j : ℕ) := chorus j
  refine ⟨loop (t:=w) h.ep f (Makes.wc 1) ?_,chorus_small (b:=b) h.ep.small⟩
  let P := b.climbs e w f
  have F := Feeds.climbs (t:=w) b e f
  have hi : P.Arch During.j :=
    (h.transfer F).below (stepi (t:=w) h.ep f) (fun j => j.hj.le)
  have hz : P.Digit (fun i => chorus i.j) :=
    ⟨stepsum (t:=w) b e f,chorus_small (b:=P) hi.ep.small⟩
  exact (hz.add (reach_digit hi)).run

structure Library (b : Bench m ι) (n t : ι→ℕ) (h g r : ι→Line) : Prop where
  ink : b.Hue fun _ => I
  gap : b.Fabric n h
  upper : b.Fabric n g
  root : b.Fabric t r
  hz : ∀ i, ∀ j<t i,r i j≠0

namespace Library
variable {t e n v : ι→ℕ} {h g r : ι→Line}

lemma transfer {n t : κ→ℕ} {h g r : κ→Line} (a : q.Library n t h g r) {f}
    (F : b.Feeds q f) :
    b.Library (fun i => n (f i)) (fun i => t (f i)) (fun i => h (f i))
      (fun i => g (f i)) (fun i => r (f i)) :=
  ⟨a.ink.transfer F,a.gap.transfer F,a.upper.transfer F,a.root.transfer F,fun _ => a.hz _⟩

lemma buildSpan (a : b.Library n t h g r) (H : b.Arch e) (hk : b.Digit v)
    (hg : ∀ i,e i+1<t i) (hp : ∀ i, 2^e i+v i ≤ n i) :
    b.Engrave (fun i => 2^e i+v i) (fun i => bridgeSpan (e i) (v i) (h i) (g i) (r i)) := by
  let P i := e i<4
  have B : b.Study P := Study.lt H.ep (Digit.wc 4)
  unfold bridgeSpan
  refine Engrave.fork B ?_ ?_
  · exact ((carve_sand a.gap a.upper a.ink hk H.span hp).transfer (restricted b P))
  · have F := restricted b (fun i => ¬P i)
    have Hb := H.sub (Digit.wc 4)
    have Hk : ∀ i,e i-4+1<t i := by intro i; have := hg i; omega
    have hr := a.root.pick Hb.succ.ep.run Hk
    have hz i := a.hz i (e i-4+1) (Hk i)
    have hS (i : {i // ¬P i}) := desc_num _ (show ¬e i.val<4 from i.property)
    refine (carve_reef (a.gap.transfer F) (a.upper.transfer F) (a.ink.transfer F)
      (draw F hk) (Hb.transfer F) (hr.transfer F) (fun i => hz _) ?_).congr
      ?_ (fun _ => rfl)
    · intro i; exact (by simpa only [hS i] using hp i.val)
    · intro i
      rw [← hS]

lemma buildHoop (a : b.Library n t h g r) (H : b.Arch e) (hk : b.Digit v)
    (hg : ∀ i,e i+1<t i) (hp : ∀ i,v i ≤ n i) {p q : ι→Reel}
    (hP : b.Engrave (fun i => min (2^e i) (v i)) p)
    (hQ : b.Engrave (fun i => v i-2^e i) q)
    (hx : ∀ i,(p i).beats=(q i).beats) :
    b.Engrave v (fun i => hoop (e i) (v i) (h i) (g i) (r i) (p i) (q i)) := by
  have hv := (hP.parallel hQ hx).congr
    (fun i => by exact (show min (2^e i) (v i)+(v i-2^e i)=v i by omega)) (fun _ => rfl)
  unfold hoop; dsimp only
  refine hv.stack (Engrave.fork (Study.lt H.span hk) ?_ ?_)
  · let P i := 2^e i<v i
    have F := restricted b P
    have hy (i : {i // P i}) : 2^(e i.val)+(v i.val-2^e i.val)=v i.val := by
      have h1 : 2^e i.val<v i.val := i.property
      omega
    exact ((a.transfer F).buildSpan (H.transfer F) (draw F (hk.sub H.span))
      (fun i => hg _) (fun i => (hy i).le.trans (hp _))).congr hy (fun _ => rfl)
  · exact (Engrave.rest hk (reach_digit H)).transfer (restricted ..)
end Library

def clipped (e v : ℕ) := min (2^e) v

def panel (h g r : Line) (e v : ℕ) : T filmTy :=
  film (clipped e v) (harp h g r e (clipped e v))

def canopy (h g r : Line) (e v : ℕ) : T (Ty.a filmTy) :=
  Tape.tab (v+1) (panel h g r e)

private lemma fromCanopy {h g r : ι→Line} {d v w : ι→ℕ}
    (hd : b.Arch d) (hk : b.Digit w) (hg : ∀ i,w i ≤ v i) (hh : ∀ i,w i ≤ 2^d i)
    (H : b.Makes (Ty.a filmTy) (fun i => canopy (h i) (g i) (r i) (d i) (v i))) :
    b.Engrave w (fun i => harp (h i) (g i) (r i) (d i) (w i)) := by
  have hp i : clipped (d i) (w i)=w i := min_eq_right (hh i)
  refine ⟨fun i => sound_harp _ _ _ _ _ (hh i),(chorus_digit hd).congr
    (fun i => (beats_harp _ _ _ _ _).symm), hk,?_⟩
  have hy := Makes.pick (n:=fun i => v i+1) (t:=filmTy)
    (fun i => panel (h i) (g i) (r i) (d i)) H hk.run (fun i => by
      exact Nat.lt_add_one_iff.mpr (hg i))
  exact hy.congr fun i => by simp only [panel,hp]

namespace Library
variable {t d n v : ι→ℕ} {h g r : ι→Line}

private lemma buildPanel (a : b.Library n t h g r) (hd : b.Arch d)
    (hp : ∀ i,v i ≤ n i) (ht : ∀ i,d i+1<t i)
    (H : b.Makes (Ty.a filmTy) fun i => canopy (h i) (g i) (r i) (d i) (v i)) {w}
    (hh : b.Digit w) (hk : ∀ i,w i ≤ v i) :
    b.Makes filmTy (fun i => panel (h i) (g i) (r i) (d i+1) (w i)) := by
  let W i := clipped (d i+1) (w i)
  let B i := 2^d i
  have hW : b.Digit W := hd.succ.span.minimum hh
  have HS i : W i ≤ v i := (min_le_right ..).trans (hk i)
  let p i j := harp (h i) (g i) (r i) (d i) j
  have hl := fromCanopy hd (hd.span.minimum hW)
    (fun i => (min_le_right ..).trans (HS i)) (fun _ => min_le_left ..) H
  have hx := fromCanopy hd (hW.sub hd.span)
    (fun i => (Nat.sub_le ..).trans (HS i))
    (fun i => branch_smaller (d i) _ (min_le_left ..)) H
  have ht' := a.buildHoop hd hW ht (fun i => (HS i).trans (hp i)) hl hx (fun i =>
    (beats_harp _ _ _ _ _).trans (beats_harp _ _ _ _ _).symm)
  refine ht'.layers.congr ?_
  intro i
  simp only [panel, harp, W]

private lemma wholeCanopy (a : b.Library n t h g r) (hd : b.Arch d) (hA : b.Digit v)
    (hn : ∀ i,0<n i) (hp : ∀ i,v i ≤ n i) (ht : ∀ i,d i<t i) :
    b.Makes (Ty.a filmTy) (fun i => canopy (h i) (g i) (r i) (d i) (v i)) := by
  let x i e := canopy (h i) (g i) (r i) e (v i)
  let c i := v i+1
  have hc := hA.add (Digit.wc 1)
  refine loop (t:=Ty.a filmTy) hd.ep x ?_ ?_
  · refine tab (t:=filmTy) hc (fun i => panel (h i) (g i) (r i) 0) ?_
    have hw : (b.scan c).Digit (fun i => clipped 0 i.j) :=
      ((Digit.wc 1).minimum (slot hc)).congr (fun i => by rw [clipped,pow_zero])
    have hh := (a.gap.pick (Makes.wc 0) hn).transfer (Feeds.scan b c)
    have H := Engrave.swatch hw _ (Fabric.flat hh)
    exact H.layers
  · let P := b.climbs d (Ty.a filmTy) x
    have F := Feeds.climbs b d x
    have hb := draw F hc
    refine tab (t:=filmTy) hb (fun i => panel (h i.i) (g i.i) (r i.i) (i.j+1)) ?_
    have G := Feeds.scan P fun i => c i.i
    have hk : P.Arch During.j := (hd.transfer F).below (stepi hd.ep x) (fun i => i.hj.le)
    exact (a.transfer (G.next F)).buildPanel (v:=fun i => v i.i.i) (hk.transfer G)
      (fun i => hp _) (fun i => (Nat.add_one_le_iff.mpr i.i.hj).trans_lt (ht _))
      (pull G (stepsum b d x)) (slot hb) (fun i => by
        have hh : i.j<v i.i.i+1 := i.hj
        exact Nat.lt_add_one_iff.mp hh)

lemma buildHarp (a : b.Library n t h g r) (hd : b.Arch d) (hA : b.Digit v)
    (hn : ∀ i,0<n i) (hp : ∀ i,v i ≤ n i) (ht : ∀ i,d i<t i)
    (hw : ∀ i,v i ≤ 2^d i) :
    b.Engrave v (fun i => harp (h i) (g i) (r i) (d i) (v i)) :=
  fromCanopy hd hA (fun _ => le_rfl) hw (wholeCanopy a hd hA hn hp ht)

end Library
end Bench
end
end PowerSaving.RAM

end OAI
end
end

section
section
namespace OAI

namespace PowerSaving.RAM
open Ty Slant Spectral Complex
noncomputable section

namespace Bench
variable {m : Bool} {ι : Type U} {b : Bench m ι}

namespace Hue

lemma either {P : ι→Prop} {f : ι→ℂ} (h : b.Study P)
    (a : (b.scrutin P).Hue (fun i => f i.val))
    (q : (b.scrutin (fun i => ¬P i)).Hue (fun i => f i.val)) :
    b.Hue f := ⟨chooseM h a.bright q.bright,
    chooseM (t:=sc) (y:=fun i => starRingEnd ℂ (f i)) h a.dull q.dull⟩

lemma gapV {u : ι→ℂ} (h : b.Hue u) {n : ι→ℕ} (hh : b.Digit n) :
    b.Hue (fun i => Spectral.gap (u i) (n i)) :=
  Hue.prod hh _ (Hue.one.sub
    ((h.transfer (Feeds.scan b n)).exponent ((slot hh).add (Digit.wc 1))))

lemma roofV {u : ι→ℂ} (h : b.Hue u) {n : ι→ℕ} (hh : b.Digit n) :
    b.Hue (fun i => Spectral.roof (u i) (n i)) :=
  Hue.prod hh _ (((h.transfer (Feeds.scan b n)).exponent (slot hh)).neg)

end Hue

private abbrev swab := Ty.a (p sc sc)
private def drum (h : Line) (n : ℕ) : T swab :=
  Tape.tab n fun i => (recoil h i, starRingEnd ℂ (recoil h i))

namespace Fabric
variable {n : ι→ℕ} {h : ι→Line} (hh : b.Fabric n h) (hg : ∀ i,h i 0≠0)

include hh hg

private lemma firstCoil (hp : ∀ i,0<n i) :
    b.Hue (fun i => recoil (h i) 0) :=
  ((hh.pick (Makes.wc 0) hp).inv hg).congr (fun i => (recoil_zero (h i)).symm)

private lemma refill {k : ι→ℕ} (hk : b.Digit k) (hy : ∀ i,k i+1 < n i)
    (hf : b.Fabric (fun i => k i+1) (fun i => recoil (h i))) :
    b.Hue (fun i => recoil (h i) (k i+1)) := by
  have hx := hk.add (Digit.wc 1)
  let U i := k i+1
  have F := Feeds.scan b U
  have hu (i : During U) : k i.i-i.j<k i.i+1 := by omega
  have hv (i : During U) : i.j+1<n i.i := (Nat.add_one_le_iff.mpr i.hj).trans_lt (hy i.i)
  have hs := (slot hx)
  have hq := ((hf.transfer F).pick ((draw F hk).sub hs).run hu).mul
    ((hh.transfer F).pick (hs.add (Digit.wc 1)).run hv)
  have hsum := Hue.sum hx (fun i j => recoil (h i) (k i-j)*h i (j+1)) hq
  have hy' i : 0<n i := lt_trans (show 0<k i+1 by omega) (hy i)
  have h0 := hh.pick (Makes.wc 0) hy'
  exact (hsum.neg.div h0 hg).congr (fun i => (recoil_next (h i) (k i)).symm)

private lemma oneLonger {k : ι→ℕ} (hk : b.Digit k) (hy : ∀ i,k i+1<n i)
    (hf : b.Fabric (fun i => k i+1) (fun i => recoil (h i))) :
    b.Fabric (fun i => k i+1+1) (fun i => recoil (h i)) := by
  let U i := k i+1
  let W i := k i+1+1
  have hu := hk.add (Digit.wc 1)
  have F := Feeds.scan b W
  let T (j : During W) := j.j<U j.i
  have hp := slot (hu.add (Digit.wc 1))
  have H : (b.scan W).Study T := Study.lt hp (draw F hu)
  unfold Bench.Fabric
  refine Hue.either H ?_ ?_
  · have G := restricted (b.scan W) T
    exact ((hf.transfer F).transfer G).pick (draw G hp).run (fun i => i.property)
  · have G := restricted (b.scan W) fun i => ¬T i
    refine (((hh.refill hg hk hy hf).transfer F).transfer G).congr ?_
    intro i
    have hh0 : i.val.j < U i.val.i+1 := i.val.hj
    have hg0 : ¬i.val.j<U i.val.i := i.property
    rw [show i.val.j=U i.val.i by omega]

lemma uncoil (hn : b.Digit n) (hp : ∀ i,0<n i) :
    b.Fabric n (fun i => recoil (h i)) := by
  let U i k := drum (h i) (k+1)
  let y i := n i-1
  have hy : b.Digit y := hn.sub (Digit.wc 1)
  have hf : b.Makes swab (fun i => drum (h i) (n i)) := by
    have H : b.Makes swab (fun i => U i (y i)) := by
      refine loop (t:=swab) hy U ?_ ?_
      · have hx := hh.firstCoil hg hp
        have H1 : b.Fabric (fun _ => 1) (fun i => recoil (h i)) := by
          refine (hx.transfer (Feeds.scan b (fun _ => 1))).congr ?_
          intro d; rw [show d.j=0 by have := d.hj; omega]
        exact H1.supply (Digit.wc 1)
      · have F := Feeds.climbs b y U
        have hw := stepi hy U
        have hq : ∀ j : During y, j.j+1<n j.i := by
          intro j; have hx : j.j<n j.i-1 := j.hj; omega
        have H1 := (hh.transfer F).oneLonger (fun i => hg _) hw hq (Fabric.recover
          (stepsum b y U))
        exact H1.supply ((hw.add (Digit.wc 1)).add (Digit.wc 1))
    exact H.congr fun i => congrArg (drum (h i)) (show y i+1=n i by unfold y; have := hp i; omega)
  exact Fabric.recover hf

end Fabric

lemma print_echo {n : ι→ℕ} (h : b.Digit n) :
    b.Engrave n (fun i => echo (n i)) :=
  Engrave.lace _ h (fun i _ _ => by omega)
    (((draw (Feeds.scan b n) (h.sub (Digit.wc 1))).sub (slot h)).run)

theorem publish {n d : ι→ℕ} {u : ι→ℂ} {r : ι→Line}
    (hd : b.Arch d) (hh : b.Digit n) (hn : ∀ i,0<n i) (hv : ∀ i,n i ≤ 2^d i)
    (hr : b.Fabric (fun i => d i+1) r) (hy : ∀ i, Springs (d i) (r i))
    (h : b.Hue u) (hu : ∀ i, IsPrimitiveRoot (u i) (n i))
    (hI : b.Hue fun _ => I) :
    b.Engrave n (fun i => ballad (n i) (d i) (u i) (r i)) := by
  have F := Feeds.scan b n
  have hX : b.Fabric n fun i => gap (u i) := (h.transfer F).gapV (slot hh)
  have hx (i : ι) (j : ℕ) (hj : j<n i) : gap (u i) j≠0 :=
    gap_ne_zero (u i) (hu i) j hj
  let f i := floorH (u i)
  have hF : b.Fabric n f := hX.inv hx
  have hg := hF.uncoil (fun i => by simp [f,floorH,gap]) hh hn
  have hL : b.Library n (fun i => d i+1) f (fun i => recoil (f i)) r :=
    ⟨hI,hF,hg,hr,fun i j hj => (hy i j (by omega)).ne_zero (by positivity)⟩
  have ht := hL.buildHarp hd hh hn (fun _ => le_rfl) (fun i => by exact Nat.lt_succ_self _)
    hv
  have hY : b.Fabric n fun i => roof (u i) := (h.transfer F).roofV (slot hh)
  have hhR : b.Fabric n fun i j => (cog (u i) j)⁻¹ :=
    (Fabric.inv (x:=fun i => cog (u i)) (hX.mul hY) (fun i => cog_ne_zero (u i) (hu i)))
  have He := print_echo hh
  have Hg := Engrave.swatch hh _ hX
  have Hh := Engrave.swatch hh _ hY
  unfold ballad ode
  exact (((Hg.stack ((He.stack ht).stack He)).stack Hh).stack
    (Engrave.swatch hh _ hhR)).stack ((Hh.stack ht).stack Hg)

end Bench
end
end PowerSaving.RAM

end OAI
end
end

section
section
namespace OAI

/-! Synchronized Fourier at working length given preparation access to local roots
(including all algorithms for scalars and schedules not already explicitly inputs). -/
namespace PowerSaving.RAM
open Ty Slant Grove Spectral
noncomputable section

namespace Bench
variable {m : Bool} {ι : Type U} {κ : Type V} {b : Bench m ι} {q : Bench m κ}
  {cl : Paint} {l e n S : ι→ℕ} {r : ι→Axes} {x : ι→Line} {z : ι→ℂ}

-- choose dyadic root canonical always
def halos : Line := fun i => root (2^i)

lemma haloSprings (n : ℕ) : Springs n halos :=
  fun i _ => root_primitive _ (by positivity)

abbrev forgeTy :=
  p w (p w (p (a w) (p sc (p (a sc) (a sc)))))

/-- local root and dimension table. -/
def forge (l e : ℕ) (r : Axes) (z : ℂ) : T forgeTy :=
  (l, e, Tape.tab l r, Complex.I,Tape.tab (e+1) halos,
    Tape.tab l fun i => spray z (extent r l) (r i))

def teams (r : Axes) (l e : ℕ) (z : ℂ) : ℕ→Reel :=
  fun i => ballad (r i) e (spray z (extent r l) (r i)) halos

abbrev kilnTy := p w (a treeTy)
def kiln (r : Axes) (l e : ℕ) (z : ℂ) : T kilnTy :=
  (score e,Tape.tab l fun i => treeT (r i) (teams r l e z i))

-- readiness via explicit finite tables
structure Foundry (b : Bench m ι) (r : ι→Axes) (l e : ι→ℕ) (z : ι→ℂ) : Prop where
  arches : ∀ i, Isles (r i) (l i)
  low : ∀ i, ∀ j<l i, r i j ≤ 2^e i
  prim : ∀ i, IsPrimitiveRoot (z i) (extent (r i) (l i))
  axes : Small b.size l
  sizes : Small b.size fun i => 2^e i
  prepared : b.Moves (fun _ => 0) forgeTy fun i => forge (l i) (e i) (r i) (z i)

namespace Foundry

lemma transfer {l e : κ→ℕ} {r : κ→Axes} {z : κ→ℂ} (h : q.Foundry r l e z)
    {f} (g : b.Instant q f) :
    b.Foundry (fun i => r (f i)) (fun i => l (f i)) (fun i => e (f i))
      (fun i => z (f i)) :=
  ⟨fun _ => h.arches _,fun _ => h.low _,fun _ => h.prim _,
    (h.axes.reindex _).trans g.covers,(h.sizes.reindex _).trans g.covers,h.prepared.transfer g⟩

lemma nickL (h : b.Foundry r l e z) : b.Nick l :=
  ⟨h.prepared.fst,h.axes⟩
lemma archE (h : b.Foundry r l e z) : b.Arch e := by
  have hh : b.Nick e :=
    ⟨h.prepared.snd.fst,h.sizes.mono fun i => Nat.lt_two_pow_self.le⟩
  exact Arch.fromSmall hh.digit h.sizes

lemma nickR (h : b.Foundry r l e z) :
    (b.scan l).Nick fun d => r d.i d.j := by
  refine ⟨Moves.pick (t:=w) (n:=fun i : During l => l i.i) (k:=During.j) (fun i => r i.i)
    (h.prepared.snd.snd.fst.transfer (Instant.scan b l))
    (chop h.nickL).close During.hj,?_⟩
  exact (h.sizes.reindex During.i).mono fun d => h.low d.i d.j d.hj

lemma unitM (h : b.Foundry r l e z) : b.Moves (fun _ => 0) sc fun _ => Complex.I :=
  h.prepared.snd.snd.snd.fst

lemma digitT (h : b.Foundry r l e z) :
    b.Digit fun i => score (e i) :=
  ((Digit.wc 2).mul (chorus_digit h.archE)).add (Digit.wc 7)

lemma kilnD (h : b.Foundry r l e z) :
    b.Makes kilnTy fun i => kiln (r i) (l i) (e i) (z i) := by
  have hP : b.Makes forgeTy fun i => forge (l i) (e i) (r i) (z i) :=
    PolyCan.of_can h.prepared (Small.const _ 0)
  have F := Feeds.scan b l
  have ht := slot h.nickL.digit
  let n (d : During l) := r d.i d.j
  let z' (d : During l) := spray (z d.i) (extent (r d.i) (l d.i)) (n d)
  have he (i : During l) : 0<n i :=
    lt_of_lt_of_le (by norm_num) ((h.arches _).good i.j i.hj)
  have hg (d : During l) : IsPrimitiveRoot (z' d) (n d) :=
    spray_axis (h.arches _) (h.prim _) _ d.hj
  have hh : (b.scan l).Hue z' :=
    Hue.of_root (Makes.pick (t:=sc) (n:=fun i : During l => l i.i) (k:=During.j) (fun i j => spray (z i.i) (extent (r i.i) (l i.i)) (r i.i j))
      (pull F hP.snd.snd.snd.snd.snd) ht.run During.hj) he (fun i => (hg i).pow_eq_one)
  let y i := e i+1
  have H := Feeds.scan b y
  have hu : b.Fabric y (fun _ => halos) :=
    Hue.of_root (n:=fun d : During y => 2^d.j)
      (Makes.pick (t:=sc) (n:=fun d => y d.i)
        (fun d : During y => halos) (pull H hP.snd.snd.snd.snd.fst)
        (slot (h.archE.ep.add (Digit.wc 1))).run During.hj)
      (fun _ => by positivity) (fun i => (haloSprings i.j _ le_rfl).pow_eq_one)
  have hk := publish (h.archE.transfer F) h.nickR.digit he (fun d => h.low _ _ d.hj)
    (hu.transfer F) (fun i => haloSprings _) hh hg (Hue.letterI (pull F hP.snd.snd.snd.fst))
  exact h.digitT.run.pair (tab (t:=treeTy) h.nickL.digit _ hk.tree)

lemma table (h : b.Foundry r l e z) (hn : Small b.size fun i => extent (r i) (l i))
    (hk : b.Moves (fun _ => 0) kilnTy fun i => kiln (r i) (l i) (e i) (z i)) :
    b.Thicket l (fun i => score (e i)) r fun i => teams (r i) (l i) (e i) (z i) :=
  ⟨⟨h.nickL,fun i => (h.arches i).good,hn,h.nickR⟩,
    ⟨hk.fst,h.digitT.small⟩,fun i j hj => sound_ballad _ _ _ _ (h.low i j hj),
    fun _ _ _ => beats_ballad _ _ _ _,hk.snd⟩
end Foundry

-- combine once after change of base; computation includes preliminary forge print
theorem effuse (h : ∀ i, Isles (r i) (l i)) (hl : ∀ i, ∀ j<l i, r i j≤2^e i)
    (hz : ∀ i, IsPrimitiveRoot (z i) (extent (r i) (l i)))
    (h1 : Small S l) (h2 : Small S fun i => 2^e i)
    (h3 : Small b.size S) (h4 : Small b.size fun i => extent (r i) (l i))
    (hp : PolyCan m b.size S b.tray forgeTy b.env fun i => forge (l i) (e i) (r i) (z i))
    (hx : b.Moves (fun _ => 0) (a (c cl)) fun i => Tape.tab (extent (r i) (l i)) (x i)) :
    ∃ d : ℕ,
    b.Moves (fun i => (score (e i)+1)*(extent (r i) (l i)*hills (l i)) + (S i+2)^d)
      (a (c cl)) fun i => Tape.tab (extent (r i) (l i))
        (freq (extent (r i) (l i)) (z i) (x i)) := by
  let n i := extent (r i) (l i)
  let f i := forge (l i) (e i) (r i) (z i)
  let D := b.extend forgeTy f
  let q : Bench m ι := ⟨S,D.tray,D.env⟩
  have F0 := Instant.extend b f
  have Hq : q.Foundry r l e z :=
    ⟨h,hl,hz,h1,h2,cherry (Bench.mk (m:=m) S b.tray b.env) f (t:=forgeTy)⟩
  have H : D.Foundry r l e z := Hq.transfer (f:=id) (show D.Instant q id from
    ⟨envNow D,h3⟩)
  obtain ⟨d,hd⟩ := hp
  obtain ⟨a,hA⟩ := Hq.kilnD
  let V i := kiln (r i) (l i) (e i) (z i)
  let K := D.extend kilnTy V
  have F := Instant.extend D V (t:=kilnTy)
  have ht := (H.transfer F).table (hn:=h4) (cherry D V (t:=kilnTy))
  let R i := (score (e i)+1)*(n i*hills (l i))
  let W i := R i+(S i+2)^(d+a)
  have hr : K.Moves R (Ty.a (c cl)) fun i => Tape.tab (n i) (freq (n i) (z i) (x i)) :=
    ht.traverse h hz (fun i j hj => creates_ballad _ _ _ _ (hl i j hj) (haloSprings _)
      (spray_axis (h _) (hz i) _ hj)) (H.unitM.transfer F) (hx.transfer (F.next F0))
  have hd' : b.Moves W forgeTy f := hd.mono (fun i => le_trans
    (Small.pow_mono_degree _ (show d≤d+a by omega)) (Nat.le_add_left _ _))
  have hA' : D.Moves W kilnTy V := (Can.ambient hA h3).mono (fun i => le_trans
    (Small.pow_mono_degree (S i) (show a≤d+a by omega)) (Nat.le_add_left _ _))
  exact ⟨d+a,caseM hd' (caseM hA' (hr.weaken (Dom.of_le fun i => Nat.le_add_right _ _)))⟩

end Bench
end
end PowerSaving.RAM

end OAI
end
end

section
section
namespace OAI

/- Binary powers for the index and coefficient preparatory scan, and application of
synchronized working transform. -/
namespace PowerSaving.RAM
open Ty Selection Grove Spectral
noncomputable section

namespace Bench
variable {ι : Type U} {κ : Type V} {m : Bool} {b : Bench m ι} {q : Bench m κ}
  {n k S : ι→ℕ} {t : Ty}

-- count halving powers
abbrev shiftTy := p w (p sc sc)
def shiftP (n : ℕ) (x : ℂ) : ℕ→T shiftTy
  | 0 => (n,x,1)
  | j+1 =>
    let (s,u,b) := shiftP n x j
    (s/2,u*u, if s%2=0 then b else b*u)

namespace shiftP
lemma stepP (n : ℕ) (x : ℂ) (j : ℕ) :
    shiftP n x (j+1)=((shiftP n x j).1/2,(shiftP n x j).2.1*(shiftP n x j).2.1,
      if (shiftP n x j).1%2=0 then (shiftP n x j).2.2
      else (shiftP n x j).2.2*(shiftP n x j).2.1) := rfl

lemma real (n : ℕ) (x : ℂ) (j : ℕ) :
    (shiftP n x j).2.2 * (shiftP n x j).2.1^(shiftP n x j).1=x^n := by
  induction j with
  | zero => exact one_mul _
  | succ j ih =>
    let s : ℕ := (shiftP n x j).1
    let a := (shiftP n x j).2.1
    let b := (shiftP n x j).2.2
    rw [stepP]; rw [← ih]
    change (if s%2=0 then b else b*a)*(a*a)^(s/2)=b*a^s
    rw [← pow_two,← pow_mul]
    split
    · rename_i H; rw [show 2*(s/2)=s by omega]
    · rename_i H; rw [mul_assoc,show a * a ^ (2*(s/2)) = a^s by
        simpa only [pow_succ'] using
          (show a^(2*(s/2)+1)=a^s by rw [show 2*(s/2)+1=s by omega])]
lemma countP (n : ℕ) (x : ℂ) (j : ℕ) :
    (shiftP n x j).1=n/2^j := by
  induction j with
  | zero => simp [shiftP]
  | succ j ih => rw [stepP]; simp [ih,Nat.div_div_eq_div_mul,pow_succ]

lemma endP (n : ℕ) (x : ℂ) (j : ℕ) (h : n<2^j) :
    (shiftP n x j).2.2=x^n := by
  simpa only [countP, Nat.div_eq_of_lt h, pow_zero,mul_one] using real n x j
end shiftP

lemma halveP (h : b.Grain S k) (g : b.Grain S n) (hs : Small S n)
    (hh : ∀ i,k i<2^n i) {x : ι→ℂ} (hp : b.Dry S sc x) :
    b.Dry S sc fun i => x i^k i := by
  let V (i : ι) (j) := shiftP (k i) (x i) j
  have ht := Dry.token b n S V (t:=shiftTy)
  have hk : (b.climbs n shiftTy V).Grain (fun i => S i.i) fun i => (V i.i i.j).1 :=
    ⟨ht.fst,(h.small.reindex _).mono fun i => by
      simp only [V,shiftP.countP]; apply Nat.div_le_self⟩
  have hx := ht.snd.fst
  have hy := ht.snd.snd
  have HU := cycleG g hs V (h.dry.pair (hp.pair Dry.one))
    ((hk.div (Grain.wc 2)).dry.pair ((hx.mul hx).pair
      ((hk.residue (Grain.wc 2)).dry.branch hy (hy.mul hx))))
  exact HU.snd.snd.congr fun i => shiftP.endP _ _ _ (hh i)

namespace Neaps

lemma n_lt (h : b.Neaps S n) (i) :
    n i < 2^S i := by
  have hh := stack_above (n i)
  rw [h.stack_eq] at hh
  omega

def layersP (S : ℕ) : ℕ := 3*S+4
lemma layersG (h : b.Neaps S n) :
    b.Grain S fun i => layersP (S i) :=
  (((Grain.wc 3).mul (h.tidal.grain S)).add (Grain.wc 4))
lemma layersS (S : ι→ℕ) : Small S fun i => layersP (S i) :=
  ((Small.const _ 3).mul (Small.self S)).add (Small.const _ 4)
lemma layersBound (h : b.Neaps S n) (i) :
    8*(n i)^3 < 2^layersP (S i) := by
  have he : 0<n i := h.pos _
  rw [layersP,pow_add,Nat.mul_comm 3,pow_mul]
  calc
    _ ≤ 8*((2^S i)^3) := by gcongr; exact (h.n_lt i).le
    _ < _ := by
      have hh : 0 < (2^S i)^3 := by positivity
      norm_num
      omega

lemma extractP (h : b.Neaps S n) (g : ∀ i,Ports (n i)) (u : b.Grain S k)
    (hk : ∀ i,k i ∣ express (n i))
    (hz : b.Dry S sc fun i => root (receipt (n i))) :
    b.Dry S sc fun i => root (k i) := by
  have hp : ∀ i,k i∣receipt (n i) := fun i => by
    simpa [receipt,g i] using hk i
  have H := halveP (h.receiptG.div u) h.layersG (layersS _) (x:=fun i => root (receipt (n i)))
    (fun i => lt_trans (lt_of_le_of_lt (Nat.div_le_self ..)
      (receipt_bound _ (h.pos _)).2) (h.layersBound i)) hz
  exact H.congr fun i => root_factor (receipt_bound _ (h.pos _)).1 (hp i)

lemma etaP (h : b.Neaps S n) (g : ∀ i,Ports (n i))
    (hz : b.Dry S sc fun i => root (receipt (n i))) :
    b.Dry S sc fun i => root (2*n i) :=
  h.extractP g ((Grain.wc 2).mul (h.num.grain S)) (fun i => express_eta (n i)) hz

lemma mediumP (h : b.Neaps S n) (g : ∀ i,Ports (n i))
    (hz : b.Dry S sc fun i => root (receipt (n i))) :
    b.Dry S sc fun i => root (barge (n i)).vol :=
  h.extractP g h.bargeL.volL (fun _ => express_volume _) hz

lemma ratioSq {a b n : ℕ} (h : a<4*n) (g : 2 ≤ b) :
    (a/b)*(a/b) ≤ 8*n^3 := by
  have H : (a/b)*2 ≤ a := le_trans (Nat.mul_le_mul_left _ g)
    (Nat.div_mul_le_self a b)
  have hh : a/b ≤ 2*n := by omega
  calc
    _ ≤ (2*n)*(2*n) := Nat.mul_le_mul hh hh
    _ = n^2*4 := by ring
    _ ≤ n^2*(8*n) := Nat.mul_le_mul_left _ (by omega)
    _ = 8*n^3 := by ring

lemma ladeGrain {X : ι→Cart} {e : ι→ℕ}
    (h : b.Lade S X) (g : Small b.size e) (hk : ∀ i, ∀ j<(X i).l, (X i).q j ≤ e i) :
    (b.scan fun i => (X i).l).Grain (fun i => S i.i) fun i => (X i.i).q i.j := by
  let L i := (X i).l
  have H := h.dataL.transfer (Instant.scan b L)
  refine ⟨Dry.pick (t:=w) (k:=During.j) (n:=fun i : During L => L i.i)
    (x:=fun i j => (X i.i).q j) H (chopG h.dimL).dry During.hj,
    (g.reindex _).mono (fun i => hk _ i.j i.hj)⟩

lemma kilnP (h : b.Neaps S n) (g : ∀ i,Ports (n i))
    {z : ι→ℂ} (hu : b.Dry S sc z)
    (hz : b.Dry S sc fun i => root (receipt (n i))) :
    b.Dry S forgeTy fun i =>
      forge (barge (n i)).l (orderE (n i)) (barge (n i)).q (z i) := by
  let X i := barge (n i)
  let e i := orderE (n i)
  let L i := (X i).l
  have hh (i) := barge_spec (n i) (h.pos _)
  have H := h.bargeL
  have hI : b.Dry S sc fun i => Complex.I :=
    (h.extractP g (Grain.wc 4) (fun i => express_I (n i)) hz).congr (fun _ => root_four)
  let Y i := e i+1
  have hY : b.Grain S Y := h.orderG.add (Grain.wc 1)
  have hSY : Small S Y := h.orderS.add (Small.const _ 1)
  have F := Instant.scan b Y
  have hj := chopG hY
  have hE : Small (b.scan Y).size (fun i => 2^i.j) :=
    ((h.powOrderS.trans h.tidal.small).reindex _).mono (fun i =>
      Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ i.hj))
  have hk := hj.twoPow ((hSY.reindex _).mono fun i => i.hj.le) hE
  have hv := arrayG hY hSY (fun _ => halos) (t:=sc)
    ((h.transfer F).extractP (fun i => g i.i) hk
      (fun i => express_halo _ _ (Nat.le_of_lt_succ i.hj)) (hz.transfer F))
  have G := Instant.scan b L
  let A (i : During L) := (X i.i).vol
  let B (i : During L) := (X i.i).q i.j
  have hb : (b.scan L).Grain (fun i => S i.i) B :=
    ladeGrain (X:=X) H h.powOrderG.small (fun i => (hh i).sizes)
  have Ha : (b.scan L).Grain (fun i => S i.i) A := H.volL.transfer G
  have HG := h.transfer G
  have HE (i : During L) : (A i / B i)*(A i / B i) < 2 ^ layersP (S i.i) := by
    have He : 2 ≤ B i := (hh _).square.isles.good i.j i.hj
    have Hh : A i < 4*n i.i := (hh _).upper
    exact lt_of_le_of_lt (ratioSq Hh He) (HG.layersBound i)
  have HD := halveP ((Ha.div hb).mul (Ha.div hb)) HG.layersG (layersS _) HE (hu.transfer G)
  have HS := arrayG H.dimL H.countS
    (fun i j => spray (z i) (extent (X i).q (X i).l) ((X i).q j)) (t:=sc)
    (HD.congr fun i => by rw [spray,show extent (X i.i).q (X i.i).l=(X i.i).vol
      from (hh _).square.agrees.symm])
  exact H.dimL.dry.pair (h.orderG.dry.pair (H.dataL.pair (hI.pair (hv.pair HS))))

-- adjusted budget name
end Neaps

open Slant
def leg (n : ℕ) := (score (orderE n)+1)*((barge n).vol*hills (barge n).l)

theorem Neaps.streamP (h : b.Neaps S n) (g : ∀ i,Ports (n i))
    (hz : b.Dry S sc fun i => root (receipt (n i)))
    {z : ι→ℂ} (hu : b.Dry S sc z)
    (hp : ∀ i, IsPrimitiveRoot (z i) (barge (n i)).vol)
    {x : ι→Line} {cl} (hx : b.Moves (fun _ => 0) (a (c cl)) fun i =>
      Tape.tab (barge (n i)).vol (x i)) :
    ∃ d : ℕ,b.Moves (fun i => leg (n i)+(S i+2)^d)
      (a (c cl)) fun i => Tape.tab (barge (n i)).vol
        (freq (barge (n i)).vol (z i) (x i)) := by
  let X i := barge (n i)
  have hX i := barge_spec (n i) (h.pos _)
  have he i : (X i).vol=extent (X i).q (X i).l := (hX _).square.agrees
  have hh := effuse (r:=fun i => (X i).q) (l:=fun i => (X i).l) (fun i => (hX _).square.isles)
    (fun i => (hX _).sizes) (fun i => he i ▸ hp i) h.bargeL.countS h.powOrderS h.tidal.small
    (h.bargeL.volume.mono (fun i => (he i).symm.le)) (b:=b) (x:=x)
    (h.kilnP g hu hz) (hx.congr fun i => congrArg (fun d => Tape.tab d (x i)) (he i))
  obtain ⟨d,hd⟩ := hh
  refine ⟨d, (hd.weaken (Dom.of_le fun i => ?_)).congr fun i => ?_⟩
  · simp only [leg, ← he]; exact le_rfl
  · simp only [← he, X]

end Bench
end
end PowerSaving.RAM

end OAI
end
end

section
section
namespace OAI

/- The working length chirp algorithm. Broad branch. -/
namespace PowerSaving.RAM
open Ty Selection Spectral
noncomputable section
namespace Bench
variable {ι : Type U} {κ : Type V} {m : Bool} {b : Bench m ι} {q : Bench m κ}
  {s t : Ty} {S n N : ι→ℕ} {ret : Bool}

def surf (d n s : ℕ) := n+leg n+(s+2)^d
lemma surf_deg (s n : ℕ) {c d : ℕ} (h : c≤d) : surf c n s ≤ surf d n s :=
  Nat.add_le_add_left (Small.pow_mono_degree _ h) _

def Swift (b : Bench m ι) (n S : ι→ℕ) (t : Ty) (x : ι→T t) : Prop :=
  ∃ d : ℕ,b.Moves (fun i => surf d (n i) (S i)) t x

namespace Swift
variable {x y : ι→T t}
lemma of_moves {W} (h : b.Moves W t x) (g : Dom n W) :
    b.Swift n S t x :=
  ⟨0,h.weaken ((Dom.of_le fun i => by unfold surf; omega).trans g)⟩
lemma of_dry (h : b.Dry S t x) : b.Swift n S t x :=
  let ⟨d,hd⟩ := h
  ⟨d, hd.mono fun _ => Nat.le_add_left _ _⟩
lemma pair {v : ι→T s} (h : b.Swift n S t x) (g : b.Swift n S s v) :
    b.Swift n S (p t s) fun i => (x i,v i) :=
  let ⟨d,hd⟩ := h
  let ⟨l,hl⟩ := g
  ⟨d+l, (hd.weaken (Dom.of_le fun i => surf_deg (S i) (n i) (by omega))).pair
    (hl.weaken (Dom.of_le fun i => surf_deg (S i) (n i) (by omega)))⟩
lemma bind {v : ι→T s} (h : b.Swift n S t x) (g : (b.extend t x).Swift n S s v) :
    b.Swift n S s v :=
  let ⟨d,hd⟩ := h
  let ⟨l,hl⟩ := g
  ⟨d+l, caseM (hd.weaken (Dom.of_le fun i => surf_deg (S i) (n i) (by omega)))
    (hl.weaken (Dom.of_le fun i => surf_deg (S i) (n i) (by omega)))⟩
end Swift

def tailVol (n : ℕ) : ℕ := (barge n).vol

structure Cruise (b : Bench m ι) (n S N : ι→ℕ) : Prop where
  dims : b.Neaps S n
  port : ∀ i, Ports (n i)
  rootP : b.Dry S sc fun i => root (receipt (n i))
  ac : ∀ i, tailVol (n i)=N i
  sizeL : b.Nick N

lemma signP (ret : Bool) (h : ∀ i,0<n i) (g : b.Dry S sc fun i => root (n i)) :
    b.Dry S sc fun i => pr ret (n i) := by
  cases ret
  · exact g
  · exact g.inv fun i => (root_primitive _ (h i)).ne_zero (Nat.ne_of_gt (h i))

lemma table_scale {x y : ι→Line} {cl} (h : b.Nick N)
    (hx : b.Moves (fun _ => 0) (a sc) fun i => Tape.tab (N i) (x i))
    (hy : b.Moves (fun _ => 0) (a (c cl)) fun i => Tape.tab (N i) (y i)) :
    b.Moves N (a (c cl)) fun i => Tape.tab (N i) fun j => x i j*y i j := by
  have F := Instant.scan b N
  refine arrayNow h _ ((Moves.pick (t:=sc) (n:=fun i : During N => N i.i)
    (k:=During.j) (fun i j => x i.i j) (hx.transfer F) (chop h).close During.hj).mul
    (Moves.pick (t:=c cl) (n:=fun i : During N => N i.i) (k:=During.j) (fun i j => y i.i j)
      (hy.transfer F) (chop h).close During.hj))

namespace Cruise
variable {cl : Paint} {x y : ι→Line}

lemma transfer {S n N : κ→ℕ} (h : q.Cruise n S N) {f} (g : b.Instant q f) :
    b.Cruise (fun i => n (f i)) (fun i => S (f i)) (fun i => N (f i)) :=
  ⟨h.dims.transfer g,fun _ => h.port _,h.rootP.transfer g,fun _ => h.ac _,h.sizeL.transfer g⟩

lemma volume_ge (h : b.Cruise n S N) (i) : 2*n i ≤ N i :=
  h.ac i ▸ (barge_spec _ (h.dims.pos i)).lower
lemma volume_lt (h : b.Cruise n S N) (i) : N i < 4*n i :=
  h.ac i ▸ (barge_spec _ (h.dims.pos i)).upper
lemma volume_pos (h : b.Cruise n S N) (i) : 0<N i := by
  have hh := h.volume_ge i; have hk := h.dims.pos i; omega

lemma dom (h : b.Cruise n S N) : Dom n N :=
  ⟨4,fun i => by have := h.volume_lt i; omega⟩

lemma flood (h : b.Cruise n S N) (r : Bool)
    (hx : b.Moves (fun _ => 0) (a (c cl)) fun i => Tape.tab (N i) (x i)) :
    b.Swift n S (a (c cl)) fun i => Tape.tab (N i) (freq (N i) (pr r (N i)) (x i)) := by
  let z (i) := pr r (N i)
  have H (i) : (barge (n i)).vol=N i := h.ac i
  have hu := signP r h.volume_pos ((h.dims.mediumP h.port h.rootP).congr fun i =>
    congrArg root (H i))
  obtain ⟨d,hd⟩ := h.dims.streamP h.port h.rootP (z:=z) (x:=x) hu
    (fun i => (H i).symm ▸ show IsPrimitiveRoot (z i) (N i) from primitive_pr _ (h.volume_pos i) r)
    (hx.congr fun i => congrArg (fun u => Tape.tab u (x i)) (H i).symm)
  refine ⟨d,?_⟩
  refine (hd.weaken (Dom.of_le fun i => ?_)).congr fun i => ?_
  · unfold surf; omega
  · rw [H]

lemma flood' (h : b.Cruise n S N) (r : Bool) (hx : b.Swift n S (a (c cl)) fun i =>
    Tape.tab (N i) (x i)) :
    b.Swift n S (a (c cl)) fun i => Tape.tab (N i) (freq (N i) (pr r (N i)) (x i)) := by
  let V (i : ι) : T (a (c cl)) := Tape.tab (N i) (x i)
  exact hx.bind ((h.transfer (Instant.extend b V)).flood r (x:=x) (cherry b V (t:=a (c cl))))

lemma posts (h : b.Cruise n S N) (r : Bool) :
    b.Swift n S (a sc) fun i => tablePow (pr r (2*n i)) (S i) := by
  let z (i) : T sc := pr r (2*n i)
  have hh : b.Swift n S sc z :=
    Swift.of_dry (signP r (fun i => by have := h.dims.pos i; omega)
      (h.dims.etaP h.port h.rootP))
  have F := Instant.extend b z (t:=sc)
  exact hh.bind (Swift.of_moves (pylon (h.dims.tidal.transfer F)
    (g:=h.dims.stackPow) (cherry b z (t:=sc))) ⟨4,fun i => by
    dsimp only [id]
    have hh : 2^S i ≤ 4*n i := h.dims.stack_eq i ▸ stack_pow (n i) (h.dims.pos i); omega⟩)

lemma pearl (h : b.Cruise n S N) (r : Bool)
    (hp : b.Moves (fun _ => 0) (a sc) fun i => tablePow (pr r (2*n i)) (S i))
    {k} (hk : b.Nick k) :
    b.Moves (fun _ => 0) sc fun i => epschirp (pr r (2*n i)) (k i) :=
  square_pow h.dims.stackPow hp ((Nick.wc 2).mul h.dims.num)
    (fun i => ⟨by have := h.dims.pos i; omega,h.dims.stack_eq i ▸ (stack_above (n i)).le⟩)
    (fun i => (primitive_pr (2*n i) (by have := h.dims.pos i; omega) r).pow_eq_one) hk

-- two prep arrays
lemma risen (h : b.Cruise n S N) (r : Bool)
    (hp : b.Moves (fun _ => 0) (a sc) fun i => tablePow (pr r (2*n i)) (S i))
    (hx : b.Moves (fun _ => 0) (a (c cl)) fun i => Tape.tab (n i) (x i)) :
    b.Swift n S (a (c cl)) fun i => Tape.tab (N i) (chirp_seed (n i) (pr r (2*n i)) (x i)) := by
  have F := Instant.scan b N
  have hh := h.transfer F
  have hj := chop h.sizeL
  have H := (hh.pearl r (hp.transfer F) hj).mul (pick_all (t:=c cl)
    (n:=fun i : During N => n i.i) (fun (i : During N) j => x i.i j) (hx.transfer F) hj)
  refine Swift.of_moves (arrayNow h.sizeL _ (H.congr fun i => ?_)) h.dom
  simp only [chirp_seed,mul_ite]; congr 1
  exact mul_zero _

lemma fallen (h : b.Cruise n S N) (r : Bool)
    (hp : b.Moves (fun _ => 0) (a sc) fun i => tablePow (pr r (2*n i)) (S i)) :
    b.Swift n S (a sc) fun i => Tape.tab (N i) (fall (n i) (N i) (pr r (2*n i))) := by
  let z i := pr r (2*n i)
  have F := Instant.scan b N
  have hh := h.transfer F
  have hj := chop h.sizeL
  have hg := hh.sizeL.sub hj
  have hk := (((hj.cmp hh.dims.num).branch hg hj)).congr
    (y:=fun i => legdist (n i.i) (N i.i) i.j) (fun i => by
    by_cases e : i.j < n i.i <;> simp [legdist,e])
  refine Swift.of_moves (arrayNow h.sizeL _ ((hh.pearl r (hp.transfer F) hk).inv fun i => ?_)) h.dom
  have Hu : 0<2*n i.i := by have := h.dims.pos i.i; omega
  exact pow_ne_zero _ ((primitive_pr _ Hu r).ne_zero (Nat.ne_of_gt Hu))

lemma pyramid (h : b.Cruise n S N) (r : Bool)
    (hp : b.Moves (fun _ => 0) (a sc) fun i => tablePow (pr r (2*n i)) (S i))
    (hx : b.Moves (fun _ => 0) (a (c cl)) fun i => Tape.tab (n i) (x i)) :
    b.Swift n S (a (c cl)) fun i =>
      Tape.tab (N i) (fetchC (N i) (pr false (N i))
        (fall (n i) (N i) (pr r (2*n i)))
        (chirp_seed (n i) (pr r (2*n i)) (x i))) := by
  let z i := pr r (2*n i)
  let A i := freq (N i) (pr false (N i)) (fall (n i) (N i) (z i))
  let B i := freq (N i) (pr false (N i)) (chirp_seed (n i) (z i) (x i))
  let V (i) : T (p (a sc) (a (c cl))) := (Tape.tab (N i) (A i),Tape.tab (N i) (B i))
  have H := (h.flood' false (h.fallen r hp)).pair (h.flood' false (h.risen r hp hx))
  have F := Instant.extend b V
  have hk := cherry b V (W:=fun _ => 0)
  exact h.flood' true (x:=fun i => pointC (N i) (pr false (N i))
        (fall (n i) (N i) (z i)) (chirp_seed (n i) (z i) (x i)))
    (H.bind (Swift.of_moves (table_scale (h.sizeL.transfer F) (x:=A) (y:=B) hk.fst hk.snd) h.dom))

lemma singing (h : b.Cruise n S N) (r : Bool)
    (hp : b.Moves (fun _ => 0) (a sc) fun i => tablePow (pr r (2*n i)) (S i))
    (hx : b.Moves (fun _ => 0) (a (c cl)) fun i => Tape.tab (n i) (x i)) :
    b.Swift n S (a (c cl)) fun i =>
      Tape.tab (n i) (freq (n i) (pr r (n i)) (x i)) := by
  let z i := pr r (2*n i)
  let B i := fetchC (N i) (pr false (N i)) (fall (n i) (N i) (z i))
    (chirp_seed (n i) (z i) (x i))
  have H := Swift.pair (h.pyramid r hp hx) (Swift.of_moves h.sizeL.numeralM h.dom)
  let V (i : ι) : T (p (a (c cl)) sc) := (Tape.tab (N i) (B i),(N i:ℂ))
  have F := Instant.extend b V
  have G := Instant.scan (b.extend _ V) n
  have hh := h.transfer (G.next F)
  have hk := Moves.transfer (cherry b V (W:=fun _ => 0)) G
  have hj := h.dims.num.transfer F
  have HL := chop hj
  have HS := Moves.pick (n:=fun i : During n => N i.i) (k:=During.j) (t:=c cl)
    (fun i => B i.i) hk.fst HL.close (fun i => by
      have hh := h.volume_ge i.i; have hk := i.hj; omega)
  have hd := (hh.pearl r (hp.transfer (G.next F)) HL).mul
    ((hk.snd.inv fun i => Nat.cast_ne_zero.mpr (Nat.ne_of_gt (h.volume_pos i.i))).mul HS)
  exact H.bind (Swift.of_moves (arrayNow hj _ (hd.congr fun i =>
    chirps _ _ (h.dims.pos i.i) (h.volume_ge i.i) r _ _ i.hj)) (Dom.self n))

lemma deliver (h : b.Cruise n S N) (r : Bool)
    (hx : b.Moves (fun _ => 0) (a (c cl)) fun i => Tape.tab (n i) (x i)) :
    b.Swift n S (a (c cl)) fun i =>
      Tape.tab (n i) (freq (n i) (pr r (n i)) (x i)) := by
  let V i := tablePow (pr r (2*n i)) (S i)
  have F := Instant.extend b V (t:=a sc)
  exact (h.posts r).bind ((h.transfer F).singing r (cherry b V (t:=a sc)) (hx.transfer F))

end Cruise

lemma Neaps.swift (h : b.Neaps S n) (g : ∀ i,Ports (n i))
    (hz : b.Dry S sc fun i => root (receipt (n i))) (r : Bool)
    {x : ι→Line} {cl} (hx : b.Moves (fun _ => 0) (a (c cl)) fun i =>
      Tape.tab (n i) (x i)) :
    b.Swift n S (a (c cl)) fun i =>
      Tape.tab (n i) (freq (n i) (pr r (n i)) (x i)) := by
  let N i := tailVol (n i)
  have F := Instant.extend b N (t:=w)
  have hh : (b.extend w N).Cruise n S N :=
    ⟨h.transfer F,g,hz.transfer F,fun i => rfl,⟨cherry b N (t:=w),h.bargeL.volume⟩⟩
  exact (Swift.of_dry h.bargeL.volL.dry).bind (hh.deliver r (hx.transfer F))

end Bench
end
end PowerSaving.RAM

end OAI
end
end

section
section
namespace OAI

/- All-length including direct initial. -/
namespace PowerSaving.RAM
open Ty Selection Spectral Finset
noncomputable section
namespace Bench
variable {ι : Type U} {κ : Type V} {m : Bool} {b : Bench m ι} {q : Bench m κ}
  {s t : Ty} {n N k : ι→ℕ} {ret : Bool}

lemma Dry.linearPow (h : b.Grain N k) (g : Small N k) {z : ι→ℂ} (hz : b.Dry N sc z) :
    b.Dry N sc fun i => z i^k i := by
  let V (i : ι) (j : ℕ) : T sc := z i^j
  have F := Instant.climbs b k V (t:=sc)
  refine cycleG h g V (one.congr fun i => (pow_zero _).symm)
    (((Dry.token b k N V (t:=sc)).mul (hz.transfer F)).congr fun i => (pow_succ _ _).symm)

-- polynomial direct branch, N^d
lemma Dry.dire (h : b.Nick N)
    {x : ι→Line} {cl} (hx : b.Dry N (a (c cl)) fun i => Tape.tab (N i) (x i))
    {z : ι→ℂ} (hz : b.Dry N sc z) :
    b.Dry N (a (c cl)) fun i => Tape.tab (N i) (freq (N i) (z i) (x i)) := by
  let D := b.scan N
  have H := Small.self N
  have F := Instant.scan b N
  let K (i : During N) := N i.i
  let V (i : During N) (j : ℕ) : T (c cl) :=
    ∑ k ∈ range j, z i.i^(i.j*k)*x i.i k
  have hk : D.Grain K K := (h.transfer F).grain _
  have G := Instant.climbs D K V (t:=c cl)
  have hj := ((chop h).grain K).transfer G
  have hp := strideG hk V
  have hA : Small (fun i : During K => K i.i) fun i => i.i.j*i.j :=
    (((Small.self K).pow 2).reindex _).mono fun i => by
      rw [pow_two]
      exact Nat.mul_le_mul i.i.hj.le i.hj.le
  have ht := (linearPow (hj.mul hp) hA (hz.transfer (G.next F))).mul
    (Dry.pick (t:=c cl) (x:=fun (i : During K) j => x i.i.i j)
      (n:=fun i : During K => N i.i.i) (k:=During.j)
      (hx.transfer (G.next F)) hp.dry During.hj)
  exact arrayG (h.grain N) H _ (cycleG hk (Small.self K) V (by
    simp only [V,range_zero,sum_empty]; exact PolyCan.zero)
    (Dry.congr (b:=D.climbs K _ V) (S:=fun (i : During K) => K i.i) (t:=c cl)
      (PolyCan.add (Dry.token D K K V (t:=c cl)) ht) fun i => (sum_range_succ ..).symm))

def fairwind (d n : ℕ) := surf d n (stackN n) +
  (if Ports n then 0 else (n+2)^d)

lemma fairwind_deg {c d : ℕ} (n : ℕ) (h : c≤d) : fairwind c n≤fairwind d n := by
  unfold fairwind
  refine add_le_add (surf_deg _ _ h) ?_
  split
  · exact le_rfl
  · exact Small.pow_mono_degree n h
lemma fairwind_left (n d : ℕ) : n + (stackN n+2)^d ≤ fairwind d n := by unfold fairwind surf; omega
lemma fairwind_n (n d : ℕ) : n≤fairwind d n := (Nat.le_add_right _ _).trans (fairwind_left n d)

def Breezy (b : Bench m ι) (n : ι→ℕ) (t : Ty) (x : ι→T t) : Prop :=
  ∃ d : ℕ,b.Moves (fun i => fairwind d (n i)) t x

namespace Breezy
variable {x y : ι→T t}
lemma of_moves {W} (h : b.Moves W t x) (g : Dom n W) : b.Breezy n t x :=
  ⟨0,h.weaken ((Dom.of_le fun i => fairwind_n (n i) 0).trans g)⟩
lemma pair {v : ι→T s} (h : b.Breezy n t x) (g : b.Breezy n s v) :
    b.Breezy n (p t s) fun i => (x i,v i) :=
  let ⟨d,hd⟩ := h
  let ⟨l,hl⟩ := g
  ⟨d+l, (hd.weaken (Dom.of_le fun i => fairwind_deg (n i) (by omega))).pair
    (hl.weaken (Dom.of_le fun i => fairwind_deg (n i) (by omega)))⟩
lemma bind {v : ι→T s} (h : b.Breezy n t x) (g : (b.extend t x).Breezy n s v) :
    b.Breezy n s v :=
  let ⟨d,hd⟩ := h
  let ⟨l,hl⟩ := g
  ⟨d+l, caseM (hd.weaken (Dom.of_le fun i => fairwind_deg (n i) (by omega)))
    (hl.weaken (Dom.of_le fun i => fairwind_deg (n i) (by omega)))⟩
lemma flagtest {f : ι→ℕ} (h : b.Breezy n w f)
    (g : (b.along (Subtype.val (p:=fun i => f i = 0))).Breezy (fun i => n i.val) t fun i => x i.val)
    (j : (b.along (Subtype.val (p:=fun i => f i ≠ 0))).Breezy (fun i => n i.val) t fun i => x i.val) :
    b.Breezy n t x := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨l,hl⟩ := g
  obtain ⟨k,hk⟩ := j
  let s := d+l+k
  refine ⟨s,Can.testz (W:=fun i => fairwind s (n i)) (n:=f) ?_ ?_ ?_⟩
  · exact Can.mono hd (fun i => fairwind_deg _ (by unfold s; omega))
  · exact Can.mono hl (fun i => fairwind_deg _ (by unfold s; omega))
  · exact Can.mono hk (fun i => fairwind_deg _ (by unfold s; omega))
end Breezy

lemma Neaps.course (h : b.Neaps (fun i => stackN (n i)) n)
    (hz : b.Moves (fun _ => 0) sc fun i => root (receipt (n i)))
    (r : Bool) {x : ι→Line} {cl} (hx : b.Moves (fun _ => 0) (a (c cl)) fun i =>
      Tape.tab (n i) (x i)) :
    b.Breezy n (a (c cl)) fun i => Tape.tab (n i) (freq (n i) (pr r (n i)) (x i)) := by
  let f (i : ι) := if Ports (n i) then 0 else 1
  have HH : b.Breezy n w f := by
    obtain ⟨d,hd⟩ := h.portG.dry
    exact ⟨d,hd.mono fun i => (Nat.le_add_left _ _).trans (fairwind_left _ d)⟩
  refine Breezy.flagtest HH ?_ ?_
  · let P i := f i=0
    have F := Instant.along b (Subtype.val (p:=P))
    have hp : ∀ i : Subtype P, Ports (n i.val) := fun i => by
      by_contra k; have hi : f i.val=0 := i.property; simp [f,k] at hi
    obtain ⟨d,hd⟩ := (h.transfer F).swift hp ((hz.transfer F).dunes _) r (hx.transfer F)
    exact ⟨d,hd.weaken (Dom.of_le fun i => Nat.le_add_right _ _)⟩
  · let P i := f i≠0
    have F := Instant.along b (Subtype.val (p:=P))
    have hp : ∀ i : Subtype P, ¬ Ports (n i.val) := fun i g => i.property (by simp [f,g])
    let H := h.transfer F
    have ht := signP r H.pos ((hz.transfer F).dunes (fun i => n i.val) |>.congr
      (y:=fun i : Subtype P => root (n i.val)) fun i => by rw [receipt,ite_eq_right (hp i)])
    obtain ⟨d,hd⟩ := Dry.dire H.num ((hx.transfer F).dunes _) ht
    exact ⟨d,Can.mono hd (fun i => by unfold fairwind; rw [ite_eq_right (hp i)]; exact Nat.le_add_left _ _)⟩

lemma Nick.landOrder (h : b.Nick N) (g : ∀ i, 0<N i) :
    b.Breezy N w fun i => receipt (N i) :=
  let ⟨d,hd⟩ := h.planOrder g
  ⟨d, hd.weaken (Dom.of_le fun i => fairwind_left (N i) d)⟩
lemma Nick.land (h : b.Nick N) (g : ∀ i, 0<N i)
    (hz : b.Moves (fun _ => 0) sc fun i => root (receipt (N i)))
    (r : Bool) {x : ι→Line} {cl} (hx : b.Moves (fun _ => 0) (a (c cl)) fun i =>
      Tape.tab (N i) (x i)) :
    b.Breezy N (a (c cl)) fun i => Tape.tab (N i) (freq (N i) (pr r (N i)) (x i)) := by
  obtain ⟨hu,hk⟩ := h.stackH g
  have H := Instant.extend b (fun i => stackN (N i)) (t:=w)
  exact (Breezy.of_moves hu (Dom.self N)).bind (hk.course (hz.transfer H) r (hx.transfer H))
lemma Nick.land' (h : b.Nick N) (g : ∀ i, 0<N i)
    (hz : b.Moves (fun _ => 0) sc fun i => root (receipt (N i)))
    (r : Bool) {x : ι→Line} {cl} (hx : b.Breezy N (a (c cl)) fun i =>
      Tape.tab (N i) (x i)) :
    b.Breezy N (a (c cl)) fun i => Tape.tab (N i) (freq (N i) (pr r (N i)) (x i)) := by
  let V (i : ι) : T (a (c cl)) := Tape.tab (N i) (x i)
  have F := Instant.extend b V (t:=a (c cl))
  exact hx.bind ((h.transfer F).land g (hz.transfer F) r (x:=x) (cherry b V (t:=a (c cl))))
end Bench
end
end PowerSaving.RAM

end OAI
end
end

section
section
namespace OAI

/- All-length bilinear convolution. -/
namespace PowerSaving
open RAM Ty Selection Spectral Finset
noncomputable section

namespace RAM.Bench
variable {ι : Type U} {κ : Type V} {b : Bench true ι} {n N : ι→ℕ}

lemma crossT (h : b.Nick N) {x y : ι→Line}
    (hx : b.Moves (fun _ => 0) (a (c Paint.left)) fun i => Tape.tab (N i) (x i))
    (hy : b.Moves (fun _ => 0) (a (c Paint.right)) fun i => Tape.tab (N i) (y i)) :
    b.Moves N convOutKind fun i => Tape.tab (N i) fun j => x i j*y i j := by
  have F := Instant.scan b N
  refine arrayNow h _ (Can.cross
    (Moves.pick (t:=c Paint.left) (n:=fun i : During N => N i.i)
      (k:=During.j) (fun i j => x i.i j) (hx.transfer F) (chop h).close During.hj)
    (Moves.pick (t:=c Paint.right) (n:=fun i : During N => N i.i) (k:=During.j) (fun i j => y i.i j)
      (hy.transfer F) (chop h).close During.hj))

def stretch (n : ℕ) := 2*n-1

lemma stretch_pos {n : ℕ} (h : 0<n) : 0 < stretch n := by unfold stretch; omega

lemma fusing (h : b.Nick n) (g : ∀ i, 0<n i) {x y : ι→Line}
    (hx : b.Moves (fun _ => 0) (a (c Paint.left)) fun i => Tape.tab (n i) (x i))
    (hy : b.Moves (fun _ => 0) (a (c Paint.right)) fun i => Tape.tab (n i) (y i))
    (hz : b.Moves (fun _ => 0) sc fun i => root (receipt (stretch (n i)))) :
    b.Breezy (fun i => stretch (n i)) convOutKind fun i => Tape.tab (stretch (n i))
      (cyclic (stretch (n i)) (padline (n i) (y i)) (padline (n i) (x i))) := by
  let N i := stretch (n i)
  let U i := padline (n i) (x i)
  let V i := padline (n i) (y i)
  let X i := freq (N i) (pr false (N i)) (U i)
  let Y i := freq (N i) (pr false (N i)) (V i)
  have H : b.Nick N := ((Nick.wc 2).mul h).sub (Nick.wc 1)
  have he : ∀ i,0<N i := fun i => stretch_pos (g i)
  have Hp := H.land' he hz false (Breezy.of_moves (padM h H hx) (Dom.self N))
  have Hq := H.land' he hz false (Breezy.of_moves (padM h H hy) (Dom.self N))
  let f (i : ι) : T (p (a (c Paint.left)) (a (c Paint.right))) :=
    (Tape.tab (N i) (X i),Tape.tab (N i) (Y i))
  have F := Instant.extend b f
  have Hb := cherry b f (W:=fun _ => 0)
  let A i := pointC (N i) (pr false (N i)) (U i) (V i)
  let B i := freq (N i) (pr true (N i)) (A i)
  have ha := H.land' he hz true (x:=A)
    ((Hp.pair Hq).bind (Breezy.of_moves (crossT (H.transfer F) (x:=X) (y:=Y) Hb.fst Hb.snd)
      (Dom.self N)))
  have hb := ha.pair (Breezy.of_moves H.numeralM (Dom.self N))
  let gg (i : ι) : T (p convOutKind sc) := (Tape.tab (N i) (B i),(N i:ℂ))
  have G := Instant.extend b gg
  have HH := H.transfer G
  have J := Instant.scan (b.extend _ gg) N
  have hj := Moves.transfer (cherry b gg (W:=fun _ => 0)) J
  have h1 := Moves.pick (t:=c Paint.both) (n:=fun i : During N => N i.i)
    (k:=During.j) (fun i => B i.i) hj.fst (chop HH).close During.hj
  have h2 := hj.snd.inv fun i => Nat.cast_ne_zero.mpr (Nat.ne_of_gt (he i.i))
  exact hb.bind (Breezy.of_moves (arrayNow HH _ ((h2.mul h1).congr (fun i =>
    freq_pad_row (n i.i) _ _ _ i.hj))) (Dom.self N))
end RAM.Bench

end
end PowerSaving

end OAI
end
end

section
section
namespace OAI

/- Static allowance to programs. -/
namespace PowerSaving
open RAM Ty Selection Spectral Slant
noncomputable section

namespace RAM.Bench
variable {ι : Type U} {κ : Type*} {m : Bool} {b : Bench m ι}
  {n : ι→ℕ} {t : Ty}

lemma fairwind_small (N : ι→ℕ) (hn : ∀ i,0<N i) (d : ℕ) :
    Small N fun i => fairwind d (N i) := by
  have H := Small.self N
  have hX i := barge_spec (N i) (hn i)
  have h4 := (Small.const _ 4).mul H
  have hu := h4.mono (fun (i : ι) => stack_le (N i) (hn i))
  have hk : Small N fun i => harvestN (N i) :=
    (((Small.const _ 16).mul (hu.add (Small.const _ 4))).pow 2)
  have hh := ((Small.const _ 8).mul hk).mono
    (fun i => Nat.lt_two_pow_self.le.trans (orderE_small (N i)))
  have hi := ((((Small.const _ 20000000).mul ((hh.add (Small.const _ 1)).pow 2)).add
    (Small.const _ 7))).mono (fun i => score_le (orderE (N i)))
  have hp : Small N fun i => hills (barge (N i)).l :=
    (hu.add (Small.const _ 1)).mono fun i => (hills_le _).trans
      (Nat.add_le_add_right (hX i).count _)
  have hj := (hi.add (Small.const _ 1)).mul
    ((h4.mono fun i => (hX i).upper.le).mul hp)
  have hl := H.add hj |>.add ((hu.add (Small.const _ 2)).pow d)
  exact hl.add (((H.add (Small.const _ 2)).pow d).mono fun i => by split <;> omega)

-- package extracted charges
abbrev Sizes := {n : ℕ // 0<n}
abbrev entry : Sizes→ℕ := Subtype.val

structure Ration where
  d : ℕ
  c : ℕ
  p : ℕ
def calorie (a : Ration) (n : ℕ) := a.c*(fairwind a.d n+1)

lemma Breezy.ration {x : ι→T t} (h : b.Breezy n t x) :
    ∃ (s : Prog m b.tray t) (a : Ration), ∀ i,
      (run s (b.env i)).OK (x i) (calorie a (n i)) ((b.size i+2)^a.p) := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨s,c,p,hc⟩ := Can.unfold_bound hd
  exact ⟨s,⟨d,c,p⟩,hc⟩

def lunch (a b : Ration) (N : ℕ→ℕ) (n : ℕ) :=
  calorie a (N n)+1+calorie b (N n)

lemma storehouse (N : ℕ→ℕ) (h : ∀ n,0<n → 0<N n) (g : Small entry (fun i => N (entry i)))
    (a b : Ration) : ∃ c : ℕ, ∀ n : ℕ, 0<n →
    let cap := (n+2)^c
    lunch a b N n + 10*(n+2) ≤ cap ∧ (n+2)^a.p ≤ cap ∧ (n+2)^b.p ≤ cap ∧
    receipt (N n) ≤ cap := by
  let M i := N (entry i)
  have H (a : Ration) : Small entry (fun i => calorie a (M i)) :=
    (Small.const _ a.c).mul (((fairwind_small M (fun i => h _ i.property) a.d).trans g).add
      (Small.const _ 1))
  have hu := (Small.self entry).add (Small.const _ 2)
  have hh := (Small.const _ 10).mul hu
  have hp := ((Small.const _ 8).mul (g.pow 3)).mono
    (fun i => (receipt_bound _ (h _ i.property)).2.le)
  have ht := ((((H a).add (Small.const _ 1)).add (H b)).add hh)
  obtain ⟨c,hc⟩ := (((ht.max (hu.pow a.p)).max (hu.pow b.p)).max hp)
  refine ⟨c,fun n hn => ?_⟩
  specialize hc (⟨n,hn⟩:Sizes)
  have hx :
      max (max (max (lunch a b N n + 10*(n+2)) ((n+2)^a.p)) ((n+2)^b.p)) (receipt (N n)) ≤
        (n+2)^c := hc
  have h1 := max_le_iff.mp hx
  have h2 := max_le_iff.mp h1.1
  have h3 := max_le_iff.mp h2.1
  exact ⟨h3.1,h3.2,h2.2,h1.2⟩

-- order environments
def onlyLength : Bench false Sizes := ⟨entry,w,entry⟩
lemma onlyLength_num : onlyLength.Nick entry := ⟨Can.id,Small.self _⟩

lemma orders2 : ∃ (s : Prog false w w) (a : Ration), ∀ n,0<n →
    (run s n).OK (receipt (stretch n)) (calorie a (stretch n)) ((n+2)^a.p) := by
  have H : onlyLength.Nick fun i => stretch (entry i) :=
    ((Nick.wc 2).mul onlyLength_num).sub (Nick.wc 1)
  obtain ⟨s,a,ha⟩ := (H.landOrder (fun i => stretch_pos i.property)).ration
  exact ⟨s,a,fun i hi => ha ⟨i,hi⟩⟩

def towerBoth : Bench true (Sizes×Line×Line) :=
  ⟨fun i => entry i.1,convInKind,fun i =>
    (entry i.1, root (receipt (stretch (entry i.1))),Tape.tab (entry i.1) i.2.1,
      Tape.tab (entry i.1) i.2.2)⟩

lemma executeBoth : ∃ (s : Prog true convInKind convOutKind) (a : Ration),
    ∀ (n : ℕ),0<n → ∀ x y : Vec n,
    (run s (n, root (receipt (stretch n)), (⟨n,x⟩ : Tape ℂ),(⟨n,y⟩ : Tape ℂ))).OK
      (⟨stretch n, conv n x y⟩ : Tape ℂ) (calorie a (stretch n)) ((n+2)^a.p) := by
  let K := towerBoth
  have ht : K.Moves (fun _ => 0) convInKind K.env := envNow K
  let n (i : Sizes × Line×Line) := entry i.1
  have hk : K.Nick n := ⟨ht.fst,Small.self _⟩
  have H := fusing hk (fun i => i.1.property) (x:=fun i => i.2.1) (y:=fun i => i.2.2)
    ht.snd.snd.fst ht.snd.snd.snd ht.snd.fst
  obtain ⟨s,a,ha⟩ := H.ration
  refine ⟨s,a,fun n hn x y => ?_⟩
  specialize ha ((⟨n,hn⟩:Sizes),extendLine x,extendLine y)
  change (run s (n,root (receipt (stretch n)),
    (⟨n,front n (extendLine x)⟩:Tape ℂ),(⟨n,front n (extendLine y)⟩:Tape ℂ))).OK
    (⟨2*n-1,front (2*n-1)
      (cyclic (2*n-1) (padline n (extendLine y)) (padline n (extendLine x)))⟩ : Tape ℂ) _ _ at ha
  rw [cyclic_pad_front,front_exact,front_exact] at ha
  exact ha

theorem flagshipBoth : ∃ order solve a b,
    ConvProgram order solve (lunch a b stretch) ∧
    ∀ n, 0<n → (run order n).val = receipt (stretch n) := by
  obtain ⟨o,a,ho⟩ := orders2
  obtain ⟨s,b,hs⟩ := executeBoth
  obtain ⟨c,hc⟩ := storehouse stretch (fun _ h => stretch_pos h)
    (((Small.const _ 2).mul (Small.self entry)).sub (Q:=fun _ => 1)) a b
  refine ⟨o,s,a,b,⟨c,fun n hn => ?_⟩,fun n hn => (ho n hn).result⟩
  obtain ⟨hu,hA,hB,hR⟩ := hc n hn
  have H := ho n hn
  have HH := receipt_bound _ (stretch_pos hn)
  have he := H.result
  refine ⟨hu,H.bound.trans hA,H.valid,he.symm ▸ HH.1,he.symm ▸ ?_,he.symm ▸ hR,fun x y => ?_⟩
  · exact HH.2.trans_le (by unfold stretch; omega)
  dsimp only
  rw [he]
  have hj := hs n hn x y
  exact ⟨hj.valid,hj.bound.trans hB,add_le_add (add_le_add_left H.time 1) hj.time,hj.result⟩

end RAM.Bench
end
end PowerSaving

end OAI
end
end

section
section
namespace OAI

/- asymptotic analysis, one n for both length functions -/
namespace PowerSaving
open RAM Bench Selection Slant Filter Asymptotics Real
noncomputable section

namespace Skies

abbrev Tm (n : ℕ) : ℝ := log (n:ℝ)
abbrev Qm (n : ℕ) : ℝ := log (Tm n)

lemma Ttop : Tendsto Tm atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
lemma Qtop : Tendsto Qm atTop atTop := Real.tendsto_log_atTop.comp Ttop
lemma log2_min : 2/3 ≤ log (2:ℝ) := by
  have hh := le_log_one_add_of_nonneg (show (0:ℝ)≤1 by norm_num)
  norm_num at *
  exact hh

-- n is problem size, N allowed between n and 2n
lemma stack_lim (n N : ℕ) (hn : 0<n) (h : n≤N) (hk : N ≤ 2*n) (ht : 1≤Tm n) :
    (stackN N:ℝ) ≤ 10 * Tm n := by
  let k := Nat.log 2 (2*N)
  have H : 2^k ≤ 2*N := Nat.pow_log_le_self _ (by omega)
  have H0 : 2^k ≤ 4*n := by omega
  have he : 0<(n:ℝ) := by exact_mod_cast hn
  have HH := log_le_log (by positivity : 0<(2:ℝ)^k)
    (show (2:ℝ)^k ≤ 4*n by exact_mod_cast H0)
  rw [log_pow,log_mul (by norm_num) he.ne'] at HH
  have H4 := log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)
  change (((k+1:ℕ):ℝ)) ≤ _
  push_cast
  unfold Tm at *
  nlinarith [log2_min,show 0≤(k:ℝ) by positivity]

lemma order_pow_lim (n N : ℕ) (hn : 0<n) (h : n≤N) (hk : N ≤ 2*n) (ht : 1 ≤ Tm n) :
    (2:ℝ)^orderE N ≤ 10^6*Tm n^2 := by
  have hh : (2:ℝ)^orderE N ≤ 8*harvestN N := by exact_mod_cast orderE_small N
  refine hh.trans ?_
  unfold harvestN silo; push_cast
  have hg := stack_lim n N hn h hk ht
  calc
    _ ≤ 8*(16*(14*Tm n))^2 := by gcongr; linarith
    _ ≤ _ := by nlinarith [sq_nonneg (Tm n)]

lemma order_lim (n N : ℕ) (hn : 0<n) (h : n≤N) (hk : N ≤ 2*n) (ht : 1 ≤ Tm n) (hu : 1 ≤ Qm n) :
    (orderE N:ℝ) ≤ 3*10^6 * Qm n := by
  have H := log_le_log (by positivity : 0<(2:ℝ)^orderE N) (order_pow_lim n N hn h hk ht)
  have he : 0<Tm n := by linarith
  rw [log_pow,log_mul (by norm_num) (by positivity),log_pow,log_pow] at H
  have H4 := log_le_sub_one_of_pos (show 0 < (10:ℝ) by norm_num)
  unfold Qm at *
  have h0 : 0 ≤ (orderE N:ℝ) := by positivity
  push_cast at H
  nlinarith [log2_min]

lemma score_lim (n N : ℕ) (hn : 0<n) (h : n≤N) (hk : N ≤ 2*n) (ht : 1 ≤ Tm n) (hu : 1 ≤ Qm n) :
    (score (orderE N):ℝ)+1 ≤ 10^32*Qm n^2 := by
  have H := order_lim n N hn h hk ht hu
  have hk : (score (orderE N):ℝ) ≤ 20000000*((orderE N:ℝ)+1)^2+7 := by
    exact_mod_cast score_le (orderE N)
  calc
    _ ≤ (20000000*((orderE N:ℝ)+1)^2+7)+1 := by gcongr
    _ ≤ (20000000*(4*10^6*Qm n)^2+7)+1 := by gcongr; linarith
    _ ≤ _ := by nlinarith

lemma hills_lim (n N : ℕ) (hn : 0<n) (h : n≤N) (hk : N ≤ 2*n) (ht : 1 ≤ Tm n) :
    (hills (barge N).l:ℝ) ≤ 100*Tm n^alpha := by
  have he : 0<Tm n := by linarith
  have H := stack_lim n N hn h hk ht
  have G : ((barge N).l:ℝ) ≤ stackN N := by
    exact_mod_cast (barge_spec N (lt_of_lt_of_le hn h)).count
  have hg := alpha_pos
  refine (hills_real _).trans ?_
  calc
    _ ≤ 2*(11*Tm n)^alpha := by gcongr; linarith
    _ = 2*(11^alpha*Tm n^alpha) := by rw [mul_rpow (by norm_num) he.le]
    _ ≤ 2*(11^(1:ℝ)*Tm n^alpha) := by gcongr <;> first | exact alpha_lt.le | norm_num
    _ ≤ _ := by
      rw [rpow_one]
      have hTT : 0 < Tm n^alpha := by positivity
      linarith

def flight (n : ℕ) := (n:ℝ)*(Tm n)^alpha*Qm n^2

lemma leg_lim (n N : ℕ) (hn : 0<n) (h : n≤N) (hk : N ≤ 2*n) (ht : 1 ≤ Tm n) (hu : 1 ≤ Qm n) :
    (leg N:ℝ) ≤ 10^40*flight n := by
  have hg : (barge N).vol ≤ 8*n := by
    have hh := (barge_spec N (by omega)).upper
    omega
  have hh : ((barge N).vol:ℝ) ≤ 8*n := by exact_mod_cast hg
  have hT : 0 < Tm n := by linarith
  unfold leg; push_cast
  calc
    _ ≤ (10^32 * Qm n^2)*((8*n)*(100*Tm n^alpha)) :=
      mul_le_mul (score_lim n N hn h hk ht hu)
        (mul_le_mul hh (hills_lim n N hn h hk ht) (by positivity) (by positivity))
        (by positivity) (by positivity)
    _ = 8*100*10^32*flight n := by unfold flight; ring
    _ ≤ _ := by
      have hh : 0 ≤ flight n := by unfold flight; positivity
      gcongr; norm_num

lemma flight_big (n : ℕ) (ht : 1 ≤ Tm n) (hu : 1 ≤ Qm n) :
    (n:ℝ) ≤ flight n := by
  have H := Real.one_le_rpow ht alpha_pos.le
  unfold flight
  calc
    (n:ℝ) = n*1*1 := by ring
    _ ≤ _ := by gcongr; nlinarith

-- little o fournishes eventual caps.
lemma dwarf {v : ℕ→ℝ} (h : Tendsto v atTop atTop) (d : ℕ) {p c : ℝ} (hp : 0<p) (hc : 0 < c) :
    ∀ᶠ n in atTop, log (v n)^d ≤ c*v n^p := by
  have H := (isLittleO_log_rpow_rpow_atTop (d:ℝ) hp).comp_tendsto h
  have hg := H.def hc
  filter_upwards [hg,h.eventually_ge_atTop 1] with n hn he
  have he' : 0<v n := by linarith
  change ‖log (v n)^(d:ℝ)‖ ≤ c*‖v n^p‖ at hn
  rw [rpow_natCast,Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg he) _),
    Real.norm_of_nonneg (by positivity)] at hn
  exact hn

variable {N : ℕ→ℕ}
-- initial branch disappears
lemma docks_ev (h : ∀ n:ℕ,n ≤ N n ∧ N n ≤ 2*n) :
    ∀ᶠ n in atTop, Ports (N n) := by
  have H := dwarf (v:=fun n => (n:ℝ)) tendsto_natCast_atTop_atTop 2
    (c:=1/10^6) (p:=1) (by norm_num) (by norm_num)
  filter_upwards [H,eventually_gt_atTop 0,Ttop.eventually_ge_atTop 1] with n hh hn ht
  rw [rpow_one] at hh
  have hh' : (Tm n)^2 ≤ 1/10^6*n := hh
  have hh1 := order_pow_lim n (N n) hn (h n).1 (h n).2 ht
  have hh2 : (2:ℝ)^(orderE (N n)) ≤ n := by linarith
  exact (show 2^orderE (N n) ≤ n by exact_mod_cast hh2).trans (h n).1

lemma polylog_ev (h : ∀ n:ℕ,n ≤ N n ∧ N n ≤ 2*n) (d : ℕ) :
    ∀ᶠ n in atTop, ((stackN (N n):ℝ)+2)^d ≤ n := by
  have h0 : 0< (12:ℝ)^d := by positivity
  have H := dwarf (v:=fun n => (n:ℝ)) tendsto_natCast_atTop_atTop d
    (c:=((12:ℝ)^d)⁻¹) (p:=1) (by norm_num) (by positivity)
  filter_upwards [H,eventually_gt_atTop 0,Ttop.eventually_ge_atTop 1] with n hh hn ht
  rw [rpow_one] at hh
  have hh' : (Tm n)^d ≤ ((12:ℝ)^d)⁻¹*n := hh
  have hh1 := stack_lim n (N n) hn (h n).1 (h n).2 ht
  calc
    _ ≤ (12*Tm n)^d := by gcongr; linarith
    _ ≤ _ := by
      rw [mul_pow]
      calc
        _ ≤ _ := mul_le_mul_of_nonneg_left hh' h0.le
        _ = _ := by rw [← mul_assoc,mul_inv_cancel₀ h0.ne',one_mul]

lemma wind_ev (h : ∀ n:ℕ,n ≤ N n ∧ N n ≤ 2*n) (d : ℕ) :
    ∀ᶠ n in atTop,(fairwind d (N n):ℝ)+1 ≤ 10^41*flight n := by
  filter_upwards [docks_ev h,polylog_ev h d,eventually_gt_atTop 0,Ttop.eventually_ge_atTop 1,
    Qtop.eventually_ge_atTop 1] with n hh hk hn ht hu
  unfold fairwind Bench.surf
  rw [ite_eq_left hh,Nat.add_zero]
  push_cast
  have hp := leg_lim n (N n) hn (h n).1 (h n).2 ht hu
  have he := flight_big n ht hu
  have he' : 1≤(n:ℝ) := by exact_mod_cast hn
  have hx : (N n:ℝ) ≤ 2*n := by exact_mod_cast (h n).2
  linarith

lemma lunch_big (a b : Ration) (h : ∀ n:ℕ,n ≤ N n ∧ N n ≤ 2*n) :
    (fun n : ℕ => (lunch a b N n:ℝ)) =O[atTop] flight := by
  let W := lunch a b N
  refine isBigO_iff.mpr ⟨(a.c:ℝ)*10^41+1+(b.c:ℝ)*10^41,?_⟩
  filter_upwards [wind_ev h a.d,wind_ev h b.d,eventually_gt_atTop 0,Ttop.eventually_ge_atTop 1,
    Qtop.eventually_ge_atTop 1] with n hh hk hn ht hu
  have he := flight_big n ht hu
  have h1 : 1≤(n:ℝ) := by exact_mod_cast hn
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by linarith)]
  unfold lunch calorie
  push_cast; simp only [add_mul,one_mul,mul_assoc]
  gcongr
  exact h1.trans he

end Skies
end
end PowerSaving

end OAI
end
end

section
section
namespace OAI

/-! Bounds on integer registers and array offsets. Allocation is charged as work. -/
namespace PowerSaving.RAM
open Ty

variable {α β : Type*} {l n : ℕ} {P : α → Prop}

variable {m : Bool} {s t : Ty} {r : Port}

end PowerSaving.RAM

end OAI
end
end

section
section
namespace OAI

/-!
Exact uniform Fourier transforms and convolution.

The construction formalizes the exact arithmetic algorithms of
*An explicit power saving for the exact discrete Fourier transform* (OpenAI).
The finite phase network originates in the complex construction of
*Integer multiplication below n log n*.

`transform_main` and `convolution_main` give fixed finite RAM programs, including
preparation and index work, polynomial storage bounds, and a canonical root whose
order is computed from the input length. Each includes the paper exponent, decimal
power saving, and little-o bound. The `_order` variants also specify the root order.

The implementation uses a smaller concrete tensor network (32 binary coordinates
per factor, 4060 triples, and a `2^50` role envelope) with a stronger saving that
implies the stated paper constants. The general rational-algebra extraction,
symbolic certificate search, circuit printer, and bounded-printer uniformization
from the synthesis appendix are outside this formalization.
-/
namespace PowerSaving
open RAM Bench Selection Filter Asymptotics Real
noncomputable section
namespace Skies

lemma multiplier_range : 1 < paperMultiplier ∧ paperMultiplier < paperM := by
  norm_num [paperMultiplier,paperM,paperDelta,paperW]

lemma theta_lt : theta < 1 := by
  have h := multiplier_range
  have hg : 0<log paperM := Real.log_pos (lt_trans h.1 h.2)
  rw [theta,div_lt_iff₀ hg,one_mul]
  exact Real.log_lt_log (by linarith) h.2

lemma alpha_theta : alpha < theta := by
  let d : ℝ := 2/(10:ℝ)^11
  have hp : 0<d := by dsimp [d] <;> norm_num
  have hm : 2 ≤ paperM := by norm_num [paperM]
  have hx : 0<paperMultiplier := lt_trans zero_lt_one multiplier_range.1
  have hu : 0<paperM := by linarith
  have h2 := (Real.log_le_log (by norm_num : 0 < (2:ℝ)) hm)
  have he := log2_min
  have hh : 0<log paperM := by linarith
  have hk := Real.log_le_sub_one_of_pos (show 0<paperM/paperMultiplier by positivity)
  rw [log_div hu.ne' hx.ne'] at hk
  have H : paperM/paperMultiplier-1 < d*(2/3) := by
    norm_num [d,paperM,paperMultiplier,paperW,paperDelta]
  rw [theta,lt_div_iff₀ hh]
  change (1-d)*log paperM < log paperMultiplier
  have H' := mul_le_mul_of_nonneg_left (he.trans h2) hp.le
  have hy := hk.trans_lt (lt_of_lt_of_le H H')
  rw [sub_mul,one_mul]
  linarith only [hy]

lemma decimal_range : alpha < decimalExponent ∧ decimalExponent < 1 := by
  norm_num [decimalExponent,alpha]

def speed (v : ℝ) (n : ℕ) := (n:ℝ)*(Tm n)^v

lemma flight_little {v : ℝ} (h : alpha < v) :
    flight =o[atTop] speed v := by
  rw [isLittleO_iff]
  intro c hc
  filter_upwards [Ttop.eventually_ge_atTop 1,dwarf Ttop 2
    (p:=v-alpha) (sub_pos.mpr h) hc] with n hn hh
  have he : 0<Tm n := by linarith
  change ‖(n:ℝ)*Tm n^alpha*Qm n^2‖ ≤ c*‖(n:ℝ)*Tm n^v‖
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ ((n:ℝ)*Tm n^alpha)*(c*Tm n^(v-alpha)) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = c*((n:ℝ)*(Tm n^alpha*Tm n^(v-alpha))) := by ring
    _ = _ := by rw [← rpow_add he, show alpha + (v-alpha)=v by ring] -- a+(v-a)

lemma speed_little {u v : ℝ} (h : u < v) :
    speed u =o[atTop] speed v := by
  rw [isLittleO_iff]
  intro c hc
  filter_upwards [Ttop.eventually_ge_atTop 1,dwarf Ttop 0
    (p:=v-u) (sub_pos.mpr h) hc] with n hn hh
  have he : 0<Tm n := by linarith
  change ‖(n:ℝ)*Tm n^u‖ ≤ c*‖(n:ℝ)*Tm n^v‖
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  have hh' : 1 ≤ c * Tm n^(v-u) := by simpa only [pow_zero] using hh
  calc
    _ = ((n:ℝ)*Tm n^u)*1 := by ring
    _ ≤ ((n:ℝ)*Tm n^u)*(c*Tm n^(v-u)) := mul_le_mul_of_nonneg_left hh' (by positivity)
    _ = c*((n:ℝ)*(Tm n^u*Tm n^(v-u))) := by ring
    _ = _ := by rw [← rpow_add he, show u+(v-u)=v by ring]

theorem decimal_little : decimalTime =o[atTop] nlogn := by
  have H := speed_little decimal_range.2
  have h : speed 1 = nlogn := funext fun n => by rw [speed,Real.rpow_one]; rfl
  rw [h] at H; exact H

lemma speed_paper : speed theta =O[atTop] paperTime := by
  rw [isBigO_iff]
  refine ⟨1,?_⟩
  filter_upwards [Ttop.eventually_ge_atTop 1,Qtop.eventually_ge_atTop 1] with n hn hh
  have he : 0<Tm n := by linarith
  have he' : 0<Qm n := by linarith
  change ‖(n:ℝ)*Tm n^theta‖ ≤ 1*‖(n:ℝ)*Tm n^theta*Qm n^(4-theta)‖
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),one_mul]
  have hb := Real.one_le_rpow hh (show 0 ≤ 4-theta by linarith [theta_lt])
  exact le_mul_of_one_le_right (by positivity) hb

lemma time_bound {N} (h : ∀ n:ℕ,n ≤ N n ∧ N n ≤ 2*n) (a b : Ration) :
    TimeBounds (lunch a b N) := by
  have H := lunch_big a b h
  have hp := H.trans_isLittleO (flight_little alpha_theta)
  have hd := H.trans_isLittleO (flight_little decimal_range.1)
  have ht : (fun n => (lunch a b N n:ℝ)) =O[atTop] decimalTime := hd.isBigO
  exact ⟨hp.isBigO.trans speed_paper,ht,ht.trans_isLittleO decimal_little⟩

end Skies

/-! Main results. Provide formula for the order besides the existential specification. -/

theorem convolution_main_order : ∃ order solve W,
    ConvProgram order solve W ∧ TimeBounds W ∧
    ∀ n, 0<n → (run order n).val = receipt (2*n-1) ∧ (run order n).val < 8*(2*n-1)^3 := by
  obtain ⟨o,s,a,b,hp,ho⟩ := flagshipBoth
  have h (n : ℕ) : n ≤ stretch n ∧ stretch n ≤ 2*n := by unfold stretch; omega
  exact ⟨o,s,lunch a b stretch,hp,Skies.time_bound h a b,fun n hn =>
    ⟨ho n hn,(ho n hn).symm ▸ (receipt_bound _ (stretch_pos hn)).2⟩⟩

theorem convolution_main_oai : ConvGoal :=
  let ⟨o,s,W,h,g,_⟩ := convolution_main_order
  ⟨o,s,W,h,g⟩

end
end PowerSaving

end OAI
end
end

theorem solution : type_of% @OAI.PowerSaving.convolution_main_oai := @OAI.PowerSaving.convolution_main_oai
