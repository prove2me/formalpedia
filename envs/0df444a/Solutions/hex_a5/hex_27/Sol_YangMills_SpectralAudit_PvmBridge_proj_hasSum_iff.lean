-- Prove2me | solution 1 for YangMills.SpectralAudit.PvmBridge.proj_hasSum_iff
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-18T08:06:27.954853+00:00
-- url     : https://prove2.me/submissions/aae06c87-d8a4-4083-8dda-cf8848eb64d1

import Definitions.hex_6f.hex_4d.Def_SpectralPVM_Defs
import Definitions.hex_68.hex_51.Def_Spectral_PVM_Basic
import Mathlib.Analysis.InnerProductSpace.Subspace

open Function Filter Topology
open scoped BigOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Ordered convergence of a pairwise-orthogonal series in a Hilbert space is
unconditional convergence.  Thus `HasSum`, rather than just convergence along
`Finset.range`, is automatic here. -/
private theorem hasSum_of_pairwise_orthogonal_of_tendsto_nat [CompleteSpace H]
    (f : ℕ → H) (a : H)
    (horth : Pairwise fun m n => inner ℂ (f m) (f n) = 0)
    (hlim : Tendsto (fun n => ∑ i ∈ Finset.range n, f i) atTop (nhds a)) :
    HasSum f a := by
  let V : ℕ → Submodule ℂ H := fun n => Submodule.span ℂ {f n}
  let g : ∀ n, V n := fun n => ⟨f n, Submodule.subset_span (Set.mem_singleton (f n))⟩
  have hVpair : Pairwise ((· ⟂ ·) on V) := by
    intro m n hmn
    change V m ⟂ V n
    rw [show V m = Submodule.span ℂ {f m} from rfl,
      show V n = Submodule.span ℂ {f n} from rfl, Submodule.isOrtho_span]
    intro u hu v hv
    rw [Set.mem_singleton_iff] at hu hv
    subst u
    subst v
    exact horth hmn
  let hV : OrthogonalFamily ℂ (fun n => V n) (fun n => (V n).subtypeₗᵢ) :=
    OrthogonalFamily.of_pairwise hVpair
  have hsq_lim : Tendsto (fun n => ∑ i ∈ Finset.range n, ‖g i‖ ^ 2)
      atTop (nhds (‖a‖ ^ 2)) := by
    have hnorm := hlim.norm.pow 2
    convert hnorm using 1
    ext n
    exact (hV.norm_sum g (Finset.range n)).symm
  have hsq_has : HasSum (fun i => ‖g i‖ ^ 2) (‖a‖ ^ 2) :=
    (hasSum_iff_tendsto_nat_of_nonneg (fun i => sq_nonneg ‖g i‖) _).2 hsq_lim
  have hg : Summable (fun i => (V i).subtypeₗᵢ (g i)) :=
    (hV.summable_iff_norm_sq_summable g).2 hsq_has.summable
  have hf : Summable f := by
    change Summable (fun i => f i) at hg
    exact hg
  exact (hf.hasSum_iff_tendsto_nat).2 hlim


/-- Images of one vector under projections of disjoint measurable sets are
orthogonal.  Only measurable-set PVM laws are used. -/
private theorem proj_inner_disjoint [CompleteSpace H] (pvm : PVM H)
    {S T : Set ℝ} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hdisj : Disjoint S T) (x : H) :
    inner ℂ (pvm.proj S x) (pvm.proj T x) = 0 := by
  have hself := (pvm.isOrthogonalProjection S hS).1
  calc
    inner ℂ (pvm.proj S x) (pvm.proj T x) =
        inner ℂ x ((pvm.proj S * pvm.proj T) x) := by
      rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_right,
        hself.adjoint_eq]
    _ = inner ℂ x (pvm.proj (S ∩ T) x) := by rw [pvm.inter S T hS hT]
    _ = 0 := by
      rw [Set.disjoint_iff_inter_eq_empty.mp hdisj, pvm.empty,
        zero_apply, inner_zero_right]

/-- Upstream's strong countable additivity is literally equivalent to the
unconditional `HasSum` formulation, on measurable pairwise-disjoint families. -/
theorem solution [CompleteSpace H] (pvm : PVM H)
    (S : ℕ → Set ℝ) (hmeas : ∀ i, MeasurableSet (S i))
    (hpair : Pairwise (Disjoint on S)) (x : H) :
    HasSum (fun i => pvm.proj (S i) x) (pvm.proj (⋃ i, S i) x) ↔
      Tendsto (fun n => ∑ i ∈ Finset.range n, pvm.proj (S i) x)
        atTop (nhds (pvm.proj (⋃ i, S i) x)) := by
  constructor
  · exact HasSum.tendsto_sum_nat
  · intro hlim
    apply hasSum_of_pairwise_orthogonal_of_tendsto_nat _ _ _ hlim
    intro i j hij
    exact proj_inner_disjoint pvm (hmeas i) (hmeas j) (hpair hij) x

/-- The forward upgrade used by a measurable-set adapter. -/
private theorem proj_hasSum [CompleteSpace H] (pvm : PVM H)
    (S : ℕ → Set ℝ) (hmeas : ∀ i, MeasurableSet (S i))
    (hpair : Pairwise (Disjoint on S)) (x : H) :
    HasSum (fun i => pvm.proj (S i) x) (pvm.proj (⋃ i, S i) x) :=
  (solution pvm S hmeas hpair x).2
    (pvm.countably_additive S hmeas hpair x)


variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The pairwise-disjointness predicates in the two declarations are definitionally equal. -/
private theorem pairwise_disjoint_on_iff (u : ℕ → Set ℝ) :
    Pairwise (Disjoint on u) ↔ ∀ m n, m ≠ n → Disjoint (u m) (u n) := Iff.rfl

/-- No new summability assumption is needed for a total projection map whose
other all-set Boolean and self-adjointness laws are already available. -/
private theorem hasSum_of_all_set_inter_adjoint [CompleteSpace H]
    (E : Set ℝ → H →L[ℂ] H) (hEmpty : E ∅ = 0)
    (hInter : ∀ s t, E (s ∩ t) = (E s).comp (E t))
    (hAdjoint : ∀ s x y, inner ℂ (E s x) y = inner ℂ x (E s y))
    (u : ℕ → Set ℝ) (hpair : ∀ m n, m ≠ n → Disjoint (u m) (u n)) (x : H)
    (hlim : Tendsto (fun n => ∑ i ∈ Finset.range n, E (u i) x)
      atTop (nhds (E (⋃ i, u i) x))) :
    HasSum (fun i => E (u i) x) (E (⋃ i, u i) x) := by
  apply hasSum_of_pairwise_orthogonal_of_tendsto_nat _ _ _ hlim
  intro m n hmn
  calc
    inner ℂ (E (u m) x) (E (u n) x) = inner ℂ x (E (u m) (E (u n) x)) :=
      hAdjoint (u m) x (E (u n) x)
    _ = inner ℂ x (E (u m ∩ u n) x) := by rw [hInter, ContinuousLinearMap.comp_apply]
    _ = 0 := by
      rw [Set.disjoint_iff_inter_eq_empty.mp (hpair m n hmn), hEmpty,
        zero_apply, inner_zero_right]

/-- Conversely, the retained `Data` field implies upstream's ordered limit verbatim. -/
private theorem data_iUnion_tendsto (D : YangMills.SpectralAudit.PVM.Data H)
    (u : ℕ → Set ℝ) (hpair : ∀ m n, m ≠ n → Disjoint (u m) (u n)) (x : H) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, D.E (u i) x)
      atTop (nhds (D.E (⋃ i, u i) x)) :=
  (D.E_iUnion_strong u hpair x).tendsto_sum_nat

