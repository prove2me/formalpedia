-- Prove2me | solution 1 for Problem97.convexHull_line_inter_eq_segment_of_extreme_pair
-- status  : ACCEPTED   (prove)
-- author  : @mysticflounder
-- created : 2026-09-08T06:06:38.073844+00:00
-- url     : https://prove2.me/submissions/df6b07fb-a2f5-4044-a805-7d796a574d89

/- Generated Prove2Me solution by exact Stage 2 source transformations.
   Target command: Erdos9796Proof.P97.ConvexCyclicOrder.Construct:12718:16824. -/
import Definitions.hex_77.hex_4c.Def_Erdos9796Counting_Adapter
import Definitions.hex_12.hex_ab.Def_Erdos9796Counting_Foundation
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Independent
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Data.Finset.Sort
import Theorems.hex_de.hex_33.Thm_Problem97_notMem_convexHull_diff_convexHull_of_notMem

section Erdos9796CountingFragment_Erdos9796Proof_P97_ConvexCyclicOrder_Construct

open Problem97

/- Fragment from Erdos9796Proof.P97.ConvexCyclicOrder.Construct; source SHA-256 57dc74b4cc61e00d4333c450728c8f4df96124ae963c47fc084dbfa1f368bf19 -/



/-!
# ConvexCyclicOrder Step 2 — polar-sort construction (partial)

Constructive content toward `Problem97.exists_isCcwConvexPolygon_of_convexIndep`
(Step 2 of the ConvexCyclicOrder construction lane used by the CGN bridge).

Strategy (locked in `docs/97-convex-cyclic-order-step2-spec.md`): enumerate `A`
by angular order around an interior point `c` of `convexHull A`, using the
in-tree `Problem97.arcAngle c · : ℝ² → Real.Angle` and Mathlib's
`Real.Angle.instCircularOrder`, cutting the circular order open at an anchor.

This file currently lands the independent sub-lemmas and the geometric
injectivity sub-lemma:

* `exists_center_interior_convexHull_of_convexIndep_noncoll` (spec §3.1) — an
  interior point of `convexHull A` exists, from `¬ Collinear ⇒ affineSpan = ⊤`.
* `three_le_card_of_convexIndep_noncoll` (spec §3.6) — `¬ Collinear ⇒ 3 ≤ A.card`.
* `arcAngle_injective_of_center_interior` (spec §3.2) — for an interior center
  `c`, `arcAngle c ·` is injective on a convex-independent `A`. Distinct points
  on a common ray from `c` would force the nearer one to be an interior point of
  the hull, contradicting convex independence.

Supporting lemmas proved en route to §3.2:

* `notMem_extremePoints_of_mem_interior` — an interior point of any set in `ℝ²`
  is never an extreme point (midpoint-of-a-ball argument).
* `notMem_convexHull_diff_convexHull_of_notMem` — a Carathéodory/Hahn-Banach
  "descent": `a ∉ convexHull (A \ {a}) ⇒ a ∉ convexHull (convexHull A \ {a})`.
* `mem_extremePoints_of_convexIndep` — convex-independent points are extreme
  points of the hull.
* `notMem_interior_of_convexIndep` — convex-independent points are not interior
  to the hull.

It also lands the cut-open enumeration:

* `cutKey` (spec §3.3) — the cut-open linear key on `Real.Angle`, taken as
  `-Real.Angle.toReal` (anchor at `0`, i.e. the `+x` direction). It is globally
  injective because `toReal` is, which is all the *enumeration* lemma needs. The
  key is **negated** so that increasing `cutKey ∘ arcAngle c` walks the boundary
  *clockwise* in the standard orientation: a direct integer-coordinate check
  (recorded in `cutKey`'s docstring) shows this is the chirality
  `IsCcwConvexPolygon` requires (`(∡ ·)·.sign = 1`), whereas the
  counter-clockwise walk gives sign `-1`. This makes the enumeration directly
  consumable by the §3.5 geometric heart.
* `exists_cut_sorted_enumeration_of_convexIndep` (spec §3.4) — sort `A` by the
  cut-open key into `φ : Fin A.card → ℝ²`, strictly monotone in the key. Pure
  bookkeeping over `Finset.orderEmbOfFin` of the key-image, using §3.2 for
  injectivity of the key on `A`.

The remaining sub-lemma — §3.5, the geometric heart (cyclic angular order ⇒
CCW), and the final assembly — are **not** in this file yet; see
`docs/97-convex-cyclic-order-step2-spec.md` §3.5 and the risk register.
-/

open scoped EuclideanGeometry Real



/-! ### §3.6 — cardinality lower bound -/



/-! ### §3.1 — interior point of the convex hull -/





/-! ### Supporting helper — interior points are not extreme

An interior point of any set in `ℝ²` cannot be an extreme point: it is the
midpoint of two distinct nearby points of the set (obtained from a ball inside
the interior), so it is a non-trivial convex combination, contradicting the
extreme-point definition. -/



/-! ### §3.2 — `arcAngle` injective on `A` for an interior center

If `c` is interior to `convexHull A`, two distinct convex-independent points of
`A` cannot share a ray from `c`: the nearer one would be a strictly interior
point of the hull, contradicting convex independence. We package this through a
sequence of standard convexity facts: a Hahn-Banach "descent" lemma, the
extreme-point characterization of the hull, and the interior/extreme
incompatibility above. The injectivity statement lives on `Real.Angle` (not
`.toReal`), as required by the cut-open enumeration in §3.4. -/



/-- Convex-independent points of `A` are extreme points of `convexHull A`. This
is the extreme-point characterization
`Convex.mem_extremePoints_iff_mem_diff_convexHull_diff` applied to the convex set
`convexHull A`, with the descent lemma bridging the convex-hull-diff condition
from `A \ {a}` to `(convexHull A) \ {a}`. -/
theorem Problem97.mem_extremePoints_of_convexIndep {A : Finset ℝ²}
    (hA : Problem97.ConvexIndep A) {a : ℝ²} (ha : a ∈ A) :
    a ∈ Set.extremePoints ℝ (convexHull ℝ (A : Set ℝ²)) := by
  rw [Convex.mem_extremePoints_iff_mem_diff_convexHull_diff (convex_convexHull _ _)]
  refine ⟨subset_convexHull _ _ (by exact_mod_cast ha), ?_⟩
  exact notMem_convexHull_diff_convexHull_of_notMem ha (hA a (by exact_mod_cast ha))


theorem solution {A : Finset ℝ²} {c : ℝ²}
    {n : ℕ} {phi : Fin n → ℝ²} (hA : Problem97.ConvexIndep A)
    (hphi_inj : Function.Injective phi) (hphi_image : Finset.univ.image phi = A)
    {i k : Fin n} (hik : i < k) :
    convexHull ℝ (A : Set ℝ²) ∩ line[ℝ, phi i, phi k] = segment ℝ (phi i) (phi k) := by
  classical
  -- The center is retained in the API to match the documented radial-chord stack.
  have _ : c = c := rfl
  let K : Set ℝ² := convexHull ℝ (A : Set ℝ²)
  have ha : phi i ∈ A := by
    rw [← hphi_image]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hb : phi k ∈ A := by
    rw [← hphi_image]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
  have haK : phi i ∈ K := by
    exact subset_convexHull _ _ (by exact_mod_cast ha)
  have hbK : phi k ∈ K := by
    exact subset_convexHull _ _ (by exact_mod_cast hb)
  have hab : phi i ≠ phi k := by
    intro h
    exact (ne_of_lt hik) (hphi_inj h)
  ext z
  constructor
  · intro hz
    rcases hz with ⟨hzK, hzL⟩
    by_cases hseg : z ∈ segment ℝ (phi i) (phi k)
    · exact hseg
    · have hcol : Collinear ℝ ({phi i, z, phi k} : Set ℝ²) := by
        rw [collinear_iff_exists_forall_eq_smul_vadd]
        refine ⟨phi i, phi k - phi i, ?_⟩
        intro p hp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl | rfl
        · exact ⟨0, by simp⟩
        · have hzLine : ∃ r : ℝ, AffineMap.lineMap (phi i) (phi k) r = p := by
            simpa using
              (mem_affineSpan_pair_iff_exists_lineMap_eq (k := ℝ) (p := p) (p₁ := phi i)
                (p₂ := phi k)).mp hzL
          rcases hzLine with ⟨r, rfl⟩
          refine ⟨r, ?_⟩
          simp [AffineMap.lineMap_apply_module']
        · exact ⟨1, by simp⟩
      rcases hcol.wbtw_or_wbtw_or_wbtw with h1 | h2 | h3
      · exact False.elim (hseg h1.mem_segment)
      · have hbseg : phi k ∈ segment ℝ z (phi i) := h2.mem_segment
        have hzk : z ≠ phi k := by
          intro h
          have hzseg : z ∈ segment ℝ (phi i) (phi k) := by
            rw [h]
            exact right_mem_segment ℝ (phi i) (phi k)
          exact hseg hzseg
        have hka : phi i ≠ phi k := hab
        have hbopen : phi k ∈ openSegment ℝ z (phi i) :=
          mem_openSegment_of_ne_left_right hzk hka hbseg
        have hbext : phi k ∈ Set.extremePoints ℝ K :=
          mem_extremePoints_of_convexIndep hA hb
        have hprop := (mem_extremePoints_iff_left.mp hbext).2
        have : z = phi k := hprop z hzK (phi i) haK hbopen
        exact False.elim (hzk this)
      · have haseg : phi i ∈ segment ℝ (phi k) z := h3.mem_segment
        have haz : phi i ≠ z := by
          intro h
          have hzseg : z ∈ segment ℝ (phi i) (phi k) := by
            rw [h]
            exact left_mem_segment ℝ z (phi k)
          exact hseg hzseg
        have haik : phi k ≠ phi i := hab.symm
        have haopen : phi i ∈ openSegment ℝ (phi k) z :=
          mem_openSegment_of_ne_left_right haik haz.symm haseg
        have haext : phi i ∈ Set.extremePoints ℝ K :=
          mem_extremePoints_of_convexIndep hA ha
        have hprop := (mem_extremePoints_iff_left.mp haext).2
        have : phi k = phi i := hprop (phi k) hbK z hzK haopen
        exact False.elim (hab this.symm)
  · intro hz
    constructor
    · have hsegK : segment ℝ (phi i) (phi k) ⊆ K := by
        exact (convex_convexHull ℝ _).segment_subset haK hbK
      exact hsegK hz
    · rw [segment_eq_image_lineMap] at hz
      rcases hz with ⟨r, hr, rfl⟩
      exact AffineMap.lineMap_mem_affineSpan_pair _ _ _







/-! ### §3.3 / §3.4 — cut-open linear key and the sorted enumeration -/







/-! ### §3.5 sub-lemma A — sign of an arc-angle difference from the clockwise gap

Two arc-angles `a, b : Real.Angle` differ by `b - a = ↑(b.toReal - a.toReal)`, whose
`Real.Angle.sign` is `SignType.sign (Real.sin (b.toReal - a.toReal))`. The cut-open key
`cutKey θ = -θ.toReal` is strictly increasing along the enumeration, so for `i < j` the
`toReal`s are strictly *decreasing*: `θ_j.toReal < θ_i.toReal`, i.e. the clockwise gap
`g := θ_j.toReal - θ_i.toReal` is negative. The sign of `(θ_j - θ_i)` is then governed by
whether the clockwise gap exceeds `π` in magnitude:

* `g ∈ (-π, 0)` (gap `< π`) ⇒ sign `-1`;
* `g ∈ (-2π, -π)` (gap `> π`) ⇒ sign `+1`. -/





/-! ### §3.5 sub-lemma C — a convex-independent triple is not collinear -/

  -- Wbtw z x y, middle x

/-! ### §3.5 sub-lemma B — interior center is "surrounded" by `A`

If `c` is interior to `convexHull A`, no closed half-plane through `c` contains all of `A`:
for every nonzero direction `u`, some `a ∈ A` has `⟪a - c, u⟫ < 0`. Proved by the §3.2
Hahn-Banach idiom in reverse — the closed half-space `{x | ⟪c,u⟫ ≤ ⟪x,u⟫}` is convex and
(if it contained all of `A`) would contain the whole hull, but a ball around the interior
point `c` pokes out of it in the `-u` direction. -/



/-! ### §3.5 sub-lemma D — center-apex chord chirality from the clockwise gap

Packages Bridge 2 (`signedArea2_center_sign_eq_arcAngle_sub_sign`) with sub-lemma A: the
center-apex signed area `signedArea2 c a b` is negative exactly when the clockwise gap
`arcAngle c b - arcAngle c a` is a "short" turn (its `toReal`-representative lies in
`(-π, 0)`), and positive on a "long" turn (`(-2π, -π)`). -/





/-! ### CGN4g radial-chord helper stack -/

end Erdos9796CountingFragment_Erdos9796Proof_P97_ConvexCyclicOrder_Construct
