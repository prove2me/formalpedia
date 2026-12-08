-- Prove2me | solution 1 for PottsCIZeroFree.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @ANON CHIHAYA
-- created : 2026-12-08T10:03:15.199109+00:00
-- url     : https://prove2.me/submissions/7cf15f29-1902-417a-b998-2773b571925c

import Mathlib
import Definitions.hex_7b.hex_7a.Def_mm_transport
import Definitions.hex_dc.hex_43.Def_PottsCIZeroFree_normPinnedPoly
import Definitions.hex_5e.hex_59.Def_PottsCIZeroFree_CouplingIndependent
import Theorems.hex_a0.hex_91.Thm_PottsCIZeroFree_lemma_3_1

/-!
# Lemma 3.2 (positive-activity Potts induction)

Strong induction on the number of free vertices for a fixed graph, proving simultaneously
zero-freeness `(Z)` and the one-vertex response bound `(R)` on the disc `|z - x| < ε`.
`(R)` uses the separator identity at a shell of small transport cost, the exterior logarithms
`s3_ext_log` and Lemma 3.1; `(Z)` uses the color recursion and a half-plane argument.
The block between `BEGIN SEC3 API` and `END SEC3 API` is the shared Section 3 infrastructure.
-/

open Classical

-- BEGIN SEC3 LIB
set_option linter.unusedSectionVars false

namespace PottsCIZeroFree

noncomputable section

variable {V : Type*} [Fintype V]

/-! ## Free balls and shells -/

/-- `B_r(v)`: the free vertices at distance `≤ r` from `v` in the free graph `G^τ`. -/
def s3Ball (G : SimpleGraph V) (Λ : Set V) (v : V) : ℕ → Set V
  | 0 => {v}
  | r + 1 => s3Ball G Λ v r ∪ {w | w ∉ Λ ∧ ∃ u ∈ s3Ball G Λ v r, G.Adj u w}

/-- `S_r(v) = B_r(v) \ B_{r-1}(v)`. -/
def s3Shell (G : SimpleGraph V) (Λ : Set V) (v : V) (r : ℕ) : Set V :=
  s3Ball G Λ v r \ s3Ball G Λ v (r - 1)

theorem s3_mem_ball_zero (G : SimpleGraph V) (Λ : Set V) (v : V) (r : ℕ) :
    v ∈ s3Ball G Λ v r := by
  induction r with
  | zero => exact Set.mem_singleton v
  | succ r ih => exact Or.inl ih

theorem s3_ball_subset_free (G : SimpleGraph V) {Λ : Set V} {v : V} (hv : v ∉ Λ) (r : ℕ) :
    s3Ball G Λ v r ⊆ Λᶜ := by
  induction r with
  | zero => intro w hw; rw [Set.mem_singleton_iff.mp hw]; exact hv
  | succ r ih =>
    rintro w (hw | hw)
    · exact ih hw
    · exact hw.1

theorem s3_ball_mono (G : SimpleGraph V) (Λ : Set V) (v : V) {r r' : ℕ} (h : r ≤ r') :
    s3Ball G Λ v r ⊆ s3Ball G Λ v r' := by
  have hmono : Monotone (s3Ball G Λ v) :=
    monotone_nat_of_le_succ fun n => fun w hw => Or.inl hw
  exact hmono h

/-- No free vertex outside `B_{r+1}(v)` is adjacent to `B_r(v)`. -/
theorem s3_ball_adj (G : SimpleGraph V) (Λ : Set V) (v : V) (r : ℕ) {u w : V}
    (hu : u ∈ s3Ball G Λ v r) (hw : w ∉ Λ) (h : G.Adj u w) : w ∈ s3Ball G Λ v (r + 1) := Or.inr ⟨hw, u, hu, h⟩

theorem s3_ball_card (G : SimpleGraph V) (Δ : ℕ) (hG : MaxDegLE G Δ) (Λ : Set V) (v : V)
    (r : ℕ) : (s3Ball G Λ v r).ncard ≤ (Δ + 1) ^ r := by
  induction r with
  | zero => simp [s3Ball]
  | succ r ih =>
    have hsub : s3Ball G Λ v (r + 1) ⊆
        ⋃ u ∈ (s3Ball G Λ v r).toFinset, insert u (G.neighborSet u) := by
      rintro w (hw | ⟨_, u, hu, hadj⟩)
      · exact Set.mem_biUnion (Set.mem_toFinset.mpr hw) (Set.mem_insert w _)
      · exact Set.mem_biUnion (Set.mem_toFinset.mpr hu) (Set.mem_insert_of_mem _ hadj)
    calc (s3Ball G Λ v (r + 1)).ncard
        ≤ (⋃ u ∈ (s3Ball G Λ v r).toFinset, insert u (G.neighborSet u)).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ ∑ u ∈ (s3Ball G Λ v r).toFinset, (insert u (G.neighborSet u)).ncard :=
          Finset.set_ncard_biUnion_le _ _
      _ ≤ ∑ _u ∈ (s3Ball G Λ v r).toFinset, (Δ + 1) := by
          apply Finset.sum_le_sum
          intro u _
          exact (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right (hG u) 1)
      _ = (s3Ball G Λ v r).ncard * (Δ + 1) := by
          rw [Finset.sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card']
      _ ≤ (Δ + 1) ^ r * (Δ + 1) := Nat.mul_le_mul_right _ ih
      _ = (Δ + 1) ^ (r + 1) := (pow_succ _ _).symm

theorem s3_shell_subset_ball (G : SimpleGraph V) (Λ : Set V) (v : V) (r : ℕ) :
    s3Shell G Λ v r ⊆ s3Ball G Λ v r := Set.sdiff_subset

theorem s3_not_mem_shell (G : SimpleGraph V) (Λ : Set V) (v : V) {r : ℕ} (hr : 1 ≤ r) :
    v ∉ s3Shell G Λ v r := fun h => h.2 (s3_mem_ball_zero G Λ v (r - 1))

theorem s3_shell_disjoint (G : SimpleGraph V) (Λ : Set V) (v : V) {r r' : ℕ} (h : r ≠ r') :
    Disjoint (s3Shell G Λ v r) (s3Shell G Λ v r') := by
  have key : ∀ {r r' : ℕ}, r < r' → Disjoint (s3Shell G Λ v r) (s3Shell G Λ v r') := by
    intro r r' hlt
    refine Set.disjoint_left.mpr fun w hw hw' => hw'.2 ?_
    exact s3_ball_mono G Λ v (by omega : r ≤ r' - 1) hw.1
  rcases lt_or_gt_of_ne h with hlt | hlt
  · exact key hlt
  · exact (key hlt).symm

/-! ## Basic facts on pinned partition functions -/

/-- `pinExp` counts the monochromatic edges of `τ ∪ φ` not inside `Λ`. -/
theorem s3aux_pinExp_eq (G : SimpleGraph V) (A : Set V) {q : ℕ} (τ : V → Fin q)
    (φ : {v // v ∉ A} → Fin q) :
    pinExp G A τ φ = {e : Sym2 V | e ∈ G.edgeSet ∧ (e.map (extend A τ φ)).IsDiag ∧
      ¬ (∀ w ∈ e, w ∈ A)}.ncard := by
  unfold pinExp monoCount pinnedMono
  have hext : ∀ e : Sym2 V, (∀ w ∈ e, w ∈ A) → e.map (extend A τ φ) = e.map τ :=
    fun e he => Sym2.map_congr fun w hw => by simp [extend, he w hw]
  have hsplit : {e : Sym2 V | e ∈ G.edgeSet ∧ (e.map (extend A τ φ)).IsDiag} =
      {e | e ∈ G.edgeSet ∧ (∀ v ∈ e, v ∈ A) ∧ (e.map τ).IsDiag} ∪
      {e | e ∈ G.edgeSet ∧ (e.map (extend A τ φ)).IsDiag ∧ ¬ (∀ w ∈ e, w ∈ A)} := by
    ext e
    simp only [Set.mem_setOf_eq, Set.mem_union]
    constructor
    · rintro ⟨he, hd⟩
      by_cases hA : ∀ w ∈ e, w ∈ A
      · exact Or.inl ⟨he, hA, by rwa [hext e hA] at hd⟩
      · exact Or.inr ⟨he, hd, hA⟩
    · rintro (⟨he, hA, hd⟩ | ⟨he, hd, _⟩)
      · exact ⟨he, by rwa [hext e hA]⟩
      · exact ⟨he, hd⟩
  have hdisj : Disjoint {e : Sym2 V | e ∈ G.edgeSet ∧ (∀ v ∈ e, v ∈ A) ∧ (e.map τ).IsDiag}
      {e | e ∈ G.edgeSet ∧ (e.map (extend A τ φ)).IsDiag ∧ ¬ (∀ w ∈ e, w ∈ A)} :=
    Set.disjoint_left.mpr fun e h1 h2 => h2.2.2 h1.2.1
  rw [hsplit, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
  omega

theorem s3aux_pinExp_congr (G : SimpleGraph V) (Λ : Set V) {q : ℕ} {τ τ' : V → Fin q}
    (h : ∀ w ∈ Λ, τ w = τ' w) (φ : {v // v ∉ Λ} → Fin q) :
    pinExp G Λ τ φ = pinExp G Λ τ' φ := by
  have hext : extend Λ τ φ = extend Λ τ' φ := by
    funext w
    by_cases hw : w ∈ Λ
    · simp [extend, hw, h w hw]
    · simp [extend, hw]
  rw [s3aux_pinExp_eq, s3aux_pinExp_eq, hext]

/-- Sums over `univ` do not depend on the `Fintype` instance. -/
theorem s3aux_sum_inst {α M : Type*} [AddCommMonoid M] (i1 i2 : Fintype α) (f : α → M) :
    @Finset.sum α M _ (@Finset.univ α i1) f = @Finset.sum α M _ (@Finset.univ α i2) f := by
  rw [Subsingleton.elim i1 i2]

theorem s3aux_card_free (A : Set V) [Fintype {u // u ∉ A}] :
    Fintype.card {u // u ∉ A} = (Aᶜ).ncard := by
  rw [Fintype.card_eq_nat_card]; rfl

/-- `Ẑ^τ_G` only reads `τ` on `Λ`. -/
theorem s3_normPinnedPoly_congr (G : SimpleGraph V) (Λ : Set V) {q : ℕ} {τ τ' : V → Fin q}
    (h : ∀ w ∈ Λ, τ w = τ' w) : normPinnedPoly G Λ τ = normPinnedPoly G Λ τ' := by
  unfold normPinnedPoly
  exact Finset.sum_congr rfl fun φ _ => by rw [s3aux_pinExp_congr G Λ h φ]

theorem s3_eval_real (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) (x : ℝ) :
    (normPinnedPoly G Λ τ).eval (x : ℂ) = (normPinnedAt G Λ τ x : ℂ) := by
  unfold normPinnedPoly normPinnedAt
  rw [Polynomial.eval_finsetSum]
  push_cast
  simp

theorem s3_normPinnedAt_nonneg (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ normPinnedAt G Λ τ x :=
  Finset.sum_nonneg fun φ _ => pow_nonneg hx _

theorem s3_normPinnedAt_pos (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (hq : 0 < q)
    (τ : V → Fin q) {x : ℝ} (hx : 0 < x) : 0 < normPinnedAt G Λ τ x := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  exact Finset.sum_pos (fun φ _ => pow_pos hx _) Finset.univ_nonempty

/-- Splitting off the color of `v`. -/
def s3aux_splitEquiv (Λ : Set V) {q : ℕ} {v : V} (hv : v ∉ Λ) :
    ({u // u ∉ Λ} → Fin q) ≃ Fin q × ({u // u ∉ childSet Λ v} → Fin q) where
  toFun φ := (φ ⟨v, hv⟩, fun u => φ ⟨u.1, fun h => u.2 (Set.mem_insert_of_mem _ h)⟩)
  invFun p u := if h : u.1 = v then p.1 else
    p.2 ⟨u.1, fun h' => (Set.mem_insert_iff.mp h').elim h u.2⟩
  left_inv φ := by
    funext u
    by_cases h : u.1 = v
    · simp only [dif_pos h]; congr 1; exact Subtype.ext h.symm
    · simp only [dif_neg h]
  right_inv p := by
    rcases p with ⟨a, ψ⟩
    refine Prod.ext ?_ ?_
    · simp
    · funext u
      have : u.1 ≠ v := fun h => u.2 (by rw [h]; exact Set.mem_insert _ _)
      simp only [dif_neg this]

theorem s3aux_color_exp (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) {v : V}
    (hv : v ∉ Λ) (a : Fin q) (ψ : {u // u ∉ childSet Λ v} → Fin q) :
    pinExp G Λ τ ((s3aux_splitEquiv Λ hv).symm (a, ψ)) =
      boundaryCount G Λ τ v a + pinExp G (childSet Λ v) (childPin τ v a) ψ := by
  set φ := (s3aux_splitEquiv Λ hv).symm (a, ψ) with hφ
  have hσ : extend Λ τ φ = extend (childSet Λ v) (childPin τ v a) ψ := by
    funext u
    by_cases hu : u ∈ Λ
    · have huv : u ≠ v := fun h => hv (h ▸ hu)
      have hu' : u ∈ childSet Λ v := Set.mem_insert_of_mem _ hu
      simp [extend, hu, hu', childPin, Function.update_of_ne huv]
    · by_cases huv : u = v
      · rw [huv]
        have hv' : v ∈ childSet Λ v := Set.mem_insert _ _
        simp [extend, hv, hv', childPin, hφ, s3aux_splitEquiv]
      · have hu' : u ∉ childSet Λ v := fun h => (Set.mem_insert_iff.mp h).elim huv hu
        simp [extend, hu, hu', hφ, s3aux_splitEquiv, huv]
  rw [s3aux_pinExp_eq, s3aux_pinExp_eq, hσ]
  set σ := extend (childSet Λ v) (childPin τ v a) ψ with hσdef
  have hσv : σ v = a := by simp [hσdef, extend, childSet, childPin]
  have hσΛ : ∀ p ∈ Λ, σ p = τ p := fun p hp => by
    have hpv : p ≠ v := fun h => hv (h ▸ hp)
    simp [hσdef, extend, childSet, childPin, hp, Function.update_of_ne hpv]
  have hTb : {e : Sym2 V | e ∈ G.edgeSet ∧ (e.map σ).IsDiag ∧ (∀ w ∈ e, w ∈ childSet Λ v) ∧
      ¬ (∀ w ∈ e, w ∈ Λ)} = (fun p => s(v, p)) '' {p : V | p ∈ Λ ∧ G.Adj v p ∧ τ p = a} := by
    ext e
    constructor
    · rintro ⟨he, hd, hin, hnot⟩
      induction e using Sym2.ind with
      | h x y =>
        rw [SimpleGraph.mem_edgeSet] at he
        rw [Sym2.map_mk, Sym2.mk_isDiag_iff] at hd
        have hx := hin x (Sym2.mem_mk_left x y)
        have hy := hin y (Sym2.mem_mk_right x y)
        by_cases hxΛ : x ∈ Λ
        · have hyΛ : y ∉ Λ := fun hyΛ => hnot fun w hw =>
            (Sym2.mem_iff.mp hw).elim (fun h => h ▸ hxΛ) (fun h => h ▸ hyΛ)
          have hyv : y = v := (Set.mem_insert_iff.mp hy).resolve_right hyΛ
          rw [hyv] at he hd
          refine ⟨x, ⟨hxΛ, he.symm, ?_⟩, ?_⟩
          · rw [← hσΛ x hxΛ, hd, hσv]
          · rw [hyv]; exact Sym2.eq_swap
        · have hxv : x = v := (Set.mem_insert_iff.mp hx).resolve_right hxΛ
          rw [hxv] at he hd
          have hyΛ : y ∈ Λ := (Set.mem_insert_iff.mp hy).resolve_left (G.ne_of_adj he).symm
          refine ⟨y, ⟨hyΛ, he, ?_⟩, ?_⟩
          · rw [← hσΛ y hyΛ, ← hd, hσv]
          · rw [hxv]
    · rintro ⟨p, ⟨hp, hadj, hτ⟩, rfl⟩
      refine ⟨hadj, ?_, ?_, ?_⟩
      · rw [Sym2.map_mk, Sym2.mk_isDiag_iff, hσv, hσΛ p hp, hτ]
      · intro w hw
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ hp
      · intro h
        exact hv (h v (Sym2.mem_mk_left v p))
  have hsplit : {e : Sym2 V | e ∈ G.edgeSet ∧ (e.map σ).IsDiag ∧ ¬ (∀ w ∈ e, w ∈ Λ)} =
      {e | e ∈ G.edgeSet ∧ (e.map σ).IsDiag ∧ (∀ w ∈ e, w ∈ childSet Λ v) ∧
        ¬ (∀ w ∈ e, w ∈ Λ)} ∪
      {e | e ∈ G.edgeSet ∧ (e.map σ).IsDiag ∧ ¬ (∀ w ∈ e, w ∈ childSet Λ v)} := by
    ext e
    simp only [Set.mem_setOf_eq, Set.mem_union]
    constructor
    · rintro ⟨he, hd, hn⟩
      by_cases hc : ∀ w ∈ e, w ∈ childSet Λ v
      · exact Or.inl ⟨he, hd, hc, hn⟩
      · exact Or.inr ⟨he, hd, hc⟩
    · rintro (⟨he, hd, _, hn⟩ | ⟨he, hd, hc⟩)
      · exact ⟨he, hd, hn⟩
      · exact ⟨he, hd, fun h => hc fun w hw => Set.mem_insert_of_mem _ (h w hw)⟩
  have hdisj : Disjoint {e : Sym2 V | e ∈ G.edgeSet ∧ (e.map σ).IsDiag ∧
        (∀ w ∈ e, w ∈ childSet Λ v) ∧ ¬ (∀ w ∈ e, w ∈ Λ)}
      {e | e ∈ G.edgeSet ∧ (e.map σ).IsDiag ∧ ¬ (∀ w ∈ e, w ∈ childSet Λ v)} :=
    Set.disjoint_left.mpr fun e h1 h2 => h2.2.2 h1.2.2.1
  rw [hsplit, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hTb,
    Set.ncard_image_of_injective _ (fun p p' h => Sym2.congr_right.mp h)]
  rfl

/-- Display (8), the color recursion: `Ẑ^τ_G = Σ_a z^{b_v^τ(a)} Ẑ^{τ^{v=a}}_G`. -/
theorem s3_color_rec (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) {v : V}
    (hv : v ∉ Λ) :
    normPinnedPoly G Λ τ =
      ∑ a : Fin q, Polynomial.X ^ boundaryCount G Λ τ v a *
        normPinnedPoly G (childSet Λ v) (childPin τ v a) := by
  unfold normPinnedPoly
  rw [Fintype.sum_equiv (s3aux_splitEquiv Λ hv) _
    (fun p => Polynomial.X ^ pinExp G Λ τ ((s3aux_splitEquiv Λ hv).symm p))
    (fun φ => by simp), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rw [s3aux_color_exp, pow_add]

/-- The free vertex count drops by one in a child. -/
theorem s3_card_child (Λ : Set V) {v : V} (hv : v ∉ Λ) :
    Fintype.card {u // u ∉ childSet Λ v} + 1 = Fintype.card {u // u ∉ Λ} := by
  rw [s3aux_card_free, s3aux_card_free]
  have h : (childSet Λ v)ᶜ = Λᶜ \ {v} := by
    ext u
    simp only [childSet, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_sdiff,
      Set.mem_singleton_iff]
    tauto
  rw [h]
  exact Set.ncard_sdiff_singleton_add_one hv

/-! ## The separator identity (14) -/

/-- The exterior pinning `τ_ξ` on `Λ ∪ B_r(v)`: `ξ` on the shell `S_r(v)`, `τ` elsewhere. -/
def s3ExtPin (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) (v : V) (r : ℕ)
    (ξ : {w // w ∈ s3Shell G Λ v r} → Fin q) : V → Fin q :=
  fun w => if h : w ∈ s3Shell G Λ v r then ξ ⟨w, h⟩ else τ w

/-- The local coloring used by `D_{c,ξ}`: `τ` on `Λ`, `c` at `v`, `φ` on `U`, `ξ` on `S`. -/
def s3LocCol (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) (v : V) (r : ℕ)
    (c : Fin q) (ξ : {w // w ∈ s3Shell G Λ v r} → Fin q)
    (φ : {w // w ∈ s3Ball G Λ v (r - 1) ∧ w ≠ v} → Fin q) : V → Fin q :=
  fun w => if hS : w ∈ s3Shell G Λ v r then ξ ⟨w, hS⟩
    else if hU : w ∈ s3Ball G Λ v (r - 1) ∧ w ≠ v then φ ⟨w, hU⟩
    else if w = v then c else τ w

/-- The exponent of `D_{c,ξ}`: monochromatic edges `e ⊆ Λ ∪ B_r(v)` with `e ⊄ Λ ∪ {v}`. -/
def s3LocExp (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) (v : V) (r : ℕ)
    (c : Fin q) (ξ : {w // w ∈ s3Shell G Λ v r} → Fin q)
    (φ : {w // w ∈ s3Ball G Λ v (r - 1) ∧ w ≠ v} → Fin q) : ℕ :=
  {e : Sym2 V | e ∈ G.edgeSet ∧ (∀ w ∈ e, w ∈ Λ ∪ s3Ball G Λ v r) ∧
      ¬ (∀ w ∈ e, w ∈ insert v Λ) ∧ (e.map (s3LocCol G Λ τ v r c ξ φ)).IsDiag}.ncard

/-- The interior polynomial `D_{c,ξ}` of (14). -/
def s3D (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) (v : V) (r : ℕ) (c : Fin q)
    (ξ : {w // w ∈ s3Shell G Λ v r} → Fin q) : Polynomial ℂ :=
  ∑ φ : {w // w ∈ s3Ball G Λ v (r - 1) ∧ w ≠ v} → Fin q,
    Polynomial.X ^ s3LocExp G Λ τ v r c ξ φ

/-! ### Splitting a child coloring into interior, shell and exterior parts -/

theorem s3aux_shell_free {G : SimpleGraph V} {Λ : Set V} {v : V} (hv : v ∉ Λ) {r : ℕ} {w : V}
    (hw : w ∈ s3Shell G Λ v r) : w ∉ childSet Λ v := by
  intro h
  rcases Set.mem_insert_iff.mp h with h | h
  · rw [h] at hw; exact hw.2 (s3_mem_ball_zero G Λ v (r - 1))
  · exact s3_ball_subset_free G hv r hw.1 h

theorem s3aux_inner_free {G : SimpleGraph V} {Λ : Set V} {v : V} (hv : v ∉ Λ) {r : ℕ} {w : V}
    (hw : w ∈ s3Ball G Λ v (r - 1) ∧ w ≠ v) : w ∉ childSet Λ v := by
  intro h
  rcases Set.mem_insert_iff.mp h with h | h
  · exact hw.2 h
  · exact s3_ball_subset_free G hv (r - 1) hw.1 h

theorem s3aux_ext_free {G : SimpleGraph V} {Λ : Set V} {v : V} {r : ℕ} {w : V}
    (hw : w ∉ Λ ∪ s3Ball G Λ v r) : w ∉ childSet Λ v := by
  intro h
  rcases Set.mem_insert_iff.mp h with h | h
  · rw [h] at hw; exact hw (Or.inr (s3_mem_ball_zero G Λ v r))
  · exact hw (Or.inl h)

theorem s3aux_rest_free {G : SimpleGraph V} {Λ : Set V} {v : V} {r : ℕ} {w : V}
    (hw : w ∉ childSet Λ v) (hS : w ∉ s3Shell G Λ v r)
    (hU : ¬ (w ∈ s3Ball G Λ v (r - 1) ∧ w ≠ v)) : w ∉ Λ ∪ s3Ball G Λ v r := by
  rintro (h | h)
  · exact hw (Set.mem_insert_of_mem _ h)
  · by_cases hm : w ∈ s3Ball G Λ v (r - 1)
    · exact hU ⟨hm, fun h' => hw (by rw [h']; exact Set.mem_insert _ _)⟩
    · exact hS ⟨h, hm⟩

/-- Child colorings `↔` (shell, interior, exterior) colorings. -/
def s3aux_sepEquiv (G : SimpleGraph V) (Λ : Set V) {q : ℕ} {v : V} (hv : v ∉ Λ) (r : ℕ) :
    ({u // u ∉ childSet Λ v} → Fin q) ≃
      ({w // w ∈ s3Shell G Λ v r} → Fin q) ×
        (({w // w ∈ s3Ball G Λ v (r - 1) ∧ w ≠ v} → Fin q) ×
          ({u // u ∉ Λ ∪ s3Ball G Λ v r} → Fin q)) where
  toFun φ := (fun s => φ ⟨s.1, s3aux_shell_free hv s.2⟩,
    fun u => φ ⟨u.1, s3aux_inner_free hv u.2⟩, fun x => φ ⟨x.1, s3aux_ext_free x.2⟩)
  invFun t u := if hS : u.1 ∈ s3Shell G Λ v r then t.1 ⟨u.1, hS⟩
    else if hU : u.1 ∈ s3Ball G Λ v (r - 1) ∧ u.1 ≠ v then t.2.1 ⟨u.1, hU⟩
    else t.2.2 ⟨u.1, s3aux_rest_free u.2 hS hU⟩
  left_inv φ := by
    funext u
    dsimp only
    split_ifs <;> rfl
  right_inv t := by
    rcases t with ⟨ξ, φU, φE⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext s
      simp [s.2]
    · funext u
      have h1 : u.1 ∉ s3Shell G Λ v r := fun h => h.2 u.2.1
      simp [h1, u.2]
    · funext x
      have h1 : x.1 ∉ s3Shell G Λ v r := fun h => x.2 (Or.inr h.1)
      have h2 : ¬ (x.1 ∈ s3Ball G Λ v (r - 1) ∧ x.1 ≠ v) :=
        fun h => x.2 (Or.inr (s3_ball_mono G Λ v (Nat.sub_le r 1) h.1))
      simp [h1, h2]

/-- The exponent splits into the interior and the exterior exponents. -/
theorem s3aux_sep_exp (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) {v : V}
    (hv : v ∉ Λ) {r : ℕ} (hr : 1 ≤ r) (c : Fin q) (ξ : {w // w ∈ s3Shell G Λ v r} → Fin q)
    (φU : {w // w ∈ s3Ball G Λ v (r - 1) ∧ w ≠ v} → Fin q)
    (φE : {u // u ∉ Λ ∪ s3Ball G Λ v r} → Fin q) :
    pinExp G (childSet Λ v) (childPin τ v c) ((s3aux_sepEquiv G Λ hv r).symm (ξ, φU, φE)) =
      s3LocExp G Λ τ v r c ξ φU +
        pinExp G (Λ ∪ s3Ball G Λ v r) (s3ExtPin G Λ τ v r ξ) φE := by
  set φ := (s3aux_sepEquiv G Λ hv r).symm (ξ, φU, φE) with hφ
  set σ := extend (childSet Λ v) (childPin τ v c) φ with hσ
  have hBr : s3Ball G Λ v (r - 1 + 1) = s3Ball G Λ v r := by rw [Nat.sub_add_cancel hr]
  have hBsub : s3Ball G Λ v (r - 1) ⊆ s3Ball G Λ v r := s3_ball_mono G Λ v (Nat.sub_le r 1)
  -- (i) `σ` agrees with the local coloring on `Λ ∪ B_r`
  have hloc : ∀ w ∈ Λ ∪ s3Ball G Λ v r, σ w = s3LocCol G Λ τ v r c ξ φU w := by
    intro w hw
    by_cases hwΛ : w ∈ Λ
    · have hwv : w ≠ v := fun h => hv (h ▸ hwΛ)
      have hwS : w ∉ s3Shell G Λ v r := fun h => s3_ball_subset_free G hv r h.1 hwΛ
      have hwU : ¬ (w ∈ s3Ball G Λ v (r - 1) ∧ w ≠ v) :=
        fun h => s3_ball_subset_free G hv (r - 1) h.1 hwΛ
      have hwc : w ∈ childSet Λ v := Set.mem_insert_of_mem _ hwΛ
      have hwB' : w ∉ s3Ball G Λ v (r - 1) := fun h => s3_ball_subset_free G hv (r - 1) h hwΛ
      simp [hσ, extend, hwc, childPin, Function.update_of_ne hwv, s3LocCol, hwS, hwB', hwv]
    · have hwB : w ∈ s3Ball G Λ v r := hw.resolve_left hwΛ
      by_cases hwv : w = v
      · rw [hwv]
        have hvc : v ∈ childSet Λ v := Set.mem_insert _ _
        have hvS : v ∉ s3Shell G Λ v r := fun h => h.2 (s3_mem_ball_zero G Λ v (r - 1))
        simp [hσ, extend, hvc, childPin, s3LocCol, hvS]
      · have hwc : w ∉ childSet Λ v := fun h => (Set.mem_insert_iff.mp h).elim hwv hwΛ
        by_cases hwS : w ∈ s3Shell G Λ v r
        · simp [hσ, extend, hwc, hφ, s3aux_sepEquiv, s3LocCol, hwS]
        · have hwU : w ∈ s3Ball G Λ v (r - 1) ∧ w ≠ v :=
            ⟨by by_contra h; exact hwS ⟨hwB, h⟩, hwv⟩
          simp [hσ, extend, hwc, hφ, s3aux_sepEquiv, s3LocCol, hwS, hwU]
  -- (ii) `σ` agrees with the exterior coloring off `B_{r-1}`
  have hext : ∀ w, w ∉ s3Ball G Λ v (r - 1) →
      σ w = extend (Λ ∪ s3Ball G Λ v r) (s3ExtPin G Λ τ v r ξ) φE w := by
    intro w hw
    by_cases hwΛ : w ∈ Λ
    · have hwv : w ≠ v := fun h => hv (h ▸ hwΛ)
      have hwS : w ∉ s3Shell G Λ v r := fun h => s3_ball_subset_free G hv r h.1 hwΛ
      have hwc : w ∈ childSet Λ v := Set.mem_insert_of_mem _ hwΛ
      have hwL : w ∈ Λ ∪ s3Ball G Λ v r := Or.inl hwΛ
      simp [hσ, extend, hwc, childPin, Function.update_of_ne hwv, hwL, s3ExtPin, hwS]
    · have hwv : w ≠ v := fun h => hw (h ▸ s3_mem_ball_zero G Λ v (r - 1))
      have hwc : w ∉ childSet Λ v := fun h => (Set.mem_insert_iff.mp h).elim hwv hwΛ
      by_cases hwB : w ∈ s3Ball G Λ v r
      · have hwS : w ∈ s3Shell G Λ v r := ⟨hwB, hw⟩
        have hwL : w ∈ Λ ∪ s3Ball G Λ v r := Or.inr hwB
        simp [hσ, extend, hwc, hφ, s3aux_sepEquiv, hwS, hwL, s3ExtPin]
      · have hwL : w ∉ Λ ∪ s3Ball G Λ v r := fun h => h.elim hwΛ hwB
        have hwS : w ∉ s3Shell G Λ v r := fun h => hwB h.1
        have hwU : ¬ (w ∈ s3Ball G Λ v (r - 1) ∧ w ≠ v) := fun h => hw h.1
        simp [hσ, extend, hwc, hφ, s3aux_sepEquiv, hwS, hwU, hwL]
  -- exterior edges avoid `B_{r-1}`
  have hfar : ∀ e : Sym2 V, e ∈ G.edgeSet → ¬ (∀ w ∈ e, w ∈ Λ ∪ s3Ball G Λ v r) →
      ∀ w ∈ e, w ∉ s3Ball G Λ v (r - 1) := by
    intro e
    induction e using Sym2.ind with
    | h x y =>
      intro he hn w hw hwB
      rw [SimpleGraph.mem_edgeSet] at he
      have key : ∀ a b, G.Adj a b → a ∈ s3Ball G Λ v (r - 1) → b ∈ Λ ∪ s3Ball G Λ v r := by
        intro a b hab ha
        by_cases hbΛ : b ∈ Λ
        · exact Or.inl hbΛ
        · exact Or.inr (by rw [← hBr]; exact s3_ball_adj G Λ v (r - 1) ha hbΛ hab)
      have hxy : x ∈ Λ ∪ s3Ball G Λ v r ∧ y ∈ Λ ∪ s3Ball G Λ v r := by
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact ⟨Or.inr (hBsub hwB), key _ _ he hwB⟩
        · exact ⟨key _ _ he.symm hwB, Or.inr (hBsub hwB)⟩
      exact hn fun u hu => (Sym2.mem_iff.mp hu).elim (fun h => h ▸ hxy.1) (fun h => h ▸ hxy.2)
  rw [s3aux_pinExp_eq, s3aux_pinExp_eq]
  have hsplit : {e : Sym2 V | e ∈ G.edgeSet ∧ (e.map σ).IsDiag ∧
      ¬ (∀ w ∈ e, w ∈ childSet Λ v)} =
      {e : Sym2 V | e ∈ G.edgeSet ∧ (∀ w ∈ e, w ∈ Λ ∪ s3Ball G Λ v r) ∧
        ¬ (∀ w ∈ e, w ∈ insert v Λ) ∧ (e.map (s3LocCol G Λ τ v r c ξ φU)).IsDiag} ∪
      {e : Sym2 V | e ∈ G.edgeSet ∧
        (e.map (extend (Λ ∪ s3Ball G Λ v r) (s3ExtPin G Λ τ v r ξ) φE)).IsDiag ∧
        ¬ (∀ w ∈ e, w ∈ Λ ∪ s3Ball G Λ v r)} := by
    ext e
    simp only [Set.mem_setOf_eq, Set.mem_union]
    constructor
    · rintro ⟨he, hd, hn⟩
      by_cases hin : ∀ w ∈ e, w ∈ Λ ∪ s3Ball G Λ v r
      · refine Or.inl ⟨he, hin, hn, ?_⟩
        rwa [Sym2.map_congr (fun w hw => hloc w (hin w hw))] at hd
      · refine Or.inr ⟨he, ?_, hin⟩
        rwa [Sym2.map_congr (fun w hw => hext w (hfar e he hin w hw))] at hd
    · rintro (⟨he, hin, hn, hd⟩ | ⟨he, hd, hnin⟩)
      · refine ⟨he, ?_, hn⟩
        rwa [Sym2.map_congr (fun w hw => hloc w (hin w hw))]
      · refine ⟨he, ?_, fun h => hnin fun w hw => ?_⟩
        · rwa [Sym2.map_congr (fun w hw => hext w (hfar e he hnin w hw))]
        · rcases Set.mem_insert_iff.mp (h w hw) with h' | h'
          · rw [h']; exact Or.inr (s3_mem_ball_zero G Λ v r)
          · exact Or.inl h'
  have hdisj : Disjoint {e : Sym2 V | e ∈ G.edgeSet ∧ (∀ w ∈ e, w ∈ Λ ∪ s3Ball G Λ v r) ∧
        ¬ (∀ w ∈ e, w ∈ insert v Λ) ∧ (e.map (s3LocCol G Λ τ v r c ξ φU)).IsDiag}
      {e : Sym2 V | e ∈ G.edgeSet ∧
        (e.map (extend (Λ ∪ s3Ball G Λ v r) (s3ExtPin G Λ τ v r ξ) φE)).IsDiag ∧
        ¬ (∀ w ∈ e, w ∈ Λ ∪ s3Ball G Λ v r)} :=
    Set.disjoint_left.mpr fun e h1 h2 => h2.2.2 h1.2.1
  rw [hsplit, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
  rfl

/-- The fiber of a shell coloring `ξ`, in any commutative semiring. -/
theorem s3aux_fiber {R : Type*} [CommSemiring R] (y : R) (G : SimpleGraph V) (Λ : Set V) {q : ℕ}
    (τ : V → Fin q) {v : V} (hv : v ∉ Λ) {r : ℕ} (hr : 1 ≤ r) (c : Fin q)
    (ξ : {w // w ∈ s3Shell G Λ v r} → Fin q) :
    ∑ φ : {u // u ∉ childSet Λ v} → Fin q,
      (if (s3aux_sepEquiv G Λ hv r φ).1 = ξ then
        y ^ pinExp G (childSet Λ v) (childPin τ v c) φ else 0) =
    (∑ φU : {w // w ∈ s3Ball G Λ v (r - 1) ∧ w ≠ v} → Fin q, y ^ s3LocExp G Λ τ v r c ξ φU) *
    (∑ φE : {u // u ∉ Λ ∪ s3Ball G Λ v r} → Fin q,
      y ^ pinExp G (Λ ∪ s3Ball G Λ v r) (s3ExtPin G Λ τ v r ξ) φE) := by
  rw [Fintype.sum_equiv (s3aux_sepEquiv G Λ hv r) _
    (fun t => if t.1 = ξ then
      y ^ pinExp G (childSet Λ v) (childPin τ v c) ((s3aux_sepEquiv G Λ hv r).symm t) else 0)
    (fun φ => by simp), Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun φU _ => Finset.sum_congr rfl fun φE _ => ?_
  rw [s3aux_sep_exp G Λ τ hv hr c ξ φU φE, pow_add]

theorem s3aux_sep_sum {R : Type*} [CommSemiring R] (y : R) (G : SimpleGraph V) (Λ : Set V)
    {q : ℕ} (τ : V → Fin q) {v : V} (hv : v ∉ Λ) {r : ℕ} (hr : 1 ≤ r) (c : Fin q) :
    ∑ φ : {u // u ∉ childSet Λ v} → Fin q, y ^ pinExp G (childSet Λ v) (childPin τ v c) φ =
      ∑ ξ : {w // w ∈ s3Shell G Λ v r} → Fin q,
        (∑ φU : {w // w ∈ s3Ball G Λ v (r - 1) ∧ w ≠ v} → Fin q,
          y ^ s3LocExp G Λ τ v r c ξ φU) *
        (∑ φE : {u // u ∉ Λ ∪ s3Ball G Λ v r} → Fin q,
          y ^ pinExp G (Λ ∪ s3Ball G Λ v r) (s3ExtPin G Λ τ v r ξ) φE) := by
  calc ∑ φ : {u // u ∉ childSet Λ v} → Fin q, y ^ pinExp G (childSet Λ v) (childPin τ v c) φ
      = ∑ φ : {u // u ∉ childSet Λ v} → Fin q, ∑ ξ : {w // w ∈ s3Shell G Λ v r} → Fin q,
          (if (s3aux_sepEquiv G Λ hv r φ).1 = ξ then
            y ^ pinExp G (childSet Λ v) (childPin τ v c) φ else 0) := by
        refine Finset.sum_congr rfl fun φ _ => ?_
        simp
    _ = ∑ ξ : {w // w ∈ s3Shell G Λ v r} → Fin q, ∑ φ : {u // u ∉ childSet Λ v} → Fin q,
          (if (s3aux_sepEquiv G Λ hv r φ).1 = ξ then
            y ^ pinExp G (childSet Λ v) (childPin τ v c) φ else 0) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun ξ _ => s3aux_fiber y G Λ τ hv hr c ξ

/-- The separator identity (14). -/
theorem s3_separator (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) {v : V}
    (hv : v ∉ Λ) {r : ℕ} (hr : 1 ≤ r) (c : Fin q) :
    normPinnedPoly G (childSet Λ v) (childPin τ v c) =
      ∑ ξ : {w // w ∈ s3Shell G Λ v r} → Fin q,
        s3D G Λ τ v r c ξ * normPinnedPoly G (Λ ∪ s3Ball G Λ v r) (s3ExtPin G Λ τ v r ξ) := by
  unfold normPinnedPoly s3D
  rw [s3aux_sep_sum (Polynomial.X : Polynomial ℂ) G Λ τ hv hr c]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  congr 1
  exact s3aux_sum_inst _ _ _

/-- Real version of `D`. -/
def s3DAt (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) (v : V) (r : ℕ) (c : Fin q)
    (ξ : {w // w ∈ s3Shell G Λ v r} → Fin q) (x : ℝ) : ℝ :=
  ∑ φ : {w // w ∈ s3Ball G Λ v (r - 1) ∧ w ≠ v} → Fin q, x ^ s3LocExp G Λ τ v r c ξ φ

theorem s3_D_eval_real (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) (v : V)
    (r : ℕ) (c : Fin q) (ξ : {w // w ∈ s3Shell G Λ v r} → Fin q) (x : ℝ) :
    (s3D G Λ τ v r c ξ).eval (x : ℂ) = (s3DAt G Λ τ v r c ξ x : ℂ) := by
  unfold s3D s3DAt
  rw [Polynomial.eval_finsetSum]
  push_cast
  simp

/-- Real separator identity. -/
theorem s3_separator_real (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) {v : V}
    (hv : v ∉ Λ) {r : ℕ} (hr : 1 ≤ r) (c : Fin q) (x : ℝ) :
    normPinnedAt G (childSet Λ v) (childPin τ v c) x =
      ∑ ξ : {w // w ∈ s3Shell G Λ v r} → Fin q,
        s3DAt G Λ τ v r c ξ x * normPinnedAt G (Λ ∪ s3Ball G Λ v r) (s3ExtPin G Λ τ v r ξ) x := by
  unfold normPinnedAt s3DAt
  rw [s3aux_sep_sum x G Λ τ hv hr c]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  congr 1
  exact s3aux_sum_inst _ _ _

/-! ## Shell marginals and the shell-sum bound (13) -/

/-- The shell marginal `ν_c = ν_c^{(r)}` of (15) at a real base point `x`. -/
def s3Nu (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) (v : V) (r : ℕ) (c : Fin q)
    (x : ℝ) (ξ : {w // w ∈ s3Shell G Λ v r} → Fin q) : ℝ :=
  s3DAt G Λ τ v r c ξ x * normPinnedAt G (Λ ∪ s3Ball G Λ v r) (s3ExtPin G Λ τ v r ξ) x /
    normPinnedAt G (childSet Λ v) (childPin τ v c) x

theorem s3_nu_dist (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) {v : V}
    (hv : v ∉ Λ) {r : ℕ} (hr : 1 ≤ r) (c : Fin q) {x : ℝ} (hx : 0 ≤ x)
    (hpos : 0 < normPinnedAt G (childSet Λ v) (childPin τ v c) x) :
    MarkovMixing.IsDist (s3Nu G Λ τ v r c x) := by
  refine ⟨fun ξ => div_nonneg (mul_nonneg (Finset.sum_nonneg fun φ _ => pow_nonneg hx _)
    (s3_normPinnedAt_nonneg _ _ _ hx)) hpos.le, ?_⟩
  unfold s3Nu
  rw [← Finset.sum_div, ← s3_separator_real G Λ τ hv hr c x, div_self hpos.ne']

/-! ### Couplings (helpers copied from the Lemma 4.2 solution) and pushforwards -/

section s3aux_transport

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

theorem s3aux_W_le_cost {ρ : Ω → Ω → ℝ} (hρ : ∀ a b, 0 ≤ ρ a b) {μ ν : Ω → ℝ}
    {π : Ω × Ω → ℝ} (hπ : MarkovMixing.IsCoupling μ ν π) :
    MarkovMixing.transportDist ρ μ ν ≤ ∑ p : Ω × Ω, ρ p.1 p.2 * π p := by
  unfold MarkovMixing.transportDist
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro e ⟨q', hq', rfl⟩
    exact Finset.sum_nonneg fun p _ => mul_nonneg (hρ _ _) (hq'.1.1 p)
  · exact ⟨π, hπ, rfl⟩

theorem s3aux_prod_coupling {μ ν : Ω → ℝ} (hμ : MarkovMixing.IsDist μ)
    (hν : MarkovMixing.IsDist ν) :
    MarkovMixing.IsCoupling μ ν (fun p => μ p.1 * ν p.2) := by
  refine ⟨⟨fun p => mul_nonneg (hμ.1 _) (hν.1 _), ?_⟩, ?_, ?_⟩
  · rw [Fintype.sum_prod_type]
    simp [← Finset.mul_sum, hν.2, hμ.2]
  · intro x
    simp [← Finset.mul_sum, hν.2]
  · intro y
    simp [← Finset.sum_mul, hμ.2]

theorem s3aux_exists_coupling_lt (ρ : Ω → Ω → ℝ) {μ ν : Ω → ℝ} (hμ : MarkovMixing.IsDist μ)
    (hν : MarkovMixing.IsDist ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ π : Ω × Ω → ℝ, MarkovMixing.IsCoupling μ ν π ∧
      ∑ p : Ω × Ω, ρ p.1 p.2 * π p < MarkovMixing.transportDist ρ μ ν + ε := by
  have hne : ({e : ℝ | ∃ π : Ω × Ω → ℝ, MarkovMixing.IsCoupling μ ν π ∧
      e = ∑ p : Ω × Ω, ρ p.1 p.2 * π p}).Nonempty :=
    ⟨_, _, s3aux_prod_coupling hμ hν, rfl⟩
  obtain ⟨e, ⟨π, hπ, rfl⟩, he⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hε)
  exact ⟨π, hπ, he⟩

/-- Pushing a coupling forward along `f` bounds the transport cost of the image laws. -/
theorem s3aux_W_push_le {Ξ : Type*} [Fintype Ξ] [DecidableEq Ξ]
    (ρ : Ξ → Ξ → ℝ) (hρ : ∀ a b, 0 ≤ ρ a b) (f : Ω → Ξ) {μ μ' : Ω → ℝ} {π : Ω × Ω → ℝ}
    (hπ : MarkovMixing.IsCoupling μ μ' π) {ν ν' : Ξ → ℝ}
    (hν : ∀ ξ, ν ξ = ∑ φ, if f φ = ξ then μ φ else 0)
    (hν' : ∀ ξ, ν' ξ = ∑ φ, if f φ = ξ then μ' φ else 0) :
    MarkovMixing.transportDist ρ ν ν' ≤ ∑ p : Ω × Ω, ρ (f p.1) (f p.2) * π p := by
  have hsingle : ∀ (p : Ω × Ω) (w : Ξ × Ξ → ℝ),
      ∑ t : Ξ × Ξ, w t * (if f p.1 = t.1 ∧ f p.2 = t.2 then π p else 0) =
        w (f p.1, f p.2) * π p := by
    intro p w
    rw [Finset.sum_eq_single (f p.1, f p.2)]
    · simp
    · intro t _ ht
      rw [if_neg, mul_zero]
      rintro ⟨h1, h2⟩
      exact ht (Prod.ext h1.symm h2.symm)
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcoup : MarkovMixing.IsCoupling ν ν'
      (fun t => ∑ p : Ω × Ω, if f p.1 = t.1 ∧ f p.2 = t.2 then π p else 0) := by
    refine ⟨⟨fun t => Finset.sum_nonneg fun p _ => ?_, ?_⟩, ?_, ?_⟩
    · split_ifs
      · exact hπ.1.1 p
      · exact le_refl 0
    · rw [Finset.sum_comm, ← hπ.1.2]
      refine Finset.sum_congr rfl fun p _ => ?_
      have := hsingle p (fun _ => 1)
      simp only [one_mul] at this
      exact this
    · intro ξ
      rw [hν ξ]
      calc ∑ y : Ξ, ∑ p : Ω × Ω, (if f p.1 = (ξ, y).1 ∧ f p.2 = (ξ, y).2 then π p else 0)
          = ∑ p : Ω × Ω, if f p.1 = ξ then π p else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => ?_
            by_cases h : f p.1 = ξ
            · rw [if_pos h, Finset.sum_eq_single (f p.2)]
              · simp [h]
              · intro b _ hb
                rw [if_neg]
                rintro ⟨-, h2⟩
                exact hb h2.symm
              · intro hh; exact absurd (Finset.mem_univ _) hh
            · rw [if_neg h]
              exact Finset.sum_eq_zero fun b _ => if_neg fun h' => h h'.1
        _ = ∑ φ, if f φ = ξ then μ φ else 0 := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun φ _ => ?_
            by_cases h : f φ = ξ
            · simp only [if_pos h]; exact hπ.2.1 φ
            · simp [h]
    · intro ξ'
      rw [hν' ξ']
      calc ∑ x : Ξ, ∑ p : Ω × Ω, (if f p.1 = (x, ξ').1 ∧ f p.2 = (x, ξ').2 then π p else 0)
          = ∑ p : Ω × Ω, if f p.2 = ξ' then π p else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => ?_
            by_cases h : f p.2 = ξ'
            · rw [if_pos h, Finset.sum_eq_single (f p.1)]
              · simp [h]
              · intro b _ hb
                rw [if_neg]
                rintro ⟨h1, -⟩
                exact hb h1.symm
              · intro hh; exact absurd (Finset.mem_univ _) hh
            · rw [if_neg h]
              exact Finset.sum_eq_zero fun b _ => if_neg fun h' => h h'.2
        _ = ∑ φ, if f φ = ξ' then μ' φ else 0 := by
            rw [Fintype.sum_prod_type, Finset.sum_comm]
            refine Finset.sum_congr rfl fun φ' _ => ?_
            by_cases h : f φ' = ξ'
            · simp only [if_pos h]; exact hπ.2.2 φ'
            · simp [h]
  calc MarkovMixing.transportDist ρ ν ν'
      ≤ ∑ t : Ξ × Ξ, ρ t.1 t.2 *
          (∑ p : Ω × Ω, if f p.1 = t.1 ∧ f p.2 = t.2 then π p else 0) :=
        s3aux_W_le_cost hρ hcoup
    _ = ∑ p : Ω × Ω, ∑ t : Ξ × Ξ, ρ t.1 t.2 *
          (if f p.1 = t.1 ∧ f p.2 = t.2 then π p else 0) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_comm
    _ = ∑ p : Ω × Ω, ρ (f p.1) (f p.2) * π p :=
        Finset.sum_congr rfl fun p _ => hsingle p (fun t => ρ t.1 t.2)

end s3aux_transport

theorem s3aux_ham_eq {α : Type*} [Fintype α] {q : ℕ} (σ σ' : α → Fin q) :
    ham σ σ' = ((Finset.univ.filter fun u => σ u ≠ σ' u).card : ℝ) := by
  unfold ham
  congr 1
  rw [← Set.ncard_coe_finset]
  congr 1
  ext u
  simp

/-- The Hamming distances on the disjoint shells add up to at most the full distance. -/
theorem s3aux_ham_shells (G : SimpleGraph V) (Λ : Set V) {q : ℕ} {v : V} (hv : v ∉ Λ) (L : ℕ)
    (φ φ' : {u // u ∉ childSet Λ v} → Fin q) :
    ∑ r ∈ Finset.Icc 2 (L + 1),
        ham (s3aux_sepEquiv G Λ hv r φ).1 (s3aux_sepEquiv G Λ hv r φ').1 ≤ ham φ φ' := by
  simp only [s3aux_ham_eq]
  have h1 : ∀ r, ((Finset.univ.filter fun s : {w // w ∈ s3Shell G Λ v r} =>
      (s3aux_sepEquiv G Λ hv r φ).1 s ≠ (s3aux_sepEquiv G Λ hv r φ').1 s).card : ℝ) ≤
      ((Finset.univ.filter fun u : {u // u ∉ childSet Λ v} =>
        u.1 ∈ s3Shell G Λ v r ∧ φ u ≠ φ' u).card : ℝ) := by
    intro r
    have hle : (Finset.univ.filter fun s : {w // w ∈ s3Shell G Λ v r} =>
        (s3aux_sepEquiv G Λ hv r φ).1 s ≠ (s3aux_sepEquiv G Λ hv r φ').1 s).card ≤
        (Finset.univ.filter fun u : {u // u ∉ childSet Λ v} =>
          u.1 ∈ s3Shell G Λ v r ∧ φ u ≠ φ' u).card :=
      Finset.card_le_card_of_injOn
        (fun s : {w // w ∈ s3Shell G Λ v r} =>
          (⟨s.1, s3aux_shell_free hv s.2⟩ : {u // u ∉ childSet Λ v}))
        (fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2, (Finset.mem_filter.mp hs).2⟩)
        (fun s _ s' _ h => Subtype.ext (congrArg Subtype.val h :))
    exact_mod_cast hle
  have h2 : ∑ r ∈ Finset.Icc 2 (L + 1), (Finset.univ.filter fun u : {u // u ∉ childSet Λ v} =>
        u.1 ∈ s3Shell G Λ v r ∧ φ u ≠ φ' u).card =
      ((Finset.Icc 2 (L + 1)).biUnion fun r => Finset.univ.filter
        fun u : {u // u ∉ childSet Λ v} => u.1 ∈ s3Shell G Λ v r ∧ φ u ≠ φ' u).card := by
    refine (Finset.card_biUnion ?_).symm
    intro r _ r' _ hrr'
    exact Finset.disjoint_left.mpr fun u hu hu' =>
      Set.disjoint_left.mp (s3_shell_disjoint G Λ v hrr') (Finset.mem_filter.mp hu).2.1
        (Finset.mem_filter.mp hu').2.1
  have h3 : ((Finset.Icc 2 (L + 1)).biUnion fun r => Finset.univ.filter
        fun u : {u // u ∉ childSet Λ v} => u.1 ∈ s3Shell G Λ v r ∧ φ u ≠ φ' u).card ≤
      (Finset.univ.filter fun u => φ u ≠ φ' u).card := by
    apply Finset.card_le_card
    intro u hu
    obtain ⟨r, _, hu⟩ := Finset.mem_biUnion.mp hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.2⟩
  calc _ ≤ ∑ r ∈ Finset.Icc 2 (L + 1), ((Finset.univ.filter fun u : {u // u ∉ childSet Λ v} =>
        u.1 ∈ s3Shell G Λ v r ∧ φ u ≠ φ' u).card : ℝ) := Finset.sum_le_sum fun r _ => h1 r
    _ ≤ _ := by
        rw [← Nat.cast_sum, h2]
        exact_mod_cast h3

theorem s3aux_childLaw_dist (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) (v : V)
    (c : Fin q) {x : ℝ} (hx : 0 ≤ x)
    (hc : 0 < normPinnedAt G (childSet Λ v) (childPin τ v c) x) :
    MarkovMixing.IsDist (childLaw G Λ τ v c x) := by
  refine ⟨fun φ => div_nonneg (pow_nonneg hx _) hc.le, ?_⟩
  unfold childLaw pinnedGibbs
  rw [← Finset.sum_div]
  exact div_self hc.ne'

theorem s3aux_nu_push (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) {v : V}
    (hv : v ∉ Λ) {r : ℕ} (hr : 1 ≤ r) (c : Fin q) (x : ℝ)
    (ξ : {w // w ∈ s3Shell G Λ v r} → Fin q) :
    s3Nu G Λ τ v r c x ξ =
      ∑ φ, if (s3aux_sepEquiv G Λ hv r φ).1 = ξ then childLaw G Λ τ v c x φ else 0 := by
  have hfib := s3aux_fiber x G Λ τ hv hr c ξ
  have hZ : normPinnedAt G (Λ ∪ s3Ball G Λ v r) (s3ExtPin G Λ τ v r ξ) x =
      ∑ φE : {u // u ∉ Λ ∪ s3Ball G Λ v r} → Fin q,
        x ^ pinExp G (Λ ∪ s3Ball G Λ v r) (s3ExtPin G Λ τ v r ξ) φE := by
    unfold normPinnedAt
    exact s3aux_sum_inst _ _ _
  have hdiv : (∑ φ, if (s3aux_sepEquiv G Λ hv r φ).1 = ξ then childLaw G Λ τ v c x φ else 0) =
      (∑ φ, if (s3aux_sepEquiv G Λ hv r φ).1 = ξ then
        x ^ pinExp G (childSet Λ v) (childPin τ v c) φ else 0) /
        normPinnedAt G (childSet Λ v) (childPin τ v c) x := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun φ _ => ?_
    unfold childLaw pinnedGibbs
    split_ifs <;> simp
  rw [hdiv, hfib]
  unfold s3Nu
  rw [hZ]
  rfl

/-- (13): the shell marginals of the two child laws over the `L` shells `r = 2, …, L+1` have
total Hamming transport cost at most `W_{1,Ham}` of the child laws. -/
theorem s3_shell_sum (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) {v : V}
    (hv : v ∉ Λ) (a b : Fin q) {x : ℝ} (hx : 0 ≤ x)
    (hpa : 0 < normPinnedAt G (childSet Λ v) (childPin τ v a) x)
    (hpb : 0 < normPinnedAt G (childSet Λ v) (childPin τ v b) x) (L : ℕ) :
    ∑ r ∈ Finset.Icc 2 (L + 1),
        MarkovMixing.transportDist (fun ξ ξ' => ham ξ ξ') (s3Nu G Λ τ v r a x)
          (s3Nu G Λ τ v r b x) ≤
      childW1 G Λ τ v a b x := by
  have hdist : ∀ c, 0 < normPinnedAt G (childSet Λ v) (childPin τ v c) x →
      MarkovMixing.IsDist (childLaw G Λ τ v c x) :=
    fun c hc => s3aux_childLaw_dist G Λ τ v c hx hc
  have hpush : ∀ c, ∀ r, 1 ≤ r → ∀ ξ, s3Nu G Λ τ v r c x ξ =
      ∑ φ, if (s3aux_sepEquiv G Λ hv r φ).1 = ξ then childLaw G Λ τ v c x φ else 0 :=
    fun c r hr ξ => s3aux_nu_push G Λ τ hv hr c x ξ
  apply le_of_forall_pos_lt_add
  intro ε hε
  obtain ⟨π, hπ, hcost⟩ :=
    s3aux_exists_coupling_lt (fun σ σ' => ham σ σ') (hdist a hpa) (hdist b hpb) hε
  calc ∑ r ∈ Finset.Icc 2 (L + 1),
        MarkovMixing.transportDist (fun ξ ξ' => ham ξ ξ') (s3Nu G Λ τ v r a x)
          (s3Nu G Λ τ v r b x)
      ≤ ∑ r ∈ Finset.Icc 2 (L + 1), ∑ p, ham (s3aux_sepEquiv G Λ hv r p.1).1
          (s3aux_sepEquiv G Λ hv r p.2).1 * π p := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hr1 : 1 ≤ r := le_trans (by norm_num) (Finset.mem_Icc.mp hr).1
        exact s3aux_W_push_le _ (fun _ _ => Nat.cast_nonneg _)
          (fun φ => (s3aux_sepEquiv G Λ hv r φ).1)
          hπ (hpush a r hr1) (hpush b r hr1)
    _ = ∑ p, (∑ r ∈ Finset.Icc 2 (L + 1), ham (s3aux_sepEquiv G Λ hv r p.1).1
          (s3aux_sepEquiv G Λ hv r p.2).1) * π p := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ => (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ p, ham p.1 p.2 * π p := Finset.sum_le_sum fun p _ =>
        mul_le_mul_of_nonneg_right (s3aux_ham_shells G Λ hv L p.1 p.2) (hπ.1.1 p)
    _ < childW1 G Λ τ v a b x + ε := hcost

/-! ## Exterior instances are one-vertex children of a smaller instance -/

/-- For a shell vertex `w` and a shell coloring `ξ`, the exterior instance of `ξ` and that of
`update ξ w b` are the two children at `w` of the instance `((Λ ∪ B_r) \ {w}, τ_ξ)`, which has
fewer free vertices than `(Λ, τ)`. -/
theorem s3_ext_child (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) {v : V}
    (hv : v ∉ Λ) {r : ℕ} (hr : 1 ≤ r) (ξ : {w // w ∈ s3Shell G Λ v r} → Fin q)
    (w : {w // w ∈ s3Shell G Λ v r}) (b : Fin q) :
    w.1 ∉ (Λ ∪ s3Ball G Λ v r) \ {w.1} ∧
    normPinnedPoly G (Λ ∪ s3Ball G Λ v r) (s3ExtPin G Λ τ v r (Function.update ξ w b)) =
      normPinnedPoly G (childSet ((Λ ∪ s3Ball G Λ v r) \ {w.1}) w.1)
        (childPin (s3ExtPin G Λ τ v r ξ) w.1 b) ∧
    normPinnedAt G (Λ ∪ s3Ball G Λ v r) (s3ExtPin G Λ τ v r (Function.update ξ w b)) =
      normPinnedAt G (childSet ((Λ ∪ s3Ball G Λ v r) \ {w.1}) w.1)
        (childPin (s3ExtPin G Λ τ v r ξ) w.1 b) ∧
    Fintype.card {u // u ∉ (Λ ∪ s3Ball G Λ v r) \ {w.1}} + 1 ≤
      Fintype.card {u // u ∉ Λ} := by
  have hwS : w.1 ∈ s3Shell G Λ v r := w.2
  have hwB : w.1 ∈ s3Ball G Λ v r := hwS.1
  have hset : childSet ((Λ ∪ s3Ball G Λ v r) \ {w.1}) w.1 = Λ ∪ s3Ball G Λ v r := by
    ext u
    simp only [childSet, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro (h | ⟨h, _⟩)
      · rw [h]; exact Or.inr hwB
      · exact h
    · intro h
      by_cases hu : u = w.1
      · exact Or.inl hu
      · exact Or.inr ⟨h, hu⟩
  have hpin : s3ExtPin G Λ τ v r (Function.update ξ w b) =
      childPin (s3ExtPin G Λ τ v r ξ) w.1 b := by
    funext u
    by_cases hu : u = w.1
    · subst hu
      simp [s3ExtPin, childPin, hwS]
    · rw [childPin, Function.update_of_ne hu]
      unfold s3ExtPin
      by_cases huS : u ∈ s3Shell G Λ v r
      · rw [dif_pos huS, dif_pos huS, Function.update_of_ne]
        intro h
        exact hu (congrArg Subtype.val h)
      · rw [dif_neg huS, dif_neg huS]
  refine ⟨fun h => h.2 rfl, by rw [hset, hpin], by rw [hset, hpin], ?_⟩
  rw [s3aux_card_free, s3aux_card_free, ← Set.ncard_sdiff_singleton_add_one (show v ∈ Λᶜ from hv)]
  have hsub : ((Λ ∪ s3Ball G Λ v r) \ {w.1})ᶜ ⊆ Λᶜ \ {v} := by
    intro u hu
    have hu' : u ∈ Λ ∪ s3Ball G Λ v r → u = w.1 := fun h => by
      by_contra hne
      exact hu ⟨h, hne⟩
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have huw := hu' (Or.inl h)
      rw [huw] at h
      exact s3_ball_subset_free G hv r hwB h
    · have huv : u = v := h
      have huw := hu' (Or.inr (by rw [huv]; exact s3_mem_ball_zero G Λ v r))
      rw [← huw, huv] at hwS
      exact s3_not_mem_shell G Λ v hr hwS
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  omega

/-- The exterior instance has fewer free vertices than the child. -/
theorem s3_card_ext (G : SimpleGraph V) (Λ : Set V) {v : V} (hv : v ∉ Λ) (r : ℕ) :
    Fintype.card {u // u ∉ Λ ∪ s3Ball G Λ v r} + 1 ≤ Fintype.card {u // u ∉ Λ} := by
  rw [s3aux_card_free, s3aux_card_free, ← Set.ncard_sdiff_singleton_add_one (show v ∈ Λᶜ from hv)]
  have hsub : (Λ ∪ s3Ball G Λ v r)ᶜ ⊆ Λᶜ \ {v} := by
    intro u hu
    refine ⟨fun h => hu (Or.inl h), fun h => hu (Or.inr ?_)⟩
    have huv : u = v := h
    rw [huv]
    exact s3_mem_ball_zero G Λ v r
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  omega

/-! ## Local bounds on `D_{c,ξ}` -/

/-- Number of terms and degree of `D_{c,ξ}`: at most `q^((Δ+1)^r)` colorings of `U`, each
exponent at most `Δ (Δ+1)^r`. -/
theorem s3_D_shape (G : SimpleGraph V) (Δ : ℕ) (hG : MaxDegLE G Δ) (Λ : Set V) {q : ℕ}
    (hq : 0 < q) (τ : V → Fin q) (v : V) (r : ℕ) (c : Fin q) (ξ : {w // w ∈ s3Shell G Λ v r} → Fin q) :
    Fintype.card ({w // w ∈ s3Ball G Λ v (r - 1) ∧ w ≠ v} → Fin q) ≤ q ^ ((Δ + 1) ^ r) ∧
    ∀ φ, s3LocExp G Λ τ v r c ξ φ ≤ Δ * (Δ + 1) ^ r := by
  constructor
  · rw [Fintype.card_fun, Fintype.card_fin]
    apply Nat.pow_le_pow_right hq
    calc Fintype.card {w // w ∈ s3Ball G Λ v (r - 1) ∧ w ≠ v}
        ≤ Fintype.card {w // w ∈ s3Ball G Λ v (r - 1)} :=
          Fintype.card_le_of_injective (fun u => ⟨u.1, u.2.1⟩)
            (fun a b h => Subtype.ext (congrArg Subtype.val h :))
      _ = (s3Ball G Λ v (r - 1)).ncard := by rw [Fintype.card_eq_nat_card]; rfl
      _ ≤ (Δ + 1) ^ (r - 1) := s3_ball_card G Δ hG Λ v (r - 1)
      _ ≤ (Δ + 1) ^ r := Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.sub_le r 1)
  · intro φ
    unfold s3LocExp
    have hsub : {e : Sym2 V | e ∈ G.edgeSet ∧ (∀ w ∈ e, w ∈ Λ ∪ s3Ball G Λ v r) ∧
        ¬ (∀ w ∈ e, w ∈ insert v Λ) ∧ (e.map (s3LocCol G Λ τ v r c ξ φ)).IsDiag} ⊆
        ⋃ u ∈ (s3Ball G Λ v r).toFinset, G.incidenceSet u := by
      rintro e ⟨he, hin, hn, -⟩
      push Not at hn
      obtain ⟨w, hw, hwn⟩ := hn
      have hwB : w ∈ s3Ball G Λ v r :=
        (hin w hw).resolve_left (fun h => hwn (Set.mem_insert_of_mem _ h))
      exact Set.mem_biUnion (Set.mem_toFinset.mpr hwB) ⟨he, hw⟩
    calc _ ≤ (⋃ u ∈ (s3Ball G Λ v r).toFinset, G.incidenceSet u).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ ∑ u ∈ (s3Ball G Λ v r).toFinset, (G.incidenceSet u).ncard :=
          Finset.set_ncard_biUnion_le _ _
      _ ≤ ∑ _u ∈ (s3Ball G Λ v r).toFinset, Δ := Finset.sum_le_sum fun u _ => by
          rw [← Nat.card_coe_set_eq, Nat.card_congr (G.incidenceSetEquivNeighborSet u),
            Nat.card_coe_set_eq]
          exact hG u
      _ = (s3Ball G Λ v r).ncard * Δ := by
          rw [Finset.sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card']
      _ ≤ (Δ + 1) ^ r * Δ := Nat.mul_le_mul_right _ (s3_ball_card G Δ hG Λ v r)
      _ = Δ * (Δ + 1) ^ r := mul_comm _ _

theorem s3aux_pow_sub_le {x z : ℂ} (hx : ‖x‖ ≤ 1) (hz : ‖z - x‖ ≤ 1) {m M : ℕ} (hm : m ≤ M) :
    ‖z ^ m - x ^ m‖ ≤ (M : ℝ) * 2 ^ M * ‖z - x‖ := by
  have hz2 : ‖z‖ ≤ 2 := by
    calc ‖z‖ = ‖(z - x) + x‖ := by ring_nf
      _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
      _ ≤ 2 := by linarith
  rw [← geom_sum₂_mul, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc ‖∑ i ∈ Finset.range m, z ^ i * x ^ (m - 1 - i)‖
      ≤ ∑ i ∈ Finset.range m, ‖z ^ i * x ^ (m - 1 - i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range m, (2 : ℝ) ^ M := Finset.sum_le_sum fun i hi => by
        rw [norm_mul, norm_pow, norm_pow]
        have hi' : i ≤ M := (Finset.mem_range.mp hi).le.trans hm
        calc ‖z‖ ^ i * ‖x‖ ^ (m - 1 - i) ≤ 2 ^ i * 1 :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz2 i)
                (pow_le_one₀ (norm_nonneg _) hx) (by positivity) (by positivity)
          _ ≤ 2 ^ M := by rw [mul_one]; exact pow_le_pow_right₀ (by norm_num) hi'
    _ = m * 2 ^ M := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ M * 2 ^ M := by gcongr

/-- Generic perturbation bound for `P = Σ_{φ ∈ ι} X^{e φ}` near a point of the unit disc. -/
theorem s3_sumpow_perturb {ι : Type*} [Fintype ι] (e : ι → ℕ) (K M : ℕ)
    (hK : Fintype.card ι ≤ K) (hM : ∀ i, e i ≤ M) {x z : ℂ} (hx : ‖x‖ ≤ 1)
    (hz : ‖z - x‖ ≤ 1) :
    ‖(∑ i, Polynomial.X ^ e i : Polynomial ℂ).eval z - (∑ i, Polynomial.X ^ e i : Polynomial ℂ).eval x‖
      ≤ (K : ℝ) * M * 2 ^ M * ‖z - x‖ := by
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X]
  rw [← Finset.sum_sub_distrib]
  have hnn : 0 ≤ (M : ℝ) * 2 ^ M * ‖z - x‖ := by positivity
  calc ‖∑ i, (z ^ e i - x ^ e i)‖ ≤ ∑ i, ‖z ^ e i - x ^ e i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, (M : ℝ) * 2 ^ M * ‖z - x‖ :=
        Finset.sum_le_sum fun i _ => s3aux_pow_sub_le hx hz (hM i)
    _ = Fintype.card ι * ((M : ℝ) * 2 ^ M * ‖z - x‖) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ K * ((M : ℝ) * 2 ^ M * ‖z - x‖) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hK) hnn
    _ = _ := by ring

/-- Generic lower bound at a real point of `[δ, 1]`. -/
theorem s3_sumpow_lower {ι : Type*} [Fintype ι] [Nonempty ι] (e : ι → ℕ) (M : ℕ)
    (hM : ∀ i, e i ≤ M) {δ x : ℝ} (hδ : 0 < δ) (hx : x ∈ Set.Icc δ 1) :
    δ ^ M ≤ ∑ i, x ^ e i := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hx0 : 0 < x := lt_of_lt_of_le hδ hx.1
  calc δ ^ M ≤ x ^ M := pow_le_pow_left₀ hδ.le hx.1 M
    _ ≤ x ^ e i₀ := pow_le_pow_of_le_one hx0.le hx.2 (hM i₀)
    _ ≤ ∑ i, x ^ e i := Finset.single_le_sum (f := fun i => x ^ e i)
        (fun i _ => pow_nonneg hx0.le _) (Finset.mem_univ i₀)

/-- Generic bound near `0`: `|P(z) − P(0)| ≤ |ι| |z|` for `|z| ≤ 1`. -/
theorem s3_sumpow_zero {ι : Type*} [Fintype ι] (e : ι → ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(∑ i, Polynomial.X ^ e i : Polynomial ℂ).eval z - (∑ i, Polynomial.X ^ e i : Polynomial ℂ).eval 0‖
      ≤ (Fintype.card ι : ℝ) * ‖z‖ := by
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X]
  rw [← Finset.sum_sub_distrib]
  calc ‖∑ i, (z ^ e i - 0 ^ e i)‖ ≤ ∑ i, ‖z ^ e i - 0 ^ e i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, ‖z‖ := Finset.sum_le_sum fun i _ => by
        rcases Nat.eq_zero_or_pos (e i) with h | h
        · rw [h]; simp
        · rw [zero_pow h.ne', sub_zero, norm_pow]
          calc ‖z‖ ^ e i ≤ ‖z‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg _) hz h
            _ = ‖z‖ := pow_one _
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- `D_{c,ξ}(0)` is a natural number (the number of hard-feasible interior colorings). -/
theorem s3_DAt_zero_nat (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) (v : V)
    (r : ℕ) (c : Fin q) (ξ : {w // w ∈ s3Shell G Λ v r} → Fin q) :
    ∃ k : ℕ, s3DAt G Λ τ v r c ξ 0 = k := by
  refine ⟨∑ φ : {w // w ∈ s3Ball G Λ v (r - 1) ∧ w ≠ v} → Fin q,
    0 ^ s3LocExp G Λ τ v r c ξ φ, ?_⟩
  unfold s3DAt
  push_cast
  rfl

/-! ## Continued logarithms of the exterior ratios (branch uniqueness, abstract form) -/

/-- Branch uniqueness on a ball: a continuous `k` with `exp ∘ k = 1` and `k x₀ = 0` is `0`. -/
theorem s3aux_log_unique {x₀ : ℂ} {ε : ℝ} {k : ℂ → ℂ} (hk : ContinuousOn k (Metric.ball x₀ ε))
    (h0 : k x₀ = 0) (h1 : ∀ z ∈ Metric.ball x₀ ε, Complex.exp (k z) = 1) :
    ∀ z ∈ Metric.ball x₀ ε, k z = 0 := by
  intro z hz
  have hx₀ : x₀ ∈ Metric.ball x₀ ε := Metric.mem_ball_self (lt_of_le_of_lt dist_nonneg hz)
  have hfc : ContinuousOn (fun w => (k w / (2 * Real.pi * Complex.I)).re) (Metric.ball x₀ ε) :=
    Complex.continuous_re.comp_continuousOn (hk.div_const _)
  have hint : ∀ w ∈ Metric.ball x₀ ε, ∃ n : ℤ, k w = n * (2 * Real.pi * Complex.I) ∧
      (k w / (2 * Real.pi * Complex.I)).re = n := by
    intro w hw
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (h1 w hw)
    refine ⟨n, hn, ?_⟩
    rw [hn, mul_div_cancel_right₀ _ Complex.two_pi_I_ne_zero]
    simp
  have hpre : IsPreconnected (Metric.ball x₀ ε) := (convex_ball x₀ ε).isPreconnected
  have hnoint : ∀ w ∈ Metric.ball x₀ ε, ∀ m : ℤ,
      (k w / (2 * Real.pi * Complex.I)).re = (m : ℝ) + 1 / 2 → False := by
    intro w hw m hm
    obtain ⟨m', -, hm'⟩ := hint w hw
    rw [hm'] at hm
    have h2 : (2 * m' : ℝ) = 2 * m + 1 := by linarith
    have h3 : 2 * m' = 2 * m + 1 := by exact_mod_cast h2
    omega
  obtain ⟨n, hn, hfn⟩ := hint z hz
  have hf0 : (k x₀ / (2 * Real.pi * Complex.I)).re = 0 := by simp [h0]
  by_contra hne
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn
    exact hne hn
  rcases lt_or_gt_of_ne hn0 with hlt | hgt
  · have hle : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
    have hmem : ((-1 : ℤ) : ℝ) + 1 / 2 ∈ Set.Icc ((k z / (2 * Real.pi * Complex.I)).re)
        ((k x₀ / (2 * Real.pi * Complex.I)).re) := by
      rw [hfn, hf0]; constructor <;> push_cast <;> linarith
    obtain ⟨w, hw, hfw⟩ := hpre.intermediate_value hz hx₀ hfc hmem
    exact hnoint w hw (-1) hfw
  · have hge : (1 : ℝ) ≤ n := by exact_mod_cast hgt
    have hmem : ((0 : ℤ) : ℝ) + 1 / 2 ∈ Set.Icc ((k x₀ / (2 * Real.pi * Complex.I)).re)
        ((k z / (2 * Real.pi * Complex.I)).re) := by
      rw [hfn, hf0]; constructor <;> push_cast <;> linarith
    obtain ⟨w, hw, hfw⟩ := hpre.intermediate_value hx₀ hz hfc hmem
    exact hnoint w hw 0 hfw

/-- Abstract exterior-response lemma. `F ξ` is the exterior ratio
`Ẑ^{τ_ξ}(z)/Ẑ^{τ_ξ}(x₀)` of the shell coloring `ξ`; `hstep` is the inductive one-vertex response
bound (a continued logarithm of `F (update ξ w b) / F ξ` of modulus `≤ α` on the disc). Then
there is a family of continued logarithms `h ξ` (all vanishing at `x₀`) whose differences are the
logarithms of the ratios and are `α`-Lipschitz for the Hamming distance (paper: "Summing along a
Hamming path", with branch uniqueness on the connected disc). -/
theorem s3_ext_log {S : Type*} [Fintype S] [DecidableEq S] {q : ℕ} (F : (S → Fin q) → ℂ → ℂ)
    (x₀ : ℂ) (ε α : ℝ) (hα : 0 ≤ α)
    (hcont : ∀ ξ, ContinuousOn (F ξ) (Metric.ball x₀ ε))
    (hne : ∀ ξ, ∀ z ∈ Metric.ball x₀ ε, F ξ z ≠ 0)
    (h1 : ∀ ξ, F ξ x₀ = 1)
    (hstep : ∀ (ξ : S → Fin q) (w : S) (b : Fin q), ∃ g : ℂ → ℂ,
      ContinuousOn g (Metric.ball x₀ ε) ∧ g x₀ = 0 ∧
      ∀ z ∈ Metric.ball x₀ ε,
        Complex.exp (g z) = F (Function.update ξ w b) z / F ξ z ∧ ‖g z‖ ≤ α) :
    ∃ h : (S → Fin q) → ℂ → ℂ,
      (∀ ξ, ContinuousOn (h ξ) (Metric.ball x₀ ε) ∧ h ξ x₀ = 0) ∧
      ∀ z ∈ Metric.ball x₀ ε, ∀ ξ ξ',
        Complex.exp (h ξ z - h ξ' z) = F ξ z / F ξ' z ∧ ‖h ξ z - h ξ' z‖ ≤ α * ham ξ ξ' := by
  rcases isEmpty_or_nonempty (S → Fin q) with hE | ⟨⟨ξ₀⟩⟩
  · exact ⟨fun _ _ => 0, fun ξ => (hE.false ξ).elim, fun z _ ξ => (hE.false ξ).elim⟩
  choose g hgc hg0 hg using hstep
  -- a continuous logarithm of `F ξ / F ξ₀`, built along a path of single-coordinate changes
  have hex : ∀ ξ : S → Fin q, ∃ L : ℂ → ℂ, ContinuousOn L (Metric.ball x₀ ε) ∧ L x₀ = 0 ∧
      ∀ z ∈ Metric.ball x₀ ε, Complex.exp (L z) = F ξ z / F ξ₀ z := by
    suffices H : ∀ n : ℕ, ∀ ξ : S → Fin q,
        (Finset.univ.filter fun s => ξ s ≠ ξ₀ s).card = n →
        ∃ L : ℂ → ℂ, ContinuousOn L (Metric.ball x₀ ε) ∧ L x₀ = 0 ∧
          ∀ z ∈ Metric.ball x₀ ε, Complex.exp (L z) = F ξ z / F ξ₀ z from
      fun ξ => H _ ξ rfl
    intro n
    induction n with
    | zero =>
      intro ξ hξ
      have hξξ : ξ = ξ₀ := by
        funext s
        by_contra hs
        have hmem : s ∈ Finset.univ.filter fun s => ξ s ≠ ξ₀ s := by simp [hs]
        rw [Finset.card_eq_zero.mp hξ] at hmem
        simp at hmem
      rw [hξξ]
      exact ⟨fun _ => 0, continuousOn_const, rfl, fun z hz => by
        rw [Complex.exp_zero, div_self (hne _ z hz)]⟩
    | succ n ih =>
      intro ξ hξ
      obtain ⟨s, hs⟩ : (Finset.univ.filter fun s => ξ s ≠ ξ₀ s).Nonempty := by
        rw [← Finset.card_pos, hξ]; exact Nat.succ_pos n
      have hcard : (Finset.univ.filter fun t => Function.update ξ s (ξ₀ s) t ≠ ξ₀ t).card = n := by
        have hset : (Finset.univ.filter fun t => Function.update ξ s (ξ₀ s) t ≠ ξ₀ t) =
            (Finset.univ.filter fun t => ξ t ≠ ξ₀ t).erase s := by
          ext t
          by_cases hts : t = s
          · rw [hts]; simp
          · simp [hts]
        rw [hset, Finset.card_erase_of_mem hs, hξ]; rfl
      obtain ⟨L, hLc, hL0, hL⟩ := ih _ hcard
      have hξeq : Function.update (Function.update ξ s (ξ₀ s)) s (ξ s) = ξ := by
        rw [Function.update_idem, Function.update_eq_self]
      refine ⟨fun z => L z + g (Function.update ξ s (ξ₀ s)) s (ξ s) z, hLc.add (hgc _ _ _),
        by simp [hL0, hg0], fun z hz => ?_⟩
      rw [Complex.exp_add, hL z hz, (hg _ s (ξ s) z hz).1, hξeq, div_mul_div_comm,
        mul_comm (F (Function.update ξ s (ξ₀ s)) z) (F ξ z),
        mul_div_mul_right _ _ (hne _ z hz)]
  choose h hhc hh0 hh using hex
  refine ⟨h, fun ξ => ⟨hhc ξ, hh0 ξ⟩, ?_⟩
  have hexp : ∀ z ∈ Metric.ball x₀ ε, ∀ ξ ξ',
      Complex.exp (h ξ z - h ξ' z) = F ξ z / F ξ' z := by
    intro z hz ξ ξ'
    rw [Complex.exp_sub, hh ξ z hz, hh ξ' z hz]
    field_simp [hne ξ z hz, hne ξ' z hz, hne ξ₀ z hz]
  -- one coordinate: the difference is exactly the step logarithm (branch uniqueness)
  have hone : ∀ ξ (w : S) (b : Fin q), ∀ z ∈ Metric.ball x₀ ε,
      h (Function.update ξ w b) z - h ξ z = g ξ w b z := by
    intro ξ w b
    have hk := s3aux_log_unique (k := fun z => h (Function.update ξ w b) z - h ξ z - g ξ w b z)
      (((hhc _).sub (hhc _)).sub (hgc _ _ _)) (by simp [hh0, hg0]) (fun z hz => by
        rw [Complex.exp_sub, hexp z hz, (hg ξ w b z hz).1, div_self]
        exact div_ne_zero (hne _ z hz) (hne _ z hz))
    intro z hz
    have := hk z hz
    linear_combination this
  have hlip : ∀ n : ℕ, ∀ ξ ξ' : S → Fin q, (Finset.univ.filter fun s => ξ s ≠ ξ' s).card = n →
      ∀ z ∈ Metric.ball x₀ ε, ‖h ξ z - h ξ' z‖ ≤ α * n := by
    intro n
    induction n with
    | zero =>
      intro ξ ξ' hξ z hz
      have hξξ : ξ = ξ' := by
        funext s
        by_contra hs
        have hmem : s ∈ Finset.univ.filter fun s => ξ s ≠ ξ' s := by simp [hs]
        rw [Finset.card_eq_zero.mp hξ] at hmem
        simp at hmem
      rw [hξξ]; simp
    | succ n ih =>
      intro ξ ξ' hξ z hz
      obtain ⟨s, hs⟩ : (Finset.univ.filter fun s => ξ s ≠ ξ' s).Nonempty := by
        rw [← Finset.card_pos, hξ]; exact Nat.succ_pos n
      have hcard : (Finset.univ.filter fun t => Function.update ξ s (ξ' s) t ≠ ξ' t).card = n := by
        have hset : (Finset.univ.filter fun t => Function.update ξ s (ξ' s) t ≠ ξ' t) =
            (Finset.univ.filter fun t => ξ t ≠ ξ' t).erase s := by
          ext t
          by_cases hts : t = s
          · rw [hts]; simp
          · simp [hts]
        rw [hset, Finset.card_erase_of_mem hs, hξ]; rfl
      have h1 : ‖h (Function.update ξ s (ξ' s)) z - h ξ z‖ ≤ α := by
        rw [hone ξ s (ξ' s) z hz]; exact (hg ξ s (ξ' s) z hz).2
      have h2 := ih _ ξ' hcard z hz
      calc ‖h ξ z - h ξ' z‖ = ‖(h (Function.update ξ s (ξ' s)) z - h ξ' z) -
            (h (Function.update ξ s (ξ' s)) z - h ξ z)‖ := by ring_nf
        _ ≤ ‖h (Function.update ξ s (ξ' s)) z - h ξ' z‖ +
            ‖h (Function.update ξ s (ξ' s)) z - h ξ z‖ := norm_sub_le _ _
        _ ≤ α * n + α := add_le_add h2 h1
        _ = α * ((n + 1 : ℕ) : ℝ) := by push_cast; ring
  intro z hz ξ ξ'
  refine ⟨hexp z hz ξ ξ', ?_⟩
  rw [s3aux_ham_eq]
  exact hlip _ ξ ξ' rfl z hz

end

end PottsCIZeroFree


namespace PottsCIZeroFree

noncomputable section

/-! ## Constants of Lemma 3.2 -/

/-- Number of shells `L = ⌈64 max(C,1)⌉`. -/
def l32L (C : ℝ) : ℕ := ⌈64 * max C 1⌉₊

/-- `s = (Δ+1)^(L+1)` bounds every ball/shell with radius `≤ L+1`. -/
def l32s (Δ : ℕ) (C : ℝ) : ℕ := (Δ + 1) ^ (l32L C + 1)

/-- The logarithmic budget `α = 1/(16 s)`. -/
def l32α (Δ : ℕ) (C : ℝ) : ℝ := 1 / (16 * (l32s Δ C : ℝ))

/-- Degree bound `M = Δ s` of the interior polynomials. -/
def l32M (Δ : ℕ) (C : ℝ) : ℕ := Δ * l32s Δ C

/-- Number-of-terms bound `K = q^s` of the interior polynomials. -/
def l32K (q Δ : ℕ) (C : ℝ) : ℕ := q ^ l32s Δ C

/-- The radius `ε`. -/
def l32ε (q Δ : ℕ) (δ C : ℝ) : ℝ :=
  min (δ / (4 * Δ))
    (l32α Δ C * δ ^ l32M Δ C /
      (16 * ((l32K q Δ C : ℝ) * l32M Δ C * 2 ^ l32M Δ C + 1)))

theorem l32s_ge_one (Δ : ℕ) (C : ℝ) : (1 : ℝ) ≤ l32s Δ C := by
  unfold l32s
  exact_mod_cast Nat.one_le_pow _ _ (Nat.succ_pos Δ)

theorem l32α_pos (Δ : ℕ) (C : ℝ) : 0 < l32α Δ C := by
  unfold l32α
  have := l32s_ge_one Δ C
  positivity

theorem l32α_le (Δ : ℕ) (C : ℝ) : l32α Δ C ≤ 1 / 16 := by
  unfold l32α
  have := l32s_ge_one Δ C
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

theorem l32α_mul_s (Δ : ℕ) (C : ℝ) : l32α Δ C * l32s Δ C = 1 / 16 := by
  unfold l32α
  have := l32s_ge_one Δ C
  field_simp

theorem l32ε_pos (q : ℕ) {Δ : ℕ} (hΔ : 2 ≤ Δ) {δ : ℝ} (hδ : 0 < δ) (C : ℝ) :
    0 < l32ε q Δ δ C := by
  unfold l32ε
  have hΔ0 : (0 : ℝ) < Δ := by exact_mod_cast (by omega : 0 < Δ)
  have := l32α_pos Δ C
  apply lt_min
  · positivity
  · positivity

theorem l32ε_le_a (q Δ : ℕ) (δ C : ℝ) : l32ε q Δ δ C ≤ δ / (4 * Δ) := min_le_left _ _

theorem l32ε_le_b (q Δ : ℕ) (δ C : ℝ) :
    l32ε q Δ δ C ≤ l32α Δ C * δ ^ l32M Δ C /
      (16 * ((l32K q Δ C : ℝ) * l32M Δ C * 2 ^ l32M Δ C + 1)) := min_le_right _ _

/-! ## Elementary complex-analysis helpers -/

/-- Near `1`: nonzero, in the slit plane, and `‖log w‖ ≤ (3/2)‖w - 1‖`. -/
theorem l32_near_one {w : ℂ} (hw : ‖w - 1‖ ≤ 1 / 2) :
    w ≠ 0 ∧ w ∈ Complex.slitPlane ∧ ‖Complex.log w‖ ≤ 3 / 2 * ‖w - 1‖ := by
  have hre : 0 < w.re := by
    have h1 := Complex.abs_re_le_norm (w - 1)
    rw [Complex.sub_re, Complex.one_re] at h1
    have h2 := neg_abs_le (w.re - 1)
    linarith
  have hs : w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hre)
  refine ⟨Complex.slitPlane_ne_zero hs, hs, ?_⟩
  have := Complex.norm_log_one_add_half_le_self (z := w - 1) hw
  rwa [add_sub_cancel] at this

/-- An average of `exp u` with `‖u‖ ≤ 1/4` is within `1/2` of `1`. -/
theorem l32_avg_near_one {X : Type*} [Fintype X] (ν : X → ℝ) (hν : MarkovMixing.IsDist ν)
    (u : X → ℂ) (hu : ∀ ξ, ‖u ξ‖ ≤ 1 / 4) :
    ‖(∑ ξ, (ν ξ : ℂ) * Complex.exp (u ξ)) - 1‖ ≤ 1 / 2 := by
  have hsum : (∑ ξ, (ν ξ : ℂ)) = 1 := by
    rw [← Complex.ofReal_sum, hν.2, Complex.ofReal_one]
  have hrw : (∑ ξ, (ν ξ : ℂ) * Complex.exp (u ξ)) - 1 =
      ∑ ξ, (ν ξ : ℂ) * (Complex.exp (u ξ) - 1) := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hsum]
  rw [hrw]
  calc ‖∑ ξ, (ν ξ : ℂ) * (Complex.exp (u ξ) - 1)‖
        ≤ ∑ ξ, ‖(ν ξ : ℂ) * (Complex.exp (u ξ) - 1)‖ := norm_sum_le _ _
    _ ≤ ∑ ξ, ν ξ * (1 / 2) := by
      apply Finset.sum_le_sum
      intro ξ _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hν.1 ξ)]
      apply mul_le_mul_of_nonneg_left _ (hν.1 ξ)
      have := Complex.norm_exp_sub_one_le (x := u ξ) (by linarith [hu ξ])
      linarith [hu ξ]
    _ = 1 / 2 := by rw [← Finset.sum_mul, hν.2]; ring

/-- A positive combination of exponentials with arguments in `(-π/2, π/2)` is nonzero. -/
theorem l32_sum_ne_zero {ι : Type*} [Fintype ι] [Nonempty ι] (c : ι → ℝ) (hc : ∀ i, 0 < c i)
    (w : ι → ℂ) (hw : ∀ i, |(w i).im| < Real.pi / 2) :
    (∑ i, (c i : ℂ) * Complex.exp (w i)) ≠ 0 := by
  intro h0
  have hre : (∑ i, (c i : ℂ) * Complex.exp (w i)).re = 0 := by rw [h0, Complex.zero_re]
  rw [Complex.re_sum] at hre
  have hpos : 0 < ∑ i, ((c i : ℂ) * Complex.exp (w i)).re := by
    apply Finset.sum_pos _ Finset.univ_nonempty
    intro i _
    rw [Complex.re_ofReal_mul, Complex.exp_re]
    have := abs_lt.mp (hw i)
    exact mul_pos (hc i) (mul_pos (Real.exp_pos _)
      (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩))
  linarith

/-- Lemma 3.1 for shell colorings with the Hamming distance `ham`. -/
theorem l32_cavg {S : Type*} [Fintype S] [DecidableEq S] {q : ℕ} (ν₀ ν₁ : (S → Fin q) → ℝ)
    (hν₀ : MarkovMixing.IsDist ν₀) (hν₁ : MarkovMixing.IsDist ν₁)
    (A γ : ℝ) (hA : 0 ≤ A) (hγ : γ ∈ Set.Icc (0 : ℝ) (1 / 8)) (h η η' : (S → Fin q) → ℂ)
    (h10 : ∀ ξ ξ', ‖h ξ - h ξ'‖ ≤ A * ham ξ ξ')
    (h11 : ∀ ξ ξ', ‖h ξ - h ξ'‖ ≤ 1 / 8)
    (h12 : ∀ ξ, ‖η ξ‖ ≤ γ ∧ ‖η' ξ‖ ≤ γ) (ξs : S → Fin q) :
    ‖Complex.log (∑ ξ, (ν₀ ξ : ℂ) * Complex.exp (h ξ - h ξs + η ξ)) -
        Complex.log (∑ ξ, (ν₁ ξ : ℂ) * Complex.exp (h ξ - h ξs + η' ξ))‖ ≤
      2 * A * MarkovMixing.transportDist (fun a b => ham a b) ν₀ ν₁ + 4 * γ := by
  have hd : ∀ ξ ξ' : Hamming (fun _ : S => Fin q),
      dist ξ ξ' = ham (Hamming.ofHamming ξ) (Hamming.ofHamming ξ') := by
    intro ξ ξ'
    rw [Hamming.dist_eq_hammingDist, ham, hammingDist, Set.ncard_eq_toFinset_card']
    congr 2
    ext u; simp
  have := (lemma_3_1 (X := Hamming (fun _ : S => Fin q)) ν₀ ν₁ hν₀ hν₁ A γ hA hγ h η η'
    (fun ξ ξ' => by rw [hd]; exact h10 ξ ξ') h11 h12).2.2 ξs
  have hfun : (fun a b : Hamming (fun _ : S => Fin q) => dist a b) =
      (fun a b => ham (q := q) (α := S) a b) := by
    funext a b; exact hd a b
  rw [hfun] at this
  exact this

/-! ## Combinatorial helpers -/

theorem l32_ham_le {S : Type*} [Fintype S] {q : ℕ} (ξ ξ' : S → Fin q) :
    ham ξ ξ' ≤ Fintype.card S := by
  unfold ham
  have := Set.ncard_le_ncard (Set.subset_univ {u : S | ξ u ≠ ξ' u}) (Set.toFinite _)
  rw [Set.ncard_univ, Nat.card_eq_fintype_card] at this
  exact_mod_cast this

theorem l32_card_shell {V : Type*} [Fintype V] (G : SimpleGraph V) (Δ : ℕ) (hG : MaxDegLE G Δ)
    (Λ : Set V) (v : V) (r : ℕ) :
    Fintype.card {w // w ∈ s3Shell G Λ v r} ≤ (Δ + 1) ^ r := by
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  exact (Set.ncard_le_ncard (s3_shell_subset_ball G Λ v r) (Set.toFinite _)).trans
    (s3_ball_card G Δ hG Λ v r)

theorem l32_bc_le {V : Type*} [Fintype V] (G : SimpleGraph V) (Δ : ℕ) (hG : MaxDegLE G Δ)
    (Λ : Set V) {q : ℕ} (τ : V → Fin q) (v : V) (c : Fin q) :
    boundaryCount G Λ τ v c ≤ Δ :=
  (Set.ncard_le_ncard (fun _ hp => hp.2.1) (Set.toFinite _)).trans (hG v)

/-- One of the shells `r ∈ [2, L+1]` has transport cost `≤ 1/64`. -/
theorem l32_shell_exists {V : Type*} [Fintype V] (G : SimpleGraph V) (Λ : Set V) {q : ℕ}
    (τ : V → Fin q) {v : V} (hv : v ∉ Λ) (a b : Fin q) {x : ℝ} (hx : 0 ≤ x)
    (hpa : 0 < normPinnedAt G (childSet Λ v) (childPin τ v a) x)
    (hpb : 0 < normPinnedAt G (childSet Λ v) (childPin τ v b) x) (C : ℝ)
    (hW : childW1 G Λ τ v a b x ≤ C) :
    ∃ r, 2 ≤ r ∧ r ≤ l32L C + 1 ∧
      MarkovMixing.transportDist (fun ξ ξ' => ham ξ ξ') (s3Nu G Λ τ v r a x)
        (s3Nu G Λ τ v r b x) ≤ 1 / 64 := by
  have hsum := s3_shell_sum G Λ τ hv a b hx hpa hpb (l32L C)
  have hL : 64 * max C 1 ≤ (l32L C : ℝ) := Nat.le_ceil _
  have hC1 : C ≤ max C 1 := le_max_left _ _
  have hC2 : (1 : ℝ) ≤ max C 1 := le_max_right _ _
  have hL1 : 1 ≤ l32L C := by
    have : (1 : ℝ) ≤ l32L C := by linarith
    exact_mod_cast this
  obtain ⟨r, hr, hle⟩ := Finset.exists_le_of_sum_le (s := Finset.Icc 2 (l32L C + 1))
    (f := fun r => MarkovMixing.transportDist (fun ξ ξ' => ham ξ ξ') (s3Nu G Λ τ v r a x)
      (s3Nu G Λ τ v r b x))
    (g := fun _ => (1 / 64 : ℝ)) ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ (by
      refine le_trans hsum ?_
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      have : (l32L C + 1 + 1 - 2 : ℕ) = l32L C := by omega
      rw [this]
      linarith)
  rw [Finset.mem_Icc] at hr
  exact ⟨r, hr.1, hr.2, hle⟩

/-- Local bound on the interior polynomial `D_{c,ξ}`. -/
theorem l32_D_close {V : Type*} [Fintype V] {q Δ : ℕ} (hq : 0 < q) (hΔ : 2 ≤ Δ) {δ : ℝ}
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) (C : ℝ) (G : SimpleGraph V) (hG : MaxDegLE G Δ)
    (Λ : Set V) (τ : V → Fin q) (v : V) {r : ℕ} (hrL : r ≤ l32L C + 1) (c : Fin q)
    (ξ : {w // w ∈ s3Shell G Λ v r} → Fin q) {x : ℝ} (hx : x ∈ Set.Icc δ 1) :
    0 < s3DAt G Λ τ v r c ξ x ∧ ∀ z ∈ Metric.ball (x : ℂ) (l32ε q Δ δ C),
      ‖(s3D G Λ τ v r c ξ).eval z / (s3D G Λ τ v r c ξ).eval (x : ℂ) - 1‖ ≤ l32α Δ C / 16 := by
  obtain ⟨hδ0, hδ1⟩ := hδ
  obtain ⟨hcard, hexp⟩ := s3_D_shape G Δ hG Λ hq τ v r c ξ
  have hK : Fintype.card ({w // w ∈ s3Ball G Λ v (r - 1) ∧ w ≠ v} → Fin q) ≤ l32K q Δ C :=
    hcard.trans (Nat.pow_le_pow_right hq (Nat.pow_le_pow_right (by omega) hrL))
  have hM : ∀ φ, s3LocExp G Λ τ v r c ξ φ ≤ l32M Δ C := fun φ =>
    (hexp φ).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hrL))
  have : Nonempty ({w // w ∈ s3Ball G Λ v (r - 1) ∧ w ≠ v} → Fin q) := ⟨fun _ => ⟨0, hq⟩⟩
  have hlow : δ ^ l32M Δ C ≤ s3DAt G Λ τ v r c ξ x :=
    s3_sumpow_lower (s3LocExp G Λ τ v r c ξ) (l32M Δ C) hM hδ0 hx
  have hδM : 0 < δ ^ l32M Δ C := pow_pos hδ0 _
  have hDx : 0 < s3DAt G Λ τ v r c ξ x := lt_of_lt_of_le hδM hlow
  refine ⟨hDx, fun z hz => ?_⟩
  have hzx : ‖z - x‖ < l32ε q Δ δ C := by rwa [Metric.mem_ball, dist_eq_norm] at hz
  have hεb := l32ε_le_b q Δ δ C
  have hεa := l32ε_le_a q Δ δ C
  have hΔ0 : (2 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hεa' : δ / (4 * Δ) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  have hx0 : 0 ≤ x := le_trans hδ0.le hx.1
  have hxn : ‖(x : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hx0]; exact hx.2
  have hz1 : ‖z - x‖ ≤ 1 := by linarith
  have hpert := s3_sumpow_perturb (s3LocExp G Λ τ v r c ξ) (l32K q Δ C) (l32M Δ C) hK hM hxn hz1
  have hDdef : s3D G Λ τ v r c ξ = ∑ φ, Polynomial.X ^ s3LocExp G Λ τ v r c ξ φ := rfl
  rw [← hDdef, s3_D_eval_real] at hpert
  rw [s3_D_eval_real]
  have hDxC : (s3DAt G Λ τ v r c ξ x : ℂ) ≠ 0 := by exact_mod_cast hDx.ne'
  have e : (s3D G Λ τ v r c ξ).eval z / (s3DAt G Λ τ v r c ξ x : ℂ) - 1 =
      ((s3D G Λ τ v r c ξ).eval z - (s3DAt G Λ τ v r c ξ x : ℂ)) /
        (s3DAt G Λ τ v r c ξ x : ℂ) := by
    field_simp
  rw [e, norm_div, Complex.norm_real, Real.norm_of_nonneg hDx.le, div_le_iff₀ hDx]
  set T : ℝ := (l32K q Δ C : ℝ) * l32M Δ C * 2 ^ l32M Δ C with hT
  have hT0 : 0 ≤ T := by positivity
  have hα0 := l32α_pos Δ C
  have h1 : l32ε q Δ δ C * (16 * (T + 1)) ≤ l32α Δ C * δ ^ l32M Δ C :=
    (le_div_iff₀ (by positivity)).mp hεb
  have h2 : T * ‖z - x‖ ≤ T * l32ε q Δ δ C := mul_le_mul_of_nonneg_left hzx.le hT0
  have h3 : l32α Δ C * δ ^ l32M Δ C ≤ l32α Δ C * s3DAt G Λ τ v r c ξ x :=
    mul_le_mul_of_nonneg_left hlow hα0.le
  have hε0 : 0 ≤ l32ε q Δ δ C := le_trans (norm_nonneg _) hzx.le
  have h4 : l32ε q Δ δ C * (16 * (T + 1)) = 16 * (T * l32ε q Δ δ C) + 16 * l32ε q Δ δ C := by
    ring
  linarith

/-! ## The response predicate -/

/-- The `(R)` part of the claim at `(Λ, τ, x)`, vertex `v` and colors `a, b`. -/
def l32Resp {V : Type*} [Fintype V] (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q)
    (x ε α : ℝ) (v : V) (a b : Fin q) : Prop :=
  ∃ g : ℂ → ℂ, ContinuousOn g (Metric.ball (x : ℂ) ε) ∧ g x = 0 ∧
    ∀ z ∈ Metric.ball (x : ℂ) ε,
      Complex.exp (g z) =
        ((normPinnedPoly G (childSet Λ v) (childPin τ v a)).eval z /
            (normPinnedPoly G (childSet Λ v) (childPin τ v a)).eval (x : ℂ)) /
          ((normPinnedPoly G (childSet Λ v) (childPin τ v b)).eval z /
            (normPinnedPoly G (childSet Λ v) (childPin τ v b)).eval (x : ℂ)) ∧
      ‖g z‖ ≤ α

theorem l32_alg {Dz Ez Esz Exs Ex Dx P : ℂ} (h1 : Esz ≠ 0) (h2 : Exs ≠ 0) (h3 : Ex ≠ 0)
    (h4 : Dx ≠ 0) (h5 : P ≠ 0) :
    Dz * Ez = Esz / Exs * (Dx * Ex / P * (Ez / Ex / (Esz / Exs) * (Dz / Dx))) * P := by
  field_simp

/-- The shell-average step `(R)` for a fixed good shell `r`. -/
theorem l32_R_core {V : Type*} [Fintype V] {q Δ : ℕ} (hq : 0 < q) (hΔ : 2 ≤ Δ) {δ : ℝ}
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) (C : ℝ)
    (G : SimpleGraph V) (hG : MaxDegLE G Δ) (Λ : Set V) (τ : V → Fin q) {x : ℝ}
    (hx : x ∈ Set.Icc δ 1) {v : V} (hv : v ∉ Λ) (a b : Fin q) {r : ℕ} (hr1 : 1 ≤ r)
    (hrL : r ≤ l32L C + 1)
    (hWr : MarkovMixing.transportDist (fun ξ ξ' => ham ξ ξ') (s3Nu G Λ τ v r a x)
      (s3Nu G Λ τ v r b x) ≤ 1 / 64)
    (hZ : ∀ (Λ' : Set V) (τ' : V → Fin q),
      Fintype.card {u // u ∉ Λ'} < Fintype.card {u // u ∉ Λ} →
      ∀ z ∈ Metric.ball (x : ℂ) (l32ε q Δ δ C), (normPinnedPoly G Λ' τ').eval z ≠ 0)
    (hR : ∀ (Λ' : Set V) (τ' : V → Fin q),
      Fintype.card {u // u ∉ Λ'} < Fintype.card {u // u ∉ Λ} →
      ∀ w, w ∉ Λ' → ∀ a b : Fin q, l32Resp G Λ' τ' x (l32ε q Δ δ C) (l32α Δ C) w a b) :
    l32Resp G Λ τ x (l32ε q Δ δ C) (l32α Δ C) v a b := by
  have hx0 : 0 < x := lt_of_lt_of_le hδ.1 hx.1
  have hα0 : 0 < l32α Δ C := l32α_pos Δ C
  have hα16 : l32α Δ C ≤ 1 / 16 := l32α_le Δ C
  have hpos : ∀ c, 0 < normPinnedAt G (childSet Λ v) (childPin τ v c) x :=
    fun c => s3_normPinnedAt_pos _ _ hq _ hx0
  have hEpos : ∀ ξ : {w // w ∈ s3Shell G Λ v r} → Fin q,
      0 < normPinnedAt G (Λ ∪ s3Ball G Λ v r) (s3ExtPin G Λ τ v r ξ) x :=
    fun ξ => s3_normPinnedAt_pos _ _ hq _ hx0
  have hEx : ∀ ξ : {w // w ∈ s3Shell G Λ v r} → Fin q,
      (normPinnedPoly G (Λ ∪ s3Ball G Λ v r) (s3ExtPin G Λ τ v r ξ)).eval (x : ℂ) =
        (normPinnedAt G (Λ ∪ s3Ball G Λ v r) (s3ExtPin G Λ τ v r ξ) x : ℂ) :=
    fun ξ => s3_eval_real _ _ _ _
  have hExne : ∀ ξ : {w // w ∈ s3Shell G Λ v r} → Fin q,
      (normPinnedPoly G (Λ ∪ s3Ball G Λ v r) (s3ExtPin G Λ τ v r ξ)).eval (x : ℂ) ≠ 0 := by
    intro ξ; rw [hEx]; exact_mod_cast (hEpos ξ).ne'
  have hEz : ∀ ξ : {w // w ∈ s3Shell G Λ v r} → Fin q, ∀ z ∈ Metric.ball (x : ℂ) (l32ε q Δ δ C),
      (normPinnedPoly G (Λ ∪ s3Ball G Λ v r) (s3ExtPin G Λ τ v r ξ)).eval z ≠ 0 := by
    intro ξ z hz
    exact hZ _ _ (by
      have := s3_card_ext G Λ hv r
      simp only [← Nat.card_eq_fintype_card] at this ⊢
      omega) z hz
  obtain ⟨F, hFdef⟩ : ∃ F : ({w // w ∈ s3Shell G Λ v r} → Fin q) → ℂ → ℂ, ∀ ξ z, F ξ z =
      (normPinnedPoly G (Λ ∪ s3Ball G Λ v r) (s3ExtPin G Λ τ v r ξ)).eval z /
        (normPinnedPoly G (Λ ∪ s3Ball G Λ v r) (s3ExtPin G Λ τ v r ξ)).eval (x : ℂ) :=
    ⟨_, fun _ _ => rfl⟩
  have hFc : ∀ ξ, ContinuousOn (F ξ) (Metric.ball (x : ℂ) (l32ε q Δ δ C)) := by
    intro ξ
    rw [show F ξ = _ from funext (hFdef ξ)]
    exact ((Polynomial.continuous _).div_const _).continuousOn
  have hFne : ∀ ξ, ∀ z ∈ Metric.ball (x : ℂ) (l32ε q Δ δ C), F ξ z ≠ 0 := fun ξ z hz => by
    rw [hFdef]; exact div_ne_zero (hEz ξ z hz) (hExne ξ)
  have hF1 : ∀ ξ, F ξ x = 1 := fun ξ => by rw [hFdef]; exact div_self (hExne ξ)
  have hstep : ∀ (ξ : {w // w ∈ s3Shell G Λ v r} → Fin q) (w : {w // w ∈ s3Shell G Λ v r})
      (b' : Fin q), ∃ g : ℂ → ℂ,
      ContinuousOn g (Metric.ball (x : ℂ) (l32ε q Δ δ C)) ∧ g x = 0 ∧
      ∀ z ∈ Metric.ball (x : ℂ) (l32ε q Δ δ C),
        Complex.exp (g z) = F (Function.update ξ w b') z / F ξ z ∧ ‖g z‖ ≤ l32α Δ C := by
    intro ξ w b'
    obtain ⟨hw, hpoly, -, hcard⟩ := s3_ext_child G Λ τ hv hr1 ξ w b'
    obtain ⟨-, hpoly', -, -⟩ := s3_ext_child G Λ τ hv hr1 ξ w (ξ w)
    rw [Function.update_eq_self] at hpoly'
    obtain ⟨g, hgc, hg0, hg⟩ := hR _ _ (by
      simp only [← Nat.card_eq_fintype_card] at hcard ⊢
      omega) w.1 hw b' (ξ w)
    refine ⟨g, hgc, hg0, fun z hz => ?_⟩
    obtain ⟨hge, hgn⟩ := hg z hz
    refine ⟨?_, hgn⟩
    rw [hge, hFdef, hFdef, hpoly, hpoly']
  obtain ⟨h, hh0, hh⟩ :=
    s3_ext_log F (x : ℂ) (l32ε q Δ δ C) (l32α Δ C) hα0.le hFc hFne hF1 hstep
  have hhx : ∀ ξ, h ξ x = 0 := fun ξ => (hh0 ξ).2
  -- shell size
  have hS : (Fintype.card {w // w ∈ s3Shell G Λ v r} : ℝ) ≤ l32s Δ C := by
    have h1 := l32_card_shell G Δ hG Λ v r
    have h2 : (Δ + 1) ^ r ≤ l32s Δ C := Nat.pow_le_pow_right (by omega) hrL
    exact_mod_cast h1.trans h2
  have hhd : ∀ z ∈ Metric.ball (x : ℂ) (l32ε q Δ δ C), ∀ ξ ξ', ‖h ξ z - h ξ' z‖ ≤ 1 / 16 := by
    intro z hz ξ ξ'
    calc ‖h ξ z - h ξ' z‖ ≤ l32α Δ C * ham ξ ξ' := (hh z hz ξ ξ').2
      _ ≤ l32α Δ C * l32s Δ C := by
          apply mul_le_mul_of_nonneg_left _ hα0.le
          exact (l32_ham_le ξ ξ').trans hS
      _ = 1 / 16 := l32α_mul_s Δ C
  -- the interior polynomials
  have hD := fun c ξ => l32_D_close hq hΔ hδ C G hG Λ τ v hrL c ξ hx
  have hDxne : ∀ c ξ, (s3D G Λ τ v r c ξ).eval (x : ℂ) ≠ 0 := fun c ξ => by
    rw [s3_D_eval_real]; exact_mod_cast (hD c ξ).1.ne'
  have hDnear : ∀ c ξ, ∀ z ∈ Metric.ball (x : ℂ) (l32ε q Δ δ C),
      ‖(s3D G Λ τ v r c ξ).eval z / (s3D G Λ τ v r c ξ).eval (x : ℂ) - 1‖ ≤ 1 / 2 :=
    fun c ξ z hz => ((hD c ξ).2 z hz).trans (by linarith)
  obtain ⟨η, hηdef⟩ : ∃ η : Fin q → ({w // w ∈ s3Shell G Λ v r} → Fin q) → ℂ → ℂ, ∀ c ξ z,
      η c ξ z = Complex.log ((s3D G Λ τ v r c ξ).eval z / (s3D G Λ τ v r c ξ).eval (x : ℂ)) :=
    ⟨_, fun _ _ _ => rfl⟩
  have hηexp : ∀ c ξ, ∀ z ∈ Metric.ball (x : ℂ) (l32ε q Δ δ C), Complex.exp (η c ξ z) =
      (s3D G Λ τ v r c ξ).eval z / (s3D G Λ τ v r c ξ).eval (x : ℂ) := fun c ξ z hz => by
    rw [hηdef]; exact Complex.exp_log (l32_near_one (hDnear c ξ z hz)).1
  have hηnorm : ∀ c ξ, ∀ z ∈ Metric.ball (x : ℂ) (l32ε q Δ δ C), ‖η c ξ z‖ ≤ l32α Δ C / 8 :=
    fun c ξ z hz => by
    rw [hηdef]
    calc _ ≤ 3 / 2 * ‖(s3D G Λ τ v r c ξ).eval z / (s3D G Λ τ v r c ξ).eval (x : ℂ) - 1‖ :=
          (l32_near_one (hDnear c ξ z hz)).2.2
      _ ≤ 3 / 2 * (l32α Δ C / 16) := by
          apply mul_le_mul_of_nonneg_left ((hD c ξ).2 z hz) (by norm_num)
      _ ≤ l32α Δ C / 8 := by linarith
  have hηcont : ∀ c ξ, ContinuousOn (η c ξ) (Metric.ball (x : ℂ) (l32ε q Δ δ C)) := fun c ξ => by
    rw [show η c ξ = _ from funext (hηdef c ξ)]
    exact ((Polynomial.continuous _).div_const _).continuousOn.clog
      (fun z hz => (l32_near_one (hDnear c ξ z hz)).2.1)
  have hηx : ∀ c ξ, η c ξ x = 0 := fun c ξ => by
    rw [hηdef, div_self (hDxne c ξ), Complex.log_one]
  -- the shell averages
  let ξs : {w // w ∈ s3Shell G Λ v r} → Fin q := fun _ => ⟨0, hq⟩
  have hνd : ∀ c, MarkovMixing.IsDist (s3Nu G Λ τ v r c x) :=
    fun c => s3_nu_dist G Λ τ hv hr1 c hx0.le (hpos c)
  obtain ⟨avg, havgdef⟩ : ∃ avg : Fin q → ℂ → ℂ, ∀ c z, avg c z =
      ∑ ξ, (s3Nu G Λ τ v r c x ξ : ℂ) * Complex.exp (h ξ z - h ξs z + η c ξ z) :=
    ⟨_, fun _ _ => rfl⟩
  have hu : ∀ c, ∀ z ∈ Metric.ball (x : ℂ) (l32ε q Δ δ C), ∀ ξ,
      ‖h ξ z - h ξs z + η c ξ z‖ ≤ 1 / 4 := by
    intro c z hz ξ
    calc _ ≤ ‖h ξ z - h ξs z‖ + ‖η c ξ z‖ := norm_add_le _ _
      _ ≤ 1 / 16 + l32α Δ C / 8 := add_le_add (hhd z hz ξ ξs) (hηnorm c ξ z hz)
      _ ≤ 1 / 4 := by linarith
  have havg1 : ∀ c, ∀ z ∈ Metric.ball (x : ℂ) (l32ε q Δ δ C), ‖avg c z - 1‖ ≤ 1 / 2 :=
    fun c z hz => by
    rw [havgdef]; exact l32_avg_near_one _ (hνd c) _ (hu c z hz)
  have havgc : ∀ c, ContinuousOn (avg c) (Metric.ball (x : ℂ) (l32ε q Δ δ C)) := fun c => by
    rw [show avg c = _ from funext (havgdef c)]
    exact continuousOn_finsetSum _ (fun ξ _ =>
      continuousOn_const.mul ((((hh0 ξ).1.sub (hh0 ξs).1).add (hηcont c ξ)).cexp))
  have havgx : ∀ c, avg c x = 1 := fun c => by
    rw [havgdef]
    simp only [hhx, hηx, sub_self, add_zero, Complex.exp_zero, mul_one]
    rw [← Complex.ofReal_sum, (hνd c).2, Complex.ofReal_one]
  -- the separator identity in ratio form
  have hratio : ∀ c, ∀ z ∈ Metric.ball (x : ℂ) (l32ε q Δ δ C),
      (normPinnedPoly G (childSet Λ v) (childPin τ v c)).eval z /
        (normPinnedPoly G (childSet Λ v) (childPin τ v c)).eval (x : ℂ) = F ξs z * avg c z := by
    intro c z hz
    have hPx := s3_eval_real G (childSet Λ v) (childPin τ v c) x
    have hPne : (normPinnedAt G (childSet Λ v) (childPin τ v c) x : ℂ) ≠ 0 := by
      exact_mod_cast (hpos c).ne'
    rw [hPx, div_eq_iff hPne, s3_separator G Λ τ hv hr1 c, Polynomial.eval_finsetSum, havgdef,
      Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro ξ _
    rw [Polynomial.eval_mul]
    have he1 : Complex.exp (h ξ z - h ξs z) = F ξ z / F ξs z := (hh z hz ξ ξs).1
    have hEsz := hEz ξs z hz
    have hExs := hExne ξs
    have hExξ := hExne ξ
    rw [Complex.exp_add, he1, hηexp c ξ z hz, hFdef ξ z, hFdef ξs z, s3_D_eval_real,
      hEx ξ, hEx ξs]
    unfold s3Nu
    push_cast
    exact l32_alg hEsz (by exact_mod_cast (hEpos ξs).ne') (by exact_mod_cast (hEpos ξ).ne')
      (by exact_mod_cast (hD c ξ).1.ne') hPne
  -- Lemma 3.1
  have hlog : ∀ z ∈ Metric.ball (x : ℂ) (l32ε q Δ δ C),
      ‖Complex.log (avg a z) - Complex.log (avg b z)‖ ≤ l32α Δ C := by
    intro z hz
    have key : ‖Complex.log (∑ ξ, (s3Nu G Λ τ v r a x ξ : ℂ) * Complex.exp (h ξ z - h ξs z + η a ξ z)) -
        Complex.log (∑ ξ, (s3Nu G Λ τ v r b x ξ : ℂ) * Complex.exp (h ξ z - h ξs z + η b ξ z))‖ ≤
        2 * l32α Δ C * MarkovMixing.transportDist (fun ξ ξ' => ham ξ ξ')
          (s3Nu G Λ τ v r a x) (s3Nu G Λ τ v r b x) + 4 * (l32α Δ C / 8) :=
      l32_cavg (s3Nu G Λ τ v r a x) (s3Nu G Λ τ v r b x) (hνd a) (hνd b) (l32α Δ C)
        (l32α Δ C / 8) hα0.le ⟨by linarith, by linarith⟩ (fun ξ => h ξ z) (fun ξ => η a ξ z)
        (fun ξ => η b ξ z) (fun ξ ξ' => (hh z hz ξ ξ').2)
        (fun ξ ξ' => (hhd z hz ξ ξ').trans (by norm_num))
        (fun ξ => ⟨hηnorm a ξ z hz, hηnorm b ξ z hz⟩) ξs
    rw [havgdef, havgdef]
    have hW2 := mul_le_mul_of_nonneg_left hWr (by linarith : (0 : ℝ) ≤ 2 * l32α Δ C)
    calc _ ≤ 2 * l32α Δ C * MarkovMixing.transportDist (fun ξ ξ' => ham ξ ξ')
          (s3Nu G Λ τ v r a x) (s3Nu G Λ τ v r b x) + 4 * (l32α Δ C / 8) := key
      _ ≤ l32α Δ C := by linarith
  refine ⟨fun z => Complex.log (avg a z) - Complex.log (avg b z), ?_, ?_, ?_⟩
  · exact ((havgc a).clog (fun z hz => (l32_near_one (havg1 a z hz)).2.1)).sub
      ((havgc b).clog (fun z hz => (l32_near_one (havg1 b z hz)).2.1))
  · simp only [havgx, Complex.log_one, sub_self]
  · intro z hz
    refine ⟨?_, hlog z hz⟩
    rw [Complex.exp_sub, Complex.exp_log (l32_near_one (havg1 a z hz)).1,
      Complex.exp_log (l32_near_one (havg1 b z hz)).1, hratio a z hz, hratio b z hz,
      mul_div_mul_left _ _ (hFne ξs z hz)]


/-- The `(R)` step: coupling independence picks a good shell, then `l32_R_core`. -/
theorem l32_R_step {V : Type*} [Fintype V] {q Δ : ℕ} (hq : 0 < q) (hΔ : 2 ≤ Δ) {δ : ℝ}
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {C : ℝ}
    (G : SimpleGraph V) (hG : MaxDegLE G Δ) (Λ : Set V) (τ : V → Fin q) {x : ℝ}
    (hx : x ∈ Set.Icc δ 1) {v : V} (hv : v ∉ Λ) (a b : Fin q)
    (hW : childW1 G Λ τ v a b x ≤ C)
    (hZ : ∀ (Λ' : Set V) (τ' : V → Fin q),
      Fintype.card {u // u ∉ Λ'} < Fintype.card {u // u ∉ Λ} →
      ∀ z ∈ Metric.ball (x : ℂ) (l32ε q Δ δ C), (normPinnedPoly G Λ' τ').eval z ≠ 0)
    (hR : ∀ (Λ' : Set V) (τ' : V → Fin q),
      Fintype.card {u // u ∉ Λ'} < Fintype.card {u // u ∉ Λ} →
      ∀ w, w ∉ Λ' → ∀ a b : Fin q, l32Resp G Λ' τ' x (l32ε q Δ δ C) (l32α Δ C) w a b) :
    l32Resp G Λ τ x (l32ε q Δ δ C) (l32α Δ C) v a b := by
  have hx0 : 0 < x := lt_of_lt_of_le hδ.1 hx.1
  obtain ⟨r, hr2, hrL, hWr⟩ := l32_shell_exists G Λ τ hv a b hx0.le
    (s3_normPinnedAt_pos _ _ hq _ hx0) (s3_normPinnedAt_pos _ _ hq _ hx0) C hW
  exact l32_R_core hq hΔ hδ C G hG Λ τ hx hv a b (by omega) hrL hWr hZ hR

/-- The parent step `(Z)`: the color recursion and a half-plane argument. -/
theorem l32_Z_step {V : Type*} [Fintype V] {q Δ : ℕ} (hq : 0 < q) (hΔ : 2 ≤ Δ) {δ : ℝ}
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) (C : ℝ) (G : SimpleGraph V) (hG : MaxDegLE G Δ) (Λ : Set V)
    (τ : V → Fin q) {x : ℝ} (hx : x ∈ Set.Icc δ 1)
    (hZc : ∀ (Λ' : Set V) (τ' : V → Fin q),
      Fintype.card {u // u ∉ Λ'} < Fintype.card {u // u ∉ Λ} →
      ∀ z ∈ Metric.ball (x : ℂ) (l32ε q Δ δ C), (normPinnedPoly G Λ' τ').eval z ≠ 0)
    (hR : ∀ v, v ∉ Λ → ∀ a b : Fin q, l32Resp G Λ τ x (l32ε q Δ δ C) (l32α Δ C) v a b) :
    ∀ z ∈ Metric.ball (x : ℂ) (l32ε q Δ δ C), (normPinnedPoly G Λ τ).eval z ≠ 0 := by
  intro z hz
  have hx0 : 0 < x := lt_of_lt_of_le hδ.1 hx.1
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
  have hzx : ‖z - x‖ < l32ε q Δ δ C := by rwa [Metric.mem_ball, dist_eq_norm] at hz
  have hε1 := l32ε_le_a q Δ δ C
  have hΔr : (2 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hΔ0 : (0 : ℝ) < Δ := by linarith
  have hzx' : ‖z / x - 1‖ ≤ 1 / (4 * Δ) := by
    have e : z / x - 1 = (z - x) / x := by field_simp
    rw [e, norm_div, Complex.norm_real, Real.norm_of_nonneg hx0.le, div_le_iff₀ hx0]
    have : δ / (4 * Δ) ≤ 1 / (4 * Δ) * x := by
      rw [div_mul_eq_mul_div, one_mul]
      exact div_le_div_of_nonneg_right hx.1 (by positivity)
    linarith
  have h4Δ : 1 / (4 * (Δ : ℝ)) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  obtain ⟨hzx0, -, hlogzx⟩ := l32_near_one (w := z / x) (by linarith)
  have hz0 : z ≠ 0 := fun h => hzx0 (by rw [h, zero_div])
  by_cases hfree : ∃ v, v ∉ Λ
  swap
  · push Not at hfree
    have : IsEmpty {u // u ∉ Λ} := ⟨fun u => u.2 (hfree u.1)⟩
    unfold normPinnedPoly
    rw [Polynomial.eval_finsetSum, Fintype.sum_unique, Polynomial.eval_pow, Polynomial.eval_X]
    exact pow_ne_zero _ hz0
  obtain ⟨v, hv⟩ := hfree
  have hcard := s3_card_child Λ hv
  have hPpos : ∀ c, 0 < normPinnedAt G (childSet Λ v) (childPin τ v c) x :=
    fun c => s3_normPinnedAt_pos _ _ hq _ hx0
  have hPx : ∀ c, (normPinnedPoly G (childSet Λ v) (childPin τ v c)).eval (x : ℂ) =
      (normPinnedAt G (childSet Λ v) (childPin τ v c) x : ℂ) := fun c => s3_eval_real _ _ _ _
  have hPne : ∀ c, (normPinnedAt G (childSet Λ v) (childPin τ v c) x : ℂ) ≠ 0 :=
    fun c => by exact_mod_cast (hPpos c).ne'
  have hcz : ∀ c, (normPinnedPoly G (childSet Λ v) (childPin τ v c)).eval z ≠ 0 := fun c =>
    hZc _ _ (by
      simp only [← Nat.card_eq_fintype_card] at hcard ⊢
      omega) z hz
  obtain ⟨R0, hR0⟩ : ∃ R0 : ℂ, R0 = (normPinnedPoly G (childSet Λ v) (childPin τ v ⟨0, hq⟩)).eval z /
      (normPinnedAt G (childSet Λ v) (childPin τ v ⟨0, hq⟩) x : ℂ) := ⟨_, rfl⟩
  have hR0ne : R0 ≠ 0 := by rw [hR0]; exact div_ne_zero (hcz _) (hPne _)
  have hg : ∀ c, ∃ g : ℂ, Complex.exp g =
      (normPinnedPoly G (childSet Λ v) (childPin τ v c)).eval z /
        (normPinnedAt G (childSet Λ v) (childPin τ v c) x : ℂ) / R0 ∧ ‖g‖ ≤ l32α Δ C := by
    intro c
    obtain ⟨g, -, -, hg⟩ := hR v hv c ⟨0, hq⟩
    obtain ⟨h1, h2⟩ := hg z hz
    refine ⟨g z, ?_, h2⟩
    rw [h1, hPx, hPx, hR0]
  choose gc hgc using hg
  rw [s3_color_rec G Λ τ hv, Polynomial.eval_finsetSum]
  have hterm : ∀ c, (Polynomial.X ^ boundaryCount G Λ τ v c *
      normPinnedPoly G (childSet Λ v) (childPin τ v c)).eval z =
      R0 * (((x ^ boundaryCount G Λ τ v c * normPinnedAt G (childSet Λ v) (childPin τ v c) x : ℝ) : ℂ) *
        Complex.exp ((boundaryCount G Λ τ v c : ℂ) * Complex.log (z / x) + gc c)) := by
    intro c
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Complex.exp_add,
      Complex.exp_nat_mul, Complex.exp_log hzx0, (hgc c).1, div_pow]
    have := hPne c
    push_cast
    field_simp
  rw [Finset.sum_congr rfl (fun c _ => hterm c), ← Finset.mul_sum]
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  refine mul_ne_zero hR0ne (l32_sum_ne_zero _ (fun c => mul_pos (pow_pos hx0 _) (hPpos c)) _
    (fun c => ?_))
  have hbc : (boundaryCount G Λ τ v c : ℝ) ≤ Δ := by exact_mod_cast l32_bc_le G Δ hG Λ τ v c
  have hlog' : ‖Complex.log (z / x)‖ ≤ 3 / (8 * Δ) := by
    calc _ ≤ 3 / 2 * ‖z / x - 1‖ := hlogzx
      _ ≤ 3 / 2 * (1 / (4 * Δ)) := by gcongr
      _ = 3 / (8 * Δ) := by field_simp; ring
  have hα16 := l32α_le Δ C
  have hb3 : (boundaryCount G Λ τ v c : ℝ) * ‖Complex.log (z / x)‖ ≤ 3 / 8 := by
    calc _ ≤ (Δ : ℝ) * (3 / (8 * Δ)) := by
          apply mul_le_mul hbc hlog' (norm_nonneg _) hΔ0.le
      _ = 3 / 8 := by field_simp
  have hπ := Real.pi_gt_three
  calc |((boundaryCount G Λ τ v c : ℂ) * Complex.log (z / x) + gc c).im|
      ≤ ‖(boundaryCount G Λ τ v c : ℂ) * Complex.log (z / x) + gc c‖ := Complex.abs_im_le_norm _
    _ ≤ ‖(boundaryCount G Λ τ v c : ℂ) * Complex.log (z / x)‖ + ‖gc c‖ := norm_add_le _ _
    _ = (boundaryCount G Λ τ v c : ℝ) * ‖Complex.log (z / x)‖ + ‖gc c‖ := by
        rw [norm_mul, Complex.norm_natCast]
    _ < Real.pi / 2 := by linarith [(hgc c).2]

/-- The induction on the number of free vertices, for a fixed graph. -/
theorem l32_main {V : Type*} [Fintype V] {q Δ : ℕ} (hq : 0 < q) (hΔ : 2 ≤ Δ) {δ : ℝ}
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {C : ℝ} (G : SimpleGraph V) (hG : MaxDegLE G Δ)
    (hCI : ∀ (Λ : Set V) (τ : V → Fin q) (v : V), v ∉ Λ → ∀ a b : Fin q, ∀ x ∈ Set.Icc δ 1,
      childW1 G Λ τ v a b x ≤ C) :
    ∀ k : ℕ, ∀ (Λ : Set V) (τ : V → Fin q), Fintype.card {u // u ∉ Λ} = k →
      ∀ x ∈ Set.Icc δ 1,
      (∀ z ∈ Metric.ball (x : ℂ) (l32ε q Δ δ C), (normPinnedPoly G Λ τ).eval z ≠ 0) ∧
      (∀ v, v ∉ Λ → ∀ a b : Fin q, l32Resp G Λ τ x (l32ε q Δ δ C) (l32α Δ C) v a b) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro Λ τ hk x hx
    have hZ : ∀ (Λ' : Set V) (τ' : V → Fin q),
        Fintype.card {u // u ∉ Λ'} < Fintype.card {u // u ∉ Λ} →
        ∀ z ∈ Metric.ball (x : ℂ) (l32ε q Δ δ C), (normPinnedPoly G Λ' τ').eval z ≠ 0 :=
      fun Λ' τ' hlt => (ih _ (by rw [← hk]; exact hlt) Λ' τ' rfl x hx).1
    have hRl : ∀ (Λ' : Set V) (τ' : V → Fin q),
        Fintype.card {u // u ∉ Λ'} < Fintype.card {u // u ∉ Λ} →
        ∀ w, w ∉ Λ' → ∀ a b : Fin q, l32Resp G Λ' τ' x (l32ε q Δ δ C) (l32α Δ C) w a b :=
      fun Λ' τ' hlt => (ih _ (by rw [← hk]; exact hlt) Λ' τ' rfl x hx).2
    have hR : ∀ v, v ∉ Λ → ∀ a b : Fin q, l32Resp G Λ τ x (l32ε q Δ δ C) (l32α Δ C) v a b :=
      fun v hv a b => l32_R_step hq hΔ hδ G hG Λ τ hx hv a b (hCI Λ τ v hv a b x hx) hZ hRl
    exact ⟨l32_Z_step hq hΔ hδ C G hG Λ τ hx hZ hR, hR⟩

end

end PottsCIZeroFree

open PottsCIZeroFree in
theorem solution (q Δ : ℕ) (hq : 0 < q) (hΔ : 2 ≤ Δ) (δ : ℝ) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1)
    (C : ℝ) (hC : 0 ≤ C) :
    ∃ α ε : ℝ, 0 < α ∧ 0 < ε ∧
      ∀ 𝒢 : GraphClass, DegBounded 𝒢 Δ → ClosedInduced 𝒢 →
        CouplingIndependent q 𝒢 C (Set.Icc δ 1) →
        ∀ n (G : SimpleGraph (Fin n)), 𝒢 n G →
          ∀ (Λ : Set (Fin n)) (τ : Fin n → Fin q), ∀ x ∈ Set.Icc δ 1,
            (∀ z : ℂ, ‖z - x‖ < ε → (normPinnedPoly G Λ τ).eval z ≠ 0) ∧
            ∀ v, v ∉ Λ → ∀ a b : Fin q, ∃ g : ℂ → ℂ,
              ContinuousOn g (Metric.ball (x : ℂ) ε) ∧ g x = 0 ∧
              ∀ z ∈ Metric.ball (x : ℂ) ε,
                Complex.exp (g z) =
                  ((normPinnedPoly G (childSet Λ v) (childPin τ v a)).eval z / (normPinnedPoly G (childSet Λ v) (childPin τ v a)).eval (x : ℂ)) /
                ((normPinnedPoly G (childSet Λ v) (childPin τ v b)).eval z / (normPinnedPoly G (childSet Λ v) (childPin τ v b)).eval (x : ℂ)) ∧
                ‖g z‖ ≤ α := by
  refine ⟨l32α Δ C, l32ε q Δ δ C, l32α_pos Δ C, l32ε_pos q hΔ hδ.1 C, ?_⟩
  intro 𝒢 hdeg _ hCI n G hG Λ τ x hx
  have key := l32_main hq hΔ hδ G (hdeg n G hG)
    (fun Λ τ v hv a b x hx => (hCI n G hG Λ τ v hv a b x hx).2.2) _ Λ τ rfl x hx
  exact ⟨fun z hz => key.1 z (by rwa [Metric.mem_ball, dist_eq_norm]),
    fun v hv a b => key.2 v hv a b⟩

