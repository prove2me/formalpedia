-- Prove2me | solution 1 for CancelFreeHessian.Formula.eq_2
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:17:14.535099+00:00
-- url     : https://prove2.me/submissions/e65ec358-2d19-4ac6-813d-730d56f85672

import Mathlib
import Definitions.hex_01.hex_dd.Def_CancelFreeHessian_Formula_Graph
import Definitions.hex_5a.hex_da.Def_CancelFreeHessian_Formula_Tree

open Classical
open CancelFreeHessian.Formula

namespace P2M43

variable {n : ℕ} (D : Dag n)

def rank : Node → ℕ
  | .gate k => 2 * k + 1
  | .leaf ℓ => 2 * ℓ.1

lemma child_cases (v : ℕ) (κ : Fin 2) :
    (D.IsOp (D.slot v κ) ∧ D.child v κ = .gate (D.slot v κ)) ∨
      (¬ D.IsOp (D.slot v κ) ∧ D.child v κ = .leaf (v, κ)) := by
  unfold Dag.child; split_ifs with h <;> simp [h]

lemma slot_lt (hW : D.WellFormed) {v : ℕ} (hv : v < D.size) (hop : D.IsOp v) (κ : Fin 2) :
    D.slot v κ < v := by
  obtain ⟨p, q, h⟩ := hop
  have := hW.2 v hv p q h
  unfold Dag.slot; rw [h]; fin_cases κ <;> simp <;> omega

lemma childOf_rank (hW : D.WellFormed) {u w : Node} (h : D.ChildOf u w) : rank u < rank w := by
  obtain ⟨v, κ, rfl, hv, hop, rfl⟩ := h
  rcases child_cases D v κ with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> simp [rank]
  have := slot_lt D hW hv hop κ; omega

lemma below_rank (hW : D.WellFormed) {u w : Node} (h : D.Below u w) : rank u ≤ rank w := by
  induction h with
  | refl => exact le_rfl
  | tail _ h2 ih => exact ih.trans (childOf_rank D hW h2).le

lemma below_eq_or_lt (hW : D.WellFormed) {u w : Node} (h : D.Below u w) :
    u = w ∨ rank u < rank w := by
  rcases Relation.ReflTransGen.cases_tail h with h | ⟨z, h1, h2⟩
  · exact Or.inl h.symm
  · exact Or.inr ((below_rank D hW h1).trans_lt (childOf_rank D hW h2))

lemma not_childOf_leaf {u : Node} {ℓ : ℕ × Fin 2} : ¬ D.ChildOf u (.leaf ℓ) := by
  rintro ⟨v, κ, h, -⟩; cases h

lemma below_leaf {u : Node} {ℓ : ℕ × Fin 2} : D.Below u (.leaf ℓ) ↔ u = .leaf ℓ := by
  constructor
  · intro h
    rcases Relation.ReflTransGen.cases_tail h with h | ⟨z, -, h2⟩
    · exact h.symm
    · exact absurd h2 (not_childOf_leaf D)
  · rintro rfl; exact Relation.ReflTransGen.refl

lemma childOf_child {v : ℕ} (hv : v < D.size) (hop : D.IsOp v) (κ : Fin 2) :
    D.ChildOf (D.child v κ) (.gate v) := ⟨v, κ, rfl, hv, hop, rfl⟩

lemma outDeg_ge_two (p : ℕ) (j1 j2 : ℕ) (κ1 κ2 : Fin 2) (hne : (j1, κ1) ≠ (j2, κ2))
    (h1 : j1 < D.size ∧ D.IsOp j1 ∧ D.slot j1 κ1 = p)
    (h2 : j2 < D.size ∧ D.IsOp j2 ∧ D.slot j2 κ2 = p) : 2 ≤ D.outDeg p := by
  unfold Dag.outDeg
  rw [← Finset.sum_product (s := Finset.range D.size) (t := (Finset.univ : Finset (Fin 2)))
    (f := fun x : ℕ × Fin 2 => if D.IsOp x.1 ∧ D.slot x.1 x.2 = p then 1 else 0)]
  have hsub : ({(j1, κ1), (j2, κ2)} : Finset (ℕ × Fin 2)) ⊆ Finset.range D.size ×ˢ Finset.univ := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [h1.1, h2.1]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset hsub)
  rw [Finset.sum_pair hne]
  simp [h1.2.1, h1.2.2, h2.2.1, h2.2.2]

lemma child_inj (hF : D.IsScalarFormula) {v1 v2 : ℕ} {κ1 κ2 : Fin 2}
    (hv1 : v1 < D.size) (hop1 : D.IsOp v1) (hv2 : v2 < D.size) (hop2 : D.IsOp v2)
    (h : D.child v1 κ1 = D.child v2 κ2) : v1 = v2 ∧ κ1 = κ2 := by
  rcases child_cases D v1 κ1 with ⟨ho1, e1⟩ | ⟨ho1, e1⟩ <;>
    rcases child_cases D v2 κ2 with ⟨ho2, e2⟩ | ⟨ho2, e2⟩ <;> rw [e1, e2] at h
  · simp only [Node.gate.injEq] at h
    by_contra hne
    have hne' : (v1, κ1) ≠ (v2, κ2) := by
      intro he; simp only [Prod.mk.injEq] at he; exact hne he
    have hlt := slot_lt D hF.1 hv1 hop1 κ1
    have := outDeg_ge_two D (D.slot v1 κ1) v1 v2 κ1 κ2 hne' ⟨hv1, hop1, rfl⟩ ⟨hv2, hop2, h.symm⟩
    have := hF.2.2.2 _ (by omega) ho1
    omega
  · cases h
  · cases h
  · simp only [Node.leaf.injEq, Prod.mk.injEq] at h; exact h

lemma parent_unique (hF : D.IsScalarFormula) {u w1 w2 : Node} (h1 : D.ChildOf u w1)
    (h2 : D.ChildOf u w2) : w1 = w2 := by
  obtain ⟨v1, κ1, rfl, hv1, hop1, e1⟩ := h1
  obtain ⟨v2, κ2, rfl, hv2, hop2, e2⟩ := h2
  rw [(child_inj D hF hv1 hop1 hv2 hop2 (e1.trans e2.symm)).1]

lemma chain (hF : D.IsScalarFormula) {x a b : Node} (ha : D.Below x a) (hb : D.Below x b) :
    D.Below a b ∨ D.Below b a := by
  induction ha using Relation.ReflTransGen.head_induction_on generalizing b with
  | refl => exact Or.inl hb
  | head hxp hpa ih =>
    rcases Relation.ReflTransGen.cases_head hb with rfl | ⟨p', h1, h2⟩
    · exact Or.inr (Relation.ReflTransGen.head hxp hpa)
    · rw [parent_unique D hF hxp h1] at ih
      exact ih h2

lemma siblings (hF : D.IsScalarFormula) {v : ℕ} (hv : v < D.size) (hop : D.IsOp v)
    {κ1 κ2 : Fin 2} (hne : κ1 ≠ κ2) {x : Node} (h1 : D.Below x (D.child v κ1))
    (h2 : D.Below x (D.child v κ2)) : False := by
  have key : ∀ κa κb : Fin 2, κa ≠ κb → D.Below (D.child v κa) (D.child v κb) → False := by
    intro κa κb hab h
    rcases Relation.ReflTransGen.cases_head h with he | ⟨p, hc, hp⟩
    · exact hab (child_inj D hF hv hop hv hop he).2
    · have := parent_unique D hF hc (childOf_child D hv hop κa)
      subst this
      have r1 := below_rank D hF.1 hp
      have r2 := childOf_rank D hF.1 (childOf_child D hv hop κb)
      omega
  rcases chain D hF h1 h2 with h | h
  · exact key _ _ hne h
  · exact key _ _ hne.symm h

/-! tval lemmas -/

variable (c : ℕ → ℝ) (φ : ℕ → ℝ × ℝ → ℝ) (y : ℕ × Fin 2 → ℝ)

lemma slot0 {k p q : ℕ} (h : D.gate k = .op p q) : D.slot k 0 = p := by
  unfold Dag.slot; rw [h]; simp
lemma slot1 {k p q : ℕ} (h : D.gate k = .op p q) : D.slot k 1 = q := by
  unfold Dag.slot; rw [h]; simp

lemma slotval (ov : Node → Option ℝ) (k : ℕ) (κ : Fin 2) :
    (if D.IsOp (D.slot k κ) then D.tval c φ y ov (D.slot k κ)
      else (ov (.leaf (k, κ))).getD (D.leafVal c y (k, κ))) =
    D.nodeVal c φ y ov (D.child k κ) := by
  unfold Dag.child; split_ifs <;> rfl

lemma tval_op (hW : D.WellFormed) (ov : Node → Option ℝ) {k : ℕ} (hk : k < D.size)
    (hop : D.IsOp k) :
    D.tval c φ y ov k = (ov (.gate k)).getD
      (φ k (D.nodeVal c φ y ov (D.child k 0), D.nodeVal c φ y ov (D.child k 1))) := by
  obtain ⟨p, q, h⟩ := hop
  have hpq := hW.2 k hk p q h
  rw [Dag.tval]
  simp only [h]
  rw [dif_pos hpq, ← slotval, ← slotval, slot0 D h, slot1 D h]

lemma tval_nonop (ov : Node → Option ℝ) {k : ℕ} (hop : ¬ D.IsOp k) :
    D.tval c φ y ov k = (ov (.gate k)).getD 0 := by
  rw [Dag.tval]
  cases h : D.gate k with
  | input i => simp
  | const => simp
  | op p q => exact absurd ⟨p, q, h⟩ hop

lemma nodeVal_of_some (ov : Node → Option ℝ) (u : Node) (t : ℝ) (h : ov u = some t) :
    D.nodeVal c φ y ov u = t := by
  cases u with
  | gate k => simp only [Dag.nodeVal]; rw [Dag.tval, h]; rfl
  | leaf ℓ => simp [Dag.nodeVal, h]

lemma tval_agree (hW : D.WellFormed) (ov ov' : Node → Option ℝ) :
    ∀ k, k < D.size → (∀ w, D.Below w (.gate k) → ov w = ov' w) →
      D.tval c φ y ov k = D.tval c φ y ov' k := by
  intro k
  refine Nat.strong_induction_on k ?_
  intro k ih hk hag
  by_cases hop : D.IsOp k
  · rw [tval_op D c φ y hW ov hk hop, tval_op D c φ y hW ov' hk hop,
      hag _ Relation.ReflTransGen.refl]
    have hch : ∀ κ : Fin 2, D.nodeVal c φ y ov (D.child k κ) = D.nodeVal c φ y ov' (D.child k κ) := by
      intro κ
      rcases child_cases D k κ with ⟨ho, e⟩ | ⟨ho, e⟩ <;> rw [e]
      · simp only [Dag.nodeVal]
        have hl := slot_lt D hW hk hop κ
        refine ih _ hl (by omega) (fun w hw => hag w ?_)
        exact hw.tail (e ▸ childOf_child D hk hop κ)
      · simp only [Dag.nodeVal]
        rw [hag _ (Relation.ReflTransGen.single (e ▸ childOf_child D hk hop κ))]
    rw [hch 0, hch 1]
  · rw [tval_nonop D c φ y ov hop, tval_nonop D c φ y ov' hop, hag _ Relation.ReflTransGen.refl]


lemma nodeVal_agree (hW : D.WellFormed) (ov ov' : Node → Option ℝ) {k : ℕ} (hk : k < D.size)
    (hop : D.IsOp k) (j : Fin 2) (hag : ∀ w, D.Below w (D.child k j) → ov w = ov' w) :
    D.nodeVal c φ y ov (D.child k j) = D.nodeVal c φ y ov' (D.child k j) := by
  rcases child_cases D k j with ⟨ho, e⟩ | ⟨ho, e⟩ <;> rw [e] at hag ⊢
  · simp only [Dag.nodeVal]
    exact tval_agree D c φ y hW ov ov' _ (by have := slot_lt D hW hk hop j; omega) hag
  · simp only [Dag.nodeVal]
    rw [hag _ Relation.ReflTransGen.refl]

lemma feeds_childOf {a b : ℕ} (hf : D.Feeds a b) (hopa : D.IsOp a) :
    D.ChildOf (.gate a) (.gate b) := by
  obtain ⟨hb, hopb, κ, hs⟩ := hf
  rcases child_cases D b κ with ⟨_, e⟩ | ⟨ho, _⟩
  · rw [hs] at e; rw [← e]; exact childOf_child D hb hopb κ
  · exact absurd (hs ▸ hopa) ho

lemma gate_below_out (hF : D.IsScalarFormula) {k : ℕ} (hk : k < D.size) (hop : D.IsOp k) :
    D.Below (.gate k) (.gate D.out) := by
  have key : ∀ b, Relation.ReflTransGen D.Feeds k b →
      b < D.size ∧ D.IsOp b ∧ D.Below (.gate k) (.gate b) := by
    intro b h
    induction h with
    | refl => exact ⟨hk, hop, Relation.ReflTransGen.refl⟩
    | tail _ hf ih =>
      exact ⟨hf.1, hf.2.1, ih.2.2.tail (feeds_childOf D hf ih.2.1)⟩
  exact (key _ (hF.2.2.1 k hk)).2.2

noncomputable def hfun (v : ℕ) (κ : Fin 2) (t : ℝ) : ℝ :=
  φ v (if κ = 0 then (t, (D.childArgs c φ y v).2) else ((D.childArgs c φ y v).1, t))

lemma comp (hF : D.IsScalarFormula) {v : ℕ} (hv : v < D.size) (hop : D.IsOp v) (κ : Fin 2) :
    D.Fnode c φ y (D.child v κ) = fun t => D.Fnode c φ y (.gate v) (hfun D c φ y v κ t) := by
  funext t
  unfold Dag.Fnode
  have hW := hF.1
  have rc : rank (D.child v κ) < rank (.gate v) := childOf_rank D hW (childOf_child D hv hop κ)
  have claim : ∀ k, k < D.size → D.Below (.gate v) (.gate k) →
      D.tval c φ y (fun w => if w = (D.child v κ) then some t else none) k =
        D.tval c φ y (fun w => if w = .gate v then some (hfun D c φ y v κ t) else none) k := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro k ih hk hb
    have hrk := below_rank D hW hb
    have hk1 : (Node.gate k) ≠ (D.child v κ) := by intro h; rw [← h] at rc; simp [rank] at rc hrk; omega
    by_cases hkv : k = v
    · subst hkv
      rw [tval_op D c φ y hW _ hk hop, tval_op D c φ y hW _ hk hop]
      simp only [if_neg hk1, if_pos rfl, Option.getD_some, Option.getD_none]
      have h1 : D.nodeVal c φ y (fun w => if w = (D.child k κ) then some t else none) (D.child k κ) = t :=
        nodeVal_of_some D c φ y _ _ t (by simp)
      have h2 : ∀ j : Fin 2, j ≠ κ →
          D.nodeVal c φ y (fun w => if w = (D.child k κ) then some t else none) (D.child k j) =
            D.nodeVal c φ y Dag.noOv (D.child k j) := by
        intro j hj
        refine nodeVal_agree D c φ y hW _ _ hk hop j (fun w hw => ?_)
        have : w ≠ (D.child k κ) := by
          rintro rfl
          exact siblings D hF hk hop hj hw Relation.ReflTransGen.refl
        simp [this, Dag.noOv]
      simp only [if_true, Option.getD_some]
      unfold hfun Dag.childArgs
      fin_cases κ
      · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte] at h1 h2 ⊢
        rw [h1, h2 1 (by decide)]
      · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte] at h1 h2 ⊢
        rw [h1, h2 0 (by decide)]
    · rcases Relation.ReflTransGen.cases_tail hb with heq | ⟨z, hz, hzk⟩
      · exact absurd (Node.gate.inj heq) hkv
      obtain ⟨k', j0, hk', hkk, hopk, rfl⟩ := hzk
      cases hk'
      rw [tval_op D c φ y hW _ hk hopk, tval_op D c φ y hW _ hk hopk]
      have hk2 : (Node.gate k) ≠ Node.gate v := fun h => hkv (Node.gate.inj h)
      simp only [if_neg hk1, if_neg hk2, Option.getD_none]
      have hch : ∀ j : Fin 2,
          D.nodeVal c φ y (fun w => if w = (D.child v κ) then some t else none) (D.child k j) =
          D.nodeVal c φ y (fun w => if w = .gate v then some (hfun D c φ y v κ t) else none)
            (D.child k j) := by
        intro j
        by_cases hj : j = j0
        · subst hj
          rcases child_cases D k j with ⟨ho, e⟩ | ⟨ho, e⟩
          · rw [e] at hz ⊢
            simp only [Dag.nodeVal]
            have hl := slot_lt D hW hk hopk j
            exact ih _ hl (by omega) hz
          · rw [e] at hz; have := (below_leaf D).1 hz; cases this
        · refine nodeVal_agree D c φ y hW _ _ hk hopk j (fun w hw => ?_)
          have hwc : w ≠ (D.child v κ) := by
            rintro rfl
            exact siblings D hF hk hopk hj hw
              ((Relation.ReflTransGen.single (childOf_child D hv hop κ)).trans hz)
          have hwv : w ≠ .gate v := by
            rintro rfl
            exact siblings D hF hk hopk hj hw hz
          simp [hwc, hwv]
      rw [hch 0, hch 1]
  exact claim _ hF.1.1 (gate_below_out D hF hv hop)


lemma cd2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) : Differentiable ℝ f ∧ Differentiable ℝ (deriv f) := by
  have h := contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) f from hf)
  exact ⟨h.1, h.2.2.differentiable (by norm_num)⟩

lemma hfun_contDiff (hφ : D.LocalC2 φ) {v : ℕ} (hv : v < D.size) (hop : D.IsOp v) (κ : Fin 2) :
    ContDiff ℝ 2 (hfun D c φ y v κ) := by
  unfold hfun
  have := hφ v hv hop
  fin_cases κ
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
    exact this.comp (contDiff_id.prodMk contDiff_const)
  · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
    exact this.comp (contDiff_const.prodMk contDiff_id)

lemma Fnode_out : D.Fnode c φ y (.gate D.out) = id := by
  funext t; simp only [Dag.Fnode]; rw [Dag.tval]; simp

lemma Fgate_contDiff (hF : D.IsScalarFormula) (hφ : D.LocalC2 φ) :
    ∀ m k, D.size - k ≤ m → k < D.size → D.IsOp k → ContDiff ℝ 2 (D.Fnode c φ y (.gate k)) := by
  intro m
  induction m with
  | zero => intro k h1 h2; omega
  | succ m ih =>
    intro k h1 hk hop
    rcases Relation.ReflTransGen.cases_head (hF.2.2.1 k hk) with h | ⟨j, hf, -⟩
    · rw [h, Fnode_out]; exact contDiff_id
    · obtain ⟨hj, hopj, κ, hs⟩ := hf
      have hlt := slot_lt D hF.1 hj hopj κ
      rw [hs] at hlt
      have hc : D.child j κ = .gate k := by
        rcases child_cases D j κ with ⟨_, e⟩ | ⟨ho, _⟩
        · rw [e, hs]
        · exact absurd (hs ▸ hop) ho
      rw [← hc, comp D c φ y hF hj hopj κ]
      exact (ih j (by omega) hj hopj).comp (hfun_contDiff D c φ y hφ hj hopj κ)

lemma hfun_at (hW : D.WellFormed) {v : ℕ} (hv : v < D.size) (hop : D.IsOp v) (κ : Fin 2) :
    hfun D c φ y v κ (D.nodeVal c φ y Dag.noOv (D.child v κ)) =
      D.nodeVal c φ y Dag.noOv (.gate v) := by
  simp only [Dag.nodeVal]
  rw [tval_op D c φ y hW _ hv hop]
  unfold hfun Dag.childArgs
  fin_cases κ <;> simp [Dag.noOv, Dag.nodeVal]

lemma hfun_deriv {v : ℕ} (κ : Fin 2) :
    deriv (hfun D c φ y v κ) (D.nodeVal c φ y Dag.noOv (D.child v κ)) =
      lp1 (φ v) κ (D.childArgs c φ y v) := by
  unfold hfun lp1
  fin_cases κ <;> simp [Dag.childArgs]

lemma hfun_deriv2 {v : ℕ} (κ : Fin 2) :
    deriv (deriv (hfun D c φ y v κ)) (D.nodeVal c φ y Dag.noOv (D.child v κ)) =
      lp2 (φ v) κ (D.childArgs c φ y v) := by
  unfold hfun lp2 lp1
  fin_cases κ <;> simp [Dag.childArgs]

theorem eq2 (hD : D.IsScalarFormula) (hout : D.IsOp D.out)
    (hφ : D.LocalC2 φ) :
    (∀ u ∈ D.nodes, ContDiff ℝ 2 (D.Fnode c φ y u)) ∧
      D.adjA c φ y (.gate D.out) = 1 ∧ D.adjB c φ y (.gate D.out) = 0 ∧
      ∀ v < D.size, D.IsOp v → ∀ κ : Fin 2,
        D.adjA c φ y (D.child v κ) =
            D.adjA c φ y (.gate v) * lp1 (φ v) κ (D.childArgs c φ y v) ∧
        D.adjB c φ y (D.child v κ) =
            D.adjB c φ y (.gate v) * lp1 (φ v) κ (D.childArgs c φ y v) ^ 2 +
              D.adjA c φ y (.gate v) * lp2 (φ v) κ (D.childArgs c φ y v) := by
  have hG : ∀ k, k < D.size → D.IsOp k → ContDiff ℝ 2 (D.Fnode c φ y (.gate k)) :=
    fun k hk hop => Fgate_contDiff D c φ y hD hφ (D.size - k) k le_rfl hk hop
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu
    unfold Dag.nodes at hu
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_range,
      Finset.mem_product, Finset.mem_univ, and_true] at hu
    rcases hu with ⟨k, ⟨hk, hop⟩, rfl⟩ | ⟨ℓ, ⟨hk, hop, hno⟩, rfl⟩
    · exact hG k hk hop
    · have hc : D.child ℓ.1 ℓ.2 = .leaf ℓ := by
        rcases child_cases D ℓ.1 ℓ.2 with ⟨ho, _⟩ | ⟨_, e⟩
        · exact absurd ho hno
        · rw [e]
      rw [← hc, comp D c φ y hD hk hop]
      exact (hG _ hk hop).comp (hfun_contDiff D c φ y hφ hk hop _)
  · simp [Dag.adjA, Fnode_out]
  · simp only [Dag.adjB, Fnode_out]
    have : deriv (id : ℝ → ℝ) = fun _ => 1 := by funext t; simp
    rw [this]; simp
  · intro v hv hop κ
    have hFv := cd2 (hG v hv hop)
    have hh := cd2 (hfun_contDiff D c φ y hφ hv hop κ)
    set F := D.Fnode c φ y (.gate v) with hFdef
    set h := hfun D c φ y v κ with hhdef
    set a := D.nodeVal c φ y Dag.noOv (D.child v κ) with ha
    have hcomp : D.Fnode c φ y (D.child v κ) = fun t => F (h t) := comp D c φ y hD hv hop κ
    have hha : h a = D.nodeVal c φ y Dag.noOv (.gate v) := hfun_at D c φ y hD.1 hv hop κ
    have hd1 : deriv h a = lp1 (φ v) κ (D.childArgs c φ y v) := hfun_deriv D c φ y κ
    have hd2 : deriv (deriv h) a = lp2 (φ v) κ (D.childArgs c φ y v) := hfun_deriv2 D c φ y κ
    have hder : deriv (fun t => F (h t)) = fun t => deriv F (h t) * deriv h t := by
      funext t
      exact ((hFv.1 (h t)).hasDerivAt.comp t (hh.1 t).hasDerivAt).deriv
    constructor
    · show deriv (D.Fnode c φ y (D.child v κ)) a = deriv F (D.nodeVal c φ y Dag.noOv (.gate v)) * _
      rw [hcomp, hder]; simp only; rw [hha, hd1]
    · show deriv (deriv (D.Fnode c φ y (D.child v κ))) a =
        deriv (deriv F) (D.nodeVal c φ y Dag.noOv (.gate v)) * _ ^ 2 +
          deriv F (D.nodeVal c φ y Dag.noOv (.gate v)) * _
      rw [hcomp, hder]
      have H : HasDerivAt (fun t => deriv F (h t) * deriv h t)
          (deriv (deriv F) (h a) * deriv h a * deriv h a + deriv F (h a) * deriv (deriv h) a) a :=
        (((hFv.2 (h a)).hasDerivAt.comp a (hh.1 a).hasDerivAt).mul (hh.2 a).hasDerivAt)
      rw [H.deriv, hha, hd1, hd2]
      ring

end P2M43

open CancelFreeHessian.Formula in
theorem solution (n : ℕ) (D : Dag n) (hD : D.IsScalarFormula) (hout : D.IsOp D.out)
    (c : ℕ → ℝ) (φ : ℕ → ℝ × ℝ → ℝ) (hφ : D.LocalC2 φ) (y : ℕ × Fin 2 → ℝ) :
    (∀ u ∈ D.nodes, ContDiff ℝ 2 (D.Fnode c φ y u)) ∧
      D.adjA c φ y (.gate D.out) = 1 ∧ D.adjB c φ y (.gate D.out) = 0 ∧
      ∀ v < D.size, D.IsOp v → ∀ κ : Fin 2,
        D.adjA c φ y (D.child v κ) =
            D.adjA c φ y (.gate v) * lp1 (φ v) κ (D.childArgs c φ y v) ∧
        D.adjB c φ y (D.child v κ) =
            D.adjB c φ y (.gate v) * lp1 (φ v) κ (D.childArgs c φ y v) ^ 2 +
              D.adjA c φ y (.gate v) * lp2 (φ v) κ (D.childArgs c φ y v) :=
  P2M43.eq2 D c φ y hD hout hφ
