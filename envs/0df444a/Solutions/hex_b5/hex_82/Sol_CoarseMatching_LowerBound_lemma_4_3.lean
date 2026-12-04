-- Prove2me | solution 1 for CoarseMatching.LowerBound.lemma_4_3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T09:38:09.565138+00:00
-- url     : https://prove2.me/submissions/eb238eb9-d149-436b-aa28-df300910d9e9
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_5a.hex_1e.Thm_CoarseMatching_LowerBound_lemma_3_1
import Theorems.hex_8b.hex_86.Thm_ExtensionComplexity_TSP_razborov_distributional
import Definitions.hex_72.hex_e5.Def_CoarseMatching_LowerBound_UniqueDisjointness

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace CoarseMatching.LowerBound.Dev.L43

open CoarseMatching.LowerBound

deriving instance Countable for CaiZhuInfo.Matrix.CommunicationTree

instance : DiscreteMeasurableSpace BitTree := ⟨fun _ => trivial⟩
instance : DiscreteMeasurableSpace (List Bool) := ⟨fun _ => trivial⟩

/-! ### Trees -/

lemma execute_prefix (T : BitTree) (a b : List Bool → Bool) (h : List Bool) :
    h <+: T.execute a b h := by
  induction T generalizing h with
  | leaf => exact List.prefix_rfl
  | alice z o iz io =>
    simp only [CaiZhuInfo.Matrix.CommunicationTree.execute]
    split_ifs
    · exact (List.prefix_append _ _).trans (io _)
    · exact (List.prefix_append _ _).trans (iz _)
  | bob z o iz io =>
    simp only [CaiZhuInfo.Matrix.CommunicationTree.execute]
    split_ifs
    · exact (List.prefix_append _ _).trans (io _)
    · exact (List.prefix_append _ _).trans (iz _)

lemma not_both_prefix {h w : List Bool} (h1 : h ++ [true] <+: w) (h2 : h ++ [false] <+: w) :
    False := by
  obtain ⟨u, hu⟩ := h1
  obtain ⟨v, hv⟩ := h2
  rw [← hv] at hu
  simp [List.append_assoc] at hu

lemma execute_mix (T : BitTree) (a b a' b' : List Bool → Bool) (h w : List Bool)
    (h1 : T.execute a b h = w) (h2 : T.execute a' b' h = w) : T.execute a b' h = w := by
  induction T generalizing h with
  | leaf => exact h1
  | alice z o iz io =>
    simp only [CaiZhuInfo.Matrix.CommunicationTree.execute] at h1 h2 ⊢
    cases ha : a h <;> cases ha' : a' h <;> simp [ha, ha'] at h1 h2 ⊢
    · exact iz _ h1 h2
    · exact (not_both_prefix (h2 ▸ execute_prefix o a' b' _)
        (h1 ▸ execute_prefix z a b _)).elim
    · exact (not_both_prefix (h1 ▸ execute_prefix o a b _)
        (h2 ▸ execute_prefix z a' b' _)).elim
    · exact io _ h1 h2
  | bob z o iz io =>
    simp only [CaiZhuInfo.Matrix.CommunicationTree.execute] at h1 h2 ⊢
    cases hb : b h <;> cases hb' : b' h <;> simp [hb, hb'] at h1 h2 ⊢
    · exact iz _ h1 h2
    · exact (not_both_prefix (h2 ▸ execute_prefix o a' b' _)
        (h1 ▸ execute_prefix z a b _)).elim
    · exact (not_both_prefix (h1 ▸ execute_prefix o a b _)
        (h2 ▸ execute_prefix z a' b' _)).elim
    · exact io _ h1 h2

def trunc : ℕ → BitTree → BitTree
  | 0, _ => .leaf
  | _+1, .leaf => .leaf
  | n+1, .alice z o => .alice (trunc n z) (trunc n o)
  | n+1, .bob z o => .bob (trunc n z) (trunc n o)

lemma trunc_length (d : ℕ) (T : BitTree) (a b : List Bool → Bool) (h : List Bool) :
    ((trunc d T).execute a b h).length ≤ h.length + d := by
  induction d generalizing T h with
  | zero => simp [trunc, CaiZhuInfo.Matrix.CommunicationTree.execute]
  | succ d ih =>
    cases T with
    | leaf => simp [trunc, CaiZhuInfo.Matrix.CommunicationTree.execute]
    | alice z o =>
      simp only [trunc, CaiZhuInfo.Matrix.CommunicationTree.execute]
      split_ifs
      · refine (ih _ _).trans ?_
        simp; omega
      · refine (ih _ _).trans ?_
        simp; omega
    | bob z o =>
      simp only [trunc, CaiZhuInfo.Matrix.CommunicationTree.execute]
      split_ifs
      · refine (ih _ _).trans ?_
        simp; omega
      · refine (ih _ _).trans ?_
        simp; omega

lemma trunc_execute (d : ℕ) (T : BitTree) (a b : List Bool → Bool) (h : List Bool)
    (hl : (T.execute a b h).length ≤ h.length + d) :
    (trunc d T).execute a b h = T.execute a b h := by
  induction d generalizing T h with
  | zero =>
    have hp := execute_prefix T a b h
    have : h = T.execute a b h := hp.eq_of_length_le (by omega)
    simpa [trunc, CaiZhuInfo.Matrix.CommunicationTree.execute] using this
  | succ d ih =>
    cases T with
    | leaf => simp [trunc]
    | alice z o =>
      simp only [trunc, CaiZhuInfo.Matrix.CommunicationTree.execute] at hl ⊢
      split_ifs at hl ⊢
      · exact ih _ _ (by simp; omega)
      · exact ih _ _ (by simp; omega)
    | bob z o =>
      simp only [trunc, CaiZhuInfo.Matrix.CommunicationTree.execute] at hl ⊢
      split_ifs at hl ⊢
      · exact ih _ _ (by simp; omega)
      · exact ih _ _ (by simp; omega)

/-! ### Measurability -/

section meas
variable {X Y : Type} (P : Protocol X Y)

lemma meas_history (x : X) (y : Y) : Measurable (fun c : P.Coins => P.history x y c) := by
  have key : ∀ (T : BitTree) (h : List Bool), Measurable (fun c : P.Coins =>
      T.execute (P.sendA x c.1 c.2.1) (P.sendB y c.1 c.2.2) h) := by
    intro T
    induction T with
    | leaf => intro h; exact measurable_const
    | alice z o iz io =>
      intro h
      simp only [CaiZhuInfo.Matrix.CommunicationTree.execute]
      refine Measurable.ite ?_ (io _) (iz _)
      have : Measurable (fun c : P.Coins => P.sendA x c.1 c.2.1 h) :=
        (P.sendA_measurable x h).comp
          (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
      exact this (measurableSet_singleton true)
    | bob z o iz io =>
      intro h
      simp only [CaiZhuInfo.Matrix.CommunicationTree.execute]
      refine Measurable.ite ?_ (io _) (iz _)
      have : Measurable (fun c : P.Coins => P.sendB y c.1 c.2.2 h) :=
        (P.sendB_measurable y h).comp
          (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
      exact this (measurableSet_singleton true)
  have G : Measurable (fun p : P.Coins × BitTree =>
      p.2.execute (P.sendA x p.1.1 p.1.2.1) (P.sendB y p.1.1 p.1.2.2) []) :=
    measurable_from_prod_countable_left (fun T => key T [])
  exact G.comp (measurable_id.prodMk (P.tree_measurable.comp measurable_fst))

lemma meas_output (x : X) (y : Y) : Measurable (fun c : P.Coins => P.output x y c) := by
  have G : Measurable (fun p : P.Coins × List Bool => P.out y p.1.1 p.1.2.2 p.2) :=
    measurable_from_prod_countable_left (fun w =>
      (P.out_measurable y w).comp
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  exact G.comp (measurable_id.prodMk (meas_history P x y))

lemma meas_set (x : X) (y : Y) (b : Bool) : MeasurableSet {c : P.Coins | P.output x y c = b} :=
  meas_output P x y (measurableSet_singleton b)

lemma measurableProtocol_of_countable [MeasurableSpace X] [MeasurableSpace Y]
    [Countable X] [Countable Y] [MeasurableSingletonClass X] [MeasurableSingletonClass Y] :
    MeasurableProtocol P := by
  have G : Measurable (fun p : P.Coins × (X × Y) => P.output p.2.1 p.2.2 p.1) :=
    measurable_from_prod_countable_left (fun xy => meas_output P xy.1 xy.2)
  exact G.comp (measurable_snd.prodMk measurable_fst)

end meas

/-! ### Finite expectations -/

def Ex {α : Type} [Fintype α] (p : PMF α) (F : α → ℝ) : ℝ := ∑ a, (p a).toReal * F a

lemma Ex_map {α β : Type} [Fintype α] [Fintype β] (p : PMF α) (g : α → β) (F : β → ℝ) :
    Ex (p.map g) F = Ex p (fun a => F (g a)) := by
  classical
  unfold Ex
  have h : ∀ b, ((p.map g) b).toReal = ∑ a, if b = g a then (p a).toReal else 0 := by
    intro b
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl (fun a _ => ?_)
      split_ifs <;> simp
    · intro a _
      split_ifs
      · exact PMF.apply_ne_top p a
      · exact ENNReal.zero_ne_top
  simp only [h, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  simp [ite_mul]

lemma Ex_bind {α β : Type} [Fintype α] [Fintype β] (p : PMF α) (q : α → PMF β) (F : β → ℝ) :
    Ex (p.bind q) F = Ex p (fun a => Ex (q a) F) := by
  unfold Ex
  have h : ∀ b, ((p.bind q) b).toReal = ∑ a, (p a).toReal * (q a b).toReal := by
    intro b
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
    · simp [ENNReal.toReal_mul]
    · intro a _
      exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  simp only [h, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))

lemma Ex_uniform {α : Type} [Fintype α] [Nonempty α] (F : α → ℝ) :
    Ex (PMF.uniformOfFintype α) F = (∑ a, F a) / Fintype.card α := by
  unfold Ex
  simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [← Finset.mul_sum, div_eq_inv_mul]

/-! ### Unique disjointness pairs -/

lemma udPair_card (m : ℕ) (s : Bool) (σ : Equiv.Perm (Fin (4*m))) :
    (udPair m s σ).1.card = m ∧ (udPair m s σ).2.card = m := by
  simp [udPair]

lemma udPair_inter (m : ℕ) (hm : 1 ≤ m) (s : Bool) (σ : Equiv.Perm (Fin (4*m))) :
    ((udPair m s σ).1 ∩ (udPair m s σ).2).card = s.toNat := by
  have h : (Finset.univ.map (udLeft m)) ∩ (Finset.univ.map (udRight m s))
      = if s then {⟨0, by omega⟩} else ∅ := by
    ext u
    simp only [Finset.mem_inter, Finset.mem_map, Finset.mem_univ, true_and]
    have vl : ∀ i : Fin m, (udLeft m i).val = i.val := fun _ => rfl
    have vr : ∀ (s : Bool) (j : Fin m), (udRight m s j).val
        = if s = true ∧ j.val = 0 then 0 else m + j.val - (if s then 1 else 0) := fun _ _ => rfl
    constructor
    · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      have h1 := congrArg Fin.val hi
      have h2 := congrArg Fin.val hj
      rw [vl] at h1
      rw [vr] at h2
      have hil := i.isLt
      have hjl := j.isLt
      cases s
      · simp at h2; omega
      · simp only [if_true, Finset.mem_singleton]
        apply Fin.ext
        simp only [true_and, if_true] at h2
        show u.val = 0
        split_ifs at h2 <;> omega
    · intro hu
      cases s
      · simp at hu
      · simp only [if_true, Finset.mem_singleton] at hu
        subst hu
        refine ⟨⟨⟨0, by omega⟩, ?_⟩, ⟨⟨0, by omega⟩, ?_⟩⟩
        · apply Fin.ext; rfl
        · apply Fin.ext; rw [vr]; simp
  simp only [udPair]
  rw [← Finset.map_inter, Finset.card_map, h]
  cases s <;> simp

lemma udPair_trans (m : ℕ) (s : Bool) (τ ρ : Equiv.Perm (Fin (4*m))) :
    ((udPair m s τ).1.map ρ.toEmbedding, (udPair m s τ).2.map ρ.toEmbedding)
      = udPair m s (τ.trans ρ) := by
  simp only [udPair, Finset.map_map]
  rfl

lemma fiber_card (m : ℕ) (X Y : Finset (Fin (4*m))) (i j : Bool) :
    Fintype.card {u : Fin (4*m) // (decide (u ∈ X), decide (u ∈ Y)) = (i, j)}
    = match i, j with
      | true, true => (X ∩ Y).card
      | true, false => X.card - (X ∩ Y).card
      | false, true => Y.card - (X ∩ Y).card
      | false, false => 4*m - (X.card + Y.card - (X ∩ Y).card) := by
  rw [Fintype.card_subtype]
  cases i <;> cases j <;> simp only [Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not]
  · have : (Finset.univ.filter fun u => u ∉ X ∧ u ∉ Y) = (X ∪ Y)ᶜ := by
      ext u; simp
    rw [this, Finset.card_compl, Fintype.card_fin]
    have := Finset.card_union_add_card_inter X Y
    omega
  · have : (Finset.univ.filter fun u => u ∉ X ∧ u ∈ Y) = Y \ X := by
      ext u; simp [and_comm]
    rw [this, Finset.card_sdiff]
  · have : (Finset.univ.filter fun u => u ∈ X ∧ u ∉ Y) = X \ Y := by
      ext u; simp
    rw [this, Finset.card_sdiff, Finset.inter_comm]
  · have : (Finset.univ.filter fun u => u ∈ X ∧ u ∈ Y) = X ∩ Y := by
      ext u; simp
    rw [this]

lemma exists_udPair (m : ℕ) (hm : 1 ≤ m) (s : Bool) (X Y : Finset (Fin (4*m)))
    (hX : X.card = m) (hY : Y.card = m) (hXY : (X ∩ Y).card = s.toNat) :
    ∃ τ : Equiv.Perm (Fin (4*m)), udPair m s τ = (X, Y) := by
  classical
  set X0 := (udPair m s (Equiv.refl _)).1 with hX0
  set Y0 := (udPair m s (Equiv.refl _)).2 with hY0
  have c1 : X0.card = m := (udPair_card m s _).1
  have c2 : Y0.card = m := (udPair_card m s _).2
  have c3 : (X0 ∩ Y0).card = s.toNat := udPair_inter m hm s _
  let f : Fin (4*m) → Bool × Bool := fun u => (decide (u ∈ X0), decide (u ∈ Y0))
  let g : Fin (4*m) → Bool × Bool := fun u => (decide (u ∈ X), decide (u ∈ Y))
  have e : ∀ c : Bool × Bool, {a // f a = c} ≃ {b // g b = c} := by
    rintro ⟨i, j⟩
    apply Fintype.equivOfCardEq
    show Fintype.card {u : Fin (4*m) // (decide (u ∈ X0), decide (u ∈ Y0)) = (i, j)}
      = Fintype.card {u : Fin (4*m) // (decide (u ∈ X), decide (u ∈ Y)) = (i, j)}
    rw [fiber_card, fiber_card, c1, c2, c3, hX, hY, hXY]
  let τ : Equiv.Perm (Fin (4*m)) := Equiv.ofFiberEquiv e
  have hτ : ∀ a, g (τ a) = f a := fun a => Equiv.ofFiberEquiv_map e a
  refine ⟨τ, ?_⟩
  have key : ∀ (A0 A : Finset (Fin (4*m))), (∀ a, (τ a ∈ A ↔ a ∈ A0)) →
      A0.map τ.toEmbedding = A := by
    intro A0 A h
    ext u
    rw [Finset.mem_map_equiv]
    have := h (τ.symm u)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  have hτ1 : ∀ a, (τ a ∈ X ↔ a ∈ X0) := fun a =>
    decide_eq_decide.mp (congrArg Prod.fst (hτ a))
  have hτ2 : ∀ a, (τ a ∈ Y ↔ a ∈ Y0) := fun a =>
    decide_eq_decide.mp (congrArg Prod.snd (hτ a))
  have r1 : (udPair m s τ).1 = X0.map τ.toEmbedding := by
    simp [hX0, udPair]
  have r2 : (udPair m s τ).2 = Y0.map τ.toEmbedding := by
    simp [hY0, udPair]
  exact Prod.ext (r1.trans (key _ _ hτ1)) (r2.trans (key _ _ hτ2))

/-! ### The embedding of bit strings -/

def emb (m k : ℕ) (hk : k ≤ 2) (x : Fin m → Bool) : Fin m ↪ Fin (4*m) :=
  ⟨fun i => ⟨if x i then i.val else k*m + i.val, by
      have := i.isLt
      have : k*m ≤ 2*m := Nat.mul_le_mul_right m hk
      split_ifs <;> omega⟩, by
    intro i j h
    have h' := congrArg Fin.val h
    simp only at h'
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp at h'; exact h'
    · have : m ≤ k*m := Nat.le_mul_of_pos_left m hk0
      split_ifs at h' <;> omega⟩

def EA (m : ℕ) (x : Fin m → Bool) : Finset (Fin (4*m)) :=
  Finset.univ.map (emb m 1 (by omega) x)
def EB (m : ℕ) (y : Fin m → Bool) : Finset (Fin (4*m)) :=
  Finset.univ.map (emb m 2 le_rfl y)

lemma EA_card (m : ℕ) (x : Fin m → Bool) : (EA m x).card = m := by simp [EA]
lemma EB_card (m : ℕ) (y : Fin m → Bool) : (EB m y).card = m := by simp [EB]

lemma EAB_card (m : ℕ) (x y : Fin m → Bool) :
    (EA m x ∩ EB m y).card = ExtensionComplexity.TSP.bitDot x y := by
  have h : EA m x ∩ EB m y = (Finset.univ.filter fun i => x i && y i).map
      (emb m 1 (by omega) x) := by
    have va : ∀ i : Fin m, (emb m 1 (by omega) x i).val
        = if x i then i.val else 1*m + i.val := fun _ => rfl
    have vb : ∀ i : Fin m, (emb m 2 le_rfl y i).val
        = if y i then i.val else 2*m + i.val := fun _ => rfl
    ext u
    simp only [EA, EB, Finset.mem_inter, Finset.mem_map, Finset.mem_univ, true_and,
      Finset.mem_filter, Bool.and_eq_true]
    constructor
    · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      have h1 := congrArg Fin.val hi
      have h2 := congrArg Fin.val hj
      rw [va] at h1
      rw [vb] at h2
      have hil := i.isLt
      have hjl := j.isLt
      cases hx : x i <;> cases hy : y j <;> simp [hx, hy] at h1 h2
      · omega
      · omega
      · omega
      · have : i = j := Fin.ext (by omega)
        subst this
        exact ⟨i, ⟨hx, hy⟩, hi⟩
    · rintro ⟨i, ⟨hx, hy⟩, hi⟩
      refine ⟨⟨i, hi⟩, ⟨i, ?_⟩⟩
      rw [← hi]
      apply Fin.ext
      rw [va, vb, hx, hy]
      simp
  rw [h, Finset.card_map]
  rfl

/-! ### Words -/

def words (d : ℕ) : Finset (List Bool) :=
  (Finset.range (d+1)).biUnion (fun n => (Finset.univ : Finset (Fin n → Bool)).image List.ofFn)

lemma mem_words (d : ℕ) (w : List Bool) (h : w.length ≤ d) : w ∈ words d := by
  simp only [words, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ,
    true_and]
  exact ⟨w.length, by omega, fun i => w[i], by simp⟩

lemma words_card (d : ℕ) : (words d).card ≤ 2^(d+1) := by
  have h1 : (words d).card ≤ ∑ n ∈ Finset.range (d+1), 2^n := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun n _ => ?_))
    refine Finset.card_image_le.trans ?_
    simp
  have h2 : ∀ k, ∑ n ∈ Finset.range k, 2^n < 2^k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega
  exact h1.trans (h2 _).le

/-! ### Concentration -/

lemma cheb {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (S : Set Ω) [DecidablePred (· ∈ S)] (hS : MeasurableSet S) (k : ℕ) (hk : 1 ≤ k)
    (h : ℝ) (hh : 0 < h) :
    (Measure.pi (fun _ : Fin k => ν)).real
      {ω | (k:ℝ)*h/2 ≤ |(∑ i, if ω i ∈ S then (1:ℝ) else 0) - k * ν.real S|}
      ≤ 1/(k*h^2) := by
  set f : Ω → ℝ := fun a => if a ∈ S then (1:ℝ) else 0 with hf
  have hfm : Measurable f := Measurable.ite hS measurable_const measurable_const
  have hfi : f = S.indicator (fun _ => (1:ℝ)) := by
    funext a; simp [hf, Set.indicator_apply]
  have hfint : ∫ a, f a ∂ν = ν.real S := by
    rw [hfi, integral_indicator_const _ hS]; simp
  have hbound : ∀ a, f a ∈ Set.Icc (0:ℝ) 1 := by
    intro a; simp only [hf]; split_ifs <;> simp
  have hmem : MemLp f 2 ν :=
    MemLp.of_bound hfm.aestronglyMeasurable 1 (ae_of_all _ (fun a => by
      simp only [hf]; split_ifs <;> simp))
  set π := Measure.pi (fun _ : Fin k => ν) with hπ
  set N : (Fin k → Ω) → ℝ := ∑ i, fun ω => f (ω i) with hN
  have hmemi : ∀ i : Fin k, MemLp (fun ω : Fin k → Ω => f (ω i)) 2 π := fun i =>
    hmem.comp_measurePreserving (measurePreserving_eval (fun _ : Fin k => ν) i)
  have hNmem : MemLp N 2 π := memLp_finsetSum' _ (fun i _ => hmemi i)
  have hint : ∫ ω, N ω ∂π = k * ν.real S := by
    simp only [hN, Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => (hmemi i).integrable (by norm_num))]
    have : ∀ i : Fin k, ∫ ω, f (ω i) ∂π = ν.real S := by
      intro i
      rw [← hfint]
      exact integral_comp_eval (μ := fun _ : Fin k => ν) (i := i) hfm.aestronglyMeasurable
    simp [this]
  have hvar : variance N π ≤ k/4 := by
    rw [hN, hπ, variance_sum_pi (fun _ => hmem)]
    have hv : variance f ν ≤ ((1 - 0)/2)^2 :=
      variance_le_sq_of_bounded (ae_of_all _ hbound) hfm.aemeasurable
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (k:ℝ)/4 = k * ((1 - 0)/2)^2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg k)
  have hkpos : (0:ℝ) < k := by exact_mod_cast hk
  have hc : (0:ℝ) < k*h/2 := by positivity
  have ch := meas_ge_le_variance_div_sq hNmem hc
  rw [hint] at ch
  have hset : {ω : Fin k → Ω | (k:ℝ)*h/2 ≤ |(∑ i, if ω i ∈ S then (1:ℝ) else 0) - k * ν.real S|}
      = {ω | (k:ℝ)*h/2 ≤ |N ω - k * ν.real S|} := by
    ext ω; simp [hN, hf]
  rw [hset]
  have hv0 : 0 ≤ variance N π / (k*h/2)^2 := div_nonneg (variance_nonneg _ _) (sq_nonneg _)
  have := ENNReal.toReal_le_of_le_ofReal hv0 ch
  refine this.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_right hvar (show (0:ℝ) ≤ k*h^2 by positivity)
  nlinarith

/-! ### One-instance bound -/

set_option maxHeartbeats 1000000 in
lemma one_instance : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ m, N ≤ m →
    ∀ σ : Protocol (Finset (Fin (4*m))) (Finset (Fin (4*m))), ∀ ℓ : ℝ, 0 ≤ ℓ →
      CostOn (fun _ _ => True) σ ℓ →
      0 < acceptance σ (udConditional m true) - acceptance σ (udConditional m false) →
      (acceptance σ (udConditional m true) - acceptance σ (udConditional m false))^2 * m
        ≤ C * (ℓ+1) := by
  classical
  obtain ⟨α, δ, hα, hδ, N, hR⟩ := ExtensionComplexity.TSP.razborov_distributional
  set ε : ℝ := min (1/2) (3*α/16) with hε
  have hεpos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε2 : ε ≤ 1/2 := min_le_left _ _
  have hεα : ε ≤ 3*α/16 := min_le_right _ _
  set c0 : ℝ := |Real.log (3*α/16) / Real.log 2| with hc0
  have hc00 : 0 ≤ c0 := abs_nonneg _
  have hE : 0 < 1/ε := by positivity
  refine ⟨(1/ε + 1 + c0)/δ, div_pos (by linarith) hδ, max N 1, le_max_right _ _, ?_⟩
  intro m hm σ ℓ hℓ hcost hpos
  have hmN : N ≤ m := le_trans (le_max_left _ _) hm
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
  set q0 := acceptance σ (udConditional m false) with hq0
  set q1 := acceptance σ (udConditional m true) with hq1
  set h := q1 - q0 with hh
  set d := ⌊ℓ⌋₊ with hd
  have hlen : ∀ x y c, (σ.history x y c).length ≤ d := fun x y c =>
    Nat.le_floor (hcost x y trivial c)
  letI : MeasurableSpace (Equiv.Perm (Fin (4*m))) := ⊤
  haveI : DiscreteMeasurableSpace (Equiv.Perm (Fin (4*m))) := ⟨fun _ => trivial⟩
  set M : ℕ := Fintype.card (Equiv.Perm (Fin (4*m))) with hM
  set u : Measure (Equiv.Perm (Fin (4*m))) := (PMF.uniformOfFintype _).toMeasure with hu
  haveI : IsProbabilityMeasure u := by rw [hu]; infer_instance
  set ν : Measure (Equiv.Perm (Fin (4*m)) × σ.Coins) := u.prod σ.coinsLaw with hν
  haveI : IsProbabilityMeasure ν := by rw [hν]; infer_instance
  set r : Finset (Fin (4*m)) × Finset (Fin (4*m)) → ℝ := fun xy =>
    σ.coinsLaw.real {c | σ.output xy.1 xy.2 c = true} with hr
  have hacc : ∀ s, acceptance σ (udConditional m s) = (∑ τ, r (udPair m s τ)) / M := by
    intro s
    have : acceptance σ (udConditional m s) = Ex (udConditional m s) r := rfl
    rw [this, udConditional, Ex_map, Ex_uniform]
  -- the one-run acceptance set on bit strings
  set Z : (Fin m → Bool) × (Fin m → Bool) → Set (Equiv.Perm (Fin (4*m)) × σ.Coins) :=
    fun p => {a | σ.output ((EA m p.1).map a.1.toEmbedding) ((EB m p.2).map a.1.toEmbedding) a.2
      = true} with hZ
  have hZm : ∀ p, MeasurableSet (Z p) := by
    intro p
    have : Measurable (fun a : σ.Coins × Equiv.Perm (Fin (4*m)) =>
        σ.output ((EA m p.1).map a.2.toEmbedding) ((EB m p.2).map a.2.toEmbedding) a.1) :=
      measurable_from_prod_countable_left (fun ρ => meas_output σ
        ((EA m p.1).map ρ.toEmbedding) ((EB m p.2).map ρ.toEmbedding))
    exact (this.comp measurable_swap) (measurableSet_singleton true)
  have hZval : ∀ p s, ExtensionComplexity.TSP.bitDot p.1 p.2 = Bool.toNat s →
      ν.real (Z p) = acceptance σ (udConditional m s) := by
    intro p s hs
    obtain ⟨τ, hτ⟩ := exists_udPair m hm1 s (EA m p.1) (EB m p.2) (EA_card _ _) (EB_card _ _)
      (by rw [EAB_card]; exact hs)
    have h1 : ν (Z p) = ∑ ρ, u {ρ} * σ.coinsLaw (Prod.mk ρ ⁻¹' Z p) := by
      rw [hν, Measure.prod_apply (hZm p), lintegral_fintype]
      exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    have h2 : ν.real (Z p) = ∑ ρ, (M:ℝ)⁻¹ * r (udPair m s (τ.trans ρ)) := by
      rw [measureReal_def, h1, ENNReal.toReal_sum]
      · refine Finset.sum_congr rfl (fun ρ _ => ?_)
        rw [ENNReal.toReal_mul, hu, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
          PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← hM]
        congr 1
        have e : udPair m s (τ.trans ρ)
            = ((EA m p.1).map ρ.toEmbedding, (EB m p.2).map ρ.toEmbedding) := by
          rw [← udPair_trans, hτ]
        rw [hr, e]
        rfl
      · intro ρ _
        exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
    rw [h2, hacc, ← Finset.mul_sum, div_eq_inv_mul]
    congr 1
    exact Equiv.sum_comp (Equiv.mulRight τ : Equiv.Perm (Equiv.Perm (Fin (4*m))))
      (fun τ' => r (udPair m s τ'))
  -- repetition
  have hh0 : 0 < h := hpos
  have hh1 : h ≤ 1 := by
    have b0 : 0 ≤ q0 := by
      rw [hq0, hacc]
      exact div_nonneg (Finset.sum_nonneg (fun _ _ => measureReal_nonneg)) (Nat.cast_nonneg _)
    have b1 : q1 ≤ 1 := by
      rw [hq1, hacc]
      apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
      have : ∀ τ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (4*m)))),
          r (udPair m true τ) ≤ 1 := fun τ _ => measureReal_le_one
      refine (Finset.sum_le_sum this).trans ?_
      simp [hM]
    linarith
  set k : ℕ := ⌈(1/ε)/h^2⌉₊ with hk
  have hk1 : 1 ≤ k := Nat.ceil_pos.mpr (div_pos hE (by positivity))
  have hkpos : (0:ℝ) < k := by exact_mod_cast hk1
  have hkge : (1/ε)/h^2 ≤ k := Nat.le_ceil _
  have hkle : (k:ℝ) ≤ (1/ε + 1)/h^2 := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ (1/ε)/h^2 from div_nonneg hE.le (sq_nonneg _))
    have h2 : (1:ℝ) ≤ 1/h^2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    rw [add_div]
    rw [← hk] at h1
    linarith
  have herr : 1/(k*h^2) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity : (0:ℝ) < h^2), div_le_iff₀ hεpos] at hkge
    linarith
  set π : Measure (Fin k → Equiv.Perm (Fin (4*m)) × σ.Coins) :=
    Measure.pi (fun _ : Fin k => ν) with hπ
  haveI : IsProbabilityMeasure π := by rw [hπ]; infer_instance
  set θ : ℝ := k*(q0+q1)/2 with hθ
  set cnt : (Fin m → Bool) × (Fin m → Bool) → (Fin k → Equiv.Perm (Fin (4*m)) × σ.Coins) → ℝ :=
    fun p ω => ∑ i, if ω i ∈ Z p then (1:ℝ) else 0 with hcnt
  have hcntm : ∀ p, Measurable (cnt p) := by
    intro p
    refine Finset.measurable_sum _ (fun i _ => ?_)
    exact Measurable.ite ((measurable_pi_apply i) (hZm p)) measurable_const measurable_const
  set Rej : (Fin m → Bool) × (Fin m → Bool) → Set (Fin k → Equiv.Perm (Fin (4*m)) × σ.Coins) :=
    fun p => {ω | cnt p ω < θ} with hRej
  have hRejm : ∀ p, MeasurableSet (Rej p) := fun p => measurableSet_lt (hcntm p) measurable_const
  have hch : ∀ p, π.real {ω | (k:ℝ)*h/2 ≤ |cnt p ω - k * ν.real (Z p)|} ≤ ε := by
    intro p
    exact (cheb ν (Z p) (hZm p) k hk1 h hh0).trans herr
  have hA0 : ∀ p, ExtensionComplexity.TSP.bitDot p.1 p.2 = 0 → 1 - ε ≤ π.real (Rej p) := by
    intro p hp
    have hv : ν.real (Z p) = q0 := hZval p false hp
    have hsub : (Rej p)ᶜ ⊆ {ω | (k:ℝ)*h/2 ≤ |cnt p ω - k * ν.real (Z p)|} := by
      intro ω hω
      simp only [hRej, Set.mem_compl_iff, Set.mem_setOf_eq, not_lt] at hω ⊢
      rw [hv]
      refine le_trans ?_ (le_abs_self _)
      rw [hθ] at hω
      rw [hh]; linarith
    have := (measureReal_mono (μ := π) hsub).trans (hch p)
    rw [probReal_compl_eq_one_sub (hRejm p)] at this
    linarith
  have hB1 : ∀ p, ExtensionComplexity.TSP.bitDot p.1 p.2 = 1 → π.real (Rej p) ≤ ε := by
    intro p hp
    have hv : ν.real (Z p) = q1 := hZval p true hp
    have hsub : Rej p ⊆ {ω | (k:ℝ)*h/2 ≤ |cnt p ω - k * ν.real (Z p)|} := by
      intro ω hω
      simp only [hRej, Set.mem_setOf_eq] at hω ⊢
      rw [hv]
      refine le_trans ?_ (neg_le_abs _)
      rw [hθ] at hω
      rw [hh]; linarith
    exact (measureReal_mono (μ := π) hsub).trans (hch p)
  obtain ⟨A, B, μ, hμ0, hμ1, hA, hB, hμA, hrect⟩ := hR m hmN
  -- rectangle decomposition for fixed coins
  set T : ℝ := (2:ℝ)^(((d+1)*k : ℕ) : ℝ) * (2:ℝ)^(-(δ*m)) with hT
  have hpt : ∀ ω : Fin k → Equiv.Perm (Fin (4*m)) × σ.Coins,
      α * (∑ p ∈ A, if ω ∈ Rej p then μ p else 0) - T
        ≤ ∑ p ∈ B, if ω ∈ Rej p then μ p else 0 := by
    intro ω
    set H : (Fin m → Bool) → (Fin m → Bool) → Fin k → List Bool := fun x y i =>
      σ.history ((EA m x).map (ω i).1.toEmbedding) ((EB m y).map (ω i).1.toEmbedding) (ω i).2
      with hH
    set Q : (Fin m → Bool) → (Fin k → List Bool) → Prop := fun y w =>
      (∑ i, if σ.out ((EB m y).map (ω i).1.toEmbedding) (ω i).2.1 (ω i).2.2.2 (w i) = true
        then (1:ℝ) else 0) < θ with hQ
    set W := Fintype.piFinset (fun _ : Fin k => words d) with hW
    have hRQ : ∀ p : (Fin m → Bool) × (Fin m → Bool), ω ∈ Rej p ↔ Q p.2 (H p.1 p.2) := by
      intro p
      exact Iff.rfl
    set R1 : (Fin k → List Bool) → Set (Fin m → Bool) := fun w => {x | ∃ y, H x y = w} with hR1
    set R2 : (Fin k → List Bool) → Set (Fin m → Bool) := fun w =>
      {y | (∃ x, H x y = w) ∧ Q y w} with hR2
    have hrc : ∀ (w : Fin k → List Bool) (p : (Fin m → Bool) × (Fin m → Bool)),
        (p.1 ∈ R1 w ∧ p.2 ∈ R2 w) ↔ (H p.1 p.2 = w ∧ ω ∈ Rej p) := by
      intro w p
      constructor
      · rintro ⟨⟨y', hy'⟩, ⟨x', hx'⟩, hq⟩
        have : H p.1 p.2 = w := by
          funext i
          exact execute_mix _ _ _ _ _ _ _ (congrFun hy' i) (congrFun hx' i)
        refine ⟨this, ?_⟩
        rw [hRQ, this]; exact hq
      · rintro ⟨h1, h2⟩
        rw [hRQ, h1] at h2
        exact ⟨⟨p.2, h1⟩, ⟨p.1, h1⟩, h2⟩
    have hsplit : ∀ S : Finset ((Fin m → Bool) × (Fin m → Bool)),
        (∑ p ∈ S, if ω ∈ Rej p then μ p else 0)
          = ∑ w ∈ W, ∑ p ∈ S.filter (fun p => p.1 ∈ R1 w ∧ p.2 ∈ R2 w), μ p := by
      intro S
      rw [← Finset.sum_filter]
      have hmaps : ∀ p ∈ S.filter (fun p => ω ∈ Rej p), H p.1 p.2 ∈ W := by
        intro p _
        rw [hW, Fintype.mem_piFinset]
        intro i
        exact mem_words _ _ (hlen _ _ _)
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext p
      simp only [Finset.mem_filter, hrc]
      tauto
    have hWc : (W.card : ℝ) ≤ (2:ℝ)^(((d+1)*k : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      have : W.card ≤ 2^((d+1)*k) := by
        rw [hW, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          pow_mul]
        exact Nat.pow_le_pow_left (words_card d) k
      exact_mod_cast this
    have hsum := Finset.sum_le_sum (s := W) (fun w _ => hrect (R1 w) (R2 w))
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum
    rw [hsplit A, hsplit B]
    refine le_trans ?_ (le_trans hsum (le_of_eq ?_))
    · have : (W.card:ℝ) * (2:ℝ)^(-(δ*m)) ≤ T :=
        mul_le_mul_of_nonneg_right hWc (Real.rpow_nonneg (by norm_num) _)
      refine sub_le_sub (le_of_eq ?_) this
      congr 1
      refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr ?_ (fun _ _ => rfl))
      congr
    · refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr ?_ (fun _ _ => rfl))
      congr
  -- averaging
  have hint : ∀ S : Finset ((Fin m → Bool) × (Fin m → Bool)),
      Integrable (fun ω => ∑ p ∈ S, if ω ∈ Rej p then μ p else 0) π ∧
      ∫ ω, (∑ p ∈ S, if ω ∈ Rej p then μ p else 0) ∂π = ∑ p ∈ S, π.real (Rej p) * μ p := by
    intro S
    have e : ∀ p, (fun ω => if ω ∈ Rej p then μ p else 0)
        = (Rej p).indicator (fun _ => μ p) := by
      intro p; funext ω; simp [Set.indicator_apply]
    have i1 : ∀ p, Integrable (fun ω => if ω ∈ Rej p then μ p else 0) π := by
      intro p; rw [e]; exact (integrable_const _).indicator (hRejm p)
    refine ⟨integrable_finsetSum _ (fun p _ => i1 p), ?_⟩
    rw [integral_finsetSum _ (fun p _ => i1 p)]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [e, integral_indicator_const _ (hRejm p), smul_eq_mul]
  have havg : α * (∑ p ∈ A, π.real (Rej p) * μ p) - T ≤ ∑ p ∈ B, π.real (Rej p) * μ p := by
    have := integral_mono (μ := π) (((hint A).1.const_mul α).sub (integrable_const T))
      (hint B).1 hpt
    simp only [Pi.sub_apply] at this
    rw [integral_sub ((hint A).1.const_mul α) (integrable_const T), integral_const_mul,
      (hint A).2, (hint B).2] at this
    simpa using this
  have hAlow : (1-ε) * (3/4) ≤ ∑ p ∈ A, π.real (Rej p) * μ p := by
    rw [← hμA, Finset.mul_sum]
    exact Finset.sum_le_sum (fun p hp => mul_le_mul_of_nonneg_right (hA0 p (hA p hp)) (hμ0 p))
  have hBup : ∑ p ∈ B, π.real (Rej p) * μ p ≤ ε := by
    have h1 : ∑ p ∈ B, π.real (Rej p) * μ p ≤ ε * ∑ p ∈ B, μ p := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun p hp => mul_le_mul_of_nonneg_right (hB1 p (hB p hp)) (hμ0 p))
    have h2 : ∑ p ∈ B, μ p ≤ 1 := by
      rw [← hμ1]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun p _ _ => hμ0 p)
    exact h1.trans (by nlinarith)
  have hTlow : 3*α/16 ≤ T := by
    have h1 : α * (3/8) ≤ α * (∑ p ∈ A, π.real (Rej p) * μ p) :=
      mul_le_mul_of_nonneg_left (le_trans (by linarith) hAlow) hα.le
    linarith
  have hexp : δ * m ≤ ((d:ℝ)+1)*k + c0 := by
    rw [hT, ← Real.rpow_add (by norm_num : (0:ℝ) < 2)] at hTlow
    have h1 := Real.log_le_log (by positivity) hTlow
    rw [Real.log_rpow (by norm_num : (0:ℝ) < 2)] at h1
    have h2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have h3 : Real.log (3*α/16) / Real.log 2 ≤ (((d+1)*k : ℕ) : ℝ) + -(δ*m) := by
      rw [div_le_iff₀ h2]; exact h1
    have h4 := neg_abs_le (Real.log (3*α/16) / Real.log 2)
    rw [← hc0] at h4
    push_cast at h3
    linarith
  have hdℓ : (d:ℝ) ≤ ℓ := Nat.floor_le hℓ
  have hfin : h^2 * (δ * m) ≤ (ℓ+1) * (1/ε + 1 + c0) := by
    have h1 := mul_le_mul_of_nonneg_left hexp (sq_nonneg h)
    have h2 : h^2 * (k:ℝ) ≤ 1/ε + 1 := by
      rw [le_div_iff₀ (by positivity : (0:ℝ) < h^2)] at hkle
      linarith
    have h3 : h^2 * c0 ≤ c0 := by
      have : h^2 ≤ 1 := by nlinarith
      nlinarith
    have h4 : ((d:ℝ)+1) * (h^2 * k) ≤ (ℓ+1) * (1/ε+1) :=
      mul_le_mul (by linarith) h2 (by positivity) (by linarith)
    have h5 : c0 ≤ (ℓ+1) * c0 := le_mul_of_one_le_left hc00 (by linarith)
    nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
  linarith

/-! ### Parity -/

lemma foldl_xor (a : Bool) (l : List Bool) : l.foldl xor a = xor a (l.foldl xor false) := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    simp only [List.foldl_cons]
    rw [ih (xor a b), ih (xor false b)]
    cases a <;> cases b <;> simp

lemma parity_cons (n : ℕ) (a : Bool) (v : Fin n → Bool) :
    parity (n+1) (Fin.cons a v) = xor a (parity n v) := by
  unfold parity
  rw [List.ofFn_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, List.foldl_cons]
  rw [foldl_xor]
  simp

def flipBits (n : ℕ) (b : Bool) (s : Fin (n+1) → Bool) : Fin (n+1) → Bool :=
  Fin.cons (xor b (parity n (Fin.tail s))) (Fin.tail s)

lemma parity_flipBits (n : ℕ) (b : Bool) (s : Fin (n+1) → Bool) :
    parity (n+1) (flipBits n b s) = b := by
  rw [flipBits, parity_cons]
  cases b <;> cases parity n (Fin.tail s) <;> rfl

lemma parityBits_eq (n : ℕ) (b : Bool) :
    parityBits (n+1) b = (PMF.uniformOfFintype (Fin (n+1) → Bool)).map (flipBits n b) := by
  unfold parityBits
  congr 1
  funext s i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.val_zero, if_true, flipBits, Fin.cons_zero]
    congr 1
    unfold parity
    rw [List.ofFn_succ]
    rfl
  · simp [flipBits, Fin.tail]

lemma sum_parity (n : ℕ) (F : (Fin (n+1) → Bool) → Bool → ℝ) :
    ∑ b : Bool, ∑ s : Fin (n+1) → Bool, F (flipBits n b s) b
      = 2 * ∑ v : Fin (n+1) → Bool, F v (parity (n+1) v) := by
  let e : Bool × (Fin (n+1) → Bool) ≃ (Fin (n+1) → Bool) × Bool :=
    { toFun := fun p => (flipBits n p.1 p.2, p.2 0)
      invFun := fun q => (parity (n+1) q.1, Fin.cons q.2 (Fin.tail q.1))
      left_inv := by
        rintro ⟨b, s⟩
        refine Prod.ext (parity_flipBits n b s) ?_
        simp only [flipBits, Fin.tail_cons]
        exact Fin.cons_self_tail s
      right_inv := by
        rintro ⟨v, a⟩
        refine Prod.ext ?_ (by simp)
        simp only [flipBits, Fin.tail_cons]
        have : parity (n+1) v = xor (v 0) (parity n (Fin.tail v)) := by
          conv_lhs => rw [← Fin.cons_self_tail v]
          rw [parity_cons]
        rw [this]
        conv_rhs => rw [← Fin.cons_self_tail v]
        congr 1
        cases v 0 <;> cases parity n (Fin.tail v) <;> rfl }
  have h1 : ∑ b : Bool, ∑ s : Fin (n+1) → Bool, F (flipBits n b s) b
      = ∑ p : Bool × (Fin (n+1) → Bool), F (e p).1 (parity (n+1) (e p).1) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun s _ => ?_))
    show _ = F (flipBits n b s) (parity (n+1) (flipBits n b s))
    rw [parity_flipBits]
  rw [h1, Equiv.sum_comp e (fun q => F q.1 (parity (n+1) q.1)), Fintype.sum_prod_type]
  simp [Finset.mul_sum, two_mul, Finset.sum_add_distrib]

/-! ### The mixture -/

noncomputable def mix (m : ℕ) : PMF (Finset (Fin (4*m)) × Finset (Fin (4*m))) :=
  (PMF.uniformOfFintype (Bool × Equiv.Perm (Fin (4*m)))).map (fun w => udPair m w.1 w.2)

def fint (m : ℕ) (X Y : Finset (Fin (4*m))) : Bool := decide (X ∩ Y).Nonempty

lemma fint_udPair (m : ℕ) (hm : 1 ≤ m) (s : Bool) (σ : Equiv.Perm (Fin (4*m))) :
    fint m (udPair m s σ).1 (udPair m s σ).2 = s := by
  have h := udPair_inter m hm s σ
  unfold fint
  cases s
  · simp only [Bool.toNat_false, Finset.card_eq_zero] at h
    simp [h]
  · simp only [Bool.toNat_true] at h
    rw [decide_eq_true_eq, ← Finset.card_pos]; omega

lemma prod_apply_fin {α β : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] (ν : Measure α) [IsFiniteMeasure ν] (κ : Measure β) [IsFiniteMeasure κ]
    (S : Set (α × β)) (hS : MeasurableSet S) :
    ((ν.prod κ) S).toReal = ∑ a, (ν {a}).toReal * κ.real (Prod.mk a ⁻¹' S) := by
  rw [Measure.prod_apply hS, lintegral_fintype, ENNReal.toReal_sum]
  · exact Finset.sum_congr rfl (fun a _ => by rw [ENNReal.toReal_mul, mul_comm]; rfl)
  · intro a _
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)

lemma success_mix (m : ℕ) (hm : 1 ≤ m) [MeasurableSpace (Finset (Fin (4*m)))]
    [DiscreteMeasurableSpace (Finset (Fin (4*m)))]
    (σ : Protocol (Finset (Fin (4*m))) (Finset (Fin (4*m))))
    (μ : ProbabilityMeasure (Finset (Fin (4*m)) × Finset (Fin (4*m))))
    (hμ : (μ : Measure _) = (mix m).toMeasure) :
    success σ μ (fint m)
      = 1/2 + (acceptance σ (udConditional m true) - acceptance σ (udConditional m false))/2 := by
  classical
  set r : Finset (Fin (4*m)) × Finset (Fin (4*m)) → ℝ := fun xy =>
    σ.coinsLaw.real {c | σ.output xy.1 xy.2 c = true} with hr
  have hacc : ∀ s, acceptance σ (udConditional m s)
      = (∑ τ, r (udPair m s τ)) / Fintype.card (Equiv.Perm (Fin (4*m))) := by
    intro s
    have : acceptance σ (udConditional m s) = Ex (udConditional m s) r := rfl
    rw [this, udConditional, Ex_map, Ex_uniform]
  set G : Finset (Fin (4*m)) × Finset (Fin (4*m)) → ℝ := fun xy =>
    σ.coinsLaw.real {c | σ.output xy.1 xy.2 c = fint m xy.1 xy.2} with hG
  have hS : MeasurableSet {s : (Finset (Fin (4*m)) × Finset (Fin (4*m))) × σ.Coins |
      σ.output s.1.1 s.1.2 s.2 = fint m s.1.1 s.1.2} := by
    have h1 := measurableProtocol_of_countable σ
    have h2 : Measurable (fun s : (Finset (Fin (4*m)) × Finset (Fin (4*m))) × σ.Coins =>
        fint m s.1.1 s.1.2) :=
      (Measurable.of_discrete (f := fun xy : Finset (Fin (4*m)) × Finset (Fin (4*m)) =>
        fint m xy.1 xy.2)).comp measurable_fst
    exact measurableSet_eq_fun h1 h2
  have h1 : success σ μ (fint m) = Ex (mix m) G := by
    unfold success
    rw [hμ, prod_apply_fin _ _ _ hS]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    rfl
  have hGv : ∀ s τ, G (udPair m s τ) = if s then r (udPair m s τ) else 1 - r (udPair m s τ) := by
    intro s τ
    simp only [hG, hr, fint_udPair m hm]
    cases s
    · simp only [Bool.false_eq_true, if_false]
      rw [← probReal_compl_eq_one_sub (meas_set σ _ _ true)]
      congr 1
      ext c; simp
    · simp
  rw [h1, mix, Ex_map, Ex_uniform, Fintype.sum_prod_type, Fintype.card_prod, hacc, hacc]
  have hM : (Fintype.card (Equiv.Perm (Fin (4*m))) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [hGv, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Fintype.card_bool]
  push_cast
  field_simp
  ring

lemma iid_sum {I V : Type} [Fintype I] [Fintype V] [Nonempty I] [DecidableEq V]
    (g : I → V) (t : ℕ) (Φ : (Fin t → V) → ℝ) :
    ∑ z : Fin t → V, (∏ i, (((PMF.uniformOfFintype I).map g) (z i)).toReal) * Φ z
      = (∑ w : Fin t → I, Φ (fun i => g (w i))) / (Fintype.card I : ℝ)^t := by
  have h : ∀ v, (((PMF.uniformOfFintype I).map g) v).toReal
      = (∑ a : I, if g a = v then (1:ℝ) else 0) / Fintype.card I := by
    intro v
    have e : (((PMF.uniformOfFintype I).map g) v).toReal
        = Ex ((PMF.uniformOfFintype I).map g) (fun b => if b = v then 1 else 0) := by
      simp [Ex]
    rw [e, Ex_map, Ex_uniform]
  simp only [h, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.prod_sum, div_mul_eq_mul_div, Finset.sum_mul]
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [Finset.sum_eq_single (fun i => g (w i))]
  · simp
  · intro z _ hz
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Ne.symm hi]), zero_mul]
  · simp

lemma xorSuccess_mix (m n : ℕ) (hm : 1 ≤ m) [MeasurableSpace (Finset (Fin (4*m)))]
    [DiscreteMeasurableSpace (Finset (Fin (4*m)))]
    (P : Protocol (UDInput m (n+1)) (UDInput m (n+1)))
    (μ : ProbabilityMeasure (Finset (Fin (4*m)) × Finset (Fin (4*m))))
    (hμ : (μ : Measure _) = (mix m).toMeasure) :
    xorSuccess (n+1) P μ (fint m)
      = 1/2 + (acceptance P (udXorLaw m (n+1) true)
          - acceptance P (udXorLaw m (n+1) false))/2 := by
  classical
  set r : UDInput m (n+1) × UDInput m (n+1) → ℝ := fun xy =>
    P.coinsLaw.real {c | P.output xy.1 xy.2 c = true} with hr
  set inp : (Fin (n+1) → Bool) → (Fin (n+1) → Equiv.Perm (Fin (4*m))) →
      UDInput m (n+1) × UDInput m (n+1) := fun s σ =>
    ((fun i => (udPair m (s i) (σ i)).1), (fun i => (udPair m (s i) (σ i)).2)) with hinp
  set M : ℝ := (Fintype.card (Fin (n+1) → Equiv.Perm (Fin (4*m))) : ℝ) with hMdef
  have hM : M ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  set Q : (Fin (n+1) → Bool) → ℝ := fun s => (∑ σ, r (inp s σ)) / M with hQ
  set B : ℝ := (Fintype.card (Fin (n+1) → Bool) : ℝ) with hBdef
  have hB : B ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hacc : ∀ b, acceptance P (udXorLaw m (n+1) b) = (∑ s, Q (flipBits n b s)) / B := by
    intro b
    have : acceptance P (udXorLaw m (n+1) b) = Ex (udXorLaw m (n+1) b) r := rfl
    rw [this, udXorLaw, Ex_bind, parityBits_eq, Ex_map, Ex_uniform]
    congr 1
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [Ex_map, Ex_uniform]
  set tgt : (Fin (n+1) → Finset (Fin (4*m)) × Finset (Fin (4*m))) → Bool := fun z =>
    (List.ofFn (fun i => fint m (z i).1 (z i).2)).foldl xor false with htgt
  set Φ : (Fin (n+1) → Finset (Fin (4*m)) × Finset (Fin (4*m))) → ℝ := fun z =>
    P.coinsLaw.real {c | P.output (fun i => (z i).1) (fun i => (z i).2) c = tgt z} with hΦ
  have hS : MeasurableSet {s : (Fin (n+1) → Finset (Fin (4*m)) × Finset (Fin (4*m))) × P.Coins |
      P.output (fun i => (s.1 i).1) (fun i => (s.1 i).2) s.2 = tgt s.1} := by
    have h1 : Measurable (fun s : (Fin (n+1) → Finset (Fin (4*m)) × Finset (Fin (4*m))) × P.Coins
        => P.output (fun i => (s.1 i).1) (fun i => (s.1 i).2) s.2) := by
      have G : Measurable (fun p : P.Coins × (Fin (n+1) → Finset (Fin (4*m)) × Finset (Fin (4*m)))
          => P.output (fun i => (p.2 i).1) (fun i => (p.2 i).2) p.1) :=
        measurable_from_prod_countable_left (fun z => meas_output P
          (fun i => (z i).1) (fun i => (z i).2))
      exact G.comp (measurable_snd.prodMk measurable_fst)
    have h2 : Measurable (fun s : (Fin (n+1) → Finset (Fin (4*m)) × Finset (Fin (4*m))) × P.Coins
        => tgt s.1) := (Measurable.of_discrete (f := tgt)).comp measurable_fst
    exact measurableSet_eq_fun h1 h2
  have h1 : xorSuccess (n+1) P μ (fint m)
      = ∑ z, (∏ i, ((mix m) (z i)).toReal) * Φ z := by
    unfold xorSuccess
    rw [prod_apply_fin _ _ _ hS]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [Measure.pi_singleton, ENNReal.toReal_prod]
    congr 1
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [hμ, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  have hΦv : ∀ s σ, Φ (fun i => udPair m (s i) (σ i))
      = if parity (n+1) s then r (inp s σ) else 1 - r (inp s σ) := by
    intro s σ
    have ht : tgt (fun i => udPair m (s i) (σ i)) = parity (n+1) s := by
      simp only [htgt, parity, fint_udPair m hm]
    simp only [hΦ, hr, ht, hinp]
    cases parity (n+1) s
    · simp only [Bool.false_eq_true, if_false]
      rw [← probReal_compl_eq_one_sub (meas_set P _ _ true)]
      congr 1
      ext c; simp
    · simp
  have h2 : xorSuccess (n+1) P μ (fint m)
      = (∑ s, if parity (n+1) s then Q s else 1 - Q s) / B := by
    rw [h1]
    have := iid_sum (I := Bool × Equiv.Perm (Fin (4*m)))
      (fun w => udPair m w.1 w.2) (n+1) Φ
    unfold mix
    rw [this]
    have e : ∑ w : Fin (n+1) → Bool × Equiv.Perm (Fin (4*m)),
        Φ (fun i => udPair m (w i).1 (w i).2)
        = ∑ s : Fin (n+1) → Bool, ∑ σ : Fin (n+1) → Equiv.Perm (Fin (4*m)),
            Φ (fun i => udPair m (s i) (σ i)) := by
      rw [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin (n+1)) (fun _ => Bool)
        (fun _ => Equiv.Perm (Fin (4*m)))) _ _ (fun w => rfl)
    have c : (Fintype.card (Bool × Equiv.Perm (Fin (4*m))) : ℝ)^(n+1) = B * M := by
      rw [hBdef, hMdef]
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      push_cast
      rw [mul_pow]
    rw [e, c, mul_comm B M, ← div_div]
    congr 1
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    simp only [hΦv, hQ]
    cases parity (n+1) s
    · simp only [Bool.false_eq_true, if_false]
      rw [Finset.sum_sub_distrib, sub_div]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      rw [← hMdef, div_self hM]
    · simp
  have h3 := sum_parity n (fun v b => if b then Q v else 1 - Q v)
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h3
  rw [← hBdef] at h3
  rw [h2, hacc, hacc]
  field_simp
  linarith

/-! ### Truncation and flipping -/

def modify {X Y : Type} (P : Protocol X Y) (d : ℕ) (f : Bool) : Protocol X Y :=
  { P with
    tree := fun r => trunc d (P.tree r)
    out := fun y r b h => xor f (P.out y r b h)
    tree_measurable := (Measurable.of_discrete (f := trunc d)).comp P.tree_measurable
    out_measurable := fun y h =>
      (Measurable.of_discrete (f := xor f)).comp (P.out_measurable y h) }

lemma modify_cost {X Y : Type} (P : Protocol X Y) (d : ℕ) (f : Bool) (x : X) (y : Y)
    (c : P.Coins) : ((modify P d f).history x y c).length ≤ d := by
  have := trunc_length d (P.tree c.1) (P.sendA x c.1 c.2.1) (P.sendB y c.1 c.2.2) []
  simp only [List.length_nil, zero_add] at this
  exact this

lemma modify_output {X Y : Type} (P : Protocol X Y) (d : ℕ) (f : Bool) (x : X) (y : Y)
    (c : P.Coins) (h : (P.history x y c).length ≤ d) :
    (modify P d f).output x y c = xor f (P.output x y c) := by
  have e : (modify P d f).history x y c = P.history x y c :=
    trunc_execute d (P.tree c.1) (P.sendA x c.1 c.2.1) (P.sendB y c.1 c.2.2) []
      (by show (P.history x y c).length ≤ ([] : List Bool).length + d; simpa using h)
  show xor f (P.out y c.1 c.2.2 ((modify P d f).history x y c)) = _
  rw [e]
  rfl

lemma udXorLaw_support (m t : ℕ) (hm : 1 ≤ m) (b : Bool) (xy : UDInput m t × UDInput m t)
    (h : udXorLaw m t b xy ≠ 0) : UDInputs m t xy.1 xy.2 := by
  have h' : xy ∈ (udXorLaw m t b).support := h
  rw [udXorLaw, PMF.mem_support_bind_iff] at h'
  obtain ⟨s, _, hs⟩ := h'
  rw [PMF.mem_support_map_iff] at hs
  obtain ⟨σ, _, rfl⟩ := hs
  refine ⟨fun i => (udPair_card m (s i) (σ i)).1, fun i => (udPair_card m (s i) (σ i)).2, fun i => ?_⟩
  show ((udPair m (s i) (σ i)).1 ∩ (udPair m (s i) (σ i)).2).card ≤ 1
  rw [udPair_inter m hm]
  exact Bool.toNat_le _

lemma modify_acceptance (m t : ℕ) (hm : 1 ≤ m) (P : Protocol (UDInput m t) (UDInput m t))
    (d : ℕ) (f : Bool)
    (hc : ∀ x y, UDInputs m t x y → ∀ c : P.Coins, (P.history x y c).length ≤ d) (b : Bool) :
    acceptance (modify P d f) (udXorLaw m t b)
      = if f then 1 - acceptance P (udXorLaw m t b) else acceptance P (udXorLaw m t b) := by
  classical
  set p := udXorLaw m t b with hp
  set r : UDInput m t × UDInput m t → ℝ := fun xy =>
    P.coinsLaw.real {c | P.output xy.1 xy.2 c = true} with hr
  have h1 : acceptance (modify P d f) p = Ex p (fun xy => if f then 1 - r xy else r xy) := by
    unfold acceptance Ex
    refine Finset.sum_congr rfl (fun xy _ => ?_)
    by_cases h0 : p xy = 0
    · simp [h0]
    have hu := udXorLaw_support m t hm b xy h0
    congr 1
    have e : {c : P.Coins | (modify P d f).output xy.1 xy.2 c = true}
        = {c : P.Coins | xor f (P.output xy.1 xy.2 c) = true} := by
      ext c
      simp only [Set.mem_setOf_eq]
      rw [modify_output P d f _ _ c (hc _ _ hu c)]
    show P.coinsLaw.real {c : P.Coins | (modify P d f).output xy.1 xy.2 c = true} = _
    rw [e]
    cases f
    · simp [hr]
    · simp only [hr, if_true]
      rw [← probReal_compl_eq_one_sub (meas_set P _ _ true)]
      congr 1
      ext c; simp
  have h2 : acceptance P p = Ex p r := rfl
  have hsum : ∑ xy, (p xy).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top p a), ← tsum_fintype (L := .unconditional _),
      PMF.tsum_coe, ENNReal.toReal_one]
  rw [h1, h2]
  cases f
  · simp
  · simp only [if_true, Ex, mul_sub, mul_one, Finset.sum_sub_distrib, hsum]

end CoarseMatching.LowerBound.Dev.L43

namespace CoarseMatching.LowerBound

open CoarseMatching.LowerBound.Dev.L43 Filter

theorem chk_lemma_4_3 : ∃ C : ℝ, 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ < 1 →
    ∃ t : ℕ, 2 ≤ t ∧ (t : ℝ) ≤ C/γ ∧
      ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
        ∀ π : Protocol (UDInput m t) (UDInput m t),
          CostOn (UDInputs m t) π ((m : ℝ)^(1-γ)) →
          udGap m t π ≤ (m : ℝ)^(-4 : ℝ) := by
  obtain ⟨K, hK, hXOR⟩ := lemma_3_1
  obtain ⟨C₁, hC₁, N, hN, hone⟩ := one_instance
  have hK0 : 0 < K := by linarith
  refine ⟨32*K+1, by linarith, ?_⟩
  intro γ hγ hγ1
  set t := ⌈32*K/γ⌉₊ with ht
  have h32 : 32 ≤ 32*K/γ := by
    rw [le_div_iff₀ hγ]; nlinarith
  have htge : 32*K/γ ≤ t := Nat.le_ceil _
  have ht2 : 2 ≤ t := by
    have : (2:ℝ) ≤ t := by linarith
    exact_mod_cast this
  have htpos : (0:ℝ) < t := by linarith
  have htle : (t:ℝ) ≤ (32*K+1)/γ := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ 32*K/γ by positivity)
    rw [← ht] at h1
    have h2 : (1:ℝ) ≤ 1/γ := by
      rw [le_div_iff₀ hγ]; linarith
    rw [add_div]; linarith
  have hKt : K/t ≤ γ/32 := by
    rw [div_le_iff₀ hγ] at htge
    rw [div_le_iff₀ htpos]; linarith
  refine ⟨t, ht2, htle, ?_⟩
  set D : ℝ := C₁ * (K * (4/γ) * 2 + 1) with hD
  have hev : ∀ᶠ m : ℕ in atTop, N ≤ m ∧ (t:ℝ) ≤ (m:ℝ)^(1-γ) ∧ K^2 * D < (m:ℝ)^(3*γ/8) := by
    refine (eventually_ge_atTop N).and (Eventually.and ?_ ?_)
    · exact ((tendsto_rpow_atTop (show 0 < 1-γ by linarith)).comp
        tendsto_natCast_atTop_atTop).eventually_ge_atTop _
    · exact ((tendsto_rpow_atTop (show 0 < 3*γ/8 by positivity)).comp
        tendsto_natCast_atTop_atTop).eventually_gt_atTop _
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.mp hev
  refine ⟨max m₁ 1, le_max_right _ _, ?_⟩
  intro m hm π hcost
  obtain ⟨hmN, hmt, hmbig⟩ := hm₁ m (le_trans (le_max_left _ _) hm)
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
  have hmR : (1:ℝ) ≤ m := by exact_mod_cast hm1
  have hm0 : (0:ℝ) < m := by linarith
  by_contra hcon
  rw [not_le] at hcon
  set g : ℝ := (m:ℝ)^(-4:ℝ) with hg
  have hg0 : 0 < g := Real.rpow_pos_of_pos hm0 _
  have hg1 : g ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hmR (by norm_num)
  set d := ⌊(m:ℝ)^(1-γ)⌋₊ with hd
  have hcd : ∀ x y, UDInputs m t x y → ∀ c : π.Coins, (π.history x y c).length ≤ d :=
    fun x y h c => Nat.le_floor (hcost x y h c)
  set a1 := acceptance π (udXorLaw m t true) with ha1
  set a0 := acceptance π (udXorLaw m t false) with ha0
  have hgap : g < |a1 - a0| := hcon
  obtain ⟨f, hf⟩ : ∃ f : Bool, g < acceptance (modify π d f) (udXorLaw m t true)
      - acceptance (modify π d f) (udXorLaw m t false) := by
    rcases le_total a0 a1 with h | h
    · refine ⟨false, ?_⟩
      rw [modify_acceptance m t hm1 π d _ hcd, modify_acceptance m t hm1 π d _ hcd]
      rw [abs_of_nonneg (by linarith)] at hgap
      simpa [← ha1, ← ha0] using hgap
    · refine ⟨true, ?_⟩
      rw [modify_acceptance m t hm1 π d _ hcd, modify_acceptance m t hm1 π d _ hcd]
      rw [abs_of_nonpos (by linarith)] at hgap
      simp only [if_true, ← ha1, ← ha0]
      linarith
  letI : MeasurableSpace (Finset (Fin (4*m))) := ⊤
  haveI : DiscreteMeasurableSpace (Finset (Fin (4*m))) := ⟨fun _ => trivial⟩
  let μ : ProbabilityMeasure (Finset (Fin (4*m)) × Finset (Fin (4*m))) :=
    ⟨(mix m).toMeasure, inferInstance⟩
  have hμ : (μ : Measure _) = (mix m).toMeasure := rfl
  set π' := modify π d f with hπ'
  set L : ℝ := (m:ℝ)^(1-γ) with hL
  have hcost' : CostOn (fun _ _ => True) π' L := by
    intro x y _ c
    have h1 : (π'.history x y c).length ≤ d := modify_cost π d f x y c
    have h2 : (d:ℝ) ≤ L := Nat.floor_le (Real.rpow_nonneg hm0.le _)
    exact le_trans (by exact_mod_cast h1) h2
  obtain ⟨n, hn⟩ : ∃ n, t = n + 1 := ⟨t-1, by omega⟩
  have hsucc : 1/2 + g/2 ≤ xorSuccess t π' μ (fint m) := by
    have key : ∀ (s : ℕ) (_ : s = n+1) (P : Protocol (UDInput m s) (UDInput m s)),
        xorSuccess s P μ (fint m)
          = 1/2 + (acceptance P (udXorLaw m s true) - acceptance P (udXorLaw m s false))/2 := by
      intro s hs P
      subst hs
      exact xorSuccess_mix m n hm1 P μ hμ
    rw [key t hn π']
    linarith
  obtain ⟨σ, _, hσc, hσs⟩ := hXOR (Finset (Fin (4*m))) (Finset (Fin (4*m))) (fint m) μ
    Measurable.of_discrete t L g ht2 hmt hg0 hg1 π'
    (measurableProtocol_of_countable π') hcost' hsucc
  rw [success_mix m hm1 σ μ hμ] at hσs
  set h := acceptance σ (udConditional m true) - acceptance σ (udConditional m false) with hh
  have hL2 : (2:ℝ) ≤ L := le_trans (by exact_mod_cast ht2) hmt
  have hlog0 : 0 ≤ Real.log (2*L) := Real.log_nonneg (by linarith)
  set ℓ : ℝ := K*L*Real.log (2*L)*g^(-K/(t : ℝ)) with hℓ
  have hℓ0 : 0 ≤ ℓ := by
    have : 0 ≤ g^(-K/(t : ℝ)) := Real.rpow_nonneg hg0.le _
    have : 0 ≤ L := by linarith
    positivity
  have e1 : g^(K/(t:ℝ)) = (m:ℝ)^(-(4*(K/t))) := by
    rw [hg, ← Real.rpow_mul hm0.le]; congr 1; ring
  have e2 : g^(-K/(t:ℝ)) = (m:ℝ)^(4*(K/t)) := by
    rw [hg, ← Real.rpow_mul hm0.le]; congr 1; ring
  have hhlow : (m:ℝ)^(-(4*(K/t))) / K ≤ h := by
    rw [e1] at hσs
    have : (m:ℝ)^(-(4*(K/t))) / (2*K) = ((m:ℝ)^(-(4*(K/t))) / K)/2 := by
      field_simp
    linarith
  have hhpos : 0 < h := lt_of_lt_of_le (div_pos (Real.rpow_pos_of_pos hm0 _) hK0) hhlow
  have hbound := hone m hmN σ ℓ hℓ0 hσc hhpos
  rw [← hh] at hbound
  set e : ℝ := 1 - 3*γ/4 + 4*(K/t) with he
  have hKt0 : 0 ≤ K/t := div_nonneg hK0.le htpos.le
  have he0 : 0 ≤ e := by rw [he]; linarith
  have hlogle : Real.log (2*L) ≤ (4/γ) * 2 * (m:ℝ)^(γ/4) := by
    have hLm : L ≤ m := by
      rw [hL]
      conv_rhs => rw [← Real.rpow_one (m:ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hmR (by linarith)
    have h1 : Real.log (2*L) ≤ Real.log (2*m) :=
      Real.log_le_log (by linarith) (by linarith)
    have h2 := Real.log_le_rpow_div (show (0:ℝ) ≤ 2*m by positivity)
      (show 0 < γ/4 by positivity)
    have h3 : (2*(m:ℝ))^(γ/4) ≤ 2 * (m:ℝ)^(γ/4) := by
      rw [Real.mul_rpow (by norm_num) hm0.le]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hm0.le _)
      conv_rhs => rw [← Real.rpow_one (2:ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    refine h1.trans (h2.trans ?_)
    rw [div_le_iff₀ (by positivity)]
    refine h3.trans (le_of_eq ?_)
    field_simp
  have hℓle : ℓ ≤ K * (4/γ) * 2 * (m:ℝ)^e := by
    have hsplit : (m:ℝ)^e = (m:ℝ)^(1-γ) * (m:ℝ)^(γ/4) * (m:ℝ)^(4*(K/t)) := by
      rw [← Real.rpow_add hm0, ← Real.rpow_add hm0]; congr 1; rw [he]; ring
    rw [hℓ, e2, hsplit, ← hL]
    have hL0 : 0 ≤ L := by linarith
    have : K*L*Real.log (2*L) * (m:ℝ)^(4*(K/t))
        ≤ K*L*((4/γ) * 2 * (m:ℝ)^(γ/4)) * (m:ℝ)^(4*(K/t)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogle (by positivity))
        (Real.rpow_nonneg hm0.le _)
    refine this.trans (le_of_eq ?_)
    ring
  have hRHS : C₁ * (ℓ+1) ≤ D * (m:ℝ)^e := by
    have h1 : (1:ℝ) ≤ (m:ℝ)^e := Real.one_le_rpow hmR he0
    rw [hD, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC₁.le
    rw [add_mul, one_mul]
    linarith
  have hLHS : (m:ℝ)^(1 - 8*(K/t)) / K^2 ≤ h^2 * m := by
    have h1 := pow_le_pow_left₀ (div_nonneg (Real.rpow_nonneg hm0.le _) hK0.le) hhlow 2
    have h2 := mul_le_mul_of_nonneg_right h1 hm0.le
    refine le_trans (le_of_eq ?_) h2
    have : (m:ℝ)^(1 - 8*(K/t))
        = (m:ℝ)^(-(4*(K/t))) * (m:ℝ)^(-(4*(K/t))) * m := by
      conv_rhs => arg 2; rw [← Real.rpow_one (m:ℝ)]
      rw [← Real.rpow_add hm0, ← Real.rpow_add hm0]; congr 1; ring
    rw [this]
    ring
  have hfinal := hLHS.trans (hbound.trans hRHS)
  rw [div_le_iff₀ (by positivity)] at hfinal
  have hge : (m:ℝ)^(3*γ/8) * (m:ℝ)^e ≤ (m:ℝ)^(1 - 8*(K/t)) := by
    rw [← Real.rpow_add hm0]
    refine Real.rpow_le_rpow_of_exponent_le hmR ?_
    rw [he]; linarith
  have : (m:ℝ)^(3*γ/8) * (m:ℝ)^e ≤ (K^2 * D) * (m:ℝ)^e := by
    refine hge.trans (hfinal.trans (le_of_eq ?_))
    ring
  have := le_of_mul_le_mul_right this (Real.rpow_pos_of_pos hm0 _)
  linarith

end CoarseMatching.LowerBound
end

theorem solution : type_of% @CoarseMatching.LowerBound.chk_lemma_4_3 := @CoarseMatching.LowerBound.chk_lemma_4_3
