-- Prove2me | solution 1 for CaiZhuInfo.Matrix.deterministic_local_decoding
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:29:39.171266+00:00
-- url     : https://prove2.me/submissions/db93b680-dd7c-4642-85ef-1fbce04f8cbb

import Mathlib
import Definitions.hex_7e.hex_b3.Def_CaiZhuInfo_Matrix_Protocol

open MeasureTheory
open scoped Classical ENNReal

namespace CZ_RERR
open CaiZhuInfo.Matrix

def consA : (tree : CommunicationTree) → (List Bool → Bool) → List Bool → tree.Outcome → Prop
  | .leaf, _, _, _ => True
  | .alice zero _, a, h, .inl o => a h = false ∧ consA zero a (h ++ [false]) o
  | .alice _ one, a, h, .inr o => a h = true ∧ consA one a (h ++ [true]) o
  | .bob zero _, a, h, .inl o => consA zero a (h ++ [false]) o
  | .bob _ one, a, h, .inr o => consA one a (h ++ [true]) o

def consB : (tree : CommunicationTree) → (List Bool → Bool) → List Bool → tree.Outcome → Prop
  | .leaf, _, _, _ => True
  | .alice zero _, b, h, .inl o => consB zero b (h ++ [false]) o
  | .alice _ one, b, h, .inr o => consB one b (h ++ [true]) o
  | .bob zero _, b, h, .inl o => b h = false ∧ consB zero b (h ++ [false]) o
  | .bob _ one, b, h, .inr o => b h = true ∧ consB one b (h ++ [true]) o

theorem exec_iff : ∀ (tree : CommunicationTree) (a b : List Bool → Bool) (hist : List Bool)
    (o : tree.Outcome), tree.executeOutcome a b hist = o ↔ consA tree a hist o ∧ consB tree b hist o
  | .leaf, a, b, hist, o => by simp [consA, consB]; rfl
  | .alice zero one, a, b, hist, .inl o => by
      have ih := exec_iff zero a b (hist ++ [false]) o
      cases ha : a hist <;> simp [CommunicationTree.executeOutcome, consA, consB, ha] <;>
        first | exact Sum.inl_injective.eq_iff.trans ih | exact Sum.inr_injective.eq_iff.trans ih
  | .alice zero one, a, b, hist, .inr o => by
      have ih := exec_iff one a b (hist ++ [true]) o
      cases ha : a hist <;> simp [CommunicationTree.executeOutcome, consA, consB, ha] <;>
        first | exact Sum.inl_injective.eq_iff.trans ih | exact Sum.inr_injective.eq_iff.trans ih
  | .bob zero one, a, b, hist, .inl o => by
      have ih := exec_iff zero a b (hist ++ [false]) o
      cases hb : b hist <;> simp [CommunicationTree.executeOutcome, consA, consB, hb] <;>
        first | exact Sum.inl_injective.eq_iff.trans ih | exact Sum.inr_injective.eq_iff.trans ih
  | .bob zero one, a, b, hist, .inr o => by
      have ih := exec_iff one a b (hist ++ [true]) o
      cases hb : b hist <;> simp [CommunicationTree.executeOutcome, consA, consB, hb] <;>
        first | exact Sum.inl_injective.eq_iff.trans ih | exact Sum.inr_injective.eq_iff.trans ih

theorem exec_msgs : ∀ (tree : CommunicationTree) (a b : List Bool → Bool) (hist : List Bool),
    tree.execute a b hist = hist ++ tree.outcomeMessages (tree.executeOutcome a b hist)
  | .leaf, a, b, hist => by simp [CommunicationTree.execute, CommunicationTree.outcomeMessages]
  | .alice zero one, a, b, hist => by
      cases ha : a hist <;>
        simp [CommunicationTree.execute, CommunicationTree.executeOutcome,
          CommunicationTree.outcomeMessages, ha, exec_msgs zero, exec_msgs one]
  | .bob zero one, a, b, hist => by
      cases hb : b hist <;>
        simp [CommunicationTree.execute, CommunicationTree.executeOutcome,
          CommunicationTree.outcomeMessages, hb, exec_msgs zero, exec_msgs one]

theorem meas_consA {Ω : Type} [MeasurableSpace Ω] (A : Ω → List Bool → Bool)
    (hA : ∀ l, Measurable fun ω => A ω l) :
    ∀ (tree : CommunicationTree) (hist : List Bool) (o : tree.Outcome),
      MeasurableSet {ω | consA tree (A ω) hist o}
  | .leaf, hist, o => by simp [consA]
  | .alice zero one, hist, .inl o => by
      simp only [consA, Set.ofPred_and]
      exact ((hA hist) (measurableSet_singleton false)).inter (meas_consA A hA zero _ o)
  | .alice zero one, hist, .inr o => by
      simp only [consA, Set.ofPred_and]
      exact ((hA hist) (measurableSet_singleton true)).inter (meas_consA A hA one _ o)
  | .bob zero one, hist, .inl o => by
      simp only [consA]; exact meas_consA A hA zero _ o
  | .bob zero one, hist, .inr o => by
      simp only [consA]; exact meas_consA A hA one _ o

theorem meas_consB {Ω : Type} [MeasurableSpace Ω] (B : Ω → List Bool → Bool)
    (hB : ∀ l, Measurable fun ω => B ω l) :
    ∀ (tree : CommunicationTree) (hist : List Bool) (o : tree.Outcome),
      MeasurableSet {ω | consB tree (B ω) hist o}
  | .leaf, hist, o => by simp [consB]
  | .alice zero one, hist, .inl o => by
      simp only [consB]; exact meas_consB B hB zero _ o
  | .alice zero one, hist, .inr o => by
      simp only [consB]; exact meas_consB B hB one _ o
  | .bob zero one, hist, .inl o => by
      simp only [consB, Set.ofPred_and]
      exact ((hB hist) (measurableSet_singleton false)).inter (meas_consB B hB zero _ o)
  | .bob zero one, hist, .inr o => by
      simp only [consB, Set.ofPred_and]
      exact ((hB hist) (measurableSet_singleton true)).inter (meas_consB B hB one _ o)


section prot
variable {X Y Z : Type} (P : Protocol X Y Z)

def Aset (x : X) (r : P.shared.Carrier) (h : P.tree.Outcome) : Set P.privateA.Carrier :=
  {α | consA P.tree (P.sendA x r α) [] h}

def Bset (y : Y) (r : P.shared.Carrier) (h : P.tree.Outcome) : Set P.privateB.Carrier :=
  {β | consB P.tree (P.sendB y r β) [] h}

def Bzset (y : Y) (r : P.shared.Carrier) (h : P.tree.Outcome) (z : Z) :
    Set P.privateB.Carrier :=
  {β | consB P.tree (P.sendB y r β) [] h ∧ P.out y r β (P.tree.outcomeMessages h) = z}

theorem mA (x : X) (r : P.shared.Carrier) (h : P.tree.Outcome) : MeasurableSet (Aset P x r h) :=
  meas_consA (fun α => P.sendA x r α)
    (fun l => (P.sendA_measurable x l).comp measurable_prodMk_left) P.tree [] h

theorem mB (y : Y) (r : P.shared.Carrier) (h : P.tree.Outcome) : MeasurableSet (Bset P y r h) :=
  meas_consB (fun β => P.sendB y r β)
    (fun l => (P.sendB_measurable y l).comp measurable_prodMk_left) P.tree [] h

theorem mBz (y : Y) (r : P.shared.Carrier) (h : P.tree.Outcome) (z : Z) :
    MeasurableSet (Bzset P y r h z) := by
  have h1 := mB P y r h
  have h2 : @Measurable _ Z inferInstance ⊤ (fun β => P.out y r β (P.tree.outcomeMessages h)) :=
    (P.out_measurable y (P.tree.outcomeMessages h)).comp measurable_prodMk_left
  have h3 : MeasurableSet {β | P.out y r β (P.tree.outcomeMessages h) = z} :=
    @h2 {z} MeasurableSpace.measurableSet_top
  exact h1.inter h3

theorem Bset_eq [Fintype Z] (y : Y) (r : P.shared.Carrier) (h : P.tree.Outcome) :
    Bset P y r h = ⋃ z ∈ (Finset.univ : Finset Z), Bzset P y r h z := by
  ext β; simp [Bset, Bzset]


theorem Bz_disj [Fintype Z] (y : Y) (r : P.shared.Carrier) (h : P.tree.Outcome) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset Z)) (Bzset P y r h) := by
  intro z _ z' _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro β h1 h2
  exact hne (h1.2.symm.trans h2.2)

theorem measB_sum [Fintype Z] (y : Y) (r : P.shared.Carrier) (h : P.tree.Outcome) :
    P.privateB.law (Bset P y r h) = ∑ z, P.privateB.law (Bzset P y r h z) := by
  rw [Bset_eq]
  exact measure_biUnion_finset (Bz_disj P y r h) (fun z _ => mBz P y r h z)

noncomputable def Tset [Fintype Z] [DecidableEq Z] (f : X → Y → Z) (x : X) (y : Y) : Finset (P.tree.Outcome × Z) :=
  Finset.univ.filter fun hz => hz.2 ≠ f x y

theorem core [Fintype Z] [DecidableEq Z] (f : X → Y → Z) (x : X) (y : Y) (r : P.shared.Carrier)
    (α : P.privateA.Carrier) (β : P.privateB.Carrier) :
    P.out y r β (P.tree.execute (P.sendA x r α) (P.sendB y r β) []) ≠ f x y ↔
      ∃ hz ∈ Tset P f x y, α ∈ Aset P x r hz.1 ∧ β ∈ Bzset P y r hz.1 hz.2 := by
  rw [exec_msgs, List.nil_append]
  constructor
  · intro hne
    have hc := (exec_iff P.tree (P.sendA x r α) (P.sendB y r β) [] _).1 rfl
    refine ⟨(P.tree.executeOutcome (P.sendA x r α) (P.sendB y r β) [],
      P.out y r β (P.tree.outcomeMessages
        (P.tree.executeOutcome (P.sendA x r α) (P.sendB y r β) []))), ?_, hc.1, hc.2, rfl⟩
    simp [Tset, hne]
  · rintro ⟨⟨h, z⟩, hT, hA, hB, hz⟩
    have he := (exec_iff P.tree (P.sendA x r α) (P.sendB y r β) [] h).2 ⟨hA, hB⟩
    simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and] at hT
    rw [he, hz]; exact hT

theorem err_set_eq [Fintype Z] [DecidableEq Z] (f : X → Y → Z) (x : X) (y : Y) (r : P.shared.Carrier) :
    {e : P.privateA.Carrier × P.privateB.Carrier |
      P.out y r e.2 (P.tree.execute (P.sendA x r e.1) (P.sendB y r e.2) []) ≠ f x y} =
      ⋃ hz ∈ Tset P f x y, Aset P x r hz.1 ×ˢ Bzset P y r hz.1 hz.2 := by
  ext e
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, exists_prop]
  exact core P f x y r e.1 e.2

theorem err_disj [Fintype Z] [DecidableEq Z] (f : X → Y → Z) (x : X) (y : Y) (r : P.shared.Carrier) :
    Set.PairwiseDisjoint (↑(Tset P f x y))
      (fun hz : P.tree.Outcome × Z => Aset P x r hz.1 ×ˢ Bzset P y r hz.1 hz.2) := by
  rintro ⟨h, z⟩ _ ⟨h', z'⟩ _ hne
  rw [Function.onFun, Set.disjoint_left]
  rintro ⟨α, β⟩ ⟨hA, hB⟩ ⟨hA', hB'⟩
  have e1 := (exec_iff P.tree (P.sendA x r α) (P.sendB y r β) [] h).2 ⟨hA, hB.1⟩
  have e2 := (exec_iff P.tree (P.sendA x r α) (P.sendB y r β) [] h').2 ⟨hA', hB'.1⟩
  have hh : h = h' := e1.symm.trans e2
  subst hh
  exact hne (Prod.ext rfl (hB.2.symm.trans hB'.2))

theorem Sw_meas [Fintype Z] [DecidableEq Z] (f : X → Y → Z) (x : X) (y : Y) :
    MeasurableSet {c : P.Coins | P.output x y c ≠ f x y} := by
  have heq : {c : P.Coins | P.output x y c ≠ f x y} = ⋃ hz ∈ Tset P f x y,
      ({c : P.Coins | consA P.tree (P.sendA x c.1 c.2.1) [] hz.1} ∩
        ({c : P.Coins | consB P.tree (P.sendB y c.1 c.2.2) [] hz.1} ∩
          {c : P.Coins | P.out y c.1 c.2.2 (P.tree.outcomeMessages hz.1) = hz.2})) := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
    exact core P f x y c.1 c.2.1 c.2.2
  rw [heq]
  refine Finset.measurableSet_biUnion _ fun hz _ => ?_
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  · exact meas_consA (fun c : P.Coins => P.sendA x c.1 c.2.1)
      (fun l => (P.sendA_measurable x l).comp
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd))) P.tree [] hz.1
  · exact meas_consB (fun c : P.Coins => P.sendB y c.1 c.2.2)
      (fun l => (P.sendB_measurable y l).comp
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd))) P.tree [] hz.1
  · have h2 : @Measurable _ Z inferInstance ⊤
        (fun c : P.Coins => P.out y c.1 c.2.2 (P.tree.outcomeMessages hz.1)) :=
      (P.out_measurable y (P.tree.outcomeMessages hz.1)).comp
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    exact @h2 {hz.2} MeasurableSpace.measurableSet_top

theorem mAr (h : P.tree.Outcome) (x : X) :
    Measurable fun r => P.privateA.law (Aset P x r h) := by
  have hT : MeasurableSet {p : P.shared.Carrier × P.privateA.Carrier |
      consA P.tree (P.sendA x p.1 p.2) [] h} :=
    meas_consA (fun p : P.shared.Carrier × P.privateA.Carrier => P.sendA x p.1 p.2)
      (fun l => P.sendA_measurable x l) P.tree [] h
  exact measurable_measure_prodMk_left hT

theorem mBr (h : P.tree.Outcome) (z : Z) (y : Y) :
    Measurable fun r => P.privateB.law (Bzset P y r h z) := by
  have h1 : MeasurableSet {p : P.shared.Carrier × P.privateB.Carrier |
      consB P.tree (P.sendB y p.1 p.2) [] h} :=
    meas_consB (fun p : P.shared.Carrier × P.privateB.Carrier => P.sendB y p.1 p.2)
      (fun l => P.sendB_measurable y l) P.tree [] h
  have h2 := P.out_measurable y (P.tree.outcomeMessages h)
  have h3 : MeasurableSet {p : P.shared.Carrier × P.privateB.Carrier |
      P.out y p.1 p.2 (P.tree.outcomeMessages h) = z} :=
    @h2 {z} MeasurableSpace.measurableSet_top
  exact measurable_measure_prodMk_left (h1.inter h3)

theorem err_enn [Fintype Z] [DecidableEq Z] (f : X → Y → Z) (x : X) (y : Y) (r : P.shared.Carrier) :
    (P.privateA.law.prod P.privateB.law) {e : P.privateA.Carrier × P.privateB.Carrier |
      P.out y r e.2 (P.tree.execute (P.sendA x r e.1) (P.sendB y r e.2) []) ≠ f x y} =
      ∑ h, ∑ z, (if z = f x y then 0 else
        P.privateA.law (Aset P x r h) * P.privateB.law (Bzset P y r h z)) := by
  rw [err_set_eq, measure_biUnion_finset (err_disj P f x y r)
    (fun hz _ => (mA P x r hz.1).prod (mBz P y r hz.1 hz.2))]
  simp only [Measure.prod_prod]
  rw [Tset, Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : z = f x y <;> simp [hz]

theorem msgs_inj : ∀ (tree : CommunicationTree) (o o' : tree.Outcome),
    tree.outcomeMessages o = tree.outcomeMessages o' → o = o'
  | .leaf, o, o', _ => rfl
  | .alice zero one, .inl o, .inl o', h => by
      simp only [CommunicationTree.outcomeMessages, List.cons.injEq, true_and] at h
      rw [msgs_inj zero o o' h]
  | .alice zero one, .inr o, .inr o', h => by
      simp only [CommunicationTree.outcomeMessages, List.cons.injEq, true_and] at h
      rw [msgs_inj one o o' h]
  | .alice zero one, .inl o, .inr o', h => by
      simp [CommunicationTree.outcomeMessages] at h
  | .alice zero one, .inr o, .inl o', h => by
      simp [CommunicationTree.outcomeMessages] at h
  | .bob zero one, .inl o, .inl o', h => by
      simp only [CommunicationTree.outcomeMessages, List.cons.injEq, true_and] at h
      rw [msgs_inj zero o o' h]
  | .bob zero one, .inr o, .inr o', h => by
      simp only [CommunicationTree.outcomeMessages, List.cons.injEq, true_and] at h
      rw [msgs_inj one o o' h]
  | .bob zero one, .inl o, .inr o', h => by
      simp [CommunicationTree.outcomeMessages] at h
  | .bob zero one, .inr o, .inl o', h => by
      simp [CommunicationTree.outcomeMessages] at h

end prot

end CZ_RERR

namespace CZ_RERR_D
open CaiZhuInfo.Matrix CZ_RERR

section law
variable {X Y Z : Type} [Fintype Z] [DecidableEq Z]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (Q : Protocol X Y Z) (μ : PMF (X × Y)) (f : X → Y → Z)

theorem law_eq :
    Q.executionLaw μ {ω | Q.outputVar ω ≠ f ω.1.1 ω.1.2} =
      ∑' w : X × Y, μ w * Q.coinsLaw {c | Q.output w.1 w.2 c ≠ f w.1 w.2} := by
  haveI : IsProbabilityMeasure Q.coinsLaw := by unfold Protocol.coinsLaw; infer_instance
  set S : Set Q.Sample := {ω | Q.outputVar ω ≠ f ω.1.1 ω.1.2}
  set T : Set (X × Y) := μ.support
  have hTc : T.Countable := μ.support_countable
  have hTm : MeasurableSet T := hTc.measurableSet
  set A : Set Q.Sample := T ×ˢ Set.univ
  have hA0 : Q.executionLaw μ Aᶜ = 0 := by
    have hsub : Aᶜ ⊆ Tᶜ ×ˢ (Set.univ : Set Q.Coins) := by
      intro ω hω
      simp only [A, Set.mem_compl_iff, Set.mem_prod, Set.mem_univ, and_true] at hω ⊢
      exact hω
    refine le_antisymm ((measure_mono hsub).trans ?_) bot_le
    unfold Protocol.executionLaw
    rw [Measure.prod_prod, (PMF.toMeasure_apply_eq_zero_iff μ hTm.compl).2 disjoint_compl_right,
      zero_mul]
  have hSA : Q.executionLaw μ S = Q.executionLaw μ (S ∩ A) := by
    refine le_antisymm ?_ (measure_mono Set.inter_subset_left)
    calc Q.executionLaw μ S ≤ Q.executionLaw μ (S ∩ A) + Q.executionLaw μ (S \ A) :=
          measure_le_inter_add_sdiff _ _ _
      _ ≤ Q.executionLaw μ (S ∩ A) + 0 := by
          gcongr
          exact (measure_mono (fun ω hω => hω.2)).trans hA0.le
      _ = _ := add_zero _
  have hU : S ∩ A = ⋃ w ∈ T, ({w} : Set (X × Y)) ×ˢ {c : Q.Coins | Q.output w.1 w.2 c ≠ f w.1 w.2} := by
    ext ω
    simp only [S, A, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, and_true,
      Set.mem_iUnion, Set.mem_singleton_iff, exists_prop]
    exact ⟨fun ⟨h1, h2⟩ => ⟨ω.1, h2, rfl, h1⟩, fun ⟨w, hw, h1, h2⟩ => by subst h1; exact ⟨h2, hw⟩⟩
  have hdisj : T.PairwiseDisjoint
      (fun w => ({w} : Set (X × Y)) ×ˢ {c : Q.Coins | Q.output w.1 w.2 c ≠ f w.1 w.2}) := by
    intro w _ w' _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨h1, -⟩ ⟨h2, -⟩
    exact hne ((Set.mem_singleton_iff.1 h1).symm.trans (Set.mem_singleton_iff.1 h2))
  rw [hSA, hU, measure_biUnion hTc hdisj
    (fun w _ => (measurableSet_singleton w).prod (Sw_meas Q f w.1 w.2))]
  unfold Protocol.executionLaw
  simp only [Measure.prod_prod]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  refine tsum_subtype_eq_of_support_subset
    (f := fun w : X × Y => μ w * Q.coinsLaw {c | Q.output w.1 w.2 c ≠ f w.1 w.2}) (s := T) ?_
  intro w hw
  simp only [Function.mem_support] at hw
  exact (PMF.mem_support_iff μ w).2 (left_ne_zero_of_mul hw)

theorem coins_eq (x : X) (y : Y) :
    Q.coinsLaw {c | Q.output x y c ≠ f x y} =
      ∫⁻ r, ∑ h, ∑ z, (if z = f x y then 0 else
        Q.privateA.law (Aset Q x r h) * Q.privateB.law (Bzset Q y r h z)) ∂Q.shared.law := by
  unfold Protocol.coinsLaw
  rw [Measure.prod_apply (Sw_meas Q f x y)]
  refine lintegral_congr fun r => ?_
  exact err_enn Q f x y r

noncomputable def Wf (y : Y) (r : Q.shared.Carrier) (h : Q.tree.Outcome) (z : Z) : ℝ≥0∞ :=
  ∑' x, μ (x, y) * Q.privateA.law (Aset Q x r h) * (if z = f x y then 0 else 1)

def Cs (y : Y) : Set X := {x | μ (x, y) ≠ 0}

theorem Cs_countable (y : Y) : (Cs μ y).Countable :=
  (μ.support_countable.image Prod.fst).mono fun x hx => by exact ⟨(x, y), hx, rfl⟩

theorem Wf_sub (y : Y) (r : Q.shared.Carrier) (h : Q.tree.Outcome) (z : Z) :
    Wf Q μ f y r h z = ∑' x : Cs μ y,
      μ (x.1, y) * Q.privateA.law (Aset Q x.1 r h) * (if z = f x.1 y then 0 else 1) := by
  unfold Wf
  refine (tsum_subtype_eq_of_support_subset ?_).symm
  intro x hx
  simp only [Function.mem_support] at hx
  exact left_ne_zero_of_mul (left_ne_zero_of_mul hx)

theorem Wf_meas (y : Y) (h : Q.tree.Outcome) (z : Z) :
    Measurable fun r => Wf Q μ f y r h z := by
  haveI := (Cs_countable μ y).to_subtype
  simp_rw [Wf_sub]
  exact Measurable.ennreal_tsum fun x =>
    (measurable_const.mul (mAr Q h x.1)).mul measurable_const

theorem law_eq2 :
    Q.executionLaw μ {ω | Q.outputVar ω ≠ f ω.1.1 ω.1.2} =
      ∑' y, ∫⁻ r, ∑ h, ∑ z, Q.privateB.law (Bzset Q y r h z) * Wf Q μ f y r h z
        ∂Q.shared.law := by
  rw [law_eq, ENNReal.tsum_prod', ENNReal.tsum_comm]
  refine tsum_congr fun y => ?_
  haveI := (Cs_countable μ y).to_subtype
  simp only [coins_eq]
  rw [← tsum_subtype_eq_of_support_subset (s := Cs μ y) ?_]
  swap
  · intro x hx
    simp only [Function.mem_support] at hx
    exact left_ne_zero_of_mul hx
  simp_rw [← lintegral_const_mul' _ _ (PMF.apply_ne_top μ _)]
  rw [← lintegral_tsum]
  swap
  · intro x
    refine (Measurable.const_mul ?_ _).aemeasurable
    refine Finset.measurable_sum _ fun h _ => Finset.measurable_sum _ fun z _ => ?_
    by_cases hz : z = f x.1 y
    · simp only [hz, if_true]; exact measurable_const
    · simp only [hz, if_false]; exact (mAr Q h x.1).mul (mBr Q h z y)
  refine lintegral_congr fun r => ?_
  simp_rw [Wf_sub, Finset.mul_sum]
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun x => ?_
  by_cases hz : z = f x.1 y
  · simp [hz]
  · simp only [hz, if_false, mul_one]; ring

end law

section amin

noncomputable def argminF {n : ℕ} (hn : 0 < n) (V : Fin n → ℝ≥0∞) : Fin n :=
  (Finset.univ.filter (fun i => ∀ j, V i ≤ V j)).min' (by
    obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ V ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    exact ⟨i, by simpa using hi⟩)

theorem argminF_le {n : ℕ} (hn : 0 < n) (V : Fin n → ℝ≥0∞) (j : Fin n) :
    V (argminF hn V) ≤ V j := by
  have h := Finset.min'_mem (Finset.univ.filter (fun i => ∀ j, V i ≤ V j)) (by
    obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ V ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    exact ⟨i, by simpa using hi⟩)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact h j

theorem argminF_eq_iff {n : ℕ} (hn : 0 < n) (V : Fin n → ℝ≥0∞) (i : Fin n) :
    argminF hn V = i ↔ (∀ j, V i ≤ V j) ∧ ∀ j, j < i → ∃ k, V k < V j := by
  constructor
  · rintro rfl
    refine ⟨argminF_le hn V, fun j hj => ?_⟩
    by_contra hc
    push Not at hc
    have hmem : j ∈ Finset.univ.filter (fun i => ∀ j, V i ≤ V j) := by simpa using hc
    have := Finset.min'_le _ _ hmem
    exact absurd hj (not_lt.2 this)
  · rintro ⟨hgood, hmin⟩
    have hmem : i ∈ Finset.univ.filter (fun i => ∀ j, V i ≤ V j) := by simpa using hgood
    refine le_antisymm (Finset.min'_le _ _ hmem) ?_
    by_contra hlt
    push Not at hlt
    obtain ⟨k, hk⟩ := hmin _ hlt
    exact absurd (argminF_le hn V k) (not_le.2 hk)

theorem argminF_fiber {Ω : Type} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (V : Ω → Fin n → ℝ≥0∞) (hV : ∀ i, Measurable fun ω => V ω i) (i : Fin n) :
    MeasurableSet {ω | argminF hn (V ω) = i} := by
  have heq : {ω | argminF hn (V ω) = i} =
      (⋂ j, {ω | V ω i ≤ V ω j}) ∩ ⋂ j, {ω | j < i → ∃ k, V ω k < V ω j} := by
    ext ω; simp only [Set.mem_ofPred_eq, argminF_eq_iff, Set.mem_inter_iff, Set.mem_iInter]
  rw [heq]
  refine (MeasurableSet.iInter fun j => measurableSet_le (hV i) (hV j)).inter
    (MeasurableSet.iInter fun j => ?_)
  by_cases hj : j < i
  · have : {ω | j < i → ∃ k, V ω k < V ω j} = ⋃ k, {ω | V ω k < V ω j} := by
      ext ω; simp [hj]
    rw [this]
    exact MeasurableSet.iUnion fun k => measurableSet_lt (hV k) (hV j)
  · have : {ω | j < i → ∃ k, V ω k < V ω j} = Set.univ := by
      ext ω; simp [hj]
    rw [this]; exact MeasurableSet.univ

theorem top_meas_of_fibers {Ω W : Type} [MeasurableSpace Ω] [Fintype W] (g : Ω → W)
    (hg : ∀ w, MeasurableSet {ω | g ω = w}) : @Measurable Ω W _ ⊤ g := by
  intro s _
  have : g ⁻¹' s = ⋃ w ∈ (Finset.univ.filter (· ∈ s)), {ω | g ω = w} := by
    ext ω; simp
  rw [this]
  exact Finset.measurableSet_biUnion _ fun w _ => hg w

end amin

theorem law_rd {X Y Z : Type} [Fintype Z] [DecidableEq Z]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P : Protocol X Y Z) (μ : PMF (X × Y)) (f : X → Y → Z) (d : Y → P.Transcript → Z)
    (hd : ∀ y, @Measurable _ Z inferInstance ⊤ (d y)) :
    (P.replaceDecoder d hd).executionLaw μ
        {ω | (P.replaceDecoder d hd).outputVar ω ≠ f ω.1.1 ω.1.2} =
      ∑' y, ∫⁻ r, ∑ h, ∑ z, P.privateB.law {β | consB P.tree (P.sendB y r β) [] h ∧
        d y (r, P.tree.outcomeMessages h) = z} * Wf P μ f y r h z ∂P.shared.law :=
  law_eq2 (P.replaceDecoder d hd) μ f

instance listMSC : MeasurableSingletonClass (List Bool) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

end CZ_RERR_D

open CaiZhuInfo.Matrix CZ_RERR CZ_RERR_D in
theorem solution {X Y Z : Type}
    [Fintype Z]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P : Protocol X Y Z) (μ : PMF (X × Y)) (f : X → Y → Z) :
    ∃ (z : Y → P.Transcript → Z)
      (hz : ∀ y, @Measurable _ Z inferInstance ⊤ (z y)),
      (P.replaceDecoder z hz).averageError μ f ≤ P.averageError μ f ∧
      (P.replaceDecoder z hz).transcriptLaw μ = P.transcriptLaw μ ∧
      (P.replaceDecoder z hz).informationCost μ = P.informationCost μ := by
  obtain ⟨w0, -⟩ := μ.support_nonempty
  have hne : ∀ (R : RandomSource), Nonempty R.Carrier := fun R => by
    by_contra hc
    rw [not_nonempty_iff] at hc
    have h1 := R.probability.measure_univ
    rw [Set.univ_eq_empty_iff.2 hc, measure_empty] at h1
    exact zero_ne_one h1
  haveI := hne P.shared
  haveI := hne P.privateB
  haveI : Nonempty Z := ⟨P.out w0.2 (Classical.arbitrary _) (Classical.arbitrary _) []⟩
  have hn : 0 < Fintype.card Z := Fintype.card_pos
  let e : Fin (Fintype.card Z) ≃ Z := (Fintype.equivFin Z).symm
  let zhat : Y → P.shared.Carrier → P.tree.Outcome → Z := fun y r h =>
    e (argminF hn (fun i => Wf P μ f y r h (e i)))
  have hzmin : ∀ y r h z, Wf P μ f y r h (zhat y r h) ≤ Wf P μ f y r h z := by
    intro y r h z
    have := argminF_le hn (fun i => Wf P μ f y r h (e i)) (e.symm z)
    simpa [zhat] using this
  have hzmeas : ∀ y h, @Measurable _ Z _ ⊤ (fun r => zhat y r h) := by
    intro y h
    refine top_meas_of_fibers _ fun z => ?_
    have : {r | zhat y r h = z} = {r | argminF hn (fun i => Wf P μ f y r h (e i)) = e.symm z} := by
      ext r; simp only [Set.mem_ofPred_eq, zhat]
      constructor
      · intro hr; rw [← hr]; simp
      · intro hr; rw [hr]; simp
    rw [this]
    exact argminF_fiber hn (fun r i => Wf P μ f y r h (e i)) (fun i => Wf_meas P μ f y h (e i)) _
  let dec : Y → P.Transcript → Z := fun y t =>
    if hl : ∃ h, P.tree.outcomeMessages h = t.2 then zhat y t.1 hl.choose else e ⟨0, hn⟩
  have hdec : ∀ y r h, dec y (r, P.tree.outcomeMessages h) = zhat y r h := by
    intro y r h
    have hl : ∃ h', P.tree.outcomeMessages h' = P.tree.outcomeMessages h := ⟨h, rfl⟩
    simp only [dec, dif_pos hl]
    rw [msgs_inj P.tree _ _ hl.choose_spec]
  have hdm : ∀ y, @Measurable _ Z inferInstance ⊤ (dec y) := by
    intro y
    refine @measurable_from_prod_countable_left _ _ _ _ _ ⊤ _ _ _ fun l => ?_
    by_cases hl : ∃ h, P.tree.outcomeMessages h = l
    · simp only [dec, dif_pos hl]
      exact hzmeas y hl.choose
    · simp only [dec, dif_neg hl]
      exact @measurable_const _ _ ⊤ _ _
  refine ⟨dec, hdm, ?_, rfl, rfl⟩
  unfold Protocol.averageError
  haveI : IsProbabilityMeasure (P.executionLaw μ) := by
    unfold Protocol.executionLaw Protocol.coinsLaw; infer_instance
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  rw [law_rd, law_eq2]
  refine ENNReal.tsum_le_tsum fun y => lintegral_mono fun r => Finset.sum_le_sum fun h _ => ?_
  simp only [hdec]
  calc ∑ z, P.privateB.law {β | consB P.tree (P.sendB y r β) [] h ∧ zhat y r h = z} *
        Wf P μ f y r h z
      = P.privateB.law (Bset P y r h) * Wf P μ f y r h (zhat y r h) := by
        rw [Finset.sum_eq_single (zhat y r h)]
        · simp [Bset]
        · intro z _ hz
          have : {β | consB P.tree (P.sendB y r β) [] h ∧ zhat y r h = z} = ∅ := by
            ext β; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
            exact fun _ h' => hz h'.symm
          rw [this, measure_empty, zero_mul]
        · simp
    _ = ∑ z, P.privateB.law (Bzset P y r h z) * Wf P μ f y r h (zhat y r h) := by
        rw [measB_sum, Finset.sum_mul]
    _ ≤ ∑ z, P.privateB.law (Bzset P y r h z) * Wf P μ f y r h z :=
        Finset.sum_le_sum fun z _ => by gcongr; exact hzmin y r h z
