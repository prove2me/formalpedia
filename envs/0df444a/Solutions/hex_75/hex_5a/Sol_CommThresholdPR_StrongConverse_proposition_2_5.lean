-- Prove2me | solution 1 for CommThresholdPR.StrongConverse.proposition_2_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:37:26.196145+00:00
-- url     : https://prove2.me/submissions/dfe762f3-23f6-4bb4-ac18-f0f34b35e8eb

import Definitions.hex_37.hex_9c.Def_CommThresholdPR_StrongConverse_LibDiv
import Definitions.hex_41.hex_cf.Def_CommThresholdPR_StrongConverse_LibProto

-- ===== inlined module P25 =====

/-! # CT.P25 — milestone `proposition_2_5` (local name `ct_proposition_2_5`) -/

noncomputable section
open scoped BigOperators
set_option linter.unusedSectionVars false
namespace CommThresholdPR.StrongConverse

section P25
variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- Law of a tree whose transcript list is encoded by `enc`. -/
def p25_encLaw (t : BinaryTree X Y A B) (ν : PMF (X × Y)) {T : Type} (enc : List Bool → T) :
    PMF (Record X Y A B T) :=
  ν.bind fun xy => (t.run xy.1 xy.2).map fun z => ⟨xy.1, xy.2, z.2.1, z.2.2, enc z.1⟩

/-- Internal information of a record law. -/
def p25_info {T : Type} [Fintype T] (L : PMF (Record X Y A B T)) : ℝ :=
  cmi L Record.x Record.v Record.y + cmi L Record.y Record.v Record.x

theorem p25_bind_congr {α β : Type} (p : PMF α) (K K' : α → PMF β)
    (h : ∀ a ∈ p.support, K a = K' a) : p.bind K = p.bind K' := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : p a = 0
  · simp [ha]
  · rw [h a ((PMF.mem_support_iff _ _).2 ha)]

/-- Decoder of the first transcript bit. -/
def p25_head {T : Type} (enc : List Bool → T) (k : ℕ) (τ : T) : Bool :=
  ((Function.invFunOn enc {l : List Bool | l.length ≤ k} τ).head?).getD false

theorem p25_head_enc {T : Type} (enc : List Bool → T) (k : ℕ)
    (hinj : Set.InjOn enc {l | l.length ≤ k}) (v : Bool) (l : List Bool) (hl : l.length + 1 ≤ k) :
    p25_head enc k (enc (v :: l)) = v := by
  unfold p25_head
  rw [hinj.leftInvOn_invFunOn (show v :: l ∈ {l : List Bool | l.length ≤ k} by simpa using hl)]
  rfl

theorem p25_entropy_bool_le {Ω : Type} (p : PMF Ω) (f : Ω → Bool) : entropy p f ≤ 1 := by
  have := entropy_le_logb_card p f
  simpa using this

/-- One node of the induction: chain rule over the first bit and averaging over it. -/
theorem p25_node {T : Type} [Fintype T] (κ : X × Y → PMF Bool) (sub : Bool → BinaryTree X Y A B)
    (ν : PMF (X × Y)) (k : ℕ) (enc : List Bool → T)
    (hinj : Set.InjOn enc {l | l.length ≤ k + 1})
    (hb : ∀ xy ∈ ν.support, ∀ v ∈ (κ xy).support, ∀ w ∈ ((sub v).run xy.1 xy.2).support,
      w.1.length ≤ k)
    (ih : ∀ c : Bool, ∀ ν' : PMF (X × Y),
      (∀ xy ∈ ν'.support, ∀ w ∈ ((sub c).run xy.1 xy.2).support, w.1.length ≤ k) →
      p25_info (p25_encLaw (sub c) ν' (fun l => enc (c :: l))) ≤ k)
    (J : PMF ((X × Y) × Bool)) (hJ : J = ν.bind fun xy => (κ xy).map fun v => (xy, v))
    (K : (X × Y) × Bool → PMF (Record X Y A B T))
    (hK : ∀ q, K q = ((sub q.2).run q.1.1 q.1.2).map
      fun w => ⟨q.1.1, q.1.2, w.2.1, w.2.2, enc (q.2 :: w.1)⟩) :
    p25_info (J.bind K) ≤
      cmi (J.bind K) Record.x (fun z => p25_head enc (k + 1) z.v) Record.y +
      cmi (J.bind K) Record.y (fun z => p25_head enc (k + 1) z.v) Record.x + k := by
  classical
  set B : Record X Y A B T → Bool := fun z => p25_head enc (k + 1) z.v with hBdef
  set L := J.bind K with hLdef
  have hJsupp : ∀ q ∈ J.support, q.1 ∈ ν.support ∧ q.2 ∈ (κ q.1).support := by
    intro q hq
    rw [hJ, PMF.mem_support_bind_iff] at hq
    obtain ⟨xy, hxy, hq⟩ := hq
    rw [PMF.mem_support_map_iff] at hq
    obtain ⟨v, hv, rfl⟩ := hq
    exact ⟨hxy, hv⟩
  have hsupp : ∀ q ∈ J.support, ∀ ω ∈ (K q).support, (ω.x, ω.y, B ω) = (q.1.1, q.1.2, q.2) := by
    intro q hq ω hω
    obtain ⟨hq1, hq2⟩ := hJsupp q hq
    rw [hK, PMF.mem_support_map_iff] at hω
    obtain ⟨w, hw, rfl⟩ := hω
    have hl := hb q.1 hq1 q.2 hq2 w hw
    simp only [hBdef, Prod.mk.injEq, true_and]
    exact p25_head_enc enc (k + 1) hinj q.2 w.1 (by omega)
  have hB : ∀ q ∈ J.support, ∀ ω ∈ (K q).support, B ω = q.2 :=
    fun q hq ω hω => congrArg (fun t => t.2.2) (hsupp q hq ω hω)
  -- chain rules
  have hx : cmi L Record.x Record.v Record.y =
      cmi L Record.x B Record.y + cmi L Record.x Record.v (fun z => (z.y, B z)) := by
    rw [← cmi_chain]
    exact (cmi_congr_ae L Record.x Record.v Record.y Record.x (fun z => (B z, z.v)) Record.y
      id id (fun τ => (p25_head enc (k + 1) τ, τ)) Prod.snd id id
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl)).symm
  have hy : cmi L Record.y Record.v Record.x =
      cmi L Record.y B Record.x + cmi L Record.y Record.v (fun z => (z.x, B z)) := by
    rw [← cmi_chain]
    exact (cmi_congr_ae L Record.y Record.v Record.x Record.y (fun z => (B z, z.v)) Record.x
      id id (fun τ => (p25_head enc (k + 1) τ, τ)) Prod.snd id id
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl)).symm
  have hsx := cmi_eq_sum L Record.x Record.v Record.y B
  have hsy := cmi_eq_sum L Record.y Record.v Record.x B
  -- slices
  have hP : ∀ c, prob L (fun ω => B ω = c) = prob J (fun q => q.2 = c) := fun c =>
    proto_prob_bind_det J K B Prod.snd hB (fun t => t = c)
  have hslice : ∀ c, prob L (fun ω => B ω = c) *
      (cmi (condition L (fun ω => B ω = c)) Record.x Record.v Record.y +
       cmi (condition L (fun ω => B ω = c)) Record.y Record.v Record.x) ≤
      prob L (fun ω => B ω = c) * k := by
    intro c
    by_cases h0 : prob L (fun ω => B ω = c) = 0
    · rw [h0, zero_mul, zero_mul]
    have hpos : 0 < prob J (fun q => q.2 = c) := by
      rw [← hP]; exact lt_of_le_of_ne (prob_nonneg _ _) (Ne.symm h0)
    refine mul_le_mul_of_nonneg_left ?_ (prob_nonneg _ _)
    have hcond : condition L (fun ω => B ω = c) = (condition J (fun q => q.2 = c)).bind K :=
      proto_condition_bind_det J K B Prod.snd hB c hpos
    set νc := (condition J (fun q => q.2 = c)).map Prod.fst with hνc
    have hcj : ∀ q ∈ (condition J (fun q => q.2 = c)).support, q ∈ J.support ∧ q.2 = c :=
      fun q hq => (mem_support_condition J _ hpos q).1 hq
    have heq : condition L (fun ω => B ω = c) = p25_encLaw (sub c) νc (fun l => enc (c :: l)) := by
      rw [hcond, p25_encLaw, hνc, PMF.bind_map]
      apply p25_bind_congr
      intro q hq
      obtain ⟨_, hq2⟩ := hcj q hq
      rw [hK]
      obtain ⟨q1, q2⟩ := q
      simp only at hq2
      subst hq2
      rfl
    rw [heq]
    apply ih c νc
    intro xy hxy w hw
    rw [hνc, PMF.mem_support_map_iff] at hxy
    obtain ⟨q, hq, rfl⟩ := hxy
    obtain ⟨hqJ, hq2⟩ := hcj q hq
    obtain ⟨h1, h2⟩ := hJsupp q hqJ
    rw [hq2] at h2
    exact hb q.1 h1 c h2 w hw
  have hone : ∑ c, prob L (fun ω => B ω = c) = 1 := by
    have := prob_eq_sum L (fun _ => True) B
    rw [prob_true] at this
    rw [this]
    exact Finset.sum_congr rfl fun c _ => prob_congr _ fun _ _ => by simp
  unfold p25_info
  rw [hx, hy, hsx, hsy]
  have hsum : ∑ c, prob L (fun ω => B ω = c) *
        cmi (condition L (fun ω => B ω = c)) Record.x Record.v Record.y +
      ∑ c, prob L (fun ω => B ω = c) *
        cmi (condition L (fun ω => B ω = c)) Record.y Record.v Record.x ≤ k := by
    rw [← Finset.sum_add_distrib]
    calc _ = ∑ c, prob L (fun ω => B ω = c) *
          (cmi (condition L (fun ω => B ω = c)) Record.x Record.v Record.y +
           cmi (condition L (fun ω => B ω = c)) Record.y Record.v Record.x) :=
          Finset.sum_congr rfl fun c _ => by ring
      _ ≤ ∑ c, prob L (fun ω => B ω = c) * k := Finset.sum_le_sum fun c _ => hslice c
      _ = k := by rw [← Finset.sum_mul, hone, one_mul]
  linarith

/-- Probability of an input-and-bit event under the first-step law. -/
theorem p25_probJ (ν : PMF (X × Y)) (κ : X × Y → PMF Bool) (E : X × Y → Bool → Prop) :
    prob (ν.bind fun xy => (κ xy).map fun v => (xy, v)) (fun q => E q.1 q.2) =
      ∑ xy, (ν xy).toReal * prob (κ xy) (fun v => E xy v) := by
  rw [prob_bind]
  refine Finset.sum_congr rfl fun xy _ => ?_
  rw [prob_map]

theorem p25_probJ_fst (ν : PMF (X × Y)) (κ : X × Y → PMF Bool) (E : X × Y → Prop) :
    prob (ν.bind fun xy => (κ xy).map fun v => (xy, v)) (fun q => E q.1) = prob ν E := by
  have := proto_prob_bind_det ν (fun xy => (κ xy).map fun v => (xy, v)) Prod.fst id
    (fun xy _ q hq => by
      rw [PMF.mem_support_map_iff] at hq; obtain ⟨v, _, rfl⟩ := hq; rfl) E
  exact this

theorem p25_run_alice (bit : X → PMF Bool) (l r : BinaryTree X Y A B) (x : X) (y : Y) :
    (BinaryTree.alice bit l r).run x y =
      (bit x).bind (fun v => ((if v then r else l).run x y).map (fun z => (v :: z.1, z.2))) := by
  show (bit x).bind (fun v => (if v then r.run x y else l.run x y).map _) = _
  congr 1; funext v; cases v <;> rfl

theorem p25_run_bob (bit : Y → PMF Bool) (l r : BinaryTree X Y A B) (x : X) (y : Y) :
    (BinaryTree.bob bit l r).run x y =
      (bit y).bind (fun v => ((if v then r else l).run x y).map (fun z => (v :: z.1, z.2))) := by
  show (bit y).bind (fun v => (if v then r.run x y else l.run x y).map _) = _
  congr 1; funext v; cases v <;> rfl

/-- Main induction (generalized over the input law and the transcript encoding). -/
theorem p25_main (t : BinaryTree X Y A B) :
    ∀ (ν : PMF (X × Y)) (k : ℕ) {T : Type} [Fintype T] (enc : List Bool → T),
      Set.InjOn enc {l | l.length ≤ k} →
      (∀ xy ∈ ν.support, ∀ z ∈ (t.run xy.1 xy.2).support, z.1.length ≤ k) →
      p25_info (p25_encLaw t ν enc) ≤ k := by
  induction t with
  | leaf pa pb =>
    intro ν k T _ enc _ _
    have hv : ∀ z ∈ (p25_encLaw (BinaryTree.leaf pa pb) ν enc).support, z.v = enc [] := by
      intro z hz
      unfold p25_encLaw at hz
      rw [PMF.mem_support_bind_iff] at hz
      obtain ⟨xy, _, hz⟩ := hz
      rw [PMF.mem_support_map_iff] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      show enc w.1 = _
      rw [proto_run_leaf_support pa pb _ _ w hw]
    unfold p25_info
    rw [cmi_eq_zero_of_ae_right _ _ _ _ (fun _ => enc []) hv,
      cmi_eq_zero_of_ae_right _ _ _ _ (fun _ => enc []) hv]
    simp
  | alice bit l r ihl ihr =>
    intro ν k T _ enc hinj hb
    classical
    obtain ⟨xy0, hxy0⟩ := ν.support_nonempty
    obtain ⟨w0, hw0⟩ := ((BinaryTree.alice bit l r).run xy0.1 xy0.2).support_nonempty
    have hk1 := hb xy0 hxy0 w0 hw0
    have hne := proto_run_ne_nil_alice bit l r _ _ w0 hw0
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by
      have : w0.1.length ≠ 0 := fun h => hne (List.length_eq_zero_iff.1 h)
      omega⟩
    set κ : X × Y → PMF Bool := fun xy => bit xy.1 with hκ
    set sub : Bool → BinaryTree X Y A B := fun v => if v then r else l with hsub
    have hL : p25_encLaw (BinaryTree.alice bit l r) ν enc =
        (ν.bind fun xy => (κ xy).map fun v => (xy, v)).bind (fun q =>
          ((sub q.2).run q.1.1 q.1.2).map
            fun w => ⟨q.1.1, q.1.2, w.2.1, w.2.2, enc (q.2 :: w.1)⟩) := by
      unfold p25_encLaw
      rw [PMF.bind_bind]
      congr 1; funext xy
      rw [p25_run_alice, PMF.map_bind, PMF.bind_map]
      congr 1; funext v
      rw [PMF.map_comp]; rfl
    have hbsub : ∀ xy ∈ ν.support, ∀ v ∈ (κ xy).support, ∀ w ∈ ((sub v).run xy.1 xy.2).support,
        w.1.length ≤ k' := by
      intro xy hxy v hv w hw
      have := hb xy hxy (v :: w.1, w.2) ((proto_run_alice_support bit l r _ _ _).2 ⟨v, hv, w, hw, rfl⟩)
      simp at this; omega
    have ih : ∀ c : Bool, ∀ ν' : PMF (X × Y),
        (∀ xy ∈ ν'.support, ∀ w ∈ ((sub c).run xy.1 xy.2).support, w.1.length ≤ k') →
        p25_info (p25_encLaw (sub c) ν' (fun l => enc (c :: l))) ≤ k' := by
      intro c ν' hb'
      have hinj' : Set.InjOn (fun l => enc (c :: l)) {l : List Bool | l.length ≤ k'} := by
        intro a ha b hb2 h
        have := hinj (show c :: a ∈ {l : List Bool | l.length ≤ k' + 1} by simpa using ha)
          (show c :: b ∈ {l : List Bool | l.length ≤ k' + 1} by simpa using hb2) h
        simpa using this
      cases c
      · exact ihl ν' k' _ hinj' hb'
      · exact ihr ν' k' _ hinj' hb'
    rw [hL]
    have hnode := p25_node κ sub ν k' enc hinj hbsub ih _ rfl _ (fun _ => rfl)
    set J := ν.bind fun xy => (κ xy).map fun v => (xy, v) with hJ
    set K : (X × Y) × Bool → PMF (Record X Y A B T) := fun q =>
      ((sub q.2).run q.1.1 q.1.2).map fun w => ⟨q.1.1, q.1.2, w.2.1, w.2.2, enc (q.2 :: w.1)⟩
      with hK
    set Bf : Record X Y A B T → Bool := fun z => p25_head enc (k' + 1) z.v with hBf
    have h1 : cmi (J.bind K) Record.x Bf Record.y ≤ 1 :=
      (cmi_le_entropy_right _ _ _ _).trans (p25_entropy_bool_le _ _)
    -- the first bit is independent of Bob's input given Alice's input
    have hsupp : ∀ q ∈ J.support, ∀ ω ∈ (K q).support, (ω.x, ω.y, Bf ω) = (q.1.1, q.1.2, q.2) := by
      intro q hq ω hω
      rw [hJ, PMF.mem_support_bind_iff] at hq
      obtain ⟨xy, hxy, hq⟩ := hq
      rw [PMF.mem_support_map_iff] at hq
      obtain ⟨v, hv, rfl⟩ := hq
      rw [hK, PMF.mem_support_map_iff] at hω
      obtain ⟨w, hw, rfl⟩ := hω
      have hl := hbsub xy hxy v hv w hw
      simp only [hBf, Prod.mk.injEq, true_and]
      exact p25_head_enc enc (k' + 1) hinj v w.1 (by omega)
    have hPL : ∀ E : X × Y × Bool → Prop,
        prob (J.bind K) (fun ω => E (ω.x, ω.y, Bf ω)) = prob J (fun q => E (q.1.1, q.1.2, q.2)) :=
      fun E => proto_prob_bind_det J K (fun ω => (ω.x, ω.y, Bf ω)) (fun q => (q.1.1, q.1.2, q.2))
        hsupp E
    have h0 : cmi (J.bind K) Record.y Bf Record.x = 0 := by
      apply cmi_eq_zero_of_condIndep
      intro a b c
      have e1 := hPL (fun t => t.2.1 = a ∧ t.2.2 = b ∧ t.1 = c)
      have e2 := hPL (fun t => t.1 = c)
      have e3 := hPL (fun t => t.2.1 = a ∧ t.1 = c)
      have e4 := hPL (fun t => t.2.2 = b ∧ t.1 = c)
      simp only at e1 e2 e3 e4
      rw [e1, e2, e3, e4]
      -- reduce to `b = true` or `b = false`
      have key : ∀ (P : X × Y → Prop), (∀ xy, P xy → xy.1 = c) →
          prob J (fun q => P q.1 ∧ q.2 = b) = prob ν P * prob (bit c) (fun v => v = b) := by
        intro P hPc
        rw [hJ]
        refine (p25_probJ ν κ (fun xy v => P xy ∧ v = b)).trans ?_
        rw [prob_def ν, Finset.sum_mul]
        refine Finset.sum_congr rfl fun xy _ => ?_
        by_cases hP : P xy
        · rw [if_pos hP]
          have hc := hPc xy hP
          congr 1
          rw [hκ]; simp only; rw [hc]
          exact prob_congr _ fun v _ => by simp [hP]
        · rw [if_neg hP, zero_mul, prob_eq_zero_of_forall, mul_zero]
          intro v _ h; exact hP h.1
      have k1 : prob J (fun q => q.1.2 = a ∧ q.2 = b ∧ q.1.1 = c) =
          prob ν (fun xy => xy.2 = a ∧ xy.1 = c) * prob (bit c) (fun v => v = b) := by
        rw [← key (fun xy => xy.2 = a ∧ xy.1 = c) (fun xy h => h.2)]
        exact prob_congr _ fun q _ => by tauto
      have k4 : prob J (fun q => q.2 = b ∧ q.1.1 = c) =
          prob ν (fun xy => xy.1 = c) * prob (bit c) (fun v => v = b) := by
        rw [← key (fun xy => xy.1 = c) (fun xy h => h)]
        exact prob_congr _ fun q _ => by tauto
      have k2 : prob J (fun q => q.1.1 = c) = prob ν (fun xy => xy.1 = c) :=
        p25_probJ_fst ν κ (fun xy => xy.1 = c)
      have k3 : prob J (fun q => q.1.2 = a ∧ q.1.1 = c) = prob ν (fun xy => xy.2 = a ∧ xy.1 = c) :=
        p25_probJ_fst ν κ (fun xy => xy.2 = a ∧ xy.1 = c)
      rw [k1, k2, k3, k4]; ring
    have := hnode
    push_cast
    linarith
  | bob bit l r ihl ihr =>
    intro ν k T _ enc hinj hb
    classical
    obtain ⟨xy0, hxy0⟩ := ν.support_nonempty
    obtain ⟨w0, hw0⟩ := ((BinaryTree.bob bit l r).run xy0.1 xy0.2).support_nonempty
    have hk1 := hb xy0 hxy0 w0 hw0
    have hne := proto_run_ne_nil_bob bit l r _ _ w0 hw0
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by
      have : w0.1.length ≠ 0 := fun h => hne (List.length_eq_zero_iff.1 h)
      omega⟩
    set κ : X × Y → PMF Bool := fun xy => bit xy.2 with hκ
    set sub : Bool → BinaryTree X Y A B := fun v => if v then r else l with hsub
    have hL : p25_encLaw (BinaryTree.bob bit l r) ν enc =
        (ν.bind fun xy => (κ xy).map fun v => (xy, v)).bind (fun q =>
          ((sub q.2).run q.1.1 q.1.2).map
            fun w => ⟨q.1.1, q.1.2, w.2.1, w.2.2, enc (q.2 :: w.1)⟩) := by
      unfold p25_encLaw
      rw [PMF.bind_bind]
      congr 1; funext xy
      rw [p25_run_bob, PMF.map_bind, PMF.bind_map]
      congr 1; funext v
      rw [PMF.map_comp]; rfl
    have hbsub : ∀ xy ∈ ν.support, ∀ v ∈ (κ xy).support, ∀ w ∈ ((sub v).run xy.1 xy.2).support,
        w.1.length ≤ k' := by
      intro xy hxy v hv w hw
      have := hb xy hxy (v :: w.1, w.2) ((proto_run_bob_support bit l r _ _ _).2 ⟨v, hv, w, hw, rfl⟩)
      simp at this; omega
    have ih : ∀ c : Bool, ∀ ν' : PMF (X × Y),
        (∀ xy ∈ ν'.support, ∀ w ∈ ((sub c).run xy.1 xy.2).support, w.1.length ≤ k') →
        p25_info (p25_encLaw (sub c) ν' (fun l => enc (c :: l))) ≤ k' := by
      intro c ν' hb'
      have hinj' : Set.InjOn (fun l => enc (c :: l)) {l : List Bool | l.length ≤ k'} := by
        intro a ha b hb2 h
        have := hinj (show c :: a ∈ {l : List Bool | l.length ≤ k' + 1} by simpa using ha)
          (show c :: b ∈ {l : List Bool | l.length ≤ k' + 1} by simpa using hb2) h
        simpa using this
      cases c
      · exact ihl ν' k' _ hinj' hb'
      · exact ihr ν' k' _ hinj' hb'
    rw [hL]
    have hnode := p25_node κ sub ν k' enc hinj hbsub ih _ rfl _ (fun _ => rfl)
    set J := ν.bind fun xy => (κ xy).map fun v => (xy, v) with hJ
    set K : (X × Y) × Bool → PMF (Record X Y A B T) := fun q =>
      ((sub q.2).run q.1.1 q.1.2).map fun w => ⟨q.1.1, q.1.2, w.2.1, w.2.2, enc (q.2 :: w.1)⟩
      with hK
    set Bf : Record X Y A B T → Bool := fun z => p25_head enc (k' + 1) z.v with hBf
    have h1 : cmi (J.bind K) Record.y Bf Record.x ≤ 1 :=
      (cmi_le_entropy_right _ _ _ _).trans (p25_entropy_bool_le _ _)
    have hsupp : ∀ q ∈ J.support, ∀ ω ∈ (K q).support, (ω.x, ω.y, Bf ω) = (q.1.1, q.1.2, q.2) := by
      intro q hq ω hω
      rw [hJ, PMF.mem_support_bind_iff] at hq
      obtain ⟨xy, hxy, hq⟩ := hq
      rw [PMF.mem_support_map_iff] at hq
      obtain ⟨v, hv, rfl⟩ := hq
      rw [hK, PMF.mem_support_map_iff] at hω
      obtain ⟨w, hw, rfl⟩ := hω
      have hl := hbsub xy hxy v hv w hw
      simp only [hBf, Prod.mk.injEq, true_and]
      exact p25_head_enc enc (k' + 1) hinj v w.1 (by omega)
    have hPL : ∀ E : X × Y × Bool → Prop,
        prob (J.bind K) (fun ω => E (ω.x, ω.y, Bf ω)) = prob J (fun q => E (q.1.1, q.1.2, q.2)) :=
      fun E => proto_prob_bind_det J K (fun ω => (ω.x, ω.y, Bf ω)) (fun q => (q.1.1, q.1.2, q.2))
        hsupp E
    have h0 : cmi (J.bind K) Record.x Bf Record.y = 0 := by
      apply cmi_eq_zero_of_condIndep
      intro a b c
      have e1 := hPL (fun t => t.1 = a ∧ t.2.2 = b ∧ t.2.1 = c)
      have e2 := hPL (fun t => t.2.1 = c)
      have e3 := hPL (fun t => t.1 = a ∧ t.2.1 = c)
      have e4 := hPL (fun t => t.2.2 = b ∧ t.2.1 = c)
      simp only at e1 e2 e3 e4
      rw [e1, e2, e3, e4]
      have key : ∀ (P : X × Y → Prop), (∀ xy, P xy → xy.2 = c) →
          prob J (fun q => P q.1 ∧ q.2 = b) = prob ν P * prob (bit c) (fun v => v = b) := by
        intro P hPc
        rw [hJ]
        refine (p25_probJ ν κ (fun xy v => P xy ∧ v = b)).trans ?_
        rw [prob_def ν, Finset.sum_mul]
        refine Finset.sum_congr rfl fun xy _ => ?_
        by_cases hP : P xy
        · rw [if_pos hP]
          have hc := hPc xy hP
          congr 1
          rw [hκ]; simp only; rw [hc]
          exact prob_congr _ fun v _ => by simp [hP]
        · rw [if_neg hP, zero_mul, prob_eq_zero_of_forall, mul_zero]
          intro v _ h; exact hP h.1
      have k1 : prob J (fun q => q.1.1 = a ∧ q.2 = b ∧ q.1.2 = c) =
          prob ν (fun xy => xy.1 = a ∧ xy.2 = c) * prob (bit c) (fun v => v = b) := by
        rw [← key (fun xy => xy.1 = a ∧ xy.2 = c) (fun xy h => h.2)]
        exact prob_congr _ fun q _ => by tauto
      have k4 : prob J (fun q => q.2 = b ∧ q.1.2 = c) =
          prob ν (fun xy => xy.2 = c) * prob (bit c) (fun v => v = b) := by
        rw [← key (fun xy => xy.2 = c) (fun xy h => h)]
        exact prob_congr _ fun q _ => by tauto
      have k2 : prob J (fun q => q.1.2 = c) = prob ν (fun xy => xy.2 = c) :=
        p25_probJ_fst ν κ (fun xy => xy.2 = c)
      have k3 : prob J (fun q => q.1.1 = a ∧ q.1.2 = c) = prob ν (fun xy => xy.1 = a ∧ xy.2 = c) :=
        p25_probJ_fst ν κ (fun xy => xy.1 = a ∧ xy.2 = c)
      rw [k1, k2, k3, k4]; ring
    have := hnode
    push_cast
    linarith

theorem p25_tree_info_le (π : Protocol X Y A B) (r : Fin π.publicSize) (hr : π.publicLaw r ≠ 0)
    (ν : PMF (X × Y)) : (π.tree r).info ν ≤ π.cost := by
  have heq : (π.tree r).law ν = p25_encLaw (π.tree r) ν (proto_padList _) := by
    unfold BinaryTree.law p25_encLaw
    congr 1; funext xy
    rw [proto_finiteRun_eq_map, PMF.map_comp]; rfl
  have hk : ((min π.cost (π.tree r).height : ℕ) : ℝ) ≤ π.cost := by
    exact_mod_cast min_le_left _ _
  refine le_trans ?_ hk
  unfold BinaryTree.info
  rw [heq]
  apply p25_main
  · intro a ha b hb h
    exact proto_padList_injOn _ (show a ∈ {l : List Bool | l.length ≤ (π.tree r).height + 1} by
      simp only [Set.mem_ofPred_eq] at ha ⊢; omega)
      (show b ∈ {l : List Bool | l.length ≤ (π.tree r).height + 1} by
      simp only [Set.mem_ofPred_eq] at hb ⊢; omega) h
  · intro xy _ z hz
    exact le_min (proto_length_le_cost π r hr _ _ z hz) (proto_length_run_le_height _ _ _ z hz)

end P25

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
end CommThresholdPR.StrongConverse

open CommThresholdPR.StrongConverse
open scoped BigOperators

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
theorem solution (ν : PMF (X × Y)) (π : Protocol X Y A B) :
    π.info ν ≤ (π.cost : ℝ) := by
  rw [info_eq_sum]
  calc ∑ r, (π.publicLaw r).toReal * (π.tree r).info ν ≤ ∑ r, (π.publicLaw r).toReal * π.cost :=
        Finset.sum_le_sum fun r _ => by
          by_cases hr : π.publicLaw r = 0
          · simp [hr]
          · exact mul_le_mul_of_nonneg_left (p25_tree_info_le π r hr ν) ENNReal.toReal_nonneg
    _ = π.cost := by rw [← Finset.sum_mul, pmf_sum_toReal, one_mul]

