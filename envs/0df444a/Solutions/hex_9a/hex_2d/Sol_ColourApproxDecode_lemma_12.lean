-- Prove2me | solution 1 for ColourApproxDecode.lemma_12
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:06:43.857512+00:00
-- url     : https://prove2.me/submissions/adc122fd-b39d-472b-b48f-0f5a92b59ee6

import Mathlib
import Definitions.hex_3d.hex_b8.Def_ColourApproxDecode_Lattice

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open ColourApproxDecode

namespace CAD12

/-- Row coordinates for one of the six orientations: nodes are indexed by (row, position), and
faces with bottom row `R` are "up" faces `{(R,s),(R+1,s),(R+2,s+1)}` or "down" faces
`{(R,s),(R+1,s+1),(R+2,s+1)}`. -/
structure RowData where
  ρ : Node → ℤ
  node : ℤ → ℤ → Node
  upF : ℤ → ℤ → Tri
  dnF : ℤ → ℤ → Tri
  kind : Tri → Bool
  lay : Tri → ℤ
  pos : Tri → ℤ
  ρ_node : ∀ R s, ρ (node R s) = R
  node_inj : ∀ R s R' s', node R s = node R' s' → R = R' ∧ s = s'
  node_surj : ∀ p, ∃ R s, p = node R s
  verts_up : ∀ R s, verts (upF R s) = {node R s, node (R + 1) s, node (R + 2) (s + 1)}
  verts_dn : ∀ R s, verts (dnF R s) = {node R s, node (R + 1) (s + 1), node (R + 2) (s + 1)}
  kind_up : ∀ R s, kind (upF R s) = false
  kind_dn : ∀ R s, kind (dnF R s) = true
  lay_up : ∀ R s, lay (upF R s) = R
  lay_dn : ∀ R s, lay (dnF R s) = R
  pos_up : ∀ R s, pos (upF R s) = s
  pos_dn : ∀ R s, pos (dnF R s) = s
  recon : ∀ t, t = if kind t then dnF (lay t) (pos t) else upF (lay t) (pos t)

variable (D : RowData)

lemma node_eq_iff (R s R' s' : ℤ) : D.node R s = D.node R' s' ↔ R = R' ∧ s = s' :=
  ⟨D.node_inj R s R' s', fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩

lemma mem_verts_up (R s : ℤ) (p : Node) :
    p ∈ verts (D.upF R s) ↔ p = D.node R s ∨ p = D.node (R + 1) s ∨ p = D.node (R + 2) (s + 1) := by
  rw [D.verts_up]; simp

lemma mem_verts_dn (R s : ℤ) (p : Node) :
    p ∈ verts (D.dnF R s) ↔
      p = D.node R s ∨ p = D.node (R + 1) (s + 1) ∨ p = D.node (R + 2) (s + 1) := by
  rw [D.verts_dn]; simp

lemma up_eq_iff (R s R' s' : ℤ) : D.upF R s = D.upF R' s' ↔ R = R' ∧ s = s' := by
  constructor
  · intro h
    have h1 := congrArg D.lay h
    have h2 := congrArg D.pos h
    rw [D.lay_up, D.lay_up] at h1
    rw [D.pos_up, D.pos_up] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨rfl, rfl⟩; rfl

lemma dn_eq_iff (R s R' s' : ℤ) : D.dnF R s = D.dnF R' s' ↔ R = R' ∧ s = s' := by
  constructor
  · intro h
    have h1 := congrArg D.lay h
    have h2 := congrArg D.pos h
    rw [D.lay_dn, D.lay_dn] at h1
    rw [D.pos_dn, D.pos_dn] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨rfl, rfl⟩; rfl

lemma up_ne_dn (R s R' s' : ℤ) : D.upF R s ≠ D.dnF R' s' := by
  intro h
  have := congrArg D.kind h
  rw [D.kind_up, D.kind_dn] at this
  exact Bool.false_ne_true this

/-- The faces containing a node. -/
lemma mem_verts_iff (R s : ℤ) (t : Tri) :
    D.node R s ∈ verts t ↔ t = D.upF R s ∨ t = D.dnF R s ∨ t = D.upF (R - 1) s ∨
      t = D.dnF (R - 1) (s - 1) ∨ t = D.upF (R - 2) (s - 1) ∨ t = D.dnF (R - 2) (s - 1) := by
  constructor
  · intro h
    have hr := D.recon t
    split_ifs at hr with hk
    · rw [hr, mem_verts_dn] at h
      simp only [node_eq_iff] at h
      rw [hr]
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; left; rw [dn_eq_iff]; exact ⟨h1.symm, h2.symm⟩
      · right; right; right; left; rw [dn_eq_iff]; constructor <;> omega
      · right; right; right; right; right; rw [dn_eq_iff]; constructor <;> omega
    · rw [hr, mem_verts_up] at h
      simp only [node_eq_iff] at h
      rw [hr]
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; rw [up_eq_iff]; exact ⟨h1.symm, h2.symm⟩
      · right; right; left; rw [up_eq_iff]; constructor <;> omega
      · right; right; right; right; left; rw [up_eq_iff]; constructor <;> omega
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · rw [mem_verts_up]; left; rfl
    · rw [mem_verts_dn]; left; rfl
    · rw [mem_verts_up]; right; left; rw [sub_add_cancel]
    · rw [mem_verts_dn]; right; left; rw [sub_add_cancel, sub_add_cancel]
    · rw [mem_verts_up]; right; right; rw [node_eq_iff]; constructor <;> ring
    · rw [mem_verts_dn]; right; right; rw [node_eq_iff]; constructor <;> ring

def ind (P : Prop) [Decidable P] : ℕ := if P then 1 else 0

lemma mem_syndrome_iff (X : Finset Tri) (p : Node) :
    p ∈ syndrome X ↔ (X.filter (fun t => p ∈ verts t)).card % 2 = 1 := by
  unfold syndrome incidence
  rw [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    have hpos : 0 < (X.filter (fun t => p ∈ verts t)).card := by omega
    obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter] at ht
    exact Finset.mem_biUnion.mpr ⟨t, ht.1, ht.2⟩

/-- The parity formula for the syndrome at a node. -/
lemma syn_card (E : Finset Tri) (R s : ℤ) :
    (E.filter (fun t => D.node R s ∈ verts t)).card =
      ind (D.upF R s ∈ E) + ind (D.dnF R s ∈ E) + ind (D.upF (R - 1) s ∈ E) +
        ind (D.dnF (R - 1) (s - 1) ∈ E) + ind (D.upF (R - 2) (s - 1) ∈ E) +
        ind (D.dnF (R - 2) (s - 1) ∈ E) := by
  classical
  have hfil : E.filter (fun t => D.node R s ∈ verts t) =
      ([D.upF R s, D.dnF R s, D.upF (R - 1) s, D.dnF (R - 1) (s - 1), D.upF (R - 2) (s - 1),
        D.dnF (R - 2) (s - 1)].filter (fun t => decide (t ∈ E))).toFinset := by
    ext t
    rw [Finset.mem_filter, List.mem_toFinset, List.mem_filter, mem_verts_iff]
    simp only [List.mem_cons, List.mem_nil_iff, or_false, decide_eq_true_eq]
    exact and_comm
  have hnd : ([D.upF R s, D.dnF R s, D.upF (R - 1) s, D.dnF (R - 1) (s - 1), D.upF (R - 2) (s - 1),
      D.dnF (R - 2) (s - 1)]).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, List.not_mem_nil,
      not_false_eq_true, List.nodup_nil, and_true, not_or]
    simp only [up_eq_iff, dn_eq_iff, ne_eq, up_ne_dn, (up_ne_dn D _ _ _ _).symm, Ne.symm]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    all_goals (try simp only [and_true, true_and, not_false_eq_true])
    all_goals omega
  rw [hfil, List.toFinset_card_of_nodup (hnd.filter _), ← List.countP_eq_length_filter]
  simp only [List.countP_cons, List.countP_nil, ind, decide_eq_true_eq]
  ring

lemma syn_iff (E : Finset Tri) (R s : ℤ) :
    D.node R s ∈ syndrome E ↔
      (ind (D.upF R s ∈ E) + ind (D.dnF R s ∈ E) + ind (D.upF (R - 1) s ∈ E) +
        ind (D.dnF (R - 1) (s - 1) ∈ E) + ind (D.upF (R - 2) (s - 1) ∈ E) +
        ind (D.dnF (R - 2) (s - 1) ∈ E)) % 2 = 1 := by
  rw [mem_syndrome_iff, syn_card]

end CAD12

namespace CAD12

variable (D : RowData)

def Al (E : Finset Tri) (R : ℤ) : Finset ℤ :=
  (E.filter (fun t => D.kind t = false ∧ D.lay t = R)).image D.pos
def Bl (E : Finset Tri) (R : ℤ) : Finset ℤ :=
  (E.filter (fun t => D.kind t = true ∧ D.lay t = R)).image D.pos

lemma mem_Al (E : Finset Tri) (R s : ℤ) : s ∈ Al D E R ↔ D.upF R s ∈ E := by
  unfold Al
  rw [Finset.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [Finset.mem_filter] at ht
    obtain ⟨htE, hk, hl⟩ := ht
    have hr := D.recon t
    rw [hk] at hr
    simp only [Bool.false_eq_true, if_false] at hr
    rw [hl] at hr
    rw [← hr]
    exact htE
  · intro h
    exact ⟨D.upF R s, Finset.mem_filter.mpr ⟨h, D.kind_up R s, D.lay_up R s⟩, D.pos_up R s⟩

lemma mem_Bl (E : Finset Tri) (R s : ℤ) : s ∈ Bl D E R ↔ D.dnF R s ∈ E := by
  unfold Bl
  rw [Finset.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [Finset.mem_filter] at ht
    obtain ⟨htE, hk, hl⟩ := ht
    have hr := D.recon t
    rw [hk] at hr
    simp only [if_true] at hr
    rw [hl] at hr
    rw [← hr]
    exact htE
  · intro h
    exact ⟨D.dnF R s, Finset.mem_filter.mpr ⟨h, D.kind_dn R s, D.lay_dn R s⟩, D.pos_dn R s⟩

def sh (X : Finset ℤ) : Finset ℤ := X.image (· + 1)
def shI (X : Finset ℤ) : Finset ℤ := X.image (· - 1)

lemma mem_sh (X : Finset ℤ) (s : ℤ) : s ∈ sh X ↔ s - 1 ∈ X := by
  unfold sh
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩; simpa using hx
  · intro h; exact ⟨s - 1, h, by ring⟩

lemma mem_shI (X : Finset ℤ) (s : ℤ) : s ∈ shI X ↔ s + 1 ∈ X := by
  unfold shI
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩; simpa using hx
  · intro h; exact ⟨s + 1, h, by ring⟩

lemma card_sh (X : Finset ℤ) : (sh X).card = X.card :=
  Finset.card_image_of_injective _ (add_left_injective 1)

lemma sh_shI (X : Finset ℤ) : sh (shI X) = X := by
  ext s; rw [mem_sh, mem_shI]; simp

lemma sh_symmDiff (X Y : Finset ℤ) : sh (symmDiff X Y) = symmDiff (sh X) (sh Y) := by
  ext s; simp only [mem_sh, Finset.mem_symmDiff]

lemma sh_inj {X Y : Finset ℤ} (h : sh X = sh Y) : X = Y := by
  ext s
  have := congrArg (fun Z => s + 1 ∈ Z) h
  simp only [mem_sh, add_sub_cancel_right] at this
  exact Iff.of_eq this

lemma sh_empty : sh ∅ = ∅ := by simp [sh]

lemma card_symmDiff_le (A B : Finset ℤ) : (symmDiff A B).card ≤ A.card + B.card := by
  have h1 : symmDiff A B = (A \ B) ∪ (B \ A) := rfl
  rw [h1]
  refine (Finset.card_union_le _ _).trans ?_
  exact Nat.add_le_add (Finset.card_le_card Finset.sdiff_subset) (Finset.card_le_card Finset.sdiff_subset)

lemma dsd (A B : Finset ℤ) (x : ℤ) :
    decide (x ∈ symmDiff A B) = (decide (x ∈ A) ^^ decide (x ∈ B)) := by
  by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [Finset.mem_symmDiff, ha, hb]

lemma fext {A B : Finset ℤ} (h : ∀ x, decide (x ∈ A) = decide (x ∈ B)) : A = B := by
  ext x
  have := h x
  by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp_all

/-- Boolean-group identities used below. -/
lemma sd_solve (b p q w : Finset ℤ) (h : b = symmDiff (symmDiff p q) w) :
    w = symmDiff b (symmDiff p q) := by
  subst h
  ext x; simp only [Finset.mem_symmDiff]; tauto

/-- The descending recursion defining the quotients `U_j / (1 + x)`. -/
def Vf (b : ℕ → Finset ℤ) (H : ℕ) (j : ℕ) : Finset ℤ :=
  if H ≤ j then ∅ else shI (symmDiff (symmDiff (Vf b H (j + 2)) (Vf b H (j + 1))) (b (j + 1)))
termination_by H - j

lemma Vf_of_le (b : ℕ → Finset ℤ) (H j : ℕ) (h : H ≤ j) : Vf b H j = ∅ := by
  rw [Vf, if_pos h]

lemma Vf_rel (b : ℕ → Finset ℤ) (H : ℕ) (hb : ∀ j, H < j → b j = ∅) (j : ℕ) :
    sh (Vf b H j) = symmDiff (symmDiff (Vf b H (j + 2)) (Vf b H (j + 1))) (b (j + 1)) := by
  by_cases h : H ≤ j
  · rw [Vf_of_le b H j h, Vf_of_le b H (j + 2) (by omega), Vf_of_le b H (j + 1) (by omega),
      hb (j + 1) (by omega), sh_empty]
    simp
  · conv_lhs => rw [Vf, if_neg h]
    rw [sh_shI]

end CAD12

namespace CAD12

/-- The combinatorial heart: for layers `a j, b j` (`j ≤ H`) satisfying the row equations above
row `2`, `U_1 = a 1 ∆ b 1` is `(1 + x) Q` with `2 |Q|` at most the weight of the layers `≥ 2`. -/
lemma partA (a b : ℕ → Finset ℤ) (H : ℕ) (hH : 1 ≤ H)
    (ha : ∀ j, H < j → a j = ∅) (hb : ∀ j, H < j → b j = ∅)
    (hC : ∀ j, 1 ≤ j → sh (symmDiff (a j) (b j)) =
      symmDiff (symmDiff (symmDiff (a (j + 2)) (b (j + 2))) (a (j + 1))) (sh (b (j + 1)))) :
    ∃ Q : Finset ℤ, symmDiff (a 1) (b 1) = symmDiff Q (sh Q) ∧
      2 * Q.card ≤ ∑ j ∈ Finset.Ico 2 (H + 1), ((a j).card + (b j).card) := by
  set V := Vf b H with hV
  have hVrel := Vf_rel b H hb
  have hVz : ∀ j, H ≤ j → V j = ∅ := fun j hj => Vf_of_le b H j hj
  -- the top layer has U = 0
  have hUH : symmDiff (a H) (b H) = ∅ := by
    have := hC H hH
    rw [ha (H + 2) (by omega), hb (H + 2) (by omega), ha (H + 1) (by omega),
      hb (H + 1) (by omega), sh_empty] at this
    apply sh_inj
    rw [this, sh_empty]
    ext x
    simp [Finset.mem_symmDiff]
  -- U_j = (1 + x) V_j
  have hR2 : ∀ d j, 1 ≤ j → H ≤ j + d → symmDiff (a j) (b j) = symmDiff (V j) (sh (V j)) := by
    intro d
    induction d with
    | zero =>
      intro j hj hjd
      rw [hVz j (by omega), sh_empty]
      have e0 : symmDiff (∅ : Finset ℤ) ∅ = ∅ := by ext x; simp [Finset.mem_symmDiff]
      rw [e0]
      rcases Nat.eq_or_lt_of_le (show H ≤ j by omega) with h | h
      · rw [← h]; exact hUH
      · rw [ha j h, hb j h, e0]
    | succ d ih =>
      intro j hj hjd
      by_cases hHj : H ≤ j
      · exact ih j hj (by omega)
      · have h1 := ih (j + 1) (by omega) (by omega)
        have h2 := ih (j + 2) (by omega) (by omega)
        have hc := hC j hj
        have hrel := hVrel j
        apply sh_inj
        rw [hc, sh_symmDiff, hrel, h2]
        have ha1 : a (j + 1) = symmDiff (symmDiff (V (j + 1)) (sh (V (j + 1)))) (b (j + 1)) := by
          rw [← h1, symmDiff_assoc, symmDiff_self, symmDiff_bot]
        rw [ha1, sh_symmDiff, sh_symmDiff]
        apply fext
        intro x
        simp only [dsd]
        generalize decide (x ∈ V (j + 2)) = p1
        generalize decide (x ∈ sh (V (j + 2))) = p2
        generalize decide (x ∈ V (j + 1)) = p3
        generalize decide (x ∈ sh (V (j + 1))) = p4
        generalize decide (x ∈ b (j + 1)) = p5
        generalize decide (x ∈ sh (b (j + 1))) = p6
        revert p1 p2 p3 p4 p5 p6
        decide
  have hU : ∀ j, 1 ≤ j → symmDiff (a j) (b j) = symmDiff (V j) (sh (V j)) :=
    fun j hj => hR2 H j hj (by omega)
  -- the layers in terms of V
  have hbrel : ∀ n, b (n + 1) = symmDiff (symmDiff (V (n + 2)) (V (n + 1))) (sh (V n)) := by
    intro n
    have := hVrel n
    rw [this]
    apply fext
    intro x
    simp only [dsd]
    generalize decide (x ∈ V (n + 2)) = p1
    generalize decide (x ∈ V (n + 1)) = p2
    generalize decide (x ∈ b (n + 1)) = p3
    revert p1 p2 p3
    decide
  have harel : ∀ n, a (n + 1) = symmDiff (symmDiff (sh (V (n + 1))) (V (n + 2))) (sh (V n)) := by
    intro n
    have h1 := hU (n + 1) (by omega)
    have h2 := hbrel n
    have : a (n + 1) = symmDiff (symmDiff (a (n + 1)) (b (n + 1))) (b (n + 1)) := by
      rw [symmDiff_assoc, symmDiff_self, symmDiff_bot]
    rw [this, h1, h2]
    apply fext
    intro x
    simp only [dsd]
    generalize decide (x ∈ V (n + 1)) = p1
    generalize decide (x ∈ sh (V (n + 1))) = p2
    generalize decide (x ∈ V (n + 2)) = p3
    generalize decide (x ∈ sh (V n)) = p4
    revert p1 p2 p3 p4
    decide
  -- weights
  set S : ℕ → ℕ := fun m => ∑ j ∈ Finset.Ico m (H + 1), ((a j).card + (b j).card) with hS
  have hSstep : ∀ m, m ≤ H → S m = (a m).card + (b m).card + S (m + 1) := by
    intro m hm
    simp only [hS]
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  have hSmono : ∀ m, S (m + 1) ≤ S m := by
    intro m
    simp only [hS]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx; rw [Finset.mem_Ico] at hx ⊢; omega
    · intros; exact Nat.zero_le _
  have hP : ∀ d n, 1 ≤ n → H ≤ n + d →
      2 * (V n).card ≤ S (n + 1) ∧
        (symmDiff (V n) (V (n + 1))).card + (symmDiff (sh (V n)) (V (n + 1))).card ≤ S (n + 1) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro n hn hnd
      by_cases hHn : H ≤ n
      · rw [hVz n hHn, hVz (n + 1) (by omega), sh_empty]
        simp
      · have hd : 1 ≤ d := by omega
        obtain ⟨_, ihP2'⟩ := ih (d - 1) (by omega) (n + 1) (by omega) (by omega)
        have ihP2 : (symmDiff (V (n + 1)) (V (n + 2))).card +
            (symmDiff (sh (V (n + 1))) (V (n + 2))).card ≤ S (n + 2) := ihP2'
        have ihP1 : 2 * (V (n + 2)).card ≤ S (n + 3) := by
          by_cases hd2 : 2 ≤ d
          · exact (ih (d - 2) (by omega) (n + 2) (by omega) (by omega)).1
          · rw [hVz (n + 2) (by omega)]; simp
        have hst : S (n + 1) = (a (n + 1)).card + (b (n + 1)).card + S (n + 2) :=
          hSstep (n + 1) (by omega)
        have hmono : S (n + 3) ≤ S (n + 2) := hSmono (n + 2)
        constructor
        · -- P1
          have e1 : sh (V n) = symmDiff (b (n + 1)) (symmDiff (V (n + 1)) (V (n + 2))) := by
            rw [hbrel n]
            apply fext
            intro x
            simp only [dsd]
            generalize decide (x ∈ V (n + 1)) = p1
            generalize decide (x ∈ V (n + 2)) = p2
            generalize decide (x ∈ sh (V n)) = p3
            revert p1 p2 p3
            decide
          have e2 : sh (V n) = symmDiff (a (n + 1)) (symmDiff (sh (V (n + 1))) (V (n + 2))) := by
            rw [harel n]
            apply fext
            intro x
            simp only [dsd]
            generalize decide (x ∈ sh (V (n + 1))) = p1
            generalize decide (x ∈ V (n + 2)) = p2
            generalize decide (x ∈ sh (V n)) = p3
            revert p1 p2 p3
            decide
          have c1 := card_symmDiff_le (b (n + 1)) (symmDiff (V (n + 1)) (V (n + 2)))
          have c2 := card_symmDiff_le (a (n + 1)) (symmDiff (sh (V (n + 1))) (V (n + 2)))
          rw [← e1, card_sh] at c1
          rw [← e2, card_sh] at c2
          omega
        · -- P2
          have e1 : sh (symmDiff (V n) (V (n + 1))) = symmDiff (a (n + 1)) (V (n + 2)) := by
            rw [sh_symmDiff, harel n]
            apply fext
            intro x
            simp only [dsd]
            generalize decide (x ∈ sh (V (n + 1))) = p1
            generalize decide (x ∈ V (n + 2)) = p2
            generalize decide (x ∈ sh (V n)) = p3
            revert p1 p2 p3
            decide
          have e2 : symmDiff (sh (V n)) (V (n + 1)) = symmDiff (b (n + 1)) (V (n + 2)) := by
            rw [hbrel n]
            apply fext
            intro x
            simp only [dsd]
            generalize decide (x ∈ V (n + 1)) = p1
            generalize decide (x ∈ V (n + 2)) = p2
            generalize decide (x ∈ sh (V n)) = p3
            revert p1 p2 p3
            decide
          have c1 := card_symmDiff_le (a (n + 1)) (V (n + 2))
          have c2 := card_symmDiff_le (b (n + 1)) (V (n + 2))
          rw [← e1, card_sh] at c1
          rw [← e2] at c2
          omega
  refine ⟨V 1, hU 1 le_rfl, ?_⟩
  exact (hP H 1 le_rfl (by omega)).1

end CAD12

namespace CAD12

variable (D : RowData)

lemma par6 (P1 P2 P3 P4 P5 P6 : Prop) [Decidable P1] [Decidable P2] [Decidable P3]
    [Decidable P4] [Decidable P5] [Decidable P6] :
    (ind P1 + ind P2 + ind P3 + ind P4 + ind P5 + ind P6) % 2 = 1 ↔
      (decide P1 ^^ decide P2 ^^ decide P3 ^^ decide P4 ^^ decide P5 ^^ decide P6) = true := by
  unfold ind
  by_cases h1 : P1 <;> by_cases h2 : P2 <;> by_cases h3 : P3 <;> by_cases h4 : P4 <;>
    by_cases h5 : P5 <;> by_cases h6 : P6 <;> simp [h1, h2, h3, h4, h5, h6]

lemma syn_iff' (E : Finset Tri) (R s : ℤ) :
    D.node R s ∈ syndrome E ↔
      (decide (D.upF R s ∈ E) ^^ decide (D.dnF R s ∈ E) ^^ decide (D.upF (R - 1) s ∈ E) ^^
        decide (D.dnF (R - 1) (s - 1) ∈ E) ^^ decide (D.upF (R - 2) (s - 1) ∈ E) ^^
        decide (D.dnF (R - 2) (s - 1) ∈ E)) = true := by
  rw [syn_iff, par6]

lemma dsh (X : Finset ℤ) (s : ℤ) : decide (s ∈ sh X) = decide (s - 1 ∈ X) := by
  simp only [mem_sh]

theorem core (c : ℤ) (E : Finset Tri) (hE : ∀ t ∈ E, ∀ p ∈ verts t, c ≤ D.ρ p)
    (hS : ∀ p ∈ syndrome E, D.ρ p ≤ c + 2) :
    ∃ E' : Finset Tri, (∀ t ∈ E', ∀ p ∈ verts t, c ≤ D.ρ p ∧ D.ρ p ≤ c + 2) ∧
      E'.card ≤ E.card ∧ ∀ p : Node, D.ρ p ≠ c + 2 → (p ∈ syndrome E' ↔ p ∈ syndrome E) := by
  classical
  -- every face of E has bottom row at least c
  have hlay : ∀ t ∈ E, c ≤ D.lay t := by
    intro t ht
    have hr := D.recon t
    have hmem : D.node (D.lay t) (D.pos t) ∈ verts t := by
      by_cases hk : D.kind t = true
      · rw [if_pos hk] at hr
        have : D.node (D.lay t) (D.pos t) ∈ verts (D.dnF (D.lay t) (D.pos t)) := by
          rw [mem_verts_dn]; left; rfl
        rwa [← hr] at this
      · rw [if_neg hk] at hr
        have : D.node (D.lay t) (D.pos t) ∈ verts (D.upF (D.lay t) (D.pos t)) := by
          rw [mem_verts_up]; left; rfl
        rwa [← hr] at this
    have := hE t ht _ hmem
    rwa [D.ρ_node] at this
  have hupE : ∀ R s, D.upF R s ∈ E → c ≤ R := fun R s h => by
    have := hlay _ h; rwa [D.lay_up] at this
  have hdnE : ∀ R s, D.dnF R s ∈ E → c ≤ R := fun R s h => by
    have := hlay _ h; rwa [D.lay_dn] at this
  -- and at most c + H
  set H : ℕ := (E.image (fun t => (D.lay t - c).toNat)).sup id + 1 with hHdef
  have hH1 : 1 ≤ H := by omega
  have htop : ∀ t ∈ E, D.lay t < c + H := by
    intro t ht
    have h1 : (D.lay t - c).toNat ≤ (E.image (fun t => (D.lay t - c).toNat)).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image_of_mem _ ht)
    have h2 := hlay t ht
    have h3 : D.lay t - c ≤ ((D.lay t - c).toNat : ℤ) := Int.self_le_toNat _
    have h4 : (((D.lay t - c).toNat : ℕ) : ℤ) ≤ (((E.image (fun t => (D.lay t - c).toNat)).sup id : ℕ) : ℤ) := by
      exact_mod_cast h1
    rw [hHdef]; push_cast; linarith
  set a : ℕ → Finset ℤ := fun j => Al D E (c + j) with hadef
  set b : ℕ → Finset ℤ := fun j => Bl D E (c + j) with hbdef
  have hma : ∀ j s, s ∈ a j ↔ D.upF (c + j) s ∈ E := fun j s => mem_Al D E _ s
  have hmb : ∀ j s, s ∈ b j ↔ D.dnF (c + j) s ∈ E := fun j s => mem_Bl D E _ s
  have ha : ∀ j, H < j → a j = ∅ := by
    intro j hj
    ext s
    simp only [Finset.notMem_empty, iff_false]
    rw [hma]
    intro h
    have := htop _ h
    rw [D.lay_up] at this
    omega
  have hb : ∀ j, H < j → b j = ∅ := by
    intro j hj
    ext s
    simp only [Finset.notMem_empty, iff_false]
    rw [hmb]
    intro h
    have := htop _ h
    rw [D.lay_dn] at this
    omega
  -- the row equations above row c + 2
  have hC : ∀ j, 1 ≤ j → sh (symmDiff (a j) (b j)) =
      symmDiff (symmDiff (symmDiff (a (j + 2)) (b (j + 2))) (a (j + 1))) (sh (b (j + 1))) := by
    intro j hj
    apply fext
    intro s
    simp only [dsd, dsh]
    have hnot : D.node (c + ((j + 2 : ℕ) : ℤ)) s ∉ syndrome E := by
      intro h
      have := hS _ h
      rw [D.ρ_node] at this
      push_cast at this
      omega
    rw [syn_iff'] at hnot
    have e1 : c + ((j + 2 : ℕ) : ℤ) - 1 = c + ((j + 1 : ℕ) : ℤ) := by push_cast; ring
    have e2 : c + ((j + 2 : ℕ) : ℤ) - 2 = c + (j : ℤ) := by push_cast; ring
    rw [e1, e2] at hnot
    have q1 : decide (s - 1 ∈ a j) = decide (D.upF (c + j) (s - 1) ∈ E) := by
      simp only [hma]
    have q2 : decide (s - 1 ∈ b j) = decide (D.dnF (c + j) (s - 1) ∈ E) := by
      simp only [hmb]
    have q3 : decide (s ∈ a (j + 2)) = decide (D.upF (c + ((j + 2 : ℕ) : ℤ)) s ∈ E) := by
      simp only [hma]
    have q4 : decide (s ∈ b (j + 2)) = decide (D.dnF (c + ((j + 2 : ℕ) : ℤ)) s ∈ E) := by
      simp only [hmb]
    have q5 : decide (s ∈ a (j + 1)) = decide (D.upF (c + ((j + 1 : ℕ) : ℤ)) s ∈ E) := by
      simp only [hma]
    have q6 : decide (s - 1 ∈ b (j + 1)) =
        decide (D.dnF (c + ((j + 1 : ℕ) : ℤ)) (s - 1) ∈ E) := by
      simp only [hmb]
    rw [q1, q2, q3, q4, q5, q6]
    revert hnot
    generalize decide (D.upF (c + ((j + 2 : ℕ) : ℤ)) s ∈ E) = p1
    generalize decide (D.dnF (c + ((j + 2 : ℕ) : ℤ)) s ∈ E) = p2
    generalize decide (D.upF (c + ((j + 1 : ℕ) : ℤ)) s ∈ E) = p3
    generalize decide (D.dnF (c + ((j + 1 : ℕ) : ℤ)) (s - 1) ∈ E) = p4
    generalize decide (D.upF (c + (j : ℤ)) (s - 1) ∈ E) = p5
    generalize decide (D.dnF (c + (j : ℤ)) (s - 1) ∈ E) = p6
    revert p1 p2 p3 p4 p5 p6
    decide
  obtain ⟨Q, hQ, hQw⟩ := partA a b H hH1 ha hb hC
  -- the replacement
  set A' := symmDiff (a 0) Q with hA'
  set B' := symmDiff (b 0) Q with hB'
  refine ⟨A'.image (D.upF c) ∪ B'.image (D.dnF c), ?_, ?_, ?_⟩
  · intro t ht p hp
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at ht
    rcases ht with ⟨x, _, rfl⟩ | ⟨x, _, rfl⟩
    · rw [mem_verts_up] at hp
      rcases hp with rfl | rfl | rfl <;> rw [D.ρ_node] <;> constructor <;> linarith
    · rw [mem_verts_dn] at hp
      rcases hp with rfl | rfl | rfl <;> rw [D.ρ_node] <;> constructor <;> linarith
  · -- weight
    have c1 : (A'.image (D.upF c) ∪ B'.image (D.dnF c)).card ≤ A'.card + B'.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
    have c2 : A'.card ≤ (a 0).card + Q.card := card_symmDiff_le (a 0) Q
    have c3 : B'.card ≤ (b 0).card + Q.card := card_symmDiff_le (b 0) Q
    have hS0 : (a 0).card + (b 0).card + ∑ j ∈ Finset.Ico 2 (H + 1), ((a j).card + (b j).card) ≤
        ∑ j ∈ Finset.range (H + 1), ((a j).card + (b j).card) := by
      have e : ∑ j ∈ Finset.range (H + 1), ((a j).card + (b j).card) =
          ((a 0).card + (b 0).card) + (((a 1).card + (b 1).card) +
            ∑ j ∈ Finset.Ico 2 (H + 1), ((a j).card + (b j).card)) := by
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (show 0 < H + 1 by omega),
          Finset.sum_eq_sum_Ico_succ_bot (show 0 + 1 < H + 1 by omega)]
      rw [e]
      omega
    have hEsum : ∑ j ∈ Finset.range (H + 1), ((a j).card + (b j).card) ≤ E.card := by
      have hle : ∀ j ∈ Finset.range (H + 1), (a j).card + (b j).card ≤
          (E.filter (fun t => D.lay t = c + j)).card := by
        intro j _
        have h1 : (a j).card ≤ (E.filter (fun t => D.kind t = false ∧ D.lay t = c + j)).card :=
          Finset.card_image_le
        have h2 : (b j).card ≤ (E.filter (fun t => D.kind t = true ∧ D.lay t = c + j)).card :=
          Finset.card_image_le
        have h3 := Finset.card_filter_add_card_filter_not
          (s := E.filter (fun t => D.lay t = c + j)) (fun t => D.kind t = false)
        rw [Finset.filter_filter, Finset.filter_filter] at h3
        have e1 : (E.filter (fun t => D.lay t = c + j ∧ D.kind t = false)) =
            (E.filter (fun t => D.kind t = false ∧ D.lay t = c + j)) := by
          ext t; simp only [Finset.mem_filter]; tauto
        have e2 : (E.filter (fun t => D.lay t = c + j ∧ ¬ D.kind t = false)) =
            (E.filter (fun t => D.kind t = true ∧ D.lay t = c + j)) := by
          ext t; simp only [Finset.mem_filter, Bool.not_eq_false]; tauto
        rw [e1, e2] at h3
        omega
      refine (Finset.sum_le_sum hle).trans ?_
      rw [← Finset.card_biUnion]
      · apply Finset.card_le_card
        intro t ht
        rw [Finset.mem_biUnion] at ht
        obtain ⟨j, _, hj⟩ := ht
        exact (Finset.mem_filter.mp hj).1
      · intro x _ y _ hxy
        rw [Function.onFun, Finset.disjoint_left]
        intro t h1 h2
        rw [Finset.mem_filter] at h1 h2
        apply hxy
        have := h1.2.symm.trans h2.2
        exact_mod_cast (add_left_cancel this)
    omega
  · -- syndrome
    intro p hp
    obtain ⟨R, s, rfl⟩ := D.node_surj p
    rw [D.ρ_node] at hp
    have hE'up : ∀ R' s', D.upF R' s' ∈ A'.image (D.upF c) ∪ B'.image (D.dnF c) ↔
        R' = c ∧ s' ∈ A' := by
      intro R' s'
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
      constructor
      · rintro (⟨x, hx, h⟩ | ⟨x, hx, h⟩)
        · rw [up_eq_iff] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, hx⟩
        · exact absurd h.symm (up_ne_dn D _ _ _ _)
      · rintro ⟨rfl, hs⟩; exact Or.inl ⟨s', hs, rfl⟩
    have hE'dn : ∀ R' s', D.dnF R' s' ∈ A'.image (D.upF c) ∪ B'.image (D.dnF c) ↔
        R' = c ∧ s' ∈ B' := by
      intro R' s'
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
      constructor
      · rintro (⟨x, hx, h⟩ | ⟨x, hx, h⟩)
        · exact absurd h (up_ne_dn D _ _ _ _)
        · rw [dn_eq_iff] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, hx⟩
      · rintro ⟨rfl, hs⟩; exact Or.inr ⟨s', hs, rfl⟩
    rw [syn_iff', syn_iff']
    simp only [hE'up, hE'dn]
    rcases lt_trichotomy R c with hR | hR | hR
    · -- below the half plane
      have n1 : ∀ R' s', R' < c → D.upF R' s' ∉ E := fun R' s' h h' => by
        have := hupE _ _ h'; omega
      have n2 : ∀ R' s', R' < c → D.dnF R' s' ∉ E := fun R' s' h h' => by
        have := hdnE _ _ h'; omega
      simp only [n1 R s hR, n2 R s hR, n1 (R - 1) s (by omega), n2 (R - 1) (s - 1) (by omega),
        n1 (R - 2) (s - 1) (by omega), n2 (R - 2) (s - 1) (by omega)]
      have : R ≠ c := by omega
      have : R - 1 ≠ c := by omega
      have : R - 2 ≠ c := by omega
      simp [*]
    · -- row c
      subst hR
      have n1 : D.upF (R - 1) s ∉ E := fun h => by have := hupE _ _ h; omega
      have n2 : D.dnF (R - 1) (s - 1) ∉ E := fun h => by have := hdnE _ _ h; omega
      have n3 : D.upF (R - 2) (s - 1) ∉ E := fun h => by have := hupE _ _ h; omega
      have n4 : D.dnF (R - 2) (s - 1) ∉ E := fun h => by have := hdnE _ _ h; omega
      have m1 : D.upF R s ∈ E ↔ s ∈ a 0 := by rw [hma]; simp
      have m2 : D.dnF R s ∈ E ↔ s ∈ b 0 := by rw [hmb]; simp
      have k1 : R - 1 ≠ R := by omega
      have k2 : R - 2 ≠ R := by omega
      simp only [n1, n2, n3, n4, k1, k2, false_and, decide_false, true_and, Bool.xor_false]
      rw [show decide (D.upF R s ∈ E) = decide (s ∈ a 0) from decide_eq_decide.mpr m1,
        show decide (D.dnF R s ∈ E) = decide (s ∈ b 0) from decide_eq_decide.mpr m2]
      rw [hA', hB', dsd, dsd]
      generalize decide (s ∈ a 0) = p1
      generalize decide (s ∈ b 0) = p2
      generalize decide (s ∈ Q) = p3
      revert p1 p2 p3
      decide
    · rcases (show R = c + 1 ∨ c + 3 ≤ R by omega) with hR1 | hR3
      · -- row c + 1
        subst hR1
        have n3 : D.upF (c + 1 - 2) (s - 1) ∉ E := fun h => by have := hupE _ _ h; omega
        have n4 : D.dnF (c + 1 - 2) (s - 1) ∉ E := fun h => by have := hdnE _ _ h; omega
        have m1 : D.upF (c + 1) s ∈ E ↔ s ∈ a 1 := by rw [hma]; simp
        have m2 : D.dnF (c + 1) s ∈ E ↔ s ∈ b 1 := by rw [hmb]; simp
        have m3 : D.upF (c + 1 - 1) s ∈ E ↔ s ∈ a 0 := by rw [hma]; simp
        have m4 : D.dnF (c + 1 - 1) (s - 1) ∈ E ↔ s - 1 ∈ b 0 := by rw [hmb]; simp
        have k1 : c + 1 ≠ c := by omega
        have k2 : c + 1 - 2 ≠ c := by omega
        have k3 : c + 1 - 1 = c := by ring
        simp only [n3, n4, k1, k2, k3, false_and, decide_false, true_and, Bool.xor_false]
        rw [show decide (D.upF (c + 1) s ∈ E) = decide (s ∈ a 1) from decide_eq_decide.mpr m1,
          show decide (D.dnF (c + 1) s ∈ E) = decide (s ∈ b 1) from decide_eq_decide.mpr m2]
        rw [k3] at m3 m4
        rw [show decide (D.upF c s ∈ E) = decide (s ∈ a 0) from decide_eq_decide.mpr m3,
          show decide (D.dnF c (s - 1) ∈ E) = decide (s - 1 ∈ b 0) from decide_eq_decide.mpr m4]
        have hrel : (decide (s ∈ a 1) ^^ decide (s ∈ b 1)) = (decide (s ∈ Q) ^^ decide (s - 1 ∈ Q)) := by
          rw [← dsd, ← dsh, ← dsd, hQ]
        rw [hA', hB', dsd, dsd]
        revert hrel
        generalize decide (s ∈ a 1) = p1
        generalize decide (s ∈ b 1) = p2
        generalize decide (s ∈ a 0) = p3
        generalize decide (s - 1 ∈ b 0) = p4
        generalize decide (s ∈ Q) = p5
        generalize decide (s - 1 ∈ Q) = p6
        revert p1 p2 p3 p4 p5 p6
        decide
      · -- above row c + 2
        have hnot : D.node R s ∉ syndrome E := by
          intro h; have := hS _ h; rw [D.ρ_node] at this; omega
        rw [syn_iff'] at hnot
        have k0 : R ≠ c := by omega
        have k1 : R - 1 ≠ c := by omega
        have k2 : R - 2 ≠ c := by omega
        simp only [k0, k1, k2, false_and, decide_false, Bool.xor_false]
        simp only [Bool.false_eq_true, false_iff]
        exact hnot

end CAD12

namespace CAD12

open QECDecodingHardness.AllThree in
lemma verts_false (u v : ℤ) : verts ((false, (u, v)) : Tri) = {(u, v), (u + 1, v), (u, v + 1)} := by
  simp [verts, triangleVertices]

open QECDecodingHardness.AllThree in
lemma verts_true (u v : ℤ) :
    verts ((true, (u, v)) : Tri) = {(u + 1, v), (u, v + 1), (u + 1, v + 1)} := by
  simp [verts, triangleVertices]

lemma set3_eq {a b c a' b' c' : Node} (h : ∀ p : Node, (p = a ∨ p = b ∨ p = c) ↔ (p = a' ∨ p = b' ∨ p = c')) :
    ({a, b, c} : Finset Node) = {a', b', c'} := by
  ext p
  simp only [Finset.mem_insert, Finset.mem_singleton]
  exact h p

def D0 : RowData where
  ρ := fun p => rowForm 0 p
  node := fun R s => (R - 2 * s, s)
  upF := fun R s => (false, (R - 2 * s, s))
  dnF := fun R s => (true, (R - 1 - 2 * s, s))
  kind := fun t => t.1
  lay := fun t => t.2.1 + 2 * t.2.2 + (if t.1 then 1 else 0)
  pos := fun t => t.2.2
  ρ_node := by intro R s; simp only [rowForm]; ring
  node_inj := by intro R s R' s' h; simp only [Prod.mk.injEq] at h; omega
  node_surj := by intro p; exact ⟨p.1 + 2 * p.2, p.2, by rw [Prod.ext_iff]; constructor <;> simp⟩
  verts_up := by
    intro R s; rw [verts_false]; apply set3_eq; intro ⟨p1, p2⟩
    simp only [Prod.mk.injEq]; constructor <;> intro h <;> omega
  verts_dn := by
    intro R s; rw [verts_true]; apply set3_eq; intro ⟨p1, p2⟩
    simp only [Prod.mk.injEq]; constructor <;> intro h <;> omega
  kind_up := by intros; rfl
  kind_dn := by intros; rfl
  lay_up := by intro R s; (try simp) <;> (try ring)
  lay_dn := by intro R s; (try simp) <;> (try ring)
  pos_up := by intro R s; (try simp) <;> (try ring)
  pos_dn := by intro R s; (try simp) <;> (try ring)
  recon := by
    intro ⟨k, u, v⟩
    cases k <;> (try simp) <;> (try constructor) <;> (try ring)

def D1 : RowData where
  ρ := fun p => rowForm 1 p
  node := fun R s => (2 * s - R, -s)
  upF := fun R s => (true, (2 * s - R - 1, -s - 1))
  dnF := fun R s => (false, (2 * s - R, -s - 1))
  kind := fun t => !t.1
  lay := fun t => if t.1 then -t.2.1 - 2 * t.2.2 - 3 else -t.2.1 - 2 * t.2.2 - 2
  pos := fun t => -t.2.2 - 1
  ρ_node := by intro R s; simp only [rowForm]; ring
  node_inj := by intro R s R' s' h; simp only [Prod.mk.injEq] at h; omega
  node_surj := by intro p; exact ⟨-2 * p.2 - p.1, -p.2, by rw [Prod.ext_iff]; constructor <;> simp <;> ring⟩
  verts_up := by
    intro R s; rw [verts_true]; apply set3_eq; intro ⟨p1, p2⟩
    simp only [Prod.mk.injEq]; constructor <;> intro h <;> omega
  verts_dn := by
    intro R s; rw [verts_false]; apply set3_eq; intro ⟨p1, p2⟩
    simp only [Prod.mk.injEq]; constructor <;> intro h <;> omega
  kind_up := by intros; rfl
  kind_dn := by intros; rfl
  lay_up := by intro R s; (try simp) <;> (try ring)
  lay_dn := by intro R s; (try simp) <;> (try ring)
  pos_up := by intro R s; (try simp) <;> (try ring)
  pos_dn := by intro R s; (try simp) <;> (try ring)
  recon := by
    intro ⟨k, u, v⟩
    cases k <;> (try simp) <;> (try constructor) <;> (try ring)

def D2 : RowData where
  ρ := fun p => rowForm 2 p
  node := fun R s => (R - s, -s)
  upF := fun R s => (true, (R - s, -s - 1))
  dnF := fun R s => (false, (R - s, -s - 1))
  kind := fun t => !t.1
  lay := fun t => t.2.1 - t.2.2 - 1
  pos := fun t => -t.2.2 - 1
  ρ_node := by intro R s; simp only [rowForm]; ring
  node_inj := by intro R s R' s' h; simp only [Prod.mk.injEq] at h; omega
  node_surj := by intro p; exact ⟨p.1 - p.2, -p.2, by rw [Prod.ext_iff]; constructor <;> simp⟩
  verts_up := by
    intro R s; rw [verts_true]; apply set3_eq; intro ⟨p1, p2⟩
    simp only [Prod.mk.injEq]; constructor <;> intro h <;> omega
  verts_dn := by
    intro R s; rw [verts_false]; apply set3_eq; intro ⟨p1, p2⟩
    simp only [Prod.mk.injEq]; constructor <;> intro h <;> omega
  kind_up := by intros; rfl
  kind_dn := by intros; rfl
  lay_up := by intro R s; (try simp) <;> (try ring)
  lay_dn := by intro R s; (try simp) <;> (try ring)
  pos_up := by intro R s; (try simp) <;> (try ring)
  pos_dn := by intro R s; (try simp) <;> (try ring)
  recon := by
    intro ⟨k, u, v⟩
    cases k <;> (try simp) <;> (try constructor) <;> (try ring)

def D3 : RowData where
  ρ := fun p => rowForm 3 p
  node := fun R s => (s - R, s)
  upF := fun R s => (false, (s - R - 1, s))
  dnF := fun R s => (true, (s - R - 1, s))
  kind := fun t => t.1
  lay := fun t => t.2.2 - t.2.1 - 1
  pos := fun t => t.2.2
  ρ_node := by intro R s; simp only [rowForm]; ring
  node_inj := by intro R s R' s' h; simp only [Prod.mk.injEq] at h; omega
  node_surj := by intro p; exact ⟨p.2 - p.1, p.2, by rw [Prod.ext_iff]; constructor <;> simp⟩
  verts_up := by
    intro R s; rw [verts_false]; apply set3_eq; intro ⟨p1, p2⟩
    simp only [Prod.mk.injEq]; constructor <;> intro h <;> omega
  verts_dn := by
    intro R s; rw [verts_true]; apply set3_eq; intro ⟨p1, p2⟩
    simp only [Prod.mk.injEq]; constructor <;> intro h <;> omega
  kind_up := by intros; rfl
  kind_dn := by intros; rfl
  lay_up := by intro R s; (try simp) <;> (try ring)
  lay_dn := by intro R s; (try simp) <;> (try ring)
  pos_up := by intro R s; (try simp) <;> (try ring)
  pos_dn := by intro R s; (try simp) <;> (try ring)
  recon := by
    intro ⟨k, u, v⟩
    cases k <;> (try simp) <;> (try constructor) <;> (try ring)

def D4 : RowData where
  ρ := fun p => rowForm 4 p
  node := fun R s => (R - s, 2 * s - R)
  upF := fun R s => (true, (R - s, 2 * s - R - 1))
  dnF := fun R s => (false, (R - s, 2 * s - R))
  kind := fun t => !t.1
  lay := fun t => 2 * t.2.1 + t.2.2 + (if t.1 then 1 else 0)
  pos := fun t => t.2.1 + t.2.2 + (if t.1 then 1 else 0)
  ρ_node := by intro R s; simp only [rowForm]; ring
  node_inj := by intro R s R' s' h; simp only [Prod.mk.injEq] at h; omega
  node_surj := by intro p; exact ⟨2 * p.1 + p.2, p.1 + p.2, by rw [Prod.ext_iff]; constructor <;> simp <;> ring⟩
  verts_up := by
    intro R s; rw [verts_true]; apply set3_eq; intro ⟨p1, p2⟩
    simp only [Prod.mk.injEq]; constructor <;> intro h <;> omega
  verts_dn := by
    intro R s; rw [verts_false]; apply set3_eq; intro ⟨p1, p2⟩
    simp only [Prod.mk.injEq]; constructor <;> intro h <;> omega
  kind_up := by intros; rfl
  kind_dn := by intros; rfl
  lay_up := by intro R s; (try simp) <;> (try ring)
  lay_dn := by intro R s; (try simp) <;> (try ring)
  pos_up := by intro R s; (try simp) <;> (try ring)
  pos_dn := by intro R s; (try simp) <;> (try ring)
  recon := by
    intro ⟨k, u, v⟩
    cases k <;> (try simp) <;> (try constructor) <;> (try ring)

def D5 : RowData where
  ρ := fun p => rowForm 5 p
  node := fun R s => (s - R, R - 2 * s)
  upF := fun R s => (false, (s - R - 1, R - 2 * s))
  dnF := fun R s => (true, (s - R - 1, R - 2 * s - 1))
  kind := fun t => t.1
  lay := fun t => -2 * t.2.1 - t.2.2 - 2 - (if t.1 then 1 else 0)
  pos := fun t => -t.2.1 - t.2.2 - 1 - (if t.1 then 1 else 0)
  ρ_node := by intro R s; simp only [rowForm]; ring
  node_inj := by intro R s R' s' h; simp only [Prod.mk.injEq] at h; omega
  node_surj := by intro p; exact ⟨-2 * p.1 - p.2, -p.1 - p.2, by rw [Prod.ext_iff]; constructor <;> simp <;> ring⟩
  verts_up := by
    intro R s; rw [verts_false]; apply set3_eq; intro ⟨p1, p2⟩
    simp only [Prod.mk.injEq]; constructor <;> intro h <;> omega
  verts_dn := by
    intro R s; rw [verts_true]; apply set3_eq; intro ⟨p1, p2⟩
    simp only [Prod.mk.injEq]; constructor <;> intro h <;> omega
  kind_up := by intros; rfl
  kind_dn := by intros; rfl
  lay_up := by intro R s; (try simp) <;> (try ring)
  lay_dn := by intro R s; (try simp) <;> (try ring)
  pos_up := by intro R s; (try simp) <;> (try ring)
  pos_dn := by intro R s; (try simp) <;> (try ring)
  recon := by
    intro ⟨k, u, v⟩
    cases k <;> (try simp) <;> (try constructor) <;> (try ring)

end CAD12

open CAD12 in
theorem solution (r : Fin 6) (c : ℤ) (E : Finset Tri)
    (hE : ∀ t ∈ E, ∀ p ∈ verts t, c ≤ rowForm r p)
    (hS : ∀ p ∈ syndrome E, rowForm r p ≤ c + 2) :
    ∃ E' : Finset Tri,
      (∀ t ∈ E', ∀ p ∈ verts t, c ≤ rowForm r p ∧ rowForm r p ≤ c + 2) ∧
      E'.card ≤ E.card ∧
      ∀ p : Node, rowForm r p ≠ c + 2 → (p ∈ syndrome E' ↔ p ∈ syndrome E) := by
  obtain ⟨D, hD⟩ : ∃ D : RowData, ∀ p, D.ρ p = rowForm r p := by
    fin_cases r
    · exact ⟨D0, fun p => rfl⟩
    · exact ⟨D1, fun p => rfl⟩
    · exact ⟨D2, fun p => rfl⟩
    · exact ⟨D3, fun p => rfl⟩
    · exact ⟨D4, fun p => rfl⟩
    · exact ⟨D5, fun p => rfl⟩
  have h := core D c E (fun t ht p hp => by rw [hD]; exact hE t ht p hp)
    (fun p hp => by rw [hD]; exact hS p hp)
  simp only [hD] at h
  exact h
