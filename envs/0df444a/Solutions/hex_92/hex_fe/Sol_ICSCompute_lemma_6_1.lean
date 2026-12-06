-- Prove2me | solution 1 for ICSCompute.lemma_6_1
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T04:54:04.180421+00:00
-- url     : https://prove2.me/submissions/d1ec4c66-6349-4fba-a1b2-581bc4ad52d8

import Mathlib
import Definitions.hex_33.hex_0e.Def_ICSCompute_IsUSOOutmap

namespace ICSCompute

namespace L61Proof

open QAlgorithms

variable {n : ℕ}

/-- `y` is a sink of the face `(F, c)` for the outmap `s`. -/
def Sink (s : Qubits n → Qubits n) (F : Finset (Fin n)) (c y : Qubits n) : Prop :=
  (∀ i ∈ F, y i = c i) ∧ ∀ i ∉ F, s y i = false

theorem sink_split (s : Qubits n → Qubits n) (F : Finset (Fin n)) (c y : Qubits n) (j : Fin n)
    (hj : j ∉ F) :
    Sink s F c y ↔ Sink s (insert j F) (Function.update c j (y j)) y ∧ s y j = false := by
  unfold Sink
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun i hi => ?_, fun i hi => h2 i (fun h => hi (Finset.mem_insert_of_mem h))⟩, h2 j hj⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · simp
    · have : i ≠ j := fun h => hj (h ▸ hi)
      rw [Function.update_of_ne this]; exact h1 i hi
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have := h1 i (Finset.mem_insert_of_mem hi)
      have hne : i ≠ j := fun h => hj (h ▸ hi)
      rwa [Function.update_of_ne hne] at this
    · by_cases hij : i = j
      · subst hij; exact h3
      · exact h2 i (by simp [hij, hi])

/-- The outmap with output bit `j` flipped. -/
def flipOut (s : Qubits n → Qubits n) (j : Fin n) : Qubits n → Qubits n :=
  fun y => Function.update (s y) j (!s y j)

theorem flipOut_ne (s : Qubits n → Qubits n) (j i : Fin n) (h : i ≠ j) (y : Qubits n) :
    flipOut s j y i = s y i := by
  simp [flipOut, Function.update_of_ne h]

theorem flipOut_eq (s : Qubits n → Qubits n) (j : Fin n) (y : Qubits n) :
    flipOut s j y j = !s y j := by
  simp [flipOut]

theorem flip_uso (s : Qubits n → Qubits n) (hs : IsUSOOutmap s) (j : Fin n) :
    IsUSOOutmap (flipOut s j) := by
  obtain ⟨hs1, hs2⟩ := hs
  refine ⟨fun x i => ?_, fun F c => ?_⟩
  · by_cases h : i = j
    · subst h; rw [flipOut_eq, flipOut_eq]; simpa using hs1 x i
    · rw [flipOut_ne s j i h, flipOut_ne s j i h]; exact hs1 x i
  by_cases hjF : j ∈ F
  · -- the sink condition does not involve coordinate `j`
    have hiff : ∀ x, ((∀ i ∈ F, x i = c i) ∧ ∀ i ∉ F, flipOut s j x i = false) ↔
        ((∀ i ∈ F, x i = c i) ∧ ∀ i ∉ F, s x i = false) := by
      intro x
      refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi => ?_
      have : i ≠ j := fun h => hi (h ▸ hjF)
      rw [flipOut_ne s j i this]
    obtain ⟨w, hw, hwu⟩ := hs2 F c
    exact ⟨w, (hiff w).mpr hw, fun y hy => hwu y ((hiff y).mp hy)⟩
  · -- facet sinks
    have hsplit_t : ∀ y, Sink (flipOut s j) F c y ↔
        Sink s (insert j F) (Function.update c j (y j)) y ∧ s y j = true := by
      intro y
      rw [sink_split _ F c y j hjF, flipOut_eq]
      have e : Sink (flipOut s j) (insert j F) (Function.update c j (y j)) y ↔
          Sink s (insert j F) (Function.update c j (y j)) y := by
        unfold Sink
        refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi => ?_
        have : i ≠ j := fun h => hi (h ▸ Finset.mem_insert_self _ _)
        rw [flipOut_ne s j i this]
      rw [e]
      simp
    have hu : ∀ b : Bool, ∃! u, Sink s (insert j F) (Function.update c j b) u := fun b =>
      hs2 (insert j F) (Function.update c j b)
    have huj : ∀ b u, Sink s (insert j F) (Function.update c j b) u → u j = b := by
      intro b u hu
      have := hu.1 j (Finset.mem_insert_self _ _)
      simpa using this
    choose u hu1 hu2 using hu
    -- the `s`-sink of `(F, c)` is one of the two facet sinks, with `s_j = false`
    obtain ⟨w, hw, hwu⟩ := hs2 F c
    have hw' := (sink_split s F c w j hjF).mp hw
    have hwu' : w = u (w j) := hu2 _ w hw'.1
    -- not both facet sinks have `s_j = false`
    have hnot : ¬ (s (u false) j = false ∧ s (u true) j = false) := by
      rintro ⟨h0, h1⟩
      have e0 := hwu (u false) ((sink_split s F c _ j hjF).mpr
        ⟨by rw [huj false _ (hu1 false)]; exact hu1 false, h0⟩)
      have e1 := hwu (u true) ((sink_split s F c _ j hjF).mpr
        ⟨by rw [huj true _ (hu1 true)]; exact hu1 true, h1⟩)
      have := congrArg (fun v => v j) (e0.trans e1.symm)
      simp only [huj false _ (hu1 false), huj true _ (hu1 true)] at this
      exact Bool.false_ne_true this
    have hex : ∃ b, s (u b) j = true := by
      by_contra hn
      push Not at hn
      exact hnot ⟨by simpa using hn false, by simpa using hn true⟩
    obtain ⟨b, hb⟩ := hex
    refine ⟨u b, (hsplit_t (u b)).mpr ⟨by rw [huj b _ (hu1 b)]; exact hu1 b, hb⟩, ?_⟩
    intro y hy
    obtain ⟨hy1, hy2⟩ := (hsplit_t y).mp hy
    have ey : y = u (y j) := hu2 _ y hy1
    by_cases hb' : y j = b
    · rw [ey, hb']
    · exfalso
      -- then both facet sinks have `s_j = true`, so `w` cannot exist
      have h2 : s (u (y j)) j = true := by rw [← ey]; exact hy2
      have hboth : ∀ b', s (u b') j = true := by
        intro b'
        by_cases hbb : b' = b
        · rw [hbb]; exact hb
        · have e : b' = y j := by
            revert hbb hb'
            generalize y j = c
            cases b' <;> cases b <;> cases c <;> simp
          rw [e]; exact h2
      have := hboth (w j)
      rw [← hwu'] at this
      rw [hw'.2] at this
      exact Bool.false_ne_true this

/-- Flipping the output bits in a set `M`. -/
def flipSet (s : Qubits n → Qubits n) (M : Finset (Fin n)) : Qubits n → Qubits n :=
  fun y i => if i ∈ M then !s y i else s y i

theorem flipSet_uso (s : Qubits n → Qubits n) (hs : IsUSOOutmap s) (M : Finset (Fin n)) :
    IsUSOOutmap (flipSet s M) := by
  induction M using Finset.induction_on with
  | empty =>
    have : flipSet s ∅ = s := by funext y i; simp [flipSet]
    rw [this]; exact hs
  | insert j M hjM ih =>
    have : flipSet s (insert j M) = flipOut (flipSet s M) j := by
      funext y i
      by_cases hij : i = j
      · subst hij; simp [flipSet, flipOut, hjM]
      · simp [flipSet, flipOut, Function.update_of_ne hij, hij]
    rw [this]
    exact flip_uso _ ih j

theorem uso_eq61 (s : Qubits n → Qubits n) (hs : IsUSOOutmap s) : Eq61 s := by
  intro x x' hne
  by_contra hcon
  push Not at hcon
  let M : Finset (Fin n) := Finset.univ.filter fun i => s x i = true
  let F : Finset (Fin n) := Finset.univ.filter fun i => x i = x' i
  obtain ⟨_, h2⟩ := flipSet_uso s hs M
  obtain ⟨w, _, hwu⟩ := h2 F x
  have hx : (∀ i ∈ F, x i = x i) ∧ ∀ i ∉ F, flipSet s M x i = false := by
    refine ⟨fun _ _ => rfl, fun i _ => ?_⟩
    simp only [flipSet, M, Finset.mem_filter, Finset.mem_univ, true_and]
    cases h : s x i <;> simp
  have hx' : (∀ i ∈ F, x' i = x i) ∧ ∀ i ∉ F, flipSet s M x' i = false := by
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi.symm
    · simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have := hcon i hi
      simp only [flipSet, M, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← this]
      cases h : s x i <;> simp
  exact hne ((hwu x hx).trans (hwu x' hx').symm)

theorem eq61_uso (s : Qubits n → Qubits n) (h : Eq61 s) : IsUSOOutmap s := by
  refine ⟨fun x i => ?_, fun F c => ?_⟩
  · have hne : x ≠ flipBit x i := by
      intro e
      have := congrFun e i
      simp [flipBit] at this
    obtain ⟨k, hk1, hk2⟩ := h x (flipBit x i) hne
    have : k = i := by
      by_contra hki
      simp [flipBit, Function.update_of_ne hki] at hk1
    subst this
    exact hk2
  · let π : Qubits n → Qubits n := fun y i => if i ∈ F then c i else y i
    let φ : Qubits n → Qubits n := fun y i => if i ∈ F then y i else s (π y) i
    have hinj : Function.Injective φ := by
      intro y y' e
      have hπ : π y = π y' := by
        by_contra hne
        obtain ⟨i, hi1, hi2⟩ := h _ _ hne
        have hiF : i ∉ F := by
          intro hiF; apply hi1; simp [π, hiF]
        have := congrFun e i
        simp only [φ, if_neg hiF] at this
        exact hi2 this
      funext i
      by_cases hiF : i ∈ F
      · have := congrFun e i
        simpa [φ, hiF] using this
      · have := congrFun hπ i
        simpa [π, hiF] using this
    have hsurj := Finite.injective_iff_surjective.mp hinj
    obtain ⟨y, hy⟩ := hsurj (fun i => if i ∈ F then c i else false)
    refine ⟨π y, ⟨fun i hi => by simp [π, hi], fun i hi => ?_⟩, ?_⟩
    · have := congrFun hy i
      simpa [φ, hi] using this
    · rintro z ⟨hz1, hz2⟩
      by_contra hne
      obtain ⟨i, hi1, hi2⟩ := h _ _ hne
      have hiF : i ∉ F := by
        intro hiF; apply hi1; simp [π, hiF, hz1 i hiF]
      apply hi2
      rw [hz2 i hiF]
      have := congrFun hy i
      simpa [φ, hiF] using this

theorem eq61_inj (s : Qubits n → Qubits n) (h : Eq61 s) : Function.Bijective s := by
  have hinj : Function.Injective s := by
    intro x x' e
    by_contra hne
    obtain ⟨i, _, hi⟩ := h x x' hne
    exact hi (congrFun e i)
  exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩

theorem eq61_iff_eq62 (s : Qubits n → Qubits n) :
    Eq61 s ↔ Eq62 (fun x => xorQ x (s x)) := by
  have key : ∀ x x' : Qubits n, ∀ i, x i ≠ x' i →
      (s x i ≠ s x' i ↔ xorQ x (s x) i = xorQ x' (s x') i) := by
    intro x x' i hi
    simp only [xorQ]
    cases hx : x i <;> cases hx' : x' i <;> cases s x i <;> cases s x' i <;> simp_all
  constructor
  · intro h x x' hne
    obtain ⟨i, hi1, hi2⟩ := h x x' hne
    exact ⟨i, hi1, (key x x' i hi1).mp hi2⟩
  · intro h x x' hne
    obtain ⟨i, hi1, hi2⟩ := h x x' hne
    exact ⟨i, hi1, (key x x' i hi1).mpr hi2⟩

theorem lemma_6_1 {n : ℕ} (s : Qubits n → Qubits n) :
    (IsUSOOutmap s ↔ Eq61 s) ∧ (IsUSOOutmap s → Function.Bijective s) ∧
      (Eq61 s ↔ Eq62 (fun x => xorQ x (s x))) :=
  ⟨⟨uso_eq61 s, eq61_uso s⟩, fun hs => eq61_inj s (uso_eq61 s hs), eq61_iff_eq62 s⟩

end L61Proof

end ICSCompute

open ICSCompute QAlgorithms in
theorem solution {n : ℕ} (s : Qubits n → Qubits n) :
    (IsUSOOutmap s ↔ Eq61 s) ∧ (IsUSOOutmap s → Function.Bijective s) ∧
      (Eq61 s ↔ Eq62 (fun x => xorQ x (s x))) :=
  L61Proof.lemma_6_1 s

#print axioms solution
