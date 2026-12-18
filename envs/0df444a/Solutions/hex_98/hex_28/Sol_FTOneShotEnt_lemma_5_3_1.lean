-- Prove2me | solution 1 for FTOneShotEnt.lemma_5_3_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:44:20.956103+00:00
-- url     : https://prove2.me/submissions/e2492528-6f95-4b42-ad66-25239bfe1439

import Mathlib
import Definitions.hex_84.hex_2d.Def_FTOneShotEnt_Circuits
import Definitions.hex_e0.hex_76.Def_FTOneShotEnt_Noise
import Definitions.hex_fa.hex_9d.Def_FTOneShotEnt_Moves

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Matrix FTOneShotEnt

namespace F531

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! operators supported on disjoint sets commute -/

lemma supp_apply {S : Finset V} {A : Op V} (h : IsSupportedOn S A) :
    ∃ B : Matrix (S → Fin 2) (S → Fin 2) ℂ, ∀ i j,
      A i j = if (∀ v, v ∉ S → i v = j v) then B (fun v => i v.1) (fun v => j v.1) else 0 := h

lemma supp_comm (S T : Finset V) (A B : Op V) (hA : IsSupportedOn S A) (hB : IsSupportedOn T B)
    (hST : Disjoint S T) : A * B = B * A := by
  classical
  obtain ⟨BA, hBA⟩ := hA
  obtain ⟨BB, hBB⟩ := hB
  ext i j
  simp only [Matrix.mul_apply, hBA, hBB, ite_mul, zero_mul, mul_ite, mul_zero]
  -- the unique intermediate configurations
  set k1 : V → Fin 2 := fun v => if v ∈ S then j v else i v
  set k2 : V → Fin 2 := fun v => if v ∈ S then i v else j v
  rw [Finset.sum_eq_single k1, Finset.sum_eq_single k2]
  · by_cases hc : ∀ v, v ∉ S → v ∉ T → i v = j v
    · have h1 : ∀ v, v ∉ S → i v = k1 v := by intro v hv; simp [k1, hv]
      have h2 : ∀ v, v ∉ T → k1 v = j v := by
        intro v hv
        by_cases hvS : v ∈ S
        · simp [k1, hvS]
        · simp [k1, hvS]; exact hc v hvS hv
      have h3 : ∀ v, v ∉ T → i v = k2 v := by
        intro v hv
        by_cases hvS : v ∈ S
        · simp [k2, hvS]
        · simp [k2, hvS]; exact hc v hvS hv
      have h4 : ∀ v, v ∉ S → k2 v = j v := by intro v hv; simp [k2, hv]
      rw [if_pos h2, if_pos h1, if_pos h4, if_pos h3]
      have e1 : (fun v : S => k1 v.1) = (fun v : S => j v.1) := by
        funext v; simp [k1, v.2]
      have e2 : (fun v : T => k1 v.1) = (fun v : T => i v.1) := by
        funext v
        have : v.1 ∉ S := fun h => Finset.disjoint_left.mp hST h v.2
        simp [k1, this]
      have e3 : (fun v : T => k2 v.1) = (fun v : T => j v.1) := by
        funext v
        have : v.1 ∉ S := fun h => Finset.disjoint_left.mp hST h v.2
        simp [k2, this]
      have e4 : (fun v : S => k2 v.1) = (fun v : S => i v.1) := by
        funext v; simp [k2, v.2]
      rw [e1, e2, e3, e4, mul_comm]
    · push_neg at hc
      obtain ⟨v, hvS, hvT, hne⟩ := hc
      have n1 : ¬ (∀ w, w ∉ T → k1 w = j w) := by
        intro h
        have h' := h v hvT
        have e : k1 v = i v := by simp [k1, hvS]
        rw [e] at h'
        exact hne h'
      have n2 : ¬ (∀ w, w ∉ T → i w = k2 w) := by
        intro h
        have h' := h v hvT
        have e : k2 v = j v := by simp [k2, hvS]
        rw [e] at h'
        exact hne h'
      rw [if_neg n1, if_neg n2]
      simp
  · intro k _ hk
    split_ifs with h1 h2 <;> try rfl
    exfalso; apply hk
    funext v
    by_cases hvS : v ∈ S
    · simp only [k2, hvS, if_true]
      have : v ∉ T := fun h => Finset.disjoint_left.mp hST hvS h
      exact (h2 v this).symm
    · simp only [k2, hvS, if_false]; exact h1 v hvS
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro k _ hk
    split_ifs with h1 h2 <;> try rfl
    exfalso; apply hk
    funext v
    by_cases hvS : v ∈ S
    · simp only [k1, hvS, if_true]
      have : v ∉ T := fun h => Finset.disjoint_left.mp hST hvS h
      exact h1 v this
    · simp only [k1, hvS, if_false]; exact (h2 v hvS).symm
  · intro h; exact absurd (Finset.mem_univ _) h

lemma isSupp_one (S : Finset V) : IsSupportedOn S (1 : Op V) := by
  refine ⟨1, fun i j => ?_⟩
  simp only [Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h]
    split_ifs with h1 h2
    · exfalso; apply h; funext v
      by_cases hv : v ∈ S
      · exact congrFun h2 ⟨v, hv⟩
      · exact h1 v hv
    · rfl
    · rfl

lemma isSupp_onQubit (q : V) (M : Matrix (Fin 2) (Fin 2) ℂ) : IsSupportedOn {q} (onQubit q M) := by
  refine ⟨fun a b => M (a ⟨q, Finset.mem_singleton_self q⟩) (b ⟨q, Finset.mem_singleton_self q⟩),
    fun i j => ?_⟩
  simp only [onQubit, tensorOp, Matrix.of_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q)]
  simp only [Function.update_self]
  split_ifs with h
  · rw [Finset.prod_eq_one, mul_one]
    intro v hv
    have hvq : v ≠ q := Finset.ne_of_mem_erase hv
    rw [Function.update_of_ne hvq, h v (by simpa using hvq)]
    simp
  · push_neg at h
    obtain ⟨v, hv, hne⟩ := h
    have hvq : v ≠ q := by simpa using hv
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hvq, Finset.mem_univ v⟩), mul_zero]
    rw [Function.update_of_ne hvq]
    simp [Matrix.one_apply, hne]

lemma onPair_apply (q1 q2 : V) (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (i k : V → Fin 2) :
    onPair q1 q2 U i k =
      if (∀ v, v ≠ q1 → v ≠ q2 → i v = k v) then U (i q1, i q2) (k q1, k q2) else 0 := by
  simp only [onPair, Matrix.of_apply]
  split_ifs with h
  · rw [Finset.prod_eq_one, mul_one]
    intro v _
    split_ifs with h1 h2
    · rfl
    · rfl
    · push_neg at h1; exact absurd (h v h1.1 h1.2) h2
  · push_neg at h
    obtain ⟨v, h1, h2, h3⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ v), mul_zero]
    simp [h1, h2, h3]

lemma isSupp_onPair (q1 q2 : V) (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    IsSupportedOn {q1, q2} (onPair q1 q2 U) := by
  refine ⟨fun a b => U (a ⟨q1, by simp⟩, a ⟨q2, by simp⟩) (b ⟨q1, by simp⟩, b ⟨q2, by simp⟩),
    fun i j => ?_⟩
  rw [onPair_apply]
  congr 1
  apply propext
  constructor
  · intro h v hv
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    exact h v hv.1 hv.2
  · intro h v h1 h2
    exact h v (by simp [h1, h2])

lemma kraus_supp (C : Circuit V) (t : ℕ) (g : Gate V) (hg : C.gateWF t g) (x : Record)
    (y : V → Fin 2) : IsSupportedOn g.support (Gate.kraus x y g) := by
  cases g with
  | idle q => exact isSupp_one _
  | prep q => exact isSupp_onQubit q _
  | meas q l => exact isSupp_onQubit q _
  | u1 q U => exact isSupp_onQubit q _
  | u2 q1 q2 U => exact isSupp_onPair q1 q2 U
  | ctrl S U => exact (hg.1 x).2

lemma up_supp (C : Circuit V) (t : ℕ) (g : Gate V) (hg : C.gateWF t g) (x : Record) :
    IsSupportedOn g.support (Gate.unitaryPart x g) := by
  cases g with
  | idle q => exact isSupp_one _
  | prep q => exact isSupp_one _
  | meas q l => exact isSupp_one _
  | u1 q U => exact isSupp_onQubit q _
  | u2 q1 q2 U => exact isSupp_onPair q1 q2 U
  | ctrl S U => exact (hg.1 x).2

lemma pw_disj (L : List (Gate V)) (hL : L.Pairwise (fun g h => Disjoint g.support h.support)) :
    ∀ g ∈ L, ∀ h ∈ L, g ≠ h → Disjoint g.support h.support := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.pairwise_cons] at hL
    intro g hg h hh hgh
    rcases List.mem_cons.mp hg with rfl | hg'
    · rcases List.mem_cons.mp hh with rfl | hh'
      · exact absurd rfl hgh
      · exact hL.1 h hh'
    · rcases List.mem_cons.mp hh with rfl | hh'
      · exact (hL.1 g hg').symm
      · exact ih hL.2 g hg' h hh' hgh

lemma layer_comm (L : List (Gate V)) (hL : L.Pairwise (fun g h => Disjoint g.support h.support))
    (f : Gate V → Op V) (hf : ∀ g ∈ L, IsSupportedOn g.support (f g)) :
    ∀ g ∈ L, ∀ h ∈ L, Commute (f g) (f h) := by
  intro g hg h hh
  by_cases hgh : g = h
  · subst hgh; exact Commute.refl _
  · have hd : Disjoint g.support h.support :=
      pw_disj L hL g hg h hh hgh
    exact supp_comm _ _ _ _ (hf g hg) (hf h hh) hd

/-! reordering products of commuting families -/

lemma prod_split (L : List (Gate V)) (f : Gate V → Op V) (hc : ∀ g ∈ L, ∀ h ∈ L, Commute (f g) (f h))
    (p : Gate V → Prop) [DecidablePred p] :
    (L.map f).prod = (L.map (fun g => if p g then f g else 1)).prod *
      (L.map (fun g => if p g then 1 else f g)).prod := by
  induction L with
  | nil => simp
  | cons g L ih =>
    have hc' : ∀ g ∈ L, ∀ h ∈ L, Commute (f g) (f h) :=
      fun a ha b hb => hc a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    simp only [List.map_cons, List.prod_cons]
    rw [ih hc']
    have hcomm : Commute (f g) (L.map (fun g => if p g then f g else 1)).prod := by
      apply Commute.list_prod_right
      intro b hb
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
      split_ifs
      · exact hc g List.mem_cons_self a (List.mem_cons_of_mem _ ha)
      · exact Commute.one_right _
    split_ifs with hp
    · simp only [Matrix.one_mul, Matrix.mul_assoc]
    · rw [Matrix.one_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hcomm.eq]

lemma prod_colours {k : ℕ} (L : List (Gate V)) (col : Gate V → Fin k) :
    ∀ (cs : List (Fin k)) (f : Gate V → Op V), cs.Nodup →
      (∀ g ∈ L, ∀ h ∈ L, Commute (f g) (f h)) → (∀ g ∈ L, col g ∉ cs → f g = 1) →
      (L.map f).prod = (cs.map (fun α => (L.map (fun g => if col g = α then f g else 1)).prod)).prod := by
  intro cs
  induction cs with
  | nil =>
    intro f _ _ hf
    simp only [List.map_nil, List.prod_nil]
    apply List.prod_eq_one
    intro x hx
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
    exact hf g hg (List.not_mem_nil)
  | cons α cs ih =>
    intro f hnd hc hf
    rw [List.nodup_cons] at hnd
    rw [prod_split L f hc (fun g => col g = α)]
    simp only [List.map_cons, List.prod_cons]
    congr 1
    have hc' : ∀ g ∈ L, ∀ h ∈ L, Commute (if col g = α then 1 else f g) (if col h = α then 1 else f h) := by
      intro g hg h hh
      split_ifs
      · exact Commute.refl _
      · exact Commute.one_left _
      · exact Commute.one_right _
      · exact hc g hg h hh
    rw [ih (fun g => if col g = α then 1 else f g) hnd.2 hc' (by
      intro g hg hcs
      split_ifs with h
      · rfl
      · exact hf g hg (by simp [h, hcs]))]
    congr 1
    apply List.map_congr_left
    intro β hβ
    have hβα : β ≠ α := fun h => hnd.1 (h ▸ hβ)
    congr 1
    apply List.map_congr_left
    intro g _
    by_cases h1 : col g = β
    · rw [if_pos h1, if_pos h1, if_neg (by rw [h1]; exact hβα)]
    · rw [if_neg h1, if_neg h1]

/-! splitting a layer -/

def pmiB : Gate V → Bool
  | Gate.idle _ => true
  | Gate.prep _ => true
  | Gate.meas _ _ => true
  | _ => false

lemma pmiB_iff (g : Gate V) : pmiB g = true ↔ g.IsPrepMeasIdle := by
  cases g <;> simp [pmiB, Gate.IsPrepMeasIdle]

lemma not_pmi_unitary (g : Gate V) (h : pmiB g = false) : g.IsUnitaryGate := by
  cases g <;> simp_all [pmiB, Gate.IsUnitaryGate]

noncomputable def idles (g : Gate V) : List (Gate V) := g.support.toList.map Gate.idle

noncomputable def pPart (L : List (Gate V)) : List (Gate V) :=
  L.flatMap (fun g => if pmiB g then [g] else idles g)

noncomputable def uPart (L : List (Gate V)) : List (Gate V) :=
  L.flatMap (fun g => if pmiB g then idles g else [g])

noncomputable def colPart {k : ℕ} (col : Gate V → Fin k) (L : List (Gate V)) (α : Fin k) :
    List (Gate V) :=
  L.flatMap (fun g => if pmiB g then idles g else if col g = α then [g] else idles g)

lemma prod_flatMap (L : List (Gate V)) (h : Gate V → List (Gate V)) (f : Gate V → Op V) :
    ((L.flatMap h).map f).prod = (L.map (fun g => ((h g).map f).prod)).prod := by
  induction L with
  | nil => simp
  | cons g L ih => simp [List.flatMap_cons, List.map_append, List.prod_append, ih]

lemma idles_kraus (g : Gate V) (x : Record) (y : V → Fin 2) :
    ((idles g).map (Gate.kraus x y)).prod = 1 := by
  unfold idles
  rw [List.map_map]
  apply List.prod_eq_one
  intro a ha
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp ha
  rfl

lemma idles_up (g : Gate V) (x : Record) :
    ((idles g).map (Gate.unitaryPart x)).prod = 1 := by
  unfold idles
  rw [List.map_map]
  apply List.prod_eq_one
  intro a ha
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp ha
  rfl

lemma single_prod (g : Gate V) (f : Gate V → Op V) : (([g] : List (Gate V)).map f).prod = f g := by
  simp

lemma pPart_kraus (L : List (Gate V)) (x : Record) (y : V → Fin 2) :
    layerKraus (pPart L) x y = (L.map (fun g => if pmiB g then Gate.kraus x y g else 1)).prod := by
  unfold layerKraus pPart
  rw [prod_flatMap]
  congr 1
  apply List.map_congr_left
  intro g _
  split_ifs
  · exact single_prod g _
  · exact idles_kraus g x y

lemma colPart_kraus {k : ℕ} (col : Gate V → Fin k) (L : List (Gate V)) (α : Fin k) (x : Record)
    (y : V → Fin 2) :
    layerKraus (colPart col L α) x y =
      (L.map (fun g => if pmiB g then 1 else if col g = α then Gate.kraus x y g else 1)).prod := by
  unfold layerKraus colPart
  rw [prod_flatMap]
  congr 1
  apply List.map_congr_left
  intro g _
  split_ifs
  · exact idles_kraus g x y
  · exact single_prod g _
  · exact idles_kraus g x y

lemma uPart_up (L : List (Gate V)) (x : Record) :
    ((uPart L).map (Gate.unitaryPart x)).prod =
      (L.map (fun g => if pmiB g then 1 else Gate.unitaryPart x g)).prod := by
  unfold uPart
  rw [prod_flatMap]
  congr 1
  apply List.map_congr_left
  intro g _
  split_ifs
  · exact idles_up g x
  · exact single_prod g _

lemma colPart_up {k : ℕ} (col : Gate V → Fin k) (L : List (Gate V)) (α : Fin k) (x : Record) :
    ((colPart col L α).map (Gate.unitaryPart x)).prod =
      (L.map (fun g => if pmiB g then 1 else if col g = α then Gate.unitaryPart x g else 1)).prod := by
  unfold colPart
  rw [prod_flatMap]
  congr 1
  apply List.map_congr_left
  intro g _
  split_ifs
  · exact idles_up g x
  · exact single_prod g _
  · exact idles_up g x

lemma pPart_up (L : List (Gate V)) (x : Record) : ((pPart L).map (Gate.unitaryPart x)).prod = 1 := by
  unfold pPart
  rw [prod_flatMap]
  apply List.prod_eq_one
  intro a ha
  obtain ⟨g, _, rfl⟩ := List.mem_map.mp ha
  split_ifs with h
  · rw [single_prod]
    cases g <;> simp_all [pmiB, Gate.unitaryPart]
  · exact idles_up g x

lemma kraus_y_free (g : Gate V) (h : pmiB g = false) (x : Record) (y y' : V → Fin 2) :
    Gate.kraus x y g = Gate.kraus x y' g := by
  cases g <;> simp_all [pmiB, Gate.kraus]

/-- the per-layer decomposition of a product of commuting gate operators -/
lemma layer_decomp {k : ℕ} (col : Gate V → Fin k) (L : List (Gate V)) (f : Gate V → Op V)
    (hc : ∀ g ∈ L, ∀ h ∈ L, Commute (f g) (f h)) :
    (L.map f).prod =
      ((List.finRange k).reverse.map (fun α =>
        (L.map (fun g => if pmiB g then 1 else if col g = α then f g else 1)).prod)).prod *
      (L.map (fun g => if pmiB g then f g else 1)).prod := by
  rw [prod_split L f hc (fun g => pmiB g = false)]
  congr 1
  · have hc' : ∀ g ∈ L, ∀ h ∈ L,
        Commute (if pmiB g = false then f g else 1) (if pmiB h = false then f h else 1) := by
      intro g hg h hh
      split_ifs
      · exact hc g hg h hh
      · exact Commute.one_right _
      · exact Commute.one_left _
      · exact Commute.refl _
    rw [prod_colours L col (List.finRange k).reverse (fun g => if pmiB g = false then f g else 1)
      (List.nodup_reverse.mpr (List.nodup_finRange k)) hc'
      (fun g _ hn => absurd (by simp) hn)]
    congr 1
    apply List.map_congr_left
    intro α _
    congr 1
    apply List.map_congr_left
    intro g _
    cases hb : pmiB g <;> simp
  · congr 1
    apply List.map_congr_left
    intro g _
    cases hb : pmiB g <;> simp

/-! circuits built from uniform blocks -/

noncomputable def mkC (D : ℕ) (f : ℕ → List (List (Gate V))) : Circuit V := ⟨(List.range D).flatMap f⟩

lemma mkC_length (D m : ℕ) (f : ℕ → List (List (Gate V))) (hf : ∀ t, (f t).length = m) :
    ((List.range D).flatMap f).length = m * D := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [hf]; ring

lemma mkC_depth (D m : ℕ) (f : ℕ → List (List (Gate V))) (hf : ∀ t, (f t).length = m) :
    (mkC D f).depth = m * D := mkC_length D m f hf

lemma mkC_layerAt (D m : ℕ) (f : ℕ → List (List (Gate V))) (hf : ∀ t, (f t).length = m)
    (t i : ℕ) (ht : t < D) (hi : i < m) : (mkC D f).layerAt (m * t + i) = (f t).getD i [] := by
  simp only [mkC, Circuit.layerAt]
  induction D with
  | zero => omega
  | succ D ih =>
    rw [List.range_succ, List.flatMap_append]
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h | h
    · rw [List.getD_append _ _ _ _ (by rw [mkC_length D m f hf]; nlinarith)]
      exact ih h
    · subst h
      rw [List.getD_append_right _ _ _ _ (by rw [mkC_length t m f hf]; nlinarith),
        mkC_length t m f hf]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      congr 1
      ring_nf; omega

lemma mkC_layerAt_ge (D m : ℕ) (f : ℕ → List (List (Gate V))) (hf : ∀ t, (f t).length = m)
    (s : ℕ) (hs : m * D ≤ s) : (mkC D f).layerAt s = [] := by
  simp only [mkC, Circuit.layerAt]
  rw [List.getD_eq_default _ _ (by rw [mkC_length D m f hf]; exact hs)]

/-- every layer index of a block circuit -/
lemma mkC_layerAt' (D m : ℕ) (hm : 0 < m) (f : ℕ → List (List (Gate V))) (hf : ∀ t, (f t).length = m)
    (s : ℕ) : (mkC D f).layerAt s = if s / m < D then (f (s / m)).getD (s % m) [] else [] := by
  split_ifs with h
  · have := mkC_layerAt D m f hf (s / m) (s % m) h (Nat.mod_lt s hm)
    rwa [Nat.div_add_mod] at this
  · apply mkC_layerAt_ge D m f hf
    by_contra hc
    push_neg at hc
    exact h ((Nat.div_lt_iff_lt_mul hm).mpr (by rw [mul_comm]; exact hc))

lemma measLabel_some (g : Gate V) (l : ℕ) : g.measLabel? = some l ↔ ∃ q, g = Gate.meas q l := by
  cases g <;> simp [Gate.measLabel?]

lemma mem_flatten_getD (layers : List (List (Gate V))) (g : Gate V) :
    g ∈ layers.flatten ↔ ∃ t, g ∈ layers.getD t [] := by
  rw [List.mem_flatten]
  constructor
  · rintro ⟨L, hL, hg⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hL
    exact ⟨t, by rw [List.getD_eq_getElem _ _ ht]; exact hg⟩
  · rintro ⟨t, ht⟩
    by_cases h : t < layers.length
    · rw [List.getD_eq_getElem _ _ h] at ht
      exact ⟨_, List.getElem_mem h, ht⟩
    · rw [List.getD_eq_default _ _ (by omega)] at ht
      simp at ht

lemma mem_take_flatten_getD (layers : List (List (Gate V))) (g : Gate V) (t : ℕ) :
    g ∈ (layers.take t).flatten ↔ ∃ s, s < t ∧ g ∈ layers.getD s [] := by
  rw [mem_flatten_getD]
  constructor
  · rintro ⟨s, hs⟩
    by_cases h : s < (layers.take t).length
    · rw [List.getD_eq_getElem _ _ h, List.getElem_take] at hs
      simp only [List.length_take] at h
      refine ⟨s, by omega, ?_⟩
      rw [List.getD_eq_getElem _ _ (by omega)]; exact hs
    · rw [List.getD_eq_default _ _ (by omega)] at hs
      simp at hs
  · rintro ⟨s, hst, hs⟩
    refine ⟨s, ?_⟩
    by_cases h : s < layers.length
    · rw [List.getD_eq_getElem _ _ h] at hs
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_take]
      exact hs
    · rw [List.getD_eq_default _ _ (by omega)] at hs
      simp at hs

lemma mem_measLabels (C : Circuit V) (l : ℕ) :
    l ∈ C.measLabels ↔ ∃ t q, Gate.meas q l ∈ C.layerAt t := by
  simp only [Circuit.measLabels, Circuit.measLabelList, List.mem_toFinset, List.mem_filterMap,
    measLabel_some]
  constructor
  · rintro ⟨g, hg, q, rfl⟩
    obtain ⟨t, ht⟩ := (mem_flatten_getD _ _).mp hg
    exact ⟨t, q, ht⟩
  · rintro ⟨t, q, h⟩
    exact ⟨_, (mem_flatten_getD _ _).mpr ⟨t, h⟩, q, rfl⟩

lemma mem_labelsBefore (C : Circuit V) (t l : ℕ) :
    l ∈ C.labelsBefore t ↔ ∃ s q, s < t ∧ Gate.meas q l ∈ C.layerAt s := by
  simp only [Circuit.labelsBefore, List.mem_toFinset, List.mem_filterMap, measLabel_some]
  constructor
  · rintro ⟨g, hg, q, rfl⟩
    obtain ⟨s, hs, h⟩ := (mem_take_flatten_getD _ _ _).mp hg
    exact ⟨s, q, hs, h⟩
  · rintro ⟨s, q, hs, h⟩
    exact ⟨_, (mem_take_flatten_getD _ _ _).mpr ⟨s, hs, h⟩, q, rfl⟩


lemma layers_eq' (C : Circuit V) : C.layers = (List.range C.depth).map C.layerAt := by
  apply List.ext_getElem
  · simp [Circuit.depth]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, Circuit.layerAt]
    rw [List.getD_eq_getElem _ _ h1]

/-! pieces of a split layer -/

noncomputable def piece (b : Gate V → Bool) (h : Gate V) : List (Gate V) := if b h then [h] else idles h

lemma pPart_eq (L : List (Gate V)) : pPart L = L.flatMap (piece pmiB) := by
  unfold pPart piece; rfl

lemma uPart_eq (L : List (Gate V)) : uPart L = L.flatMap (piece (fun h => !pmiB h)) := by
  unfold uPart piece
  congr 1; funext h
  cases hb : pmiB h <;> simp [hb]

lemma colPart_eq {k : ℕ} (col : Gate V → Fin k) (L : List (Gate V)) (α : Fin k) :
    colPart col L α = L.flatMap (piece (fun h => !pmiB h && decide (col h = α))) := by
  unfold colPart piece
  congr 1; funext h
  cases hb : pmiB h <;> by_cases hc : col h = α <;> simp [hb, hc]

lemma mem_idles (g h : Gate V) : g ∈ idles h ↔ ∃ q ∈ h.support, g = Gate.idle q := by
  unfold idles
  simp only [List.mem_map, Finset.mem_toList]
  constructor
  · rintro ⟨q, hq, rfl⟩; exact ⟨q, hq, rfl⟩
  · rintro ⟨q, hq, rfl⟩; exact ⟨q, hq, rfl⟩

lemma piece_sub (b : Gate V → Bool) (h g : Gate V) (hg : g ∈ piece b h) : g.support ⊆ h.support := by
  unfold piece at hg
  split_ifs at hg
  · rw [List.mem_singleton] at hg; subst hg; exact le_rfl
  · obtain ⟨q, hq, rfl⟩ := (mem_idles g h).mp hg
    intro x hx
    simp only [Gate.support, Finset.mem_singleton] at hx
    rw [hx]; exact hq

lemma piece_pw (b : Gate V → Bool) (h : Gate V) :
    (piece b h).Pairwise (fun g g' => Disjoint g.support g'.support) := by
  unfold piece
  split_ifs
  · exact List.pairwise_singleton _ _
  · unfold idles
    rw [List.pairwise_map]
    refine List.Pairwise.imp ?_ h.support.nodup_toList
    intro a c hac
    simp [Gate.support, hac]

lemma piece_cover (b : Gate V → Bool) (h : Gate V) (v : V) (hv : v ∈ h.support) :
    ∃ g ∈ piece b h, v ∈ g.support := by
  unfold piece
  split_ifs
  · exact ⟨h, List.mem_singleton_self h, hv⟩
  · exact ⟨Gate.idle v, (mem_idles _ _).mpr ⟨v, hv, rfl⟩, by simp [Gate.support]⟩

lemma piece_partition (b : Gate V → Bool) (L : List (Gate V)) (hL : Circuit.IsPartitionLayer L) :
    Circuit.IsPartitionLayer (L.flatMap (piece b)) := by
  refine ⟨?_, ?_⟩
  · rw [List.pairwise_flatMap]
    refine ⟨fun h _ => piece_pw b h, ?_⟩
    refine List.Pairwise.imp ?_ hL.1
    intro a c hac x hx y hy
    exact Finset.disjoint_of_subset_left (piece_sub b a x hx)
      (Finset.disjoint_of_subset_right (piece_sub b c y hy) hac)
  · intro v
    obtain ⟨h, hh, hv⟩ := hL.2 v
    obtain ⟨g, hg, hvg⟩ := piece_cover b h v hv
    exact ⟨g, List.mem_flatMap.mpr ⟨h, hh, hg⟩, hvg⟩

lemma idleLayer_partition : Circuit.IsPartitionLayer (idleLayer V) := by
  refine ⟨?_, ?_⟩
  · unfold idleLayer
    rw [List.pairwise_map]
    refine List.Pairwise.imp ?_ (Finset.univ : Finset V).nodup_toList
    intro a c hac
    simp [Gate.support, hac]
  · intro v
    exact ⟨Gate.idle v, by simp [idleLayer], by simp [Gate.support]⟩

lemma mem_idleLayer (g : Gate V) : g ∈ idleLayer V ↔ ∃ q, g = Gate.idle q := by
  unfold idleLayer
  simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨q, rfl⟩; exact ⟨q, rfl⟩
  · rintro ⟨q, rfl⟩; exact ⟨q, rfl⟩

lemma mem_piece (b : Gate V → Bool) (h g : Gate V) :
    g ∈ piece b h ↔ (b h = true ∧ g = h) ∨ (b h = false ∧ ∃ q ∈ h.support, g = Gate.idle q) := by
  unfold piece
  cases hb : b h
  · simp [mem_idles]
  · simp

lemma gateWF_transfer (C C' : Circuit V) (t s : ℕ) (g : Gate V) (hg : C.gateWF t g)
    (hl : ∀ l ∈ C.labelsBefore t, l ∈ C'.labelsBefore s) : C'.gateWF s g := by
  cases g with
  | ctrl S U =>
    refine ⟨hg.1, fun x y hxy => hg.2 x y (fun l hl' => hxy l (hl l hl'))⟩
  | _ => exact hg

lemma piece_filterMap (b : Gate V → Bool) (L : List (Gate V)) :
    (L.flatMap (piece b)).filterMap Gate.measLabel? =
      L.filterMap (fun h => if b h then h.measLabel? else none) := by
  induction L with
  | nil => rfl
  | cons h L ih =>
    rw [List.flatMap_cons, List.filterMap_append, ih]
    unfold piece
    cases hb : b h
    · simp only [Bool.false_eq_true, if_false]
      have : List.filterMap Gate.measLabel? (idles h) = [] := by
        rw [List.filterMap_eq_nil_iff]
        intro a ha
        obtain ⟨q, _, rfl⟩ := (mem_idles a h).mp ha
        rfl
      rw [this, List.nil_append]
      simp [List.filterMap_cons, hb]
    · simp only [if_true, List.filterMap_cons, hb]
      cases h.measLabel? <;> rfl

/-! edge colouring and gate colours -/

lemma exists_colouring (G : SimpleGraph V) :
    ∃ c : G.edgeSet → Fin (max (edgeChromaticNumber G) 1), IsEdgeColoring G c := by
  classical
  obtain ⟨cc⟩ := SimpleGraph.colorable_chromaticNumber_of_fintype G.lineGraph
  refine ⟨fun e => Fin.castLE (le_max_left _ _) (cc e), ?_⟩
  intro e f hef hv
  intro heq
  have hadj : G.lineGraph.Adj e f := by
    obtain ⟨v, hve, hvf⟩ := hv
    refine ⟨hef, v, ?_, ?_⟩ <;> assumption
  exact cc.valid hadj (Fin.castLE_injective _ heq)

open Classical in
noncomputable def col (G : SimpleGraph V) {k : ℕ} (hk : 0 < k) (c : G.edgeSet → Fin k) :
    Gate V → Fin k
  | Gate.u2 q1 q2 _ => if h : G.Adj q1 q2 then c ⟨s(q1, q2), (SimpleGraph.mem_edgeSet G).mpr h⟩
      else ⟨0, hk⟩
  | Gate.ctrl S _ => if h : ∃ a b, S = {a, b} ∧ G.Adj a b then
      c ⟨s(h.choose, h.choose_spec.choose),
        (SimpleGraph.mem_edgeSet G).mpr h.choose_spec.choose_spec.2⟩ else ⟨0, hk⟩
  | _ => ⟨0, hk⟩

lemma colourClass_adj (G : SimpleGraph V) {k : ℕ} (c : G.edgeSet → Fin k) (α : Fin k) (a b : V)
    (hab : G.Adj a b) (hc : c ⟨s(a, b), (SimpleGraph.mem_edgeSet G).mpr hab⟩ = α) :
    (colourClass G c α).Adj a b := by
  unfold colourClass
  rw [SimpleGraph.fromEdgeSet_adj]
  exact ⟨⟨(SimpleGraph.mem_edgeSet G).mpr hab, hc⟩, G.ne_of_adj hab⟩

lemma col_local (G : SimpleGraph V) {k : ℕ} (hk : 0 < k) (c : G.edgeSet → Fin k) (g : Gate V)
    (hloc : g.IsLocalGate G id) : g.IsLocalGate (colourClass G c (col G hk c g)) id := by
  classical
  cases g with
  | u2 q1 q2 U =>
    have hadj : G.Adj q1 q2 := hloc
    show (colourClass G c (col G hk c (Gate.u2 q1 q2 U))).Adj q1 q2
    apply colourClass_adj G c _ q1 q2 hadj
    simp only [col, dif_pos hadj]
  | ctrl S U =>
    rcases hloc with ⟨hcard, hadj⟩ | ht
    · left
      refine ⟨hcard, ?_⟩
      intro a ha b hb hab
      have hS : S = {a, b} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · rw [Finset.card_pair hab]; exact hcard
      have hex : ∃ a b, S = {a, b} ∧ G.Adj a b := ⟨a, b, hS, hadj a ha b hb hab⟩
      have hspec := hex.choose_spec.choose_spec
      set a' := hex.choose
      set b' := hex.choose_spec.choose
      have hcol : col G hk c (Gate.ctrl S U) =
          c ⟨s(a', b'), (SimpleGraph.mem_edgeSet G).mpr hspec.2⟩ := by
        simp only [col, dif_pos hex]
        rfl
      rw [hcol]
      have hsym : s(a, b) = s(a', b') := by
        have h1 : ({a, b} : Finset V) = {a', b'} := by rw [← hS, hspec.1]
        have ha' : a ∈ ({a', b'} : Finset V) := by rw [← h1]; simp
        have hb' : b ∈ ({a', b'} : Finset V) := by rw [← h1]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
        rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
        · exact absurd rfl hab
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl hab
      have hadj' : G.Adj a b := hadj a ha b hb hab
      apply colourClass_adj G c _ a b hadj'
      congr 1
      exact Subtype.ext hsym
    · right; exact ht
  | _ => trivial

/-! well-formedness of block circuits -/

lemma measLabel_none_of_not_pmi (h : Gate V) (hb : pmiB h = false) : h.measLabel? = none := by
  cases h <;> simp_all [pmiB, Gate.measLabel?]

lemma lab_pPart (L : List (Gate V)) : (pPart L).filterMap Gate.measLabel? = L.filterMap Gate.measLabel? := by
  rw [pPart_eq, piece_filterMap]
  congr 1
  funext h
  cases hb : pmiB h
  · simp [measLabel_none_of_not_pmi h hb]
  · simp

lemma lab_uPart (L : List (Gate V)) : (uPart L).filterMap Gate.measLabel? = [] := by
  rw [uPart_eq, piece_filterMap, List.filterMap_eq_nil_iff]
  intro h _
  cases hb : pmiB h
  · simp [measLabel_none_of_not_pmi h hb]
  · simp [hb]

lemma lab_colPart {k : ℕ} (col : Gate V → Fin k) (L : List (Gate V)) (α : Fin k) :
    (colPart col L α).filterMap Gate.measLabel? = [] := by
  rw [colPart_eq, piece_filterMap, List.filterMap_eq_nil_iff]
  intro h _
  cases hb : pmiB h
  · simp [measLabel_none_of_not_pmi h hb]
  · simp [hb]

lemma lab_idle : (idleLayer V).filterMap Gate.measLabel? = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro g hg
  obtain ⟨q, rfl⟩ := (mem_idleLayer g).mp hg
  rfl

lemma flatten_flatMap' {α : Type*} (l : List ℕ) (f : ℕ → List (List α)) :
    (l.flatMap f).flatten = l.flatMap (fun t => (f t).flatten) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.flatten_append, ih]

lemma filterMap_flatMap' {α β : Type*} (l : List ℕ) (F : ℕ → List α) (g : α → Option β) :
    (l.flatMap F).filterMap g = l.flatMap (fun t => (F t).filterMap g) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.filterMap_append, ih]

def Derived (C : Circuit V) (t : ℕ) (L' : List (Gate V)) : Prop :=
  L' = C.layerAt t ∨ L' = idleLayer V ∨ ∃ b : Gate V → Bool, L' = (C.layerAt t).flatMap (piece b)

lemma mkC_measLabelList (C : Circuit V) (f : ℕ → List (List (Gate V)))
    (hlab : ∀ t < C.depth, ((f t).flatten).filterMap Gate.measLabel? =
      (C.layerAt t).filterMap Gate.measLabel?) :
    (mkC C.depth f).measLabelList = C.measLabelList := by
  simp only [Circuit.measLabelList, mkC]
  rw [flatten_flatMap', filterMap_flatMap']
  conv_rhs => rw [layers_eq' C]
  rw [← List.flatMap_def, filterMap_flatMap']
  apply List.flatMap_congr
  intro t ht
  exact hlab t (List.mem_range.mp ht)

theorem mkC_wf (C : Circuit V) (hC : C.WellFormed) (m : ℕ) (hm : 0 < m)
    (f : ℕ → List (List (Gate V))) (hf : ∀ t, (f t).length = m)
    (hder : ∀ t < C.depth, ∀ L' ∈ f t, Derived C t L')
    (hfirst : ∀ t < C.depth, ∀ q l, Gate.meas q l ∈ C.layerAt t → Gate.meas q l ∈ (f t).getD 0 [])
    (hlab : ∀ t < C.depth, ((f t).flatten).filterMap Gate.measLabel? =
      (C.layerAt t).filterMap Gate.measLabel?) :
    (mkC C.depth f).WellFormed := by
  refine ⟨?_, ?_⟩
  · intro s hs
    rw [mkC_depth C.depth m f hf] at hs
    have ht : s / m < C.depth := by
      rw [Nat.div_lt_iff_lt_mul hm]; rw [mul_comm]; exact hs
    have hi : s % m < m := Nat.mod_lt s hm
    rw [mkC_layerAt' C.depth m hm f hf s, if_pos ht]
    have hmem : (f (s / m)).getD (s % m) [] ∈ f (s / m) := by
      rw [List.getD_eq_getElem _ _ (by rw [hf]; exact hi)]
      exact List.getElem_mem _
    have hCt := hC.1 (s / m) ht
    have hlabels : ∀ l ∈ C.labelsBefore (s / m), l ∈ (mkC C.depth f).labelsBefore s := by
      intro l hl
      obtain ⟨s', q, hs', hq⟩ := (mem_labelsBefore C (s / m) l).mp hl
      rw [mem_labelsBefore]
      refine ⟨m * s', q, ?_, ?_⟩
      · have h1 : m * (s' + 1) ≤ m * (s / m) := Nat.mul_le_mul_left m hs'
        have h2 : m * (s / m) ≤ s := Nat.mul_div_le s m
        nlinarith
      · have := mkC_layerAt C.depth m f hf s' 0 (by omega) hm
        rw [Nat.add_zero] at this
        rw [this]
        exact hfirst s' (by omega) q l hq
    rcases hder (s / m) ht _ hmem with h | h | ⟨b, h⟩
    · rw [h]
      exact ⟨hCt.1, fun g hg => gateWF_transfer C _ (s / m) s g (hCt.2 g hg) hlabels⟩
    · rw [h]
      refine ⟨idleLayer_partition, fun g hg => ?_⟩
      obtain ⟨q, rfl⟩ := (mem_idleLayer g).mp hg
      trivial
    · rw [h]
      refine ⟨piece_partition b _ hCt.1, fun g hg => ?_⟩
      obtain ⟨g0, hg0, hgp⟩ := List.mem_flatMap.mp hg
      rcases (mem_piece b g0 g).mp hgp with ⟨_, rfl⟩ | ⟨_, q, _, rfl⟩
      · exact gateWF_transfer C _ (s / m) s g (hCt.2 g hg0) hlabels
      · trivial
  · rw [mkC_measLabelList C f hlab]; exact hC.2

/-! the five circuits -/

section Spec
variable (C : Circuit V) (k : ℕ) (col : Gate V → Fin k)

noncomputable def b1 (t : ℕ) : List (List (Gate V)) := [C.layerAt t, idleLayer V]
noncomputable def b2 (t : ℕ) : List (List (Gate V)) :=
  if t % 2 = 0 then [pPart (C.layerAt t), uPart (C.layerAt t)] else [C.layerAt t, idleLayer V]
noncomputable def b3 (t : ℕ) : List (List (Gate V)) := [pPart (C.layerAt t), uPart (C.layerAt t)]
noncomputable def b4 (t : ℕ) : List (List (Gate V)) :=
  [pPart (C.layerAt t), uPart (C.layerAt t)] ++ List.replicate (k - 1) (idleLayer V)
noncomputable def b5 (t : ℕ) : List (List (Gate V)) :=
  pPart (C.layerAt t) :: (List.finRange k).map (colPart col (C.layerAt t))

lemma b1_len (t : ℕ) : (b1 C t).length = 2 := rfl
lemma b2_len (t : ℕ) : (b2 C t).length = 2 := by unfold b2; split_ifs <;> rfl
lemma b3_len (t : ℕ) : (b3 C t).length = 2 := rfl
lemma b4_len (hk : 1 ≤ k) (t : ℕ) : (b4 C k t).length = k + 1 := by
  simp [b4]; omega
lemma b5_len (t : ℕ) : (b5 C k col t).length = k + 1 := by simp [b5]

lemma meas_mem_pPart (L : List (Gate V)) (q : V) (l : ℕ) (h : Gate.meas q l ∈ L) :
    Gate.meas q l ∈ pPart L := by
  rw [pPart_eq]
  exact List.mem_flatMap.mpr ⟨_, h, (mem_piece _ _ _).mpr (Or.inl ⟨rfl, rfl⟩)⟩

lemma der_pPart (t : ℕ) : Derived C t (pPart (C.layerAt t)) := Or.inr (Or.inr ⟨_, pPart_eq _⟩)
lemma der_uPart (t : ℕ) : Derived C t (uPart (C.layerAt t)) := Or.inr (Or.inr ⟨_, uPart_eq _⟩)
lemma der_colPart (t : ℕ) (α : Fin k) : Derived C t (colPart col (C.layerAt t) α) :=
  Or.inr (Or.inr ⟨_, colPart_eq _ _ _⟩)

variable (hC : C.WellFormed)
include hC

lemma wf1 : (mkC C.depth (b1 C)).WellFormed := by
  apply mkC_wf C hC 2 (by norm_num) _ (b1_len C)
  · intro t _ L' hL'
    simp only [b1, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hL'
    rcases hL' with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · intro t _ q l h; simpa [b1] using h
  · intro t _; simp [b1, List.filterMap_append, lab_idle]

lemma wf2 : (mkC C.depth (b2 C)).WellFormed := by
  apply mkC_wf C hC 2 (by norm_num) _ (b2_len C)
  · intro t _ L' hL'
    unfold b2 at hL'
    split_ifs at hL'
    · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hL'
      rcases hL' with rfl | rfl
      · exact der_pPart C t
      · exact der_uPart C t
    · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hL'
      rcases hL' with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  · intro t _ q l h
    unfold b2
    split_ifs
    · exact meas_mem_pPart _ q l h
    · simpa using h
  · intro t _
    unfold b2
    split_ifs
    · simp [List.filterMap_append, lab_pPart, lab_uPart]
    · simp [List.filterMap_append, lab_idle]

lemma wf3 : (mkC C.depth (b3 C)).WellFormed := by
  apply mkC_wf C hC 2 (by norm_num) _ (b3_len C)
  · intro t _ L' hL'
    simp only [b3, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hL'
    rcases hL' with rfl | rfl
    · exact der_pPart C t
    · exact der_uPart C t
  · intro t _ q l h; exact meas_mem_pPart _ q l h
  · intro t _; simp [b3, List.filterMap_append, lab_pPart, lab_uPart]

lemma wf4 (hk : 1 ≤ k) : (mkC C.depth (b4 C k)).WellFormed := by
  apply mkC_wf C hC (k + 1) (by omega) _ (b4_len C k hk)
  · intro t _ L' hL'
    simp only [b4, List.cons_append, List.mem_cons, List.mem_append, List.mem_singleton,
      List.mem_replicate] at hL'
    rcases hL' with rfl | rfl | h | ⟨_, rfl⟩
    · exact der_pPart C t
    · exact der_uPart C t
    · simp at h
    · exact Or.inr (Or.inl rfl)
  · intro t _ q l h; simp only [b4, List.cons_append, List.getD_cons_zero]; exact meas_mem_pPart _ q l h
  · intro t _
    simp only [b4, List.cons_append, List.flatten_cons, List.filterMap_append, lab_pPart, lab_uPart,
      List.nil_append]
    have : (List.replicate (k - 1) (idleLayer V)).flatten.filterMap Gate.measLabel? = [] := by
      induction (k - 1) with
      | zero => rfl
      | succ j ih => simp [List.replicate_succ, List.flatten_cons, List.filterMap_append, lab_idle, ih]
    rw [this, List.append_nil]

lemma wf5 (hk : 1 ≤ k) : (mkC C.depth (b5 C k col)).WellFormed := by
  apply mkC_wf C hC (k + 1) (by omega) _ (b5_len C k col)
  · intro t _ L' hL'
    simp only [b5, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hL'
    rcases hL' with rfl | ⟨α, rfl⟩
    · exact der_pPart C t
    · exact der_colPart C k col t α
  · intro t _ q l h; simp only [b5, List.getD_cons_zero]; exact meas_mem_pPart _ q l h
  · intro t _
    simp only [b5, List.flatten_cons, List.filterMap_append, lab_pPart]
    have : ((List.finRange k).map (colPart col (C.layerAt t))).flatten.filterMap Gate.measLabel? = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro g hg
      obtain ⟨L', hL', hg'⟩ := List.mem_flatten.mp hg
      obtain ⟨α, _, rfl⟩ := List.mem_map.mp hL'
      have := lab_colPart col (C.layerAt t) α
      rw [List.filterMap_eq_nil_iff] at this
      exact this g hg'
    rw [this, List.append_nil]

end Spec

/-! the depth-2 substitution -/

noncomputable def Om (L : List (Gate V)) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => ∃ h ∈ L, pmiB h = false ∧ v ∈ h.support)

lemma mem_Om (L : List (Gate V)) (v : V) : v ∈ Om L ↔ ∃ h ∈ L, pmiB h = false ∧ v ∈ h.support := by
  unfold Om; simp

lemma pmi_support_nonempty (h : Gate V) (hb : pmiB h = true) : h.support.Nonempty := by
  cases h <;> simp_all [pmiB, Gate.support]

lemma up_pmi (h : Gate V) (hb : pmiB h = true) (x : Record) : Gate.unitaryPart x h = 1 := by
  cases h <;> simp_all [pmiB, Gate.unitaryPart]

section Sub2
variable (L : List (Gate V)) (hL : Circuit.IsPartitionLayer L)
include hL

lemma sub_nonpmi (h : Gate V) (hh : h ∈ L) (hb : pmiB h = false) : h.support ⊆ Om L := by
  intro v hv; exact (mem_Om L v).mpr ⟨h, hh, hb, hv⟩

lemma disj_pmi (h : Gate V) (hh : h ∈ L) (hb : pmiB h = true) : Disjoint h.support (Om L) := by
  rw [Finset.disjoint_left]
  intro v hv hvO
  obtain ⟨h', hh', hb', hv'⟩ := (mem_Om L v).mp hvO
  have hne : h ≠ h' := by intro e; rw [e] at hb; rw [hb] at hb'; exact Bool.noConfusion hb'
  exact Finset.disjoint_left.mp (pw_disj L hL.1 h hh h' hh' hne) hv hv'

lemma not_sub_pmi (h : Gate V) (hh : h ∈ L) (hb : pmiB h = true) : ¬ h.support ⊆ Om L := by
  intro hs
  obtain ⟨v, hv⟩ := pmi_support_nonempty h hb
  exact Finset.disjoint_left.mp (disj_pmi L hL h hh hb) hv (hs hv)

lemma idle_dich (q : V) (Ω : Finset V) :
    (Gate.idle q : Gate V).support ⊆ Ω ∨ Disjoint (Gate.idle q : Gate V).support Ω := by
  by_cases hq : q ∈ Ω
  · left; simp [Gate.support, hq]
  · right; simp [Gate.support, hq]

lemma dich_L (g : Gate V) (hg : g ∈ L) : g.support ⊆ Om L ∨ Disjoint g.support (Om L) := by
  cases hb : pmiB g
  · exact Or.inl (sub_nonpmi L hL g hg hb)
  · exact Or.inr (disj_pmi L hL g hg hb)

lemma unit_L (g : Gate V) (hg : g ∈ L) (hs : g.support ⊆ Om L) : g.IsUnitaryGate := by
  cases hb : pmiB g
  · exact not_pmi_unitary g hb
  · exact absurd hs (not_sub_pmi L hL g hg hb)

lemma dich_piece (b : Gate V → Bool) (g : Gate V) (hg : g ∈ L.flatMap (piece b)) :
    g.support ⊆ Om L ∨ Disjoint g.support (Om L) := by
  obtain ⟨h, hh, hgp⟩ := List.mem_flatMap.mp hg
  rcases (mem_piece b h g).mp hgp with ⟨_, rfl⟩ | ⟨_, q, _, rfl⟩
  · exact dich_L L hL g hh
  · exact idle_dich L hL q _

lemma unit_piece (b : Gate V → Bool) (g : Gate V) (hg : g ∈ L.flatMap (piece b))
    (hs : g.support ⊆ Om L) : g.IsUnitaryGate := by
  obtain ⟨h, hh, hgp⟩ := List.mem_flatMap.mp hg
  rcases (mem_piece b h g).mp hgp with ⟨_, rfl⟩ | ⟨_, q, _, rfl⟩
  · exact unit_L L hL g hh hs
  · trivial

end Sub2

lemma prod_filter_map (l : List (Gate V)) (p : Gate V → Bool) (f : Gate V → Op V) :
    ((l.filter p).map f).prod = (l.map (fun g => if p g then f g else 1)).prod := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : p a
    · simp [List.filter_cons, h, ih]
    · simp [List.filter_cons, h, ih]

lemma find_eq (l : List (Gate V)) (v : V) (g0 : Gate V) (hu : ∀ g ∈ l, v ∈ g.support → g = g0)
    (h0 : g0 ∈ l) (hv : v ∈ g0.support) :
    l.find? (fun g => decide (v ∈ g.support)) = some g0 := by
  induction l with
  | nil => simp at h0
  | cons a l ih =>
    by_cases ha : v ∈ a.support
    · have := hu a List.mem_cons_self ha
      subst this
      simp [List.find?_cons, ha]
    · simp only [List.find?_cons, ha, decide_false]
      have h0' : g0 ∈ l := by
        rcases List.mem_cons.mp h0 with rfl | h
        · exact absurd hv ha
        · exact h
      exact ih (fun g hg => hu g (List.mem_cons_of_mem _ hg)) h0'

lemma gate_find_block (L : List (Gate V)) (hL : Circuit.IsPartitionLayer L) (v : V) (hv : v ∉ Om L) :
    (pPart L).find? (fun g => decide (v ∈ g.support)) = L.find? (fun g => decide (v ∈ g.support)) ∧
    (uPart L).find? (fun g => decide (v ∈ g.support)) =
      (idleLayer V).find? (fun g => decide (v ∈ g.support)) := by
  obtain ⟨g0, hg0, hvg0⟩ := hL.2 v
  have hb0 : pmiB g0 = true := by
    cases hb : pmiB g0
    · exact absurd ((mem_Om L v).mpr ⟨g0, hg0, hb, hvg0⟩) hv
    · rfl
  have huL : ∀ g ∈ L, v ∈ g.support → g = g0 := by
    intro g hg hvg
    by_contra hne
    exact Finset.disjoint_left.mp (pw_disj L hL.1 g hg g0 hg0 hne) hvg hvg0
  constructor
  · rw [find_eq L v g0 huL hg0 hvg0, pPart_eq]
    apply find_eq _ v g0
    · intro g hg hvg
      obtain ⟨h, hh, hgp⟩ := List.mem_flatMap.mp hg
      rcases (mem_piece _ h g).mp hgp with ⟨_, rfl⟩ | ⟨hb, q, hq, rfl⟩
      · exact huL g hh hvg
      · simp only [Gate.support, Finset.mem_singleton] at hvg
        subst hvg
        exact absurd ((mem_Om L v).mpr ⟨h, hh, hb, hq⟩) hv
    · exact List.mem_flatMap.mpr ⟨g0, hg0, (mem_piece _ _ _).mpr (Or.inl ⟨hb0, rfl⟩)⟩
    · exact hvg0
  · have hidle : (idleLayer V).find? (fun g => decide (v ∈ g.support)) = some (Gate.idle v) := by
      apply find_eq _ v
      · intro g hg hvg
        obtain ⟨q, rfl⟩ := (mem_idleLayer g).mp hg
        simp only [Gate.support, Finset.mem_singleton] at hvg
        rw [hvg]
      · exact (mem_idleLayer _).mpr ⟨v, rfl⟩
      · simp [Gate.support]
    rw [hidle, uPart_eq]
    apply find_eq _ v
    · intro g hg hvg
      obtain ⟨h, hh, hgp⟩ := List.mem_flatMap.mp hg
      rcases (mem_piece _ h g).mp hgp with ⟨hb, rfl⟩ | ⟨_, q, hq, rfl⟩
      · simp only [Bool.not_eq_true'] at hb
        exact absurd ((mem_Om L v).mpr ⟨g, hh, hb, hvg⟩) hv
      · simp only [Gate.support, Finset.mem_singleton] at hvg
        rw [hvg]
    · refine List.mem_flatMap.mpr ⟨g0, hg0, (mem_piece _ _ _).mpr (Or.inr ⟨by simp [hb0], v, hvg0, rfl⟩)⟩
    · simp [Gate.support]

lemma region2 (A : Circuit V) (R : Rect V) (hΔ : R.Δ = 2) (x : Record) :
    regionOp A R x =
      (((A.layerAt (R.t + 1)).map (fun g => if decide (g.support ⊆ R.Ω) then Gate.unitaryPart x g else 1)).prod) *
      (((A.layerAt R.t).map (fun g => if decide (g.support ⊆ R.Ω) then Gate.unitaryPart x g else 1)).prod) := by
  unfold regionOp
  rw [hΔ]
  simp [List.range_succ, prod_filter_map]

lemma prod_idle_one (Ω : Finset V) (x : Record) :
    ((idleLayer V).map (fun g => if decide (g.support ⊆ Ω) then Gate.unitaryPart x g else 1)).prod = 1 := by
  apply List.prod_eq_one
  intro a ha
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
  obtain ⟨q, rfl⟩ := (mem_idleLayer g).mp hg
  split_ifs <;> rfl

lemma prod_pPart_one (L : List (Gate V)) (Ω : Finset V) (x : Record) :
    ((pPart L).map (fun g => if decide (g.support ⊆ Ω) then Gate.unitaryPart x g else 1)).prod = 1 := by
  unfold pPart
  rw [prod_flatMap]
  apply List.prod_eq_one
  intro a ha
  obtain ⟨h, _, rfl⟩ := List.mem_map.mp ha
  split_ifs with hb
  · rw [single_prod]; split_ifs
    · exact up_pmi h hb x
    · rfl
  · apply List.prod_eq_one
    intro b hb'
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hb'
    obtain ⟨q, _, rfl⟩ := (mem_idles g h).mp hg
    split_ifs <;> rfl

lemma prod_uPart_eq (L : List (Gate V)) (Ω : Finset V) (x : Record) :
    ((uPart L).map (fun g => if decide (g.support ⊆ Ω) then Gate.unitaryPart x g else 1)).prod =
      (L.map (fun g => if decide (g.support ⊆ Ω) then Gate.unitaryPart x g else 1)).prod := by
  unfold uPart
  rw [prod_flatMap]
  congr 1
  apply List.map_congr_left
  intro h _
  by_cases hb : pmiB h = true
  · rw [if_pos hb]
    have e1 : (if decide (h.support ⊆ Ω) = true then Gate.unitaryPart x h else 1) = 1 := by
      split_ifs <;> simp [up_pmi h hb x]
    rw [e1]
    apply List.prod_eq_one
    intro b hb'
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hb'
    obtain ⟨q, _, rfl⟩ := (mem_idles g h).mp hg
    split_ifs <;> rfl
  · rw [if_neg hb]
    exact single_prod h _

theorem sub2 (C : Circuit V) (hC : C.WellFormed) (chg : ℕ → Prop) [DecidablePred chg]
    (fA fB : ℕ → List (List (Gate V))) (hA : ∀ t, (fA t).length = 2) (hB : ∀ t, (fB t).length = 2)
    (hch : ∀ t, chg t → fA t = [C.layerAt t, idleLayer V] ∧
      fB t = [pPart (C.layerAt t), uPart (C.layerAt t)])
    (hun : ∀ t, ¬ chg t → fA t = fB t)
    (hsep : ∀ t t', chg t → chg t' → t ≠ t' → t + 2 ≤ t' ∨ t' + 2 ≤ t) :
    IsSubstitutionMove 2 (mkC C.depth fA) (mkC C.depth fB) := by
  classical
  set D := C.depth with hD
  set T : List ℕ := (List.range D).filter (fun t => decide (chg t)) with hT
  have hTnd : T.Nodup := List.Nodup.filter _ List.nodup_range
  have hTmem : ∀ t, t ∈ T ↔ t < D ∧ chg t := by
    intro t; simp [hT]
  let R : Fin T.length → Rect V := fun j => ⟨Om (C.layerAt T[j]), 2 * T[j], 2⟩
  have hjD : ∀ j : Fin T.length, T[j] < D ∧ chg T[j] := fun j => (hTmem _).mp (List.getElem_mem _)
  have lA0 : ∀ t, t < D → (mkC D fA).layerAt (2 * t) = (fA t).getD 0 [] := by
    intro t ht; have := mkC_layerAt D 2 fA hA t 0 ht (by norm_num); simpa using this
  have lA1 : ∀ t, t < D → (mkC D fA).layerAt (2 * t + 1) = (fA t).getD 1 [] :=
    fun t ht => mkC_layerAt D 2 fA hA t 1 ht (by norm_num)
  have lB0 : ∀ t, t < D → (mkC D fB).layerAt (2 * t) = (fB t).getD 0 [] := by
    intro t ht; have := mkC_layerAt D 2 fB hB t 0 ht (by norm_num); simpa using this
  have lB1 : ∀ t, t < D → (mkC D fB).layerAt (2 * t + 1) = (fB t).getD 1 [] :=
    fun t ht => mkC_layerAt D 2 fB hB t 1 ht (by norm_num)
  refine ⟨by rw [mkC_depth D 2 fA hA, mkC_depth D 2 fB hB], T.length, R, ?_, ?_, ?_, ?_⟩
  · intro i j hij s v ⟨hi, hj⟩
    have hne : T[i] ≠ T[j] := by
      intro h
      exact hij (Fin.ext ((List.Nodup.getElem_inj_iff hTnd).mp h))
    have := hsep T[i] T[j] (hjD i).2 (hjD j).2 hne
    simp only [Rect.Mem, R] at hi hj
    omega
  · intro j
    obtain ⟨htD, hct⟩ := hjD j
    obtain ⟨eA, eB⟩ := hch _ hct
    have hLp := (hC.1 T[j] htD).1
    have hs2 : ∀ s, 2 * T[j] ≤ s → s < 2 * T[j] + 2 → s = 2 * T[j] ∨ s = 2 * T[j] + 1 := by
      intro s h1 h2; omega
    refine ⟨⟨⟨(by show (1:ℕ) ≤ 2; norm_num), ?_, ?_⟩, ?_⟩, ⟨⟨(by show (1:ℕ) ≤ 2; norm_num), ?_, ?_⟩, ?_⟩,
      (by show (2:ℕ) ≤ 2; norm_num)⟩
    · show 2 * T[j] + 2 ≤ (mkC D fA).depth
      rw [mkC_depth D 2 fA hA]; omega
    · intro s h1 h2 g hg
      rcases hs2 s h1 h2 with rfl | rfl
      · rw [lA0 _ htD, eA] at hg
        exact dich_L _ hLp g hg
      · rw [lA1 _ htD, eA] at hg
        obtain ⟨q, rfl⟩ := (mem_idleLayer g).mp hg
        exact idle_dich _ hLp q _
    · intro s h1 h2 g hg hsub
      rcases hs2 s h1 h2 with rfl | rfl
      · rw [lA0 _ htD, eA] at hg
        exact unit_L _ hLp g hg hsub
      · rw [lA1 _ htD, eA] at hg
        obtain ⟨q, rfl⟩ := (mem_idleLayer g).mp hg
        trivial
    · show 2 * T[j] + 2 ≤ (mkC D fB).depth
      rw [mkC_depth D 2 fB hB]; omega
    · intro s h1 h2 g hg
      rcases hs2 s h1 h2 with rfl | rfl
      · rw [lB0 _ htD, eB] at hg
        simp only [List.getD_cons_zero] at hg
        rw [pPart_eq] at hg
        exact dich_piece _ hLp _ g hg
      · rw [lB1 _ htD, eB] at hg
        simp only [List.getD_cons_succ, List.getD_cons_zero] at hg
        rw [uPart_eq] at hg
        exact dich_piece _ hLp _ g hg
    · intro s h1 h2 g hg hsub
      rcases hs2 s h1 h2 with rfl | rfl
      · rw [lB0 _ htD, eB] at hg
        simp only [List.getD_cons_zero] at hg
        rw [pPart_eq] at hg
        exact unit_piece _ hLp _ g hg hsub
      · rw [lB1 _ htD, eB] at hg
        simp only [List.getD_cons_succ, List.getD_cons_zero] at hg
        rw [uPart_eq] at hg
        exact unit_piece _ hLp _ g hg hsub
  · intro j x ρ
    obtain ⟨htD, hct⟩ := hjD j
    obtain ⟨eA, eB⟩ := hch _ hct
    congr 1
    rw [region2 _ _ rfl, region2 _ _ rfl]
    show _ = _
    simp only [R]
    rw [lA0 _ htD, lA1 _ htD, lB0 _ htD, lB1 _ htD, eA, eB]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [prod_idle_one, prod_pPart_one, prod_uPart_eq, Matrix.one_mul, Matrix.mul_one]
  · intro s v hv
    simp only [Circuit.gateAt]
    by_cases hsD : s / 2 < D
    · set t := s / 2 with ht
      have hs : s = 2 * t + s % 2 := by omega
      by_cases hct : chg t
      · obtain ⟨j, hj⟩ : ∃ j : Fin T.length, T[j] = t := by
          obtain ⟨i, hi, hit⟩ := List.mem_iff_getElem.mp ((hTmem t).mpr ⟨hsD, hct⟩)
          exact ⟨⟨i, hi⟩, hit⟩
        have hvO : v ∉ Om (C.layerAt t) := by
          intro hvO
          apply hv j
          simp only [Rect.InOps, R, hj]
          refine ⟨by omega, by omega, hvO⟩
        obtain ⟨eA, eB⟩ := hch _ hct
        have hb := gate_find_block (C.layerAt t) (hC.1 t hsD).1 v hvO
        rcases Nat.mod_two_eq_zero_or_one s with h0 | h1
        · rw [show s = 2 * t by omega, lA0 _ hsD, lB0 _ hsD, eA, eB]
          simpa using hb.1
        · rw [show s = 2 * t + 1 by omega, lA1 _ hsD, lB1 _ hsD, eA, eB]
          simpa using hb.2
      · have e := hun t hct
        rw [mkC_layerAt' D 2 (by norm_num) fA hA, mkC_layerAt' D 2 (by norm_num) fB hB, if_pos hsD,
          if_pos hsD, e]
    · rw [mkC_layerAt' D 2 (by norm_num) fA hA, mkC_layerAt' D 2 (by norm_num) fB hB, if_neg hsD,
        if_neg hsD]

/-! the depth-k substitution -/

lemma b4_get (C : Circuit V) (k : ℕ) (t i : ℕ) (hi : i < k) :
    (b4 C k t).getD (1 + i) [] = if i = 0 then uPart (C.layerAt t) else idleLayer V := by
  unfold b4
  split_ifs with h
  · subst h; rfl
  · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    rw [show 1 + (i' + 1) = i' + 2 by omega]
    simp only [List.cons_append, List.getD_cons_succ]
    rw [List.getD_eq_getElem _ _ (by simp; omega)]
    simp

lemma b5_get (C : Circuit V) (k : ℕ) (col : Gate V → Fin k) (t i : ℕ) (hi : i < k) :
    (b5 C k col t).getD (1 + i) [] = colPart col (C.layerAt t) ⟨i, hi⟩ := by
  unfold b5
  rw [show 1 + i = i + 1 by omega, List.getD_cons_succ,
    List.getD_eq_getElem _ _ (by simp; exact hi)]
  simp

lemma prod_list_range_one (k : ℕ) (hk : 1 ≤ k) (F : ℕ → Op V) (hF : ∀ i, 1 ≤ i → i < k → F i = 1) :
    ((List.range k).map F).reverse.prod = F 0 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, List.reverse_cons, List.prod_append, List.prod_cons,
    List.prod_nil, Matrix.mul_one]
  rw [List.prod_eq_one, Matrix.one_mul]
  intro a ha
  rw [List.mem_reverse] at ha
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
  exact hF _ (by simp) (by simp at hi ⊢; omega)

theorem subk (C : Circuit V) (hC : C.WellFormed) (k : ℕ) (hk : 1 ≤ k) (col : Gate V → Fin k) :
    IsSubstitutionMove k (mkC C.depth (b4 C k)) (mkC C.depth (b5 C k col)) := by
  classical
  set D := C.depth with hD
  have hA := b4_len C k hk
  have hB := b5_len C k col
  let R : Fin D → Rect V := fun j => ⟨Finset.univ, (k + 1) * j + 1, k⟩
  have lA : ∀ t i, t < D → i < k → (mkC D (b4 C k)).layerAt ((k + 1) * t + 1 + i) =
      if i = 0 then uPart (C.layerAt t) else idleLayer V := by
    intro t i ht hi
    rw [Nat.add_assoc, mkC_layerAt D (k + 1) _ hA t (1 + i) ht (by omega), b4_get C k t i hi]
  have lB : ∀ t i (hi : i < k), t < D → (mkC D (b5 C k col)).layerAt ((k + 1) * t + 1 + i) =
      colPart col (C.layerAt t) ⟨i, hi⟩ := by
    intro t i hi ht
    rw [Nat.add_assoc, mkC_layerAt D (k + 1) _ hB t (1 + i) ht (by omega), b5_get C k col t i hi]
  refine ⟨by rw [mkC_depth D (k + 1) _ hA, mkC_depth D (k + 1) _ hB], D, R, ?_, ?_, ?_, ?_⟩
  · intro i j hij s v ⟨hi, hj⟩
    simp only [Rect.Mem, R] at hi hj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · have := Nat.mul_le_mul_left (k + 1) (show (i : ℕ) + 1 ≤ j by omega)
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
    · have := Nat.mul_le_mul_left (k + 1) (show (j : ℕ) + 1 ≤ i by omega)
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
  · intro j
    have hjD := j.2
    have hdep : (k + 1) * (j : ℕ) + 1 + k ≤ (k + 1) * D := by
      have := Nat.mul_le_mul_left (k + 1) (show (j : ℕ) + 1 ≤ D by omega)
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
    have hsplit : ∀ s, (k + 1) * (j : ℕ) + 1 ≤ s → s < (k + 1) * (j : ℕ) + 1 + k →
        ∃ i, i < k ∧ s = (k + 1) * (j : ℕ) + 1 + i := by
      intro s h1 h2; exact ⟨s - ((k + 1) * j + 1), by omega, by omega⟩
    refine ⟨⟨⟨hk, ?_, ?_⟩, ?_⟩, ⟨⟨hk, ?_, ?_⟩, ?_⟩, le_rfl⟩
    · show (k + 1) * (j : ℕ) + 1 + k ≤ (mkC D (b4 C k)).depth
      rw [mkC_depth D (k + 1) _ hA]; exact hdep
    · intro s _ _ g _; left; exact Finset.subset_univ _
    · intro s h1 h2 g hg _
      obtain ⟨i, hi, rfl⟩ := hsplit s h1 h2
      rw [lA j i hjD hi] at hg
      split_ifs at hg
      · rw [uPart_eq] at hg
        obtain ⟨h, _, hgp⟩ := List.mem_flatMap.mp hg
        rcases (mem_piece _ h g).mp hgp with ⟨hb, rfl⟩ | ⟨_, q, _, rfl⟩
        · exact not_pmi_unitary g (by simpa using hb)
        · trivial
      · obtain ⟨q, rfl⟩ := (mem_idleLayer g).mp hg; trivial
    · show (k + 1) * (j : ℕ) + 1 + k ≤ (mkC D (b5 C k col)).depth
      rw [mkC_depth D (k + 1) _ hB]; exact hdep
    · intro s _ _ g _; left; exact Finset.subset_univ _
    · intro s h1 h2 g hg _
      obtain ⟨i, hi, rfl⟩ := hsplit s h1 h2
      rw [lB j i hi hjD, colPart_eq] at hg
      obtain ⟨h, _, hgp⟩ := List.mem_flatMap.mp hg
      rcases (mem_piece _ h g).mp hgp with ⟨hb, rfl⟩ | ⟨_, q, _, rfl⟩
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
        exact not_pmi_unitary g hb.1
      · trivial
  · intro j x ρ
    have hjD := j.2
    congr 1
    have hL := hC.1 j hjD
    have hcomm : ∀ g ∈ C.layerAt j, ∀ h ∈ C.layerAt j,
        Commute (Gate.unitaryPart x g) (Gate.unitaryPart x h) :=
      layer_comm _ hL.1.1 _ (fun g hg => up_supp C j g (hL.2 g hg) x)
    have hfilt : ∀ l : List (Gate V), ((l.filter fun g => decide (g.support ⊆ (Finset.univ : Finset V))).map
        (Gate.unitaryPart x)).prod = (l.map (Gate.unitaryPart x)).prod := by
      intro l; congr 2; exact List.filter_eq_self.mpr (fun g _ => by simp)
    unfold regionOp
    simp only [R, hfilt]
    -- the A side
    rw [prod_list_range_one k hk _ (by
      intro i hi hik
      rw [lA j i hjD hik, if_neg (by omega)]
      apply List.prod_eq_one
      intro a ha
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
      obtain ⟨q, rfl⟩ := (mem_idleLayer g).mp hg
      rfl)]
    rw [show (k + 1) * (j : ℕ) + 1 + 0 = (k + 1) * (j : ℕ) + 1 + 0 from rfl, lA j 0 hjD (by omega),
      if_pos rfl, uPart_up]
    -- the B side
    have hBl : (List.range k).map (fun i => ((mkC D (b5 C k col)).layerAt ((k + 1) * (j : ℕ) + 1 + i)).map
        (Gate.unitaryPart x) |>.prod) = (List.finRange k).map (fun α =>
          ((C.layerAt j).map (fun g => if pmiB g then 1 else if col g = α then Gate.unitaryPart x g
            else 1)).prod) := by
      rw [← List.map_coe_finRange_eq_range, List.map_map]
      apply List.map_congr_left
      intro α _
      simp only [Function.comp]
      rw [lB j α.val α.2 hjD, colPart_up]
    rw [hBl]
    have hdec := layer_decomp col (C.layerAt j) (Gate.unitaryPart x) hcomm
    have e1 : ((C.layerAt j).map (fun g => if pmiB g then Gate.unitaryPart x g else 1)).prod = 1 := by
      apply List.prod_eq_one
      intro a ha
      obtain ⟨g, _, rfl⟩ := List.mem_map.mp ha
      split_ifs with hb
      · exact up_pmi g hb x
      · rfl
    have e2 : ((C.layerAt j).map (fun g => if pmiB g then 1 else Gate.unitaryPart x g)).prod =
        ((C.layerAt j).map (Gate.unitaryPart x)).prod := by
      congr 1
      apply List.map_congr_left
      intro g _
      split_ifs with hb
      · exact (up_pmi g hb x).symm
      · rfl
    rw [e2, hdec, e1, Matrix.mul_one, List.map_reverse]
  · intro s v hv
    simp only [Circuit.gateAt]
    by_cases hsD : s / (k + 1) < D
    · set t := s / (k + 1) with ht
      have hs : s = (k + 1) * t + s % (k + 1) := (Nat.div_add_mod s (k + 1)).symm
      have hmod : s % (k + 1) = 0 := by
        by_contra hne
        apply hv ⟨t, hsD⟩
        simp only [Rect.InOps, R]
        have := Nat.mod_lt s (show 0 < k + 1 by omega)
        refine ⟨by omega, by omega, Finset.mem_univ v⟩
      rw [mkC_layerAt' D (k + 1) (by omega) _ hA, mkC_layerAt' D (k + 1) (by omega) _ hB, if_pos hsD,
        if_pos hsD, hmod]
      simp [b4, b5]
    · rw [mkC_layerAt' D (k + 1) (by omega) _ hA, mkC_layerAt' D (k + 1) (by omega) _ hB, if_neg hsD,
        if_neg hsD]

noncomputable def PP (C : Circuit V) (f : ℕ → V → Pauli) (r : Record) (yy : ℕ → V → Fin 2)
    (k : ℕ) : Op V :=
  ((List.range k).map (fun t => pauliOp (f t) * layerKraus (C.layerAt t) r (yy t))).reverse.prod

lemma PP_zero (C : Circuit V) (f : ℕ → V → Pauli) (r : Record) (yy : ℕ → V → Fin 2) :
    PP C f r yy 0 = 1 := by simp [PP]

lemma PP_succ (C : Circuit V) (f : ℕ → V → Pauli) (r : Record) (yy : ℕ → V → Fin 2) (k : ℕ) :
    PP C f r yy (k + 1) = (pauliOp (f k) * layerKraus (C.layerAt k) r (yy k)) * PP C f r yy k := by
  simp [PP, List.range_succ, List.map_append, List.reverse_append]

lemma noisyKraus_eq_PP (C : Circuit V) (F : Fault C.depth V) (r : Record)
    (y : Fin C.depth → V → Fin 2) :
    C.noisyKraus F r y = PP C (fun t v => F.at t v) r
      (fun t v => if h : t < C.depth then y ⟨t, h⟩ v else 0) C.depth := by
  unfold Circuit.noisyKraus PP
  congr 2
  rw [← List.map_coe_finRange_eq_range, List.map_map]
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_apply, Fault.at, dif_pos t.2]


lemma tensorOp_one : tensorOp (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = (1 : Op V) := by
  ext i j
  simp only [tensorOp, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.prod_boole]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h, if_neg]
    intro h'
    exact h (funext fun v => h' v (Finset.mem_univ v))

lemma pauliOp_I : pauliOp (fun _ : V => Pauli.I) = 1 := by
  unfold pauliOp
  convert tensorOp_one (V := V) using 2
  funext v
  simp [Pauli.mat, Pauli.I]

lemma PP_add (C : Circuit V) (f : ℕ → V → Pauli) (r : Record) (yy : ℕ → V → Fin 2) (a b : ℕ) :
    PP C f r yy (a + b) = ((List.range b).map (fun i => pauliOp (f (a + i)) *
      layerKraus (C.layerAt (a + i)) r (yy (a + i)))).reverse.prod * PP C f r yy a := by
  unfold PP
  rw [List.range_add, List.map_append, List.reverse_append, List.prod_append, List.map_map]
  rfl

lemma prep_mem_pPart (L : List (Gate V)) (v : V) : Gate.prep v ∈ pPart L ↔ Gate.prep v ∈ L := by
  rw [pPart_eq]
  constructor
  · intro h
    obtain ⟨h0, hh0, hp⟩ := List.mem_flatMap.mp h
    rcases (mem_piece _ h0 _).mp hp with ⟨_, e⟩ | ⟨_, q, _, e⟩
    · rw [e]; exact hh0
    · cases e
  · intro h
    exact List.mem_flatMap.mpr ⟨_, h, (mem_piece _ _ _).mpr (Or.inl ⟨rfl, rfl⟩)⟩

lemma prep_not_colPart {k : ℕ} (col : Gate V → Fin k) (L : List (Gate V)) (α : Fin k) (v : V) :
    Gate.prep v ∉ colPart col L α := by
  rw [colPart_eq]
  intro h
  obtain ⟨h0, _, hp⟩ := List.mem_flatMap.mp h
  rcases (mem_piece _ h0 _).mp hp with ⟨hb, e⟩ | ⟨_, q, _, e⟩
  · subst e; simp [pmiB] at hb
  · cases e

/-! the channel -/

section Chan
variable (C : Circuit V) (hC : C.WellFormed) (k : ℕ) (hk : 1 ≤ k) (col : Gate V → Fin k)
include hC

lemma block_kraus (n : ℕ) (hn : n < C.depth) (r : Record) (yn : V → Fin 2) :
    layerKraus (C.layerAt n) r yn =
      ((List.finRange k).reverse.map (fun α => layerKraus (colPart col (C.layerAt n) α) r 0)).prod *
        layerKraus (pPart (C.layerAt n)) r yn := by
  have hL := hC.1 n hn
  have hcomm := layer_comm _ hL.1.1 (Gate.kraus r yn) (fun g hg => kraus_supp C n g (hL.2 g hg) r yn)
  have e1 : (List.finRange k).reverse.map (fun α => layerKraus (colPart col (C.layerAt n) α) r 0) =
      (List.finRange k).reverse.map (fun α => ((C.layerAt n).map (fun g => if pmiB g then 1
        else if col g = α then Gate.kraus r yn g else 1)).prod) := by
    apply List.map_congr_left
    intro α _
    rw [colPart_kraus]
    congr 1
    apply List.map_congr_left
    intro g _
    cases hb : pmiB g
    · simp only [Bool.false_eq_true, if_false]
      split_ifs
      · exact kraus_y_free g hb r 0 yn
      · rfl
    · simp
  rw [e1, pPart_kraus]
  exact layer_decomp col _ _ hcomm

lemma lab5 (t : ℕ) : ((b5 C k col t).flatten).filterMap Gate.measLabel? =
    (C.layerAt t).filterMap Gate.measLabel? := by
  simp only [b5, List.flatten_cons, List.filterMap_append, lab_pPart]
  have : ((List.finRange k).map (colPart col (C.layerAt t))).flatten.filterMap Gate.measLabel? = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro g hg
    obtain ⟨L', hL', hg'⟩ := List.mem_flatten.mp hg
    obtain ⟨α, _, rfl⟩ := List.mem_map.mp hL'
    have := lab_colPart col (C.layerAt t) α
    rw [List.filterMap_eq_nil_iff] at this
    exact this g hg'
  rw [this, List.append_nil]

include hk

lemma PP_blocks (r : Record) (y : Fin C.depth → V → Fin 2) (yy' : ℕ → V → Fin 2)
    (hy0 : ∀ n (hn : n < C.depth), yy' ((k + 1) * n) = y ⟨n, hn⟩)
    (hy1 : ∀ n i, n < C.depth → 1 ≤ i → i < k + 1 → yy' ((k + 1) * n + i) = 0) :
    ∀ n, n ≤ C.depth → PP (mkC C.depth (b5 C k col)) (fun _ _ => Pauli.I) r yy' ((k + 1) * n) =
      PP C (fun _ _ => Pauli.I) r (fun t v => if h : t < C.depth then y ⟨t, h⟩ v else 0) n := by
  intro n
  induction n with
  | zero => intro _; simp [PP_zero]
  | succ n ih =>
    intro hn
    have hnD : n < C.depth := by omega
    rw [show (k + 1) * (n + 1) = (k + 1) * n + (k + 1) by ring, PP_add, PP_succ, ih (by omega)]
    congr 1
    rw [pauliOp_I, Matrix.one_mul]
    simp only [pauliOp_I, Matrix.one_mul]
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons, List.prod_nil,
      Matrix.mul_one, Nat.add_zero]
    have hlay0 : (mkC C.depth (b5 C k col)).layerAt ((k + 1) * n) = pPart (C.layerAt n) := by
      have := mkC_layerAt C.depth (k + 1) _ (b5_len C k col) n 0 hnD (by omega)
      rw [Nat.add_zero] at this
      rw [this]; rfl
    have hyn : (fun v => if h : n < C.depth then y ⟨n, h⟩ v else 0) = y ⟨n, hnD⟩ := by
      funext v; rw [dif_pos hnD]
    rw [hlay0, hy0 n hnD, hyn, block_kraus C hC k col n hnD r (y ⟨n, hnD⟩)]
    congr 1
    rw [List.map_map, ← List.map_coe_finRange_eq_range, List.map_map, ← List.map_reverse]
    congr 1
    apply List.map_congr_left
    intro α _
    simp only [Function.comp]
    have hl := mkC_layerAt C.depth (k + 1) _ (b5_len C k col) n (1 + α.val) hnD (by omega)
    rw [b5_get C k col n α.val α.2] at hl
    rw [show (k + 1) * n + (α.val + 1) = (k + 1) * n + (1 + α.val) by ring, hl,
      hy1 n (1 + α.val) hnD (by omega) (by omega)]

theorem chan_eq : (mkC C.depth (b5 C k col)).channel = C.channel := by
  classical
  set C' := mkC C.depth (b5 C k col) with hC'
  set D := C.depth with hD
  have hdp : C'.depth = (k + 1) * D := mkC_depth D (k + 1) _ (b5_len C k col)
  have hML : C'.measLabels = C.measLabels := by
    unfold Circuit.measLabels
    rw [hC', mkC_measLabelList C _ (fun t _ => lab5 C hC k col t)]
  let Φ : (C.measLabels → Fin 2) → (C'.measLabels → Fin 2) :=
    fun z l' => z ⟨l'.1, by rw [← hML]; exact l'.2⟩
  have hΦ : Function.Bijective Φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · intro z z' h
      funext l
      have := congrFun h ⟨l.1, by rw [hML]; exact l.2⟩
      exact this
    · simp only [Fintype.card_fun, Fintype.card_coe, hML]
  have hext : ∀ z, C'.extLabels (Φ z) = C.extLabels z := by
    intro z
    funext l
    simp only [Circuit.extLabels]
    by_cases hl : l ∈ C.measLabels
    · have hl' : l ∈ C'.measLabels := by rw [hML]; exact hl
      rw [dif_pos hl, dif_pos hl']
    · have hl' : l ∉ C'.measLabels := by rw [hML]; exact hl
      rw [dif_neg hl, dif_neg hl']
  have hbound : ∀ s : Fin C'.depth, (s : ℕ) / (k + 1) < D := by
    intro s
    apply Nat.div_lt_of_lt_mul
    exact lt_of_lt_of_eq s.2 hdp
  let e : (Fin D → V → Fin 2) → (Fin C'.depth → V → Fin 2) := fun y s v =>
    if (s : ℕ) % (k + 1) = 0 then y ⟨(s : ℕ) / (k + 1), hbound s⟩ v else 0
  have hsD : ∀ t : Fin D, (k + 1) * (t : ℕ) < C'.depth := by
    intro t
    rw [hdp]
    have := Nat.mul_le_mul_left (k + 1) (show (t : ℕ) + 1 ≤ D by omega)
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  have he_at : ∀ y (t : Fin D) v, e y ⟨(k + 1) * t, hsD t⟩ v = y t v := by
    intro y t v
    simp only [e]
    rw [if_pos (Nat.mul_mod_right _ _)]
    have h' : (⟨((k + 1) * (t : ℕ)) / (k + 1), hbound ⟨(k + 1) * t, hsD t⟩⟩ : Fin D) = t :=
      Fin.ext (Nat.mul_div_cancel_left _ (Nat.succ_pos k))
    rw [h']
  have he_inj : Function.Injective e := by
    intro y1 y2 h
    funext t v
    rw [← he_at y1 t v, ← he_at y2 t v, h]
  have hlayP : ∀ t, t < D → C'.layerAt ((k + 1) * t) = pPart (C.layerAt t) := by
    intro t ht
    have := mkC_layerAt D (k + 1) _ (b5_len C k col) t 0 ht (by omega)
    rw [Nat.add_zero] at this
    rw [this]; rfl
  have hlayU : ∀ s : ℕ, s < C'.depth → s % (k + 1) ≠ 0 →
      ∃ α, C'.layerAt s = colPart col (C.layerAt (s / (k + 1))) α := by
    intro s hs hm
    have ht : s / (k + 1) < D := by apply Nat.div_lt_of_lt_mul; rw [← hdp]; exact hs
    have hi : s % (k + 1) - 1 < k := by have := Nat.mod_lt s (show 0 < k + 1 by omega); omega
    refine ⟨⟨s % (k + 1) - 1, hi⟩, ?_⟩
    have := mkC_layerAt D (k + 1) _ (b5_len C k col) (s / (k + 1)) (1 + (s % (k + 1) - 1)) ht
      (by omega)
    rw [b5_get C k col _ _ hi, show 1 + (s % (k + 1) - 1) = s % (k + 1) by omega,
      Nat.div_add_mod] at this
    exact this
  have hrange : ∀ y' : Fin C'.depth → V → Fin 2, (∀ s v, y' s v ≠ 0 → C'.IsPrepAt s v) →
      ∃ y, e y = y' := by
    intro y' hy'
    refine ⟨fun t v => y' ⟨(k + 1) * t, hsD t⟩ v, ?_⟩
    funext s v
    simp only [e]
    split_ifs with hm
    · congr 1
      apply Fin.ext
      simp only
      exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm)
    · by_contra hne
      have hp := hy' s v (Ne.symm hne)
      obtain ⟨α, hα⟩ := hlayU s s.2 hm
      unfold Circuit.IsPrepAt at hp
      rw [hα] at hp
      exact prep_not_colPart col _ α v hp
  have hcons : ∀ y : Fin D → V → Fin 2,
      (∀ s v, e y s v ≠ 0 → C'.IsPrepAt s v) ↔ (∀ t v, y t v ≠ 0 → C.IsPrepAt t v) := by
    intro y
    constructor
    · intro h t v hne
      have := h ⟨(k + 1) * t, hsD t⟩ v (by rw [he_at]; exact hne)
      unfold Circuit.IsPrepAt at this ⊢
      rw [hlayP t t.2, prep_mem_pPart] at this
      exact this
    · intro h s v hne
      simp only [e] at hne
      split_ifs at hne with hm
      · have hp := h _ v hne
        unfold Circuit.IsPrepAt at hp ⊢
        have hs : (s : ℕ) = (k + 1) * ((s : ℕ) / (k + 1)) := by
          rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm)]
        rw [hs, hlayP _ (hbound s), prep_mem_pPart]
        exact hp
      · exact absurd rfl hne
  have hfone : ∀ n : ℕ, (fun t v => (Fault.one n V).at t v) = fun _ _ => Pauli.I := by
    intro n
    funext t v
    simp only [Fault.at, Fault.one]
    split_ifs <;> rfl
  funext ρ
  unfold Circuit.channel Circuit.noisyChannel Circuit.noisyBranch
  rw [← hΦ.sum_comp]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  have hsum : ∀ G : (Fin C'.depth → V → Fin 2) → Op V, (∀ y', G y' ≠ 0 → ∃ y, e y = y') →
      ∑ y', G y' = ∑ y, G (e y) := by
    intro G hG
    rw [← Finset.sum_image (fun a _ b _ h => he_inj h)]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro y' _ hy'
    by_contra hne
    obtain ⟨y, rfl⟩ := hG y' hne
    exact hy' (Finset.mem_image_of_mem e (Finset.mem_univ y))
  rw [hsum _ (by
    intro y' hy'
    split_ifs at hy' with hc
    · exact hrange y' hc
    · exact absurd rfl hy')]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  have hK : C'.noisyKraus (Fault.one _ V) (C'.extLabels (Φ z)) (e y) =
      C.noisyKraus (Fault.one _ V) (C.extLabels z) y := by
    rw [noisyKraus_eq_PP, noisyKraus_eq_PP, hfone, hfone, hext]
    rw [congrArg (PP C' (fun _ _ => Pauli.I) (C.extLabels z) _) hdp]
    apply PP_blocks C hC k hk col (C.extLabels z) y
    · intro n hn
      funext v
      have h1 : (k + 1) * n < C'.depth := hsD ⟨n, hn⟩
      rw [dif_pos h1]
      exact he_at y ⟨n, hn⟩ v
    · intro n i hn hi1 hi2
      funext v
      split_ifs with h1
      · simp only [e]
        rw [if_neg]
        · rfl
        · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi2]; omega
      · rfl
    · exact le_rfl
  rw [hK]
  by_cases hc : ∀ t v, y t v ≠ 0 → C.IsPrepAt t v
  · rw [if_pos ((hcons y).mpr hc), if_pos hc]
  · rw [if_neg (fun h => hc ((hcons y).mp h)), if_neg hc]

end Chan

/-! inflation moves -/

lemma flatten_map_single (l : List ℕ) (f : ℕ → List (Gate V)) :
    (l.map (fun t => [f t])).flatten = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatten_cons, ih]

lemma infl1 (C : Circuit V) : IsInflationMove 1 C (mkC C.depth (b1 C)) := by
  refine ⟨(List.range C.depth).map (fun t => [C.layerAt t]), ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hb
    simp
  · rw [flatten_map_single, ← layers_eq' C]
  · simp only [mkC, List.flatMap_def, List.map_map]
    rfl

lemma infl4 (C : Circuit V) (k : ℕ) : IsInflationMove (k - 1) (mkC C.depth (b3 C)) (mkC C.depth (b4 C k)) := by
  refine ⟨(List.range C.depth).map (b3 C), ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hb
    simp [b3]
  · simp only [mkC, List.flatMap_def]
  · simp only [mkC, List.flatMap_def, List.map_map]
    rfl

lemma mem_piece' (b : Gate V → Bool) (L : List (Gate V)) (g : Gate V) (hg : g ∈ L.flatMap (piece b)) :
    ∃ h ∈ L, (b h = true ∧ g = h) ∨ (∃ q, g = Gate.idle q) := by
  obtain ⟨h, hh, hgp⟩ := List.mem_flatMap.mp hg
  rcases (mem_piece b h g).mp hgp with ⟨hb, rfl⟩ | ⟨_, q, _, rfl⟩
  · exact ⟨g, hh, Or.inl ⟨hb, rfl⟩⟩
  · exact ⟨h, hh, Or.inr ⟨q, rfl⟩⟩

end F531

open F531 in
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (C : Circuit V)
    (hC : C.WellFormed) (hloc : C.IsGLocal G) :
    let χ := max (edgeChromaticNumber G) 1
    ∃ (c : G.edgeSet → Fin χ) (C' : Circuit V), IsEdgeColoring G c ∧ C'.WellFormed ∧
      C'.IsGLocal G ∧ C'.depth = (χ + 1) * C.depth ∧ C'.channel = C.channel ∧
      (∀ t < C.depth, ∀ g ∈ C'.layerAt ((χ + 1) * t), g.IsPrepMeasIdle) ∧
      (∀ t < C.depth, ∀ α : Fin χ, ∀ g ∈ C'.layerAt ((χ + 1) * t + 1 + α),
        g.IsUnitaryGate ∧ g.IsLocalGate (colourClass G c α) id) ∧
      ∃ C₁ C₂ C₃ C₄ : Circuit V, C₁.WellFormed ∧ C₂.WellFormed ∧ C₃.WellFormed ∧ C₄.WellFormed ∧
        IsInflationMove 1 C C₁ ∧ IsSubstitutionMove 2 C₁ C₂ ∧
        IsSubstitutionMove 2 C₂ C₃ ∧ IsInflationMove (χ - 1) C₃ C₄ ∧ IsSubstitutionMove χ C₄ C' := by
  intro χ
  have hχ : 1 ≤ χ := le_max_right _ _
  have hχ0 : 0 < χ := by omega
  obtain ⟨c, hc⟩ := exists_colouring G
  set cl : Gate V → Fin χ := F531.col G hχ0 c with hcl
  have hlocL : ∀ t, ∀ g ∈ C.layerAt t, g.IsLocalGate G id := hloc
  refine ⟨c, mkC C.depth (b5 C χ cl), hc, wf5 C χ cl hC hχ, ?_, mkC_depth _ _ _ (b5_len C χ cl),
    chan_eq C hC χ hχ cl, ?_, ?_, mkC C.depth (b1 C), mkC C.depth (b2 C), mkC C.depth (b3 C),
    mkC C.depth (b4 C χ), wf1 C hC, wf2 C hC, wf3 C hC, wf4 C χ hC hχ, infl1 C, ?_, ?_, infl4 C χ,
    subk C hC χ hχ cl⟩
  · -- G-locality
    intro s g hg
    rw [mkC_layerAt' C.depth (χ + 1) (by omega) _ (b5_len C χ cl)] at hg
    split_ifs at hg with hs
    · have hmem : (b5 C χ cl (s / (χ + 1))).getD (s % (χ + 1)) [] ∈ b5 C χ cl (s / (χ + 1)) := by
        rw [List.getD_eq_getElem _ _ (by rw [b5_len]; exact Nat.mod_lt _ (by omega))]
        exact List.getElem_mem _
      set L' := (b5 C χ cl (s / (χ + 1))).getD (s % (χ + 1)) []
      simp only [b5, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hmem
      rcases hmem with h | ⟨α, h⟩
      · rw [h, pPart_eq] at hg
        obtain ⟨h0, hh0, hb⟩ := mem_piece' _ _ g hg
        rcases hb with ⟨_, rfl⟩ | ⟨q, rfl⟩
        · exact hlocL _ g hh0
        · trivial
      · rw [← h, colPart_eq] at hg
        obtain ⟨h0, hh0, hb⟩ := mem_piece' _ _ g hg
        rcases hb with ⟨_, rfl⟩ | ⟨q, rfl⟩
        · exact hlocL _ g hh0
        · trivial
    · simp at hg
  · -- the preparation / measurement layers
    intro t ht g hg
    have := mkC_layerAt C.depth (χ + 1) _ (b5_len C χ cl) t 0 ht (by omega)
    rw [Nat.add_zero] at this
    rw [this] at hg
    simp only [b5, List.getD_cons_zero] at hg
    rw [pPart_eq] at hg
    obtain ⟨h0, _, hb⟩ := mem_piece' _ _ g hg
    rcases hb with ⟨hb, rfl⟩ | ⟨q, rfl⟩
    · exact (pmiB_iff g).mp hb
    · trivial
  · -- the coloured unitary layers
    intro t ht α g hg
    have := mkC_layerAt C.depth (χ + 1) _ (b5_len C χ cl) t (1 + α) ht (by omega)
    rw [b5_get C χ cl t α α.2, ← Nat.add_assoc] at this
    rw [this, colPart_eq] at hg
    obtain ⟨h0, hh0, hb⟩ := mem_piece' _ _ g hg
    rcases hb with ⟨hb, rfl⟩ | ⟨q, rfl⟩
    · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hb
      refine ⟨not_pmi_unitary g hb.1, ?_⟩
      have hl := col_local G hχ0 c g (hlocL t g hh0)
      rw [← hcl, hb.2] at hl
      exact hl
    · exact ⟨trivial, trivial⟩
  · -- first depth-2 substitution
    apply sub2 C hC (fun t => t % 2 = 0) (b1 C) (b2 C) (b1_len C) (b2_len C)
    · intro t h
      exact ⟨rfl, by simp [b2, h]⟩
    · intro t h
      simp [b1, b2, h]
    · intro t t' h1 h2 hne; omega
  · -- second depth-2 substitution
    apply sub2 C hC (fun t => t % 2 = 1) (b2 C) (b3 C) (b2_len C) (b3_len C)
    · intro t h
      exact ⟨by simp [b2, show t % 2 ≠ 0 by omega], rfl⟩
    · intro t h
      simp [b2, b3, show t % 2 = 0 by omega]
    · intro t t' h1 h2 hne; omega
