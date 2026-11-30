-- Prove2me | solution 1 for ResistantSets.halfDense_strictlyNonPolar_resistant_iff
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T20:06:17.98997+00:00
-- url     : https://prove2.me/submissions/c78319fd-4bf4-44f8-afbf-58304b98880f

import Mathlib
import Definitions.hex_18.hex_c0.Def_ResistantSets_twist
import Definitions.hex_a8.hex_15.Def_ResistantSets_IsMinimalPoint
import Definitions.hex_5e.hex_af.Def_ResistantSets_minor
import Definitions.hex_95.hex_c9.Def_ResistantSets_IsResistant
import Definitions.hex_ad.hex_bb.Def_ResistantSets_IsValidPair
import Definitions.hex_26.hex_91.Def_ResistantSets_IsStraightInfeasiblePath
import Definitions.hex_82.hex_c2.Def_ResistantSets_reflProd
import Definitions.hex_c6.hex_7d.Def_ResistantSets_IsPolar
import Definitions.hex_87.hex_03.Def_ResistantSets_HasRestriction
import Definitions.hex_3c.hex_81.Def_ResistantSets_Rk1
import Definitions.hex_0f.hex_42.Def_ResistantSets_R5
import Definitions.hex_74.hex_bb.Def_ResistantSets_circuitVerts
import Definitions.hex_a2.hex_1e.Def_ResistantSets_D3
import Definitions.hex_48.hex_af.Def_ResistantSets_Diamond
import Definitions.hex_a2.hex_bc.Def_ResistantSets_IsHypercube
import Definitions.hex_25.hex_74.Def_ResistantSets_IsHalfDense
import Definitions.hex_74.hex_96.Def_ResistantSets_IsStrictlyNonPolar
import Definitions.hex_7e.hex_6f.Def_ResistantSets_IsIso



/-!
Proposition 5.3, Abdi–Cornuéjols–Lee. Informal proof, in general position (no relabeling).
Write the circuit as `K_s` (`circVert`, period `2L`, `K_{s+1} = K_s △ e_{ι (s mod L)}`).
Let `A` be the infeasible face point with code `101` after the twist; `A △ e_{κ0}`,
`△ e_{κ1}`, `△ e_{κ2}` are the other three infeasible points, all on `K`. A point of `K`
adjacent to `K_s` is `K_{s+1}` or `K_{s-1}` (`rs_nbr`), so the four points are consecutive
circuit vertices, in one direction or the other (`rs_path3`). Rotating the circuit to start
there (`rs_circVert_rot`) gives the hypothesis of (⋆) of Lemma 5.2 (`star`, from the lemma_5_2
solution) with window `ι 0, …, ι 3`. Iterating (⋆) `L − 3` times (`d3_window`) shows that
`v △ χ{ι 2, …, ι (L−1)}`, a vertex of `K`, is feasible: a contradiction. This covers `n = 5`
(one step) as well as `n ≥ 6`.
-/

namespace ResistantSets.Common
open ResistantSets

theorem rs_mem_twist {n : ℕ} (S : Finset (Fin n → Bool)) (x y : Fin n → Bool) :
    y ∈ twist S x ↔ vxor y x ∈ S := by
  unfold twist
  constructor
  · intro h
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
    have : vxor (vxor z x) x = z := by funext j; simp [vxor]
    rwa [this]
  · intro h
    exact Finset.mem_image.2 ⟨vxor y x, h, by funext j; simp [vxor]⟩

@[simp] theorem rs_vxor_apply {n : ℕ} (x y : Fin n → Bool) (j : Fin n) :
    vxor x y j = xor (x j) (y j) := rfl

@[simp] theorem rs_unitVec_apply {n : ℕ} (i j : Fin n) : unitVec i j = decide (j = i) := rfl

@[simp] theorem rs_cmpl_apply {n : ℕ} (x : Fin n → Bool) (j : Fin n) : cmpl x j = !x j := rfl

@[simp] theorem rs_chi_apply {n : ℕ} (C : Finset (Fin n)) (j : Fin n) :
    chi C j = decide (j ∈ C) := rfl

theorem rs_vxor_comm {n : ℕ} (x y : Fin n → Bool) : vxor x y = vxor y x := by
  funext j; simp [Bool.xor_comm]

theorem rs_vxor_assoc {n : ℕ} (x y z : Fin n → Bool) :
    vxor (vxor x y) z = vxor x (vxor y z) := by
  funext j; simp

@[simp] theorem rs_vxor_vxor_cancel {n : ℕ} (x y : Fin n → Bool) : vxor (vxor x y) y = x := by
  funext j; simp

@[simp] theorem rs_vxor_self {n : ℕ} (x : Fin n → Bool) : vxor x x = fun _ => false := by
  funext j; simp

@[simp] theorem rs_vxor_zero {n : ℕ} (x : Fin n → Bool) : vxor x (fun _ => false) = x := by
  funext j; simp

/-- The support order on `{0,1}ⁿ` is the pointwise order of `Fin n → Bool`. -/
theorem rs_le_iff {n : ℕ} (c a : Fin n → Bool) : c ≤ a ↔ ∀ i, c i = true → a i = true := by
  simp only [Pi.le_def, Bool.le_iff_imp]

theorem rs_isMinimalPoint_iff {n : ℕ} (T : Finset (Fin n → Bool)) (a : Fin n → Bool) :
    IsMinimalPoint T a ↔ Minimal (· ∈ T) a := by
  unfold IsMinimalPoint
  constructor
  · rintro ⟨ha, h⟩
    exact ⟨ha, fun c hc hca => (h c hc ((rs_le_iff c a).1 hca)).ge⟩
  · rintro ⟨ha, h⟩
    exact ⟨ha, fun c hc hca => le_antisymm ((rs_le_iff c a).2 hca) (h hc ((rs_le_iff c a).2 hca))⟩

/-- Every point of a set of `{0,1}ⁿ` lies above a minimal point of that set. -/
theorem rs_exists_minimalPoint_le {n : ℕ} (T : Finset (Fin n → Bool)) (a : Fin n → Bool)
    (ha : a ∈ T) : ∃ b, IsMinimalPoint T b ∧ ∀ i, b i = true → a i = true := by
  obtain ⟨b, hba, hb⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ T) a ha
  exact ⟨b, (rs_isMinimalPoint_iff T b).2 hb, (rs_le_iff b a).1 hba⟩

/-- Minimal points of `S △ x`, stated without the image. -/
theorem rs_isMinimalPoint_twist {n : ℕ} (S : Finset (Fin n → Bool)) (x a : Fin n → Bool) :
    IsMinimalPoint (twist S x) a ↔
      vxor a x ∈ S ∧ ∀ c, vxor c x ∈ S → (∀ i, c i = true → a i = true) → c = a := by
  unfold IsMinimalPoint
  simp only [rs_mem_twist]

/-- Lemma 4.8 (Sight Propagation); first proved as lemma_4_8. -/
theorem rs_sight_propagation {n : ℕ} (S : Finset (Fin n → Bool)) (hS : IsResistant S)
    (x y : Fin n → Bool) (hxy : IsValidPair S x y) (i : Fin n)
    (hi : vxor x (unitVec i) ∉ S) :
    Xor (vxor y (unitVec i) ∈ S ∧
        IsValidPair S (vxor x (unitVec i)) (vxor y (unitVec i)))
      (vxor y (unitVec i) ∉ S ∧ IsValidPair S (vxor x (unitVec i)) y) := by
  obtain ⟨hx, hy, hmin⟩ := hxy
  set p := vxor y x with hp
  have hmin' := (rs_isMinimalPoint_twist S x p).1 hmin
  obtain ⟨hpT, hpmin⟩ := hmin'
  set e := unitVec i
  -- pair facts in terms of p
  have key1 : vxor (vxor y e) (vxor x e) = p := by
    funext j; simp [p]; cases y j <;> cases x j <;> cases e j <;> rfl
  have key2 : vxor y (vxor x e) = vxor p e := by
    funext j; simp [p]
  have twx : ∀ c, vxor c (vxor x e) = vxor (vxor c e) x := by
    intro c; funext j; simp; cases c j <;> cases x j <;> cases e j <;> rfl
  have hyeS : vxor y e ∈ S ↔ vxor (vxor p e) x ∈ S := by
    have : vxor (vxor p e) x = vxor y e := by
      funext j; simp [p]; cases y j <;> cases x j <;> cases e j <;> rfl
    rw [this]
  -- exclusivity is immediate; reduce to one implication each way
  suffices H : (vxor y e ∈ S → IsMinimalPoint (twist S (vxor x e)) p) ∧
      (vxor y e ∉ S → IsMinimalPoint (twist S (vxor x e)) (vxor p e)) by
    by_cases hA : vxor y e ∈ S
    · exact Or.inl ⟨⟨hA, hi, hA, by rw [key1]; exact H.1 hA⟩, fun h => h.1 hA⟩
    · exact Or.inr ⟨⟨hA, hi, hy, by rw [key2]; exact H.2 hA⟩, fun h => hA h.1⟩
  have he_apply : ∀ j, e j = decide (j = i) := fun j => rfl
  by_cases hpi : p i = true
  · -- p_i = 1: y △ eᵢ ∉ S
    have hnot : vxor y e ∉ S := by
      intro hA
      have := hpmin (vxor p e) (hyeS.1 hA) (by
        intro j hj; by_cases hji : j = i
        · subst hji; exact hpi
        · simpa [he_apply, hji] using hj)
      have h2 := congrFun this i
      simp [he_apply] at h2
    refine ⟨fun h => absurd h hnot, fun _ => ?_⟩
    rw [rs_isMinimalPoint_twist]
    refine ⟨by rw [twx]; simpa using hpT, fun c hc hcle => ?_⟩
    rw [twx] at hc
    have := hpmin (vxor c e) hc (by
      intro j hj; by_cases hji : j = i
      · subst hji; exact hpi
      · have := hcle j; simp [he_apply, hji] at hj this ⊢; exact this hj)
    rw [← this]; simp
  · -- p_i = 0
    have hpi0 : p i = false := by simpa using hpi
    have he_notT : vxor e x ∉ S := by
      rw [rs_vxor_comm]; exact hi
    -- Remark 4.7
    have claim : ∀ z, vxor z x ∈ S → (∀ j, z j = true → (vxor p e) j = true) → z i = true →
        z = vxor p e := by
      intro z hz hzle hzi
      obtain ⟨z', hz'min, hz'le⟩ := rs_exists_minimalPoint_le (twist S x) z
        ((rs_mem_twist S x z).2 hz)
      by_cases hz'i : z' i = true
      · exfalso
        have hne : z' ≠ p := by intro h; rw [h] at hz'i; simp [hpi0] at hz'i
        have hdis := hS x z' p hz'min hmin hne
        have hz'e : z' = e := by
          funext j; by_cases hji : j = i
          · subst hji; simp [he_apply, hz'i]
          · have h1 := hdis j
            have h2 := hzle j; have h3 := hz'le j
            simp [he_apply, hji] at h2 ⊢
            cases hz' : z' j
            · rfl
            · exact absurd ⟨hz', h2 (h3 hz')⟩ h1
        have := ((rs_isMinimalPoint_twist S x z').1 hz'min).1
        rw [hz'e] at this; exact he_notT this
      · have hz'p : z' = p := by
          have hz'm := ((rs_isMinimalPoint_twist S x z').1 hz'min).1
          exact hpmin z' hz'm (by
            intro j hj; by_cases hji : j = i
            · subst hji; exact absurd hj hz'i
            · have := hzle j (hz'le j hj); simpa [he_apply, hji] using this)
        funext j; by_cases hji : j = i
        · subst hji; simp [he_apply, hzi, hpi0]
        · have h1 := hzle j; have h2 := hz'le j
          rw [hz'p] at h2
          simp [he_apply, hji] at h1 ⊢
          cases hzj : z j
          · cases hpj : p j
            · rfl
            · rw [h2 hpj] at hzj; exact absurd hzj (by simp)
          · exact (h1 hzj).symm
    constructor
    · intro hA
      rw [rs_isMinimalPoint_twist]
      refine ⟨by rw [twx]; exact hyeS.1 hA, fun c hc hcle => ?_⟩
      rw [twx] at hc
      have hci : c i = false := by
        cases h : c i
        · rfl
        · rw [hcle i h] at hpi0; exact absurd hpi0 (by simp)
      have := claim (vxor c e) hc (by
        intro j hj; by_cases hji : j = i
        · subst hji; simp [he_apply, hpi0]
        · simp [he_apply, hji] at hj ⊢; exact hcle j hj) (by simp [he_apply, hci])
      have := congrArg (fun w => vxor w e) this
      simpa using this
    · intro hA
      rw [rs_isMinimalPoint_twist]
      refine ⟨by rw [twx]; simpa using hpT, fun c hc hcle => ?_⟩
      rw [twx] at hc
      by_cases hci : c i = true
      · have := hpmin (vxor c e) hc (by
          intro j hj; by_cases hji : j = i
          · subst hji; simp [he_apply, hci] at hj
          · have := hcle j; simp [he_apply, hji] at hj this ⊢; exact this hj)
        rw [← this]; simp
      · exfalso
        have hci0 : c i = false := by simpa using hci
        have := claim (vxor c e) hc (by
          intro j hj; by_cases hji : j = i
          · subst hji; simp [he_apply, hpi0]
          · simp [he_apply, hji] at hj ⊢; have := hcle j hj; simpa [he_apply, hji] using this)
          (by simp [he_apply, hci0])
        have hcp : c = p := by
          have := congrArg (fun w => vxor w e) this
          simpa using this
        rw [hcp] at hc
        exact hA (hyeS.2 hc)


theorem rs_mem_seqPrefix {n ℓ : ℕ} (ι : Fin ℓ → Fin n) (j : ℕ) (k : Fin n) :
    k ∈ seqPrefix ι j ↔ ∃ q : Fin ℓ, q.val < j ∧ ι q = k := by
  unfold seqPrefix; simp

theorem rs_pathVertex_zero {n ℓ : ℕ} (a : Fin n → Bool) (ι : Fin ℓ → Fin n) :
    pathVertex a ι 0 = a := by
  funext k; simp [pathVertex, rs_mem_seqPrefix]

/-- `ι q ∉ seqPrefix ι q` for injective `ι`. -/
theorem rs_not_mem_seqPrefix_self {n ℓ : ℕ} {ι : Fin ℓ → Fin n} (hι : Function.Injective ι)
    (q : Fin ℓ) : ι q ∉ seqPrefix ι q.val := by
  rw [rs_mem_seqPrefix]
  rintro ⟨q', hq', h⟩
  have := hι h; subst this; omega

theorem rs_mem_seqPrefix_succ {n ℓ : ℕ} (ι : Fin ℓ → Fin n) (q : Fin ℓ) (k : Fin n) :
    k ∈ seqPrefix ι (q.val + 1) ↔ k ∈ seqPrefix ι q.val ∨ k = ι q := by
  simp only [rs_mem_seqPrefix]
  constructor
  · rintro ⟨q', hq', rfl⟩
    by_cases h : q'.val < q.val
    · exact Or.inl ⟨q', h, rfl⟩
    · right; congr 1; ext; omega
  · rintro (⟨q', hq', rfl⟩ | rfl)
    · exact ⟨q', by omega, rfl⟩
    · exact ⟨q, by omega, rfl⟩

theorem rs_pathVertex_succ {n ℓ : ℕ} (a : Fin n → Bool) {ι : Fin ℓ → Fin n}
    (hι : Function.Injective ι) (q : Fin ℓ) :
    pathVertex a ι (q.val + 1) = vxor (pathVertex a ι q.val) (unitVec (ι q)) := by
  funext k
  have h1 := rs_mem_seqPrefix_succ ι q k
  have h2 := rs_not_mem_seqPrefix_self hι q
  simp only [pathVertex, rs_vxor_apply, rs_chi_apply, rs_unitVec_apply]
  by_cases hk : k = ι q
  · subst hk; simp [h2, h1]
  · by_cases hm : k ∈ seqPrefix ι q.val <;> simp [hk, hm, h1]

/-- If `a ∉ S` and `a △ e_c ∈ S`, then `a` sees `a △ e_c`. -/
theorem rs_validPair_unitVec {n : ℕ} (S : Finset (Fin n → Bool)) (a : Fin n → Bool) (c : Fin n)
    (ha : a ∉ S) (hac : vxor a (unitVec c) ∈ S) : IsValidPair S a (vxor a (unitVec c)) := by
  refine ⟨ha, hac, ?_⟩
  rw [rs_isMinimalPoint_twist]
  have he : vxor (vxor a (unitVec c)) a = unitVec c := by
    funext k; simp; cases a k <;> simp
  rw [he]
  refine ⟨by rw [rs_vxor_comm]; exact hac, fun z hz hzle => ?_⟩
  by_cases hzc : z c = true
  · funext k; by_cases hk : k = c
    · subst hk; simp [hzc]
    · have := hzle k; simp [hk] at this ⊢; exact this
  · exfalso
    have hz0 : z = fun _ => false := by
      funext k; by_cases hk : k = c
      · subst hk; simpa using hzc
      · have := hzle k; simp [hk] at this; simpa using this
    rw [hz0, rs_vxor_comm, rs_vxor_zero] at hz; exact ha hz

/-- Invariant along the path: vertex `j` sees `p △ v_j`, with `c ∈ supp p ⊆ {c} ∪ prefix_j`. -/
def PathInv {n ℓ : ℕ} (S : Finset (Fin n → Bool)) (a : Fin n → Bool) (ι : Fin ℓ → Fin n)
    (c : Fin n) (j : ℕ) (p : Fin n → Bool) : Prop :=
  IsValidPair S (pathVertex a ι j) (vxor p (pathVertex a ι j)) ∧ p c = true ∧
    ∀ k, p k = true → k = c ∨ k ∈ seqPrefix ι j

theorem rs_pathInv_step {n ℓ : ℕ} (S : Finset (Fin n → Bool)) (hS : IsResistant S)
    (a : Fin n → Bool) {ι : Fin ℓ → Fin n} (hι : Function.Injective ι) (c : Fin n)
    (hc : ∀ q, ι q ≠ c) (q : Fin ℓ) (hnext : pathVertex a ι (q.val + 1) ∉ S)
    (p : Fin n → Bool) (hp : PathInv S a ι c q.val p) :
    ∃ p', PathInv S a ι c (q.val + 1) p' ∧ ∀ k, p k = true → p' k = true := by
  obtain ⟨hv, hpc, hsupp⟩ := hp
  set v := pathVertex a ι q.val
  set i := ι q
  have hsucc : pathVertex a ι (q.val + 1) = vxor v (unitVec i) := rs_pathVertex_succ a hι q
  have hpi : p i = false := by
    cases h : p i
    · rfl
    · rcases hsupp i h with h' | h'
      · exact absurd h' (hc q)
      · exact absurd h' (rs_not_mem_seqPrefix_self hι q)
  have hsub : ∀ k, k ∈ seqPrefix ι q.val → k ∈ seqPrefix ι (q.val + 1) := fun k hk =>
    (rs_mem_seqPrefix_succ ι q k).2 (Or.inl hk)
  have hnext' : vxor v (unitVec i) ∉ S := hsucc ▸ hnext
  rcases rs_sight_propagation S hS v (vxor p v) hv i hnext' with ⟨⟨_, h1⟩, _⟩ | ⟨⟨_, h2⟩, _⟩
  · refine ⟨p, ⟨?_, hpc, fun k hk => (hsupp k hk).imp id (hsub k)⟩, fun k hk => hk⟩
    rw [hsucc]
    have : vxor (vxor p v) (unitVec i) = vxor p (vxor v (unitVec i)) := rs_vxor_assoc _ _ _
    rwa [this] at h1
  · refine ⟨vxor p (unitVec i), ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [hsucc]
      have : vxor p v = vxor (vxor p (unitVec i)) (vxor v (unitVec i)) := by
        funext k; simp; cases p k <;> cases v k <;> simp
      rwa [this] at h2
    · simp [Ne.symm (hc q), hpc, i]
    · intro k hk
      by_cases hki : k = i
      · exact Or.inr ((rs_mem_seqPrefix_succ ι q k).2 (Or.inr hki))
      · have : p k = true := by simpa [hki] using hk
        exact (hsupp k this).imp id (hsub k)
    · intro k hk
      by_cases hki : k = i
      · rw [hki] at hk; rw [hpi] at hk; exact absurd hk (by simp)
      · simp [hki, hk]

theorem rs_pathInv_reach {n ℓ : ℕ} (S : Finset (Fin n → Bool)) (hS : IsResistant S)
    (a : Fin n → Bool) {ι : Fin ℓ → Fin n} (hP : IsStraightInfeasiblePath S a ι) (c : Fin n)
    (hc : ∀ q, ι q ≠ c) :
    ∀ m j p, j + m ≤ ℓ → PathInv S a ι c j p →
      ∃ p', PathInv S a ι c (j + m) p' ∧ ∀ k, p k = true → p' k = true := by
  intro m
  induction m with
  | zero => intro j p _ hp; exact ⟨p, hp, fun k hk => hk⟩
  | succ m ih =>
    intro j p hjm hp
    obtain ⟨p', hp', hle⟩ := ih j p (by omega) hp
    obtain ⟨p'', hp'', hle'⟩ := rs_pathInv_step S hS a hP.1 c hc ⟨j + m, by omega⟩
      (hP.2 _ (by simp; omega)) p' hp'
    exact ⟨p'', by simpa [Nat.add_assoc] using hp'', fun k hk => hle' k (hle k hk)⟩

/-- Path propagation (Lemma 4.10) for a general coordinate `c` avoided by the path. -/
theorem rs_path_propagation {n ℓ : ℕ} (S : Finset (Fin n → Bool)) (hS : IsResistant S)
    (a : Fin n → Bool) (ι : Fin ℓ → Fin n) (hP : IsStraightInfeasiblePath S a ι) (c : Fin n)
    (hc : ∀ q, ι q ≠ c) (ha : vxor a (unitVec c) ∈ S)
    (hb : vxor (pathVertex a ι ℓ) (unitVec c) ∈ S) :
    ∀ j ≤ ℓ, vxor (pathVertex a ι j) (unitVec c) ∈ S := by
  intro j hj
  have h0 : PathInv S a ι c 0 (unitVec c) := by
    refine ⟨?_, by simp, fun k hk => Or.inl (by simpa using hk)⟩
    rw [rs_pathVertex_zero, rs_vxor_comm]
    exact rs_validPair_unitVec S a c (by simpa [rs_pathVertex_zero] using hP.2 0 (by omega)) ha
  obtain ⟨pj, hpj, hle1⟩ := rs_pathInv_reach S hS a hP c hc j 0 _ (by omega) h0
  rw [Nat.zero_add] at hpj
  obtain ⟨pl, hpl, hle2⟩ := rs_pathInv_reach S hS a hP c hc (ℓ - j) j pj (by omega) hpj
  rw [Nat.add_sub_cancel' hj] at hpl
  -- at `b`, both `pl` and `e_c` are minimal points of `S △ b` containing `c`
  have hbv := rs_validPair_unitVec S _ c (hP.2 ℓ le_rfl) hb
  have hm1 := hpl.1.2.2
  rw [rs_vxor_vxor_cancel] at hm1
  have hm2 := hbv.2.2
  have he : vxor (vxor (pathVertex a ι ℓ) (unitVec c)) (pathVertex a ι ℓ) = unitVec c := by
    funext k; simp; cases pathVertex a ι ℓ k <;> simp
  rw [he] at hm2
  have hpl_eq : pl = unitVec c := by
    by_contra hne
    exact hS _ pl (unitVec c) hm1 hm2 hne c ⟨hpl.2.1, by simp⟩
  have hpj_eq : pj = unitVec c := by
    funext k
    by_cases hk : k = c
    · subst hk; simp [hpj.2.1]
    · have := hle2 k; rw [hpl_eq] at this
      simp [hk] at this ⊢; simpa using this
  have := hpj.1.2.1
  rw [hpj_eq, rs_vxor_comm] at this
  exact this

/-- Membership in `S₁ ∗ {0}`. -/
theorem rs_mem_reflProd_zero {m : ℕ} (S₁ : Finset (Fin m → Bool)) (z : Fin (m + 1) → Bool) :
    z ∈ reflProd (n₂ := 1) S₁ {fun _ => false} ↔ (Fin.init z ∈ S₁ ↔ z (Fin.last m) = false) := by
  unfold reflProd
  have hl : (fun j : Fin 1 => z (Fin.natAdd m j)) ∈ ({fun _ => false} : Finset (Fin 1 → Bool)) ↔
      z (Fin.last m) = false := by
    rw [Finset.mem_singleton]
    constructor
    · intro h; exact congrFun h 0
    · intro h; funext j; rw [Subsingleton.elim j 0]; exact h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hl]
  change ((Fin.init z ∈ S₁ ∧ _) ∨ (Fin.init z ∉ S₁ ∧ ¬ _)) ↔ _
  tauto

theorem rs_forall_fin4 {P : (Fin 4 → Bool) → Prop} :
    (∀ x, P x) ↔ ∀ b0 b1 b2 b3 : Bool, P ![b0, b1, b2, b3] := by
  constructor
  · intro h b0 b1 b2 b3; exact h _
  · intro h x
    have : x = ![x 0, x 1, x 2, x 3] := by funext i; fin_cases i <;> rfl
    rw [this]; exact h _ _ _ _

/-! ### Helpers first proved in proposition_6_1 -/

/-- Local fragile lemma (F): at `x ∉ S`, if `x△e_p, x△e_q, x△e_r ∉ S`, then `x△e_p△e_q` and
`x△e_q△e_r` cannot both be feasible (two minimal points of `S △ x` sharing `q`). -/
theorem rs_local_fragile {n : ℕ} (S : Finset (Fin n → Bool)) (hS : IsResistant S)
    (x : Fin n → Bool) (p q r : Fin n) (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r)
    (h0 : x ∉ S) (hp : vxor x (unitVec p) ∉ S) (hq : vxor x (unitVec q) ∉ S)
    (hr : vxor x (unitVec r) ∉ S)
    (hpq' : vxor x (vxor (unitVec p) (unitVec q)) ∈ S)
    (hqr' : vxor x (vxor (unitVec q) (unitVec r)) ∈ S) : False := by
  -- a two-point support {u, v} with x, x△e_u, x△e_v ∉ S gives a minimal point of S △ x
  have key : ∀ u v : Fin n, u ≠ v → vxor x (unitVec u) ∉ S → vxor x (unitVec v) ∉ S →
      vxor x (vxor (unitVec u) (unitVec v)) ∈ S →
      IsMinimalPoint (twist S x) (vxor (unitVec u) (unitVec v)) := by
    intro u v huv hu hv huv'
    rw [rs_isMinimalPoint_twist]
    refine ⟨by rw [rs_vxor_comm]; exact huv', fun c hc hle => ?_⟩
    have hsupp : ∀ i, i ≠ u → i ≠ v → c i = false := by
      intro i hiu hiv
      by_contra h
      have := hle i (by simpa using h)
      simp [hiu, hiv] at this
    have hcu : c = fun i => (decide (i = u) && c u) || (decide (i = v) && c v) := by
      funext i
      by_cases hiu : i = u
      · subst hiu; simp [huv]
      · by_cases hiv : i = v
        · subst hiv; simp [hiu]
        · simp [hiu, hiv, hsupp i hiu hiv]
    rw [rs_vxor_comm] at hc
    cases h1 : c u <;> cases h2 : c v <;> rw [h1, h2] at hcu <;> subst hcu
    · exact absurd (by simpa using hc) h0
    · apply absurd _ hv; convert hc using 1; funext i; simp
    · apply absurd _ hu; convert hc using 1; funext i; simp
    · funext i
      by_cases hiu : i = u
      · subst hiu; simp [huv]
      · simp [hiu]
  have m1 := key p q hpq hp hq hpq'
  have m2 := key q r hqr hq hr hqr'
  refine hS x _ _ m1 m2 ?_ q ⟨by simp [hpq.symm], by simp [hqr]⟩
  intro h
  have := congrFun h p
  simp [hpq, hpr] at this

theorem rs_pathVertex_vxor {n ℓ : ℕ} (c d : Fin n → Bool) (ι : Fin ℓ → Fin n) (k : ℕ) :
    pathVertex (vxor c d) ι k = vxor (pathVertex c ι k) d := by
  funext i; simp only [pathVertex, rs_vxor_apply]
  cases c i <;> cases d i <;> cases chi (seqPrefix ι k) i <;> rfl

theorem rs_mem_seqPrefix_cons {n ℓ : ℕ} (j : Fin n) (ι : Fin ℓ → Fin n) (k : ℕ) (i : Fin n) :
    i ∈ seqPrefix (Fin.cons j ι : Fin (ℓ + 1) → Fin n) (k + 1) ↔ i = j ∨ i ∈ seqPrefix ι k := by
  simp only [rs_mem_seqPrefix]
  constructor
  · rintro ⟨q, hq, rfl⟩
    cases q using Fin.cases with
    | zero => left; simp
    | succ q => right; exact ⟨q, by simp at hq; omega, by simp⟩
  · rintro (rfl | ⟨q, hq, rfl⟩)
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨q.succ, by simp; omega, by simp⟩

/-- Prepending direction `j` to a path from `c`: vertex `k + 1` is vertex `k` of `ι` flipped at `j`. -/
theorem rs_pathVertex_cons {n ℓ : ℕ} (c : Fin n → Bool) (j : Fin n) (ι : Fin ℓ → Fin n)
    (hj : ∀ q, ι q ≠ j) (k : ℕ) :
    pathVertex c (Fin.cons j ι : Fin (ℓ + 1) → Fin n) (k + 1) =
      vxor (pathVertex c ι k) (unitVec j) := by
  have hjn : j ∉ seqPrefix ι k := by
    rw [rs_mem_seqPrefix]; rintro ⟨q, -, hq⟩; exact hj q hq
  funext i
  simp only [pathVertex, rs_vxor_apply, rs_chi_apply, rs_unitVec_apply, rs_mem_seqPrefix_cons]
  by_cases hi : i = j
  · subst hi; simp [hjn]
  · simp [hi]

theorem rs_mem_seqPrefix_snoc {n ℓ : ℕ} (ι : Fin ℓ → Fin n) (j : Fin n) (k : ℕ) (i : Fin n) :
    i ∈ seqPrefix (Fin.snoc ι j : Fin (ℓ + 1) → Fin n) k ↔
      i ∈ seqPrefix ι k ∨ (ℓ < k ∧ i = j) := by
  simp only [rs_mem_seqPrefix]
  constructor
  · rintro ⟨q, hq, rfl⟩
    cases q using Fin.lastCases with
    | last => right; simp at hq ⊢; omega
    | cast q => left; exact ⟨q, by simpa using hq, by simp⟩
  · rintro (⟨q, hq, rfl⟩ | ⟨hk, rfl⟩)
    · exact ⟨q.castSucc, by simpa using hq, by simp⟩
    · exact ⟨Fin.last ℓ, by simpa using hk, by simp⟩

theorem rs_pathVertex_snoc_le {n ℓ : ℕ} (a : Fin n → Bool) (ι : Fin ℓ → Fin n) (j : Fin n)
    (k : ℕ) (hk : k ≤ ℓ) :
    pathVertex a (Fin.snoc ι j : Fin (ℓ + 1) → Fin n) k = pathVertex a ι k := by
  funext i
  simp only [pathVertex, rs_vxor_apply, rs_chi_apply, rs_mem_seqPrefix_snoc]
  have : ¬ ℓ < k := by omega
  simp [this]

theorem rs_pathVertex_snoc_last {n ℓ : ℕ} (a : Fin n → Bool) (ι : Fin ℓ → Fin n) (j : Fin n)
    (hj : ∀ q, ι q ≠ j) :
    pathVertex a (Fin.snoc ι j : Fin (ℓ + 1) → Fin n) (ℓ + 1) =
      vxor (pathVertex a ι ℓ) (unitVec j) := by
  have hjn : j ∉ seqPrefix ι (ℓ + 1) := by
    rw [rs_mem_seqPrefix]; rintro ⟨q, -, hq⟩; exact hj q hq
  have hpre : seqPrefix ι (ℓ + 1) = seqPrefix ι ℓ := by
    ext i; simp only [rs_mem_seqPrefix]
    exact ⟨fun ⟨q, _, h⟩ => ⟨q, q.isLt, h⟩, fun ⟨q, _, h⟩ => ⟨q, by omega, h⟩⟩
  funext i
  simp only [pathVertex, rs_vxor_apply, rs_chi_apply, rs_unitVec_apply, rs_mem_seqPrefix_snoc]
  rw [← hpre]
  by_cases hi : i = j
  · subst hi; simp [hjn]
  · simp [hi]

/-- Extend a straight infeasible path at the front by an unused direction `j`. -/
theorem rs_isip_cons {n ℓ : ℕ} (S : Finset (Fin n → Bool)) (a : Fin n → Bool)
    (ι : Fin ℓ → Fin n) (hP : IsStraightInfeasiblePath S a ι) (j : Fin n) (hj : ∀ q, ι q ≠ j)
    (h : vxor a (unitVec j) ∉ S) :
    IsStraightInfeasiblePath S (vxor a (unitVec j)) (Fin.cons j ι : Fin (ℓ + 1) → Fin n) := by
  refine ⟨Fin.cons_injective_iff.2 ⟨by rintro ⟨q, hq⟩; exact hj q hq, hP.1⟩, ?_⟩
  intro k hk
  cases k with
  | zero => rw [rs_pathVertex_zero]; exact h
  | succ k =>
    rw [rs_pathVertex_cons _ _ _ hj, rs_pathVertex_vxor, rs_vxor_vxor_cancel]
    exact hP.2 k (by omega)

/-- Extend a straight infeasible path at the back by an unused direction `j`. -/
theorem rs_isip_snoc {n ℓ : ℕ} (S : Finset (Fin n → Bool)) (a : Fin n → Bool)
    (ι : Fin ℓ → Fin n) (hP : IsStraightInfeasiblePath S a ι) (j : Fin n) (hj : ∀ q, ι q ≠ j)
    (h : vxor (pathVertex a ι ℓ) (unitVec j) ∉ S) :
    IsStraightInfeasiblePath S a (Fin.snoc ι j : Fin (ℓ + 1) → Fin n) := by
  refine ⟨?_, ?_⟩
  · intro p q hpq
    cases p using Fin.lastCases with
    | last =>
      cases q using Fin.lastCases with
      | last => rfl
      | cast q => simp at hpq; exact absurd hpq.symm (hj q)
    | cast p =>
      cases q using Fin.lastCases with
      | last => simp at hpq; exact absurd hpq (hj p)
      | cast q => simp at hpq; rw [hP.1 hpq]
  · intro k hk
    by_cases hkl : k ≤ ℓ
    · rw [rs_pathVertex_snoc_le _ _ _ _ hkl]; exact hP.2 k hkl
    · obtain rfl : k = ℓ + 1 := by omega
      rw [rs_pathVertex_snoc_last _ _ _ hj]; exact h

/-! ### Straight circuits (first proved in lemma_5_1) -/

theorem rs_mem_seqSuffix {n ℓ : ℕ} (ι : Fin ℓ → Fin n) (j : ℕ) (k : Fin n) :
    k ∈ seqSuffix ι j ↔ ∃ q : Fin ℓ, j ≤ q.val ∧ ι q = k := by
  unfold seqSuffix; simp

theorem rs_decide_xor (A B : Prop) [Decidable A] [Decidable B] :
    (decide A ^^ decide B) = decide (¬(A ↔ B)) := by
  by_cases hA : A <;> by_cases hB : B <;> simp [hA, hB]

theorem rs_mod_cases {t M : ℕ} (h : t < 2 * M) :
    (t % M = t ∧ t < M) ∨ (t % M = t - M ∧ M ≤ t) := by
  by_cases ht : t < M
  · exact Or.inl ⟨Nat.mod_eq_of_lt ht, ht⟩
  · right
    refine ⟨?_, by omega⟩
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- Vertex `s` of the straight circuit `(v₀ : ι)`, `ι` of length `L`; periodic with period `2L`. -/
def circVert {n L : ℕ} (v₀ : Fin n → Bool) (ι : Fin L → Fin n) (s : ℕ) : Fin n → Bool :=
  fun c => xor (v₀ c)
    (decide (∃ p : Fin L, ι p = c ∧ p.val < s % (2 * L) ∧ s % (2 * L) ≤ p.val + L))

theorem rs_circVert_apply {n L : ℕ} (v₀ : Fin n → Bool) {ι : Fin L → Fin n}
    (hι : Function.Injective ι) (s : ℕ) (p : Fin L) :
    circVert v₀ ι s (ι p) =
      xor (v₀ (ι p)) (decide (p.val < s % (2 * L) ∧ s % (2 * L) ≤ p.val + L)) := by
  unfold circVert
  congr 1
  apply decide_eq_decide.2
  constructor
  · rintro ⟨q, hq, h⟩; rw [hι hq] at h; exact h
  · intro h; exact ⟨p, rfl, h⟩

theorem rs_circVert_apply_of_not {n L : ℕ} (v₀ : Fin n → Bool) (ι : Fin L → Fin n) (s : ℕ)
    (c : Fin n) (hc : ∀ p, ι p ≠ c) : circVert v₀ ι s c = v₀ c := by
  unfold circVert; simp [hc]

theorem rs_circVert_mod {n L : ℕ} (v₀ : Fin n → Bool) (ι : Fin L → Fin n) (s : ℕ) :
    circVert v₀ ι (s % (2 * L)) = circVert v₀ ι s := by
  unfold circVert; simp

theorem rs_circVert_add_period {n L : ℕ} (v₀ : Fin n → Bool) (ι : Fin L → Fin n) (s : ℕ) :
    circVert v₀ ι (s + 2 * L) = circVert v₀ ι s := by
  unfold circVert; simp [Nat.add_mod_right]

theorem rs_circVert_zero {n L : ℕ} (v₀ : Fin n → Bool) (ι : Fin L → Fin n) :
    circVert v₀ ι 0 = v₀ := by
  funext c; unfold circVert; simp

/-- One step along the circuit: `K_{s+1} = K_s △ e_{ι (s mod L)}`. -/
theorem rs_circVert_step {n L : ℕ} (v₀ : Fin n → Bool) {ι : Fin L → Fin n}
    (hι : Function.Injective ι) (hL : 0 < L) (s : ℕ) :
    circVert v₀ ι (s + 1) = vxor (circVert v₀ ι s) (unitVec (ι ⟨s % L, Nat.mod_lt _ hL⟩)) := by
  funext c
  by_cases hc : ∃ p, ι p = c
  · obtain ⟨p, rfl⟩ := hc
    rw [rs_vxor_apply, rs_circVert_apply _ hι, rs_circVert_apply _ hι, rs_unitVec_apply]
    have hpq : (ι p = ι ⟨s % L, Nat.mod_lt _ hL⟩) ↔ p.val = s % L :=
      hι.eq_iff.trans Fin.ext_iff
    simp only [hpq]
    clear hpq
    rw [← Nat.mod_add_mod s (2 * L) 1]
    have hm : s % L = s % (2 * L) % L := (Nat.mod_mod_of_dvd s (dvd_mul_left L 2)).symm
    have ht : s % (2 * L) < 2 * L := Nat.mod_lt _ (by omega)
    have hp := p.isLt
    generalize s % L = r at *
    generalize s % (2 * L) = t at *
    subst hm
    rw [Bool.xor_assoc]
    congr 1
    rcases rs_mod_cases (M := 2 * L) (t := t + 1) (by omega) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
    rcases rs_mod_cases (M := L) (t := t) (by omega) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
    rw [h1, h2, rs_decide_xor, decide_eq_decide] <;> omega
  · push_neg at hc
    rw [rs_vxor_apply, rs_circVert_apply_of_not _ _ _ _ hc, rs_circVert_apply_of_not _ _ _ _ hc,
      rs_unitVec_apply]
    have hne : c ≠ ι ⟨s % L, Nat.mod_lt _ hL⟩ := fun h => hc _ h.symm
    simp [hne]

/-- The arc of length `m` from `K_s`: coordinates `ι (s mod L), ι (s+1 mod L), …`. -/
def arcSeq {n L : ℕ} (ι : Fin L → Fin n) (hL : 0 < L) (s m : ℕ) : Fin m → Fin n :=
  fun q => ι ⟨(s + q.val) % L, Nat.mod_lt _ hL⟩

theorem rs_arcSeq_injective {n L : ℕ} {ι : Fin L → Fin n} (hι : Function.Injective ι)
    (hL : 0 < L) (s m : ℕ) (hm : m ≤ L) : Function.Injective (arcSeq ι hL s m) := by
  intro q q' h
  have h1 := congrArg Fin.val (hι h)
  simp only at h1
  have h2 : q.val ≡ q'.val [MOD L] := Nat.ModEq.add_left_cancel' s h1
  unfold Nat.ModEq at h2
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
  exact Fin.ext h2

/-- Vertex `j` of the arc from `K_s` is `K_{s+j}`. -/
theorem rs_arc_vertex {n L : ℕ} (v₀ : Fin n → Bool) {ι : Fin L → Fin n}
    (hι : Function.Injective ι) (hL : 0 < L) (s m : ℕ) (hm : m ≤ L) :
    ∀ j ≤ m, pathVertex (circVert v₀ ι s) (arcSeq ι hL s m) j = circVert v₀ ι (s + j) := by
  intro j
  induction j with
  | zero => intro _; rw [rs_pathVertex_zero]; rfl
  | succ j ih =>
    intro hj
    rw [rs_pathVertex_succ _ (rs_arcSeq_injective hι hL s m hm) ⟨j, by omega⟩, ih (by omega),
      ← Nat.add_assoc, rs_circVert_step _ hι hL]
    rfl

theorem rs_circVert_prefix {n L : ℕ} (v₀ : Fin n → Bool) {ι : Fin L → Fin n}
    (hι : Function.Injective ι) (j : ℕ) (hj : j ≤ L) (hL : 0 < L) :
    circVert v₀ ι j = vxor v₀ (chi (seqPrefix ι j)) := by
  funext c
  by_cases hc : ∃ p, ι p = c
  · obtain ⟨p, rfl⟩ := hc
    rw [rs_circVert_apply _ hι, rs_vxor_apply, rs_chi_apply, Nat.mod_eq_of_lt (by omega)]
    congr 1; apply decide_eq_decide.2
    rw [rs_mem_seqPrefix]
    constructor
    · intro h; exact ⟨p, h.1, rfl⟩
    · rintro ⟨q, hq, h⟩; rw [hι h] at hq; exact ⟨hq, by omega⟩
  · push_neg at hc
    rw [rs_circVert_apply_of_not _ _ _ _ hc, rs_vxor_apply, rs_chi_apply]
    simp [rs_mem_seqPrefix, hc]

theorem rs_circVert_suffix {n L : ℕ} (v₀ : Fin n → Bool) {ι : Fin L → Fin n}
    (hι : Function.Injective ι) (j : ℕ) (hj : j ≤ L) :
    circVert v₀ ι (L + j) = vxor v₀ (chi (seqSuffix ι j)) := by
  funext c
  by_cases hc : ∃ p, ι p = c
  · obtain ⟨p, rfl⟩ := hc
    have hp := p.isLt
    rw [rs_circVert_apply _ hι, rs_vxor_apply, rs_chi_apply]
    congr 1; apply decide_eq_decide.2
    rw [rs_mem_seqSuffix]
    have e : (∃ q : Fin L, j ≤ q.val ∧ ι q = ι p) ↔ j ≤ p.val :=
      ⟨fun ⟨q, hq, h⟩ => hι h ▸ hq, fun h => ⟨p, h, rfl⟩⟩
    rw [e]
    rcases rs_mod_cases (M := 2 * L) (t := L + j) (by omega) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
      rw [h1] <;> omega
  · push_neg at hc
    rw [rs_circVert_apply_of_not _ _ _ _ hc, rs_vxor_apply, rs_chi_apply]
    simp [rs_mem_seqSuffix, hc]

theorem rs_circVert_mem {n L : ℕ} (v₀ : Fin n → Bool) {ι : Fin L → Fin n}
    (hι : Function.Injective ι) (hL : 0 < L) (s : ℕ) :
    circVert v₀ ι s ∈ circuitVerts v₀ ι := by
  rw [← rs_circVert_mod]
  have ht : s % (2 * L) < 2 * L := Nat.mod_lt _ (by omega)
  generalize s % (2 * L) = t at *
  unfold circuitVerts
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
  by_cases h : t ≤ L
  · exact Or.inl ⟨t, Finset.mem_range.2 (by omega), (rs_circVert_prefix _ hι t h hL).symm⟩
  · refine Or.inr ⟨t - L, Finset.mem_range.2 (by omega), ?_⟩
    rw [← rs_circVert_suffix _ hι _ (by omega)]; congr 1; omega

theorem rs_exists_circVert {n L : ℕ} (v₀ : Fin n → Bool) {ι : Fin L → Fin n}
    (hι : Function.Injective ι) (hL : 0 < L) (w : Fin n → Bool) (hw : w ∈ circuitVerts v₀ ι) :
    ∃ s, w = circVert v₀ ι s := by
  unfold circuitVerts at hw
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hw
  rcases hw with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ <;> rw [Finset.mem_range] at hj
  · exact ⟨j, (rs_circVert_prefix _ hι j (by omega) hL).symm⟩
  · exact ⟨L + j, (rs_circVert_suffix _ hι j (by omega)).symm⟩

/-- `ι` of length `n − 1`, injective and avoiding `ℓ`, hits every other coordinate. -/
theorem rs_seq_surj {n L : ℕ} {ι : Fin L → Fin n} (hι : Function.Injective ι) (ℓ : Fin n)
    (hlast : ∀ p, ι p ≠ ℓ) (hLn : L + 1 = n) : ∀ c, c ≠ ℓ → ∃ p, ι p = c := by
  have hsub : Finset.univ.image ι ⊆ Finset.univ.erase ℓ := by
    intro x hx; simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
    obtain ⟨p, rfl⟩ := hx; simp [hlast p]
  have hcard : (Finset.univ.erase ℓ).card ≤ (Finset.univ.image ι).card := by
    rw [Finset.card_image_of_injective _ hι, Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp; omega
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  intro c hc
  have : c ∈ Finset.univ.image ι := heq ▸ (by simp [hc])
  simpa using this

/-- The antipode of `K_s △ e_ℓ` is `K_{s+L}` for a circuit in the plane `x_ℓ = 0` using
every other coordinate. -/
theorem rs_circVert_antipode {n L : ℕ} (v₀ : Fin n → Bool) {ι : Fin L → Fin n}
    (hι : Function.Injective ι) (ℓ : Fin n) (hlast : ∀ p, ι p ≠ ℓ)
    (hsurj : ∀ c, c ≠ ℓ → ∃ p, ι p = c) (hv : v₀ ℓ = false) (s : ℕ) :
    cmpl (vxor (circVert v₀ ι s) (unitVec ℓ)) = circVert v₀ ι (s + L) := by
  funext c
  by_cases hc : c = ℓ
  · subst hc
    have hn : ∀ p, ι p ≠ c := hlast
    rw [rs_cmpl_apply, rs_vxor_apply, rs_circVert_apply_of_not _ _ _ _ hn,
      rs_circVert_apply_of_not _ _ _ _ hn, hv]
    simp
  · obtain ⟨p, rfl⟩ := hsurj c hc
    have hp := p.isLt
    rw [rs_cmpl_apply, rs_vxor_apply, rs_circVert_apply _ hι, rs_circVert_apply _ hι,
      rs_unitVec_apply, ← Nat.mod_add_mod s (2 * L) L]
    simp only [hlast p, decide_false, Bool.xor_false]
    have ht : s % (2 * L) < 2 * L := Nat.mod_lt _ (by omega)
    generalize s % (2 * L) = t at *
    rcases rs_mod_cases (M := 2 * L) (t := t + L) (by omega) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
    rw [h1] <;> cases v₀ (ι p) <;> simp only [Bool.false_xor, Bool.true_xor, Bool.not_not] <;>
      rw [Bool.eq_iff_iff] <;> simp <;> omega

/-- The arc `K_{s0}, …, K_{s0+L-1}` with `s0 = p + 1 + eL` avoids coordinate `ι p`. -/
theorem rs_arcSeq_avoid {n L : ℕ} {ι : Fin L → Fin n} (hι : Function.Injective ι)
    (hL : 0 < L) (p : Fin L) (e a m : ℕ) (ha : p.val + 1 + e * L ≤ a)
    (ham : a + m ≤ p.val + 1 + e * L + (L - 1)) : ∀ q, arcSeq ι hL a m q ≠ ι p := by
  intro q h
  have h1 := congrArg Fin.val (hι h)
  simp only at h1
  have hq := q.isLt
  have hp := p.isLt
  rw [show a + q.val = (p.val + 1 + (a - (p.val + 1 + e * L) + q.val)) + e * L by omega,
    Nat.add_mul_mod_self_right] at h1
  rcases rs_mod_cases (M := L) (t := p.val + 1 + (a - (p.val + 1 + e * L) + q.val)) (by omega)
    with ⟨h2, _⟩ | ⟨h2, _⟩ <;> omega

/-- Step at `p + eL`: flipping `K_{p+1+eL}` at `ι p` gives `K_{p+eL}`. -/
theorem rs_circVert_flip {n L : ℕ} (v₀ : Fin n → Bool) {ι : Fin L → Fin n}
    (hι : Function.Injective ι) (hL : 0 < L) (p : Fin L) (e : ℕ) :
    vxor (circVert v₀ ι (p.val + e * L + 1)) (unitVec (ι p)) = circVert v₀ ι (p.val + e * L) := by
  rw [rs_circVert_step _ hι hL]
  have : (⟨(p.val + e * L) % L, Nat.mod_lt _ hL⟩ : Fin L) = p := by
    ext; simp [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.isLt]
  rw [this, rs_vxor_vxor_cancel]

/-- Claim of Lemma 5.1 on one arc: `K_{s0+t} △ e_{ι p} ∉ S` forces its `e_ℓ`-lift into `S`. -/
theorem rs_claim_arc {n L : ℕ} (S : Finset (Fin n → Bool)) (hS : IsResistant S)
    (v₀ : Fin n → Bool) {ι : Fin L → Fin n} (hι : Function.Injective ι) (hL : 0 < L)
    (ℓ : Fin n) (hlast : ∀ p, ι p ≠ ℓ) (hinf : ∀ s, circVert v₀ ι s ∉ S)
    (hlift : ∀ s, vxor (circVert v₀ ι s) (unitVec ℓ) ∈ S) (p : Fin L) (e t : ℕ)
    (ht : t ≤ L - 1)
    (hw : vxor (circVert v₀ ι (p.val + 1 + e * L + t)) (unitVec (ι p)) ∉ S) :
    vxor (vxor (circVert v₀ ι (p.val + 1 + e * L + t)) (unitVec (ι p))) (unitVec ℓ) ∈ S := by
  set K := circVert v₀ ι with hK
  set s0 := p.val + 1 + e * L with hs0
  set i := ι p with hi
  have hil : i ≠ ℓ := hlast p
  have hav := rs_arcSeq_avoid hι hL p e
  have hstart : vxor (K s0) (unitVec i) = K (p.val + e * L) := by
    rw [show s0 = p.val + e * L + 1 by omega]; exact rs_circVert_flip v₀ hι hL p e
  have hend : vxor (K (s0 + (L - 1))) (unitVec i) = K (s0 + L) := by
    have := rs_circVert_flip v₀ hι hL p (e + 1)
    rw [show p.val + (e + 1) * L + 1 = s0 + L by rw [hs0, Nat.add_mul]; omega,
      show p.val + (e + 1) * L = s0 + (L - 1) by rw [hs0, Nat.add_mul]; omega] at this
    show vxor (circVert v₀ ι (s0 + (L - 1))) (unitVec (ι p)) = circVert v₀ ι (s0 + L)
    rw [← this, rs_vxor_vxor_cancel]
  -- the feasible `e_i`-lifts of the arc cannot lie on both sides of position `t`
  have hdich : (∀ j < t, vxor (K (s0 + j)) (unitVec i) ∉ S) ∨
      (∀ j, t < j → j ≤ L - 1 → vxor (K (s0 + j)) (unitVec i) ∉ S) := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨⟨j1, hj1, h1⟩, ⟨j2, hj2, hj2', h2⟩⟩ := hcon
    have hv := rs_arc_vertex v₀ hι hL (s0 + j1) (j2 - j1) (by omega)
    have hP : IsStraightInfeasiblePath S (K (s0 + j1)) (arcSeq ι hL (s0 + j1) (j2 - j1)) :=
      ⟨rs_arcSeq_injective hι hL _ _ (by omega), fun k hk => by rw [hv k hk]; exact hinf _⟩
    have := rs_path_propagation S hS _ _ hP i (hav _ _ (by omega) (by omega)) h1
      (by rw [hv _ le_rfl, show s0 + j1 + (j2 - j1) = s0 + j2 by omega]; exact h2)
      (t - j1) (by omega)
    rw [hv _ (by omega), show s0 + j1 + (t - j1) = s0 + t by omega] at this
    exact hw this
  have hc : ∀ q : Fin L, ι q ≠ ℓ := hlast
  rcases hdich with hA | hB
  · -- path `K_{s0-1}, lifts of K_{s0}, …, K_{s0+t}` then `K_{s0+t}`
    set σ := arcSeq ι hL s0 t
    have hv := rs_arc_vertex v₀ hι hL s0 t (by omega)
    have hpv : ∀ j ≤ t, pathVertex (vxor (K s0) (unitVec i)) σ j = vxor (K (s0 + j)) (unitVec i) := by
      intro j hj; rw [rs_pathVertex_vxor, hv j hj]
    have hP0 : IsStraightInfeasiblePath S (vxor (K s0) (unitVec i)) σ := by
      refine ⟨rs_arcSeq_injective hι hL _ _ (by omega), fun j hj => ?_⟩
      rw [hpv j hj]
      rcases Nat.lt_or_ge j t with h | h
      · exact hA j h
      · rw [show j = t by omega]; exact hw
    have hσi : ∀ q, σ q ≠ i := hav s0 t le_rfl (by omega)
    have hlastv : vxor (pathVertex (vxor (K s0) (unitVec i)) σ t) (unitVec i) = K (s0 + t) := by
      rw [hpv t le_rfl, rs_vxor_vxor_cancel]
    have hP1 := rs_isip_snoc S _ σ hP0 i hσi (by rw [hlastv]; exact hinf _)
    have hcl : ∀ q, (Fin.snoc σ i : Fin (t + 1) → Fin n) q ≠ ℓ := by
      intro q
      cases q using Fin.lastCases with
      | last => simpa using hil
      | cast q => simpa [σ, arcSeq] using hc _
    have := rs_path_propagation S hS _ _ hP1 ℓ hcl
      (by rw [hstart]; exact hlift _)
      (by rw [rs_pathVertex_snoc_last _ _ _ hσi, hlastv]; exact hlift _) t (by omega)
    rw [rs_pathVertex_snoc_le _ _ _ _ le_rfl, hpv t le_rfl] at this
    exact this
  · -- path `K_{s0+t}, w, lifts of K_{s0+t+1}, …, K_{s0+L-1}`
    set m := L - 1 - t
    set σ := arcSeq ι hL (s0 + t) m
    set x := K (s0 + t)
    set w := vxor x (unitVec i)
    have hv := rs_arc_vertex v₀ hι hL (s0 + t) m (by omega)
    have hpv : ∀ k ≤ m, pathVertex w σ k = vxor (K (s0 + t + k)) (unitVec i) := by
      intro k hk; rw [rs_pathVertex_vxor, hv k hk]
    have hσi : ∀ q, σ q ≠ i := hav (s0 + t) m (by omega) (by omega)
    have hP0 : IsStraightInfeasiblePath S w σ := by
      refine ⟨rs_arcSeq_injective hι hL _ _ (by omega), fun k hk => ?_⟩
      rw [hpv k hk]
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; exact hw
      · rw [Nat.add_assoc]; exact hB (t + k) (by omega) (by omega)
    have hwx : vxor w (unitVec i) = x := rs_vxor_vxor_cancel _ _
    have hP1 := rs_isip_cons S w σ hP0 i hσi (by rw [hwx]; exact hinf _)
    have hcl : ∀ q, (Fin.cons i σ : Fin (m + 1) → Fin n) q ≠ ℓ := by
      intro q
      cases q using Fin.cases with
      | zero => simpa using hil
      | succ q => simpa [σ, arcSeq] using hc _
    have := rs_path_propagation S hS _ _ hP1 ℓ hcl
      (by rw [hwx]; exact hlift _)
      (by
        rw [rs_pathVertex_cons _ _ _ hσi, rs_pathVertex_vxor, hpv m le_rfl, rs_vxor_vxor_cancel,
          show s0 + t + m = s0 + (L - 1) by omega, hend]
        exact hlift _) 1 (by omega)
    have h0 := rs_pathVertex_cons (vxor w (unitVec i)) i σ hσi 0
    rw [Nat.zero_add] at h0
    rw [h0, rs_pathVertex_zero, rs_vxor_vxor_cancel] at this
    exact this

/-- Claim of Lemma 5.1: for `w = K_s △ e_{ι p}`, `w ∉ S` implies `w △ e_ℓ ∈ S`. -/
theorem rs_claim {n L : ℕ} (S : Finset (Fin n → Bool)) (hS : IsResistant S)
    (v₀ : Fin n → Bool) {ι : Fin L → Fin n} (hι : Function.Injective ι) (hL : 0 < L)
    (ℓ : Fin n) (hlast : ∀ p, ι p ≠ ℓ) (hinf : ∀ s, circVert v₀ ι s ∉ S)
    (hlift : ∀ s, vxor (circVert v₀ ι s) (unitVec ℓ) ∈ S) (s : ℕ) (p : Fin L)
    (hw : vxor (circVert v₀ ι s) (unitVec (ι p)) ∉ S) :
    vxor (vxor (circVert v₀ ι s) (unitVec (ι p))) (unitVec ℓ) ∈ S := by
  have key : ∃ e t, t ≤ L - 1 ∧ circVert v₀ ι (p.val + 1 + e * L + t) = circVert v₀ ι s := by
    rw [← rs_circVert_mod]
    have hs : s % (2 * L) < 2 * L := Nat.mod_lt _ (by omega)
    have hp := p.isLt
    generalize s % (2 * L) = s' at *
    by_cases h1 : p.val + 1 ≤ s' ∧ s' ≤ p.val + L
    · exact ⟨0, s' - p.val - 1, by omega, by congr 1; omega⟩
    · by_cases h2 : s' ≤ p.val
      · refine ⟨1, s' + L - p.val - 1, by omega, ?_⟩
        rw [← rs_circVert_add_period v₀ ι s']; congr 1; omega
      · exact ⟨1, s' - p.val - L - 1, by omega, by congr 1; omega⟩
  obtain ⟨e, t, ht, heq⟩ := key
  rw [← heq] at hw ⊢
  exact rs_claim_arc S hS v₀ hι hL ℓ hlast hinf hlift p e t ht hw

/-- Lemma 5.1 for a circuit `(v₀ : ι)` with `ι` of length `L = n − 1` in the plane `x_ℓ = 0`. -/
theorem rs_straight_circuit {n L : ℕ} (hLn : L + 1 = n) (S : Finset (Fin n → Bool))
    (hS : IsResistant S) (hanti : ¬ HasAntipodal S) (v₀ : Fin n → Bool) (ι : Fin L → Fin n)
    (hK : IsStraightCircuit ι) (ℓ : Fin n)
    (hKinf : ∀ w ∈ circuitVerts v₀ ι, w ∉ S)
    (hKplane : ∀ w ∈ circuitVerts v₀ ι, w ℓ = false)
    (hKlift : ∀ w ∈ circuitVerts v₀ ι, vxor w (unitVec ℓ) ∈ S)
    (u : Fin n → Bool) (hu : u ℓ = false)
    (hadj : ∃ w ∈ circuitVerts v₀ ι, ∃ i : Fin n, u = vxor w (unitVec i)) :
    (u ∉ S ∧ cmpl (vxor u (unitVec ℓ)) ∉ S ∧ vxor u (unitVec ℓ) ∈ S ∧ cmpl u ∈ S) ∨
      (u ∈ S ∧ cmpl (vxor u (unitVec ℓ)) ∈ S ∧ vxor u (unitVec ℓ) ∉ S ∧ cmpl u ∉ S) := by
  obtain ⟨hL2, hι⟩ := hK
  have hL : 0 < L := by omega
  have hmem := rs_circVert_mem v₀ hι hL
  have hinf : ∀ s, circVert v₀ ι s ∉ S := fun s => hKinf _ (hmem s)
  have hlift : ∀ s, vxor (circVert v₀ ι s) (unitVec ℓ) ∈ S := fun s => hKlift _ (hmem s)
  have hplane : ∀ s, circVert v₀ ι s ℓ = false := fun s => hKplane _ (hmem s)
  have hlast : ∀ p, ι p ≠ ℓ := by
    intro p hp
    have h2 := hplane (p.val + 1)
    rw [rs_circVert_step _ hι hL, rs_vxor_apply, hplane, rs_unitVec_apply] at h2
    have : (⟨p.val % L, Nat.mod_lt _ hL⟩ : Fin L) = p := by
      ext; simp [Nat.mod_eq_of_lt p.isLt]
    rw [this, hp] at h2
    simp at h2
  have hsurj := rs_seq_surj hι ℓ hlast hLn
  have hv : v₀ ℓ = false := by have := hplane 0; rwa [rs_circVert_zero] at this
  have hno : ∀ y, y ∈ S → cmpl y ∉ S := fun y hy hc =>
    hanti ⟨y, hy, cmpl y, hc, fun i => by rw [rs_cmpl_apply]; cases y i <;> decide⟩
  obtain ⟨w, hw, i, rfl⟩ := hadj
  obtain ⟨s, rfl⟩ := rs_exists_circVert v₀ hι hL w hw
  have hil : i ≠ ℓ := by
    rintro rfl; rw [rs_vxor_apply, hplane] at hu; simp at hu
  obtain ⟨p, rfl⟩ := hsurj i hil
  have hclaim := rs_claim S hS v₀ hι hL ℓ hlast hinf hlift
  set u := vxor (circVert v₀ ι s) (unitVec (ι p))
  have hu' : cmpl (vxor u (unitVec ℓ)) = vxor (circVert v₀ ι (s + L)) (unitVec (ι p)) := by
    rw [← rs_circVert_antipode v₀ hι ℓ hlast hsurj hv s]
    funext c; simp only [u, rs_cmpl_apply, rs_vxor_apply]
    cases circVert v₀ ι s c <;> cases unitVec (ι p) c <;> cases unitVec ℓ c <;> rfl
  have hu'' : vxor (cmpl (vxor u (unitVec ℓ))) (unitVec ℓ) = cmpl u := by
    funext c; simp only [rs_cmpl_apply, rs_vxor_apply]
    cases u c <;> cases unitVec ℓ c <;> rfl
  have hc2 : cmpl (vxor u (unitVec ℓ)) ∉ S → cmpl u ∈ S := by
    intro h; rw [← hu'']; rw [hu'] at h ⊢; exact hclaim _ p h
  by_cases huS : u ∈ S
  · right
    have h1 : cmpl u ∉ S := hno u huS
    have h2 : cmpl (vxor u (unitVec ℓ)) ∈ S := by
      by_contra h; exact h1 (hc2 h)
    refine ⟨huS, h2, fun h => hno _ h h2, h1⟩
  · left
    have h1 : vxor u (unitVec ℓ) ∈ S := hclaim s p huS
    have h2 : cmpl (vxor u (unitVec ℓ)) ∉ S := hno _ h1
    exact ⟨huS, h2, h1, hc2 h2⟩


def rs_rfourB (y : Fin 4 → Bool) : Bool :=
  let c0 := y 0 != y 1; let c1 := y 1 != y 2; let c2 := y 2 != y 3
  !(c0 && c1) && !(c0 && c2) && !(c1 && c2)

theorem rs_mem_rfour (y : Fin 4 → Bool) : y ∈ Rfour ↔ rs_rfourB y = true := by
  simp only [Rfour, Finset.mem_filter, Finset.mem_univ, true_and]
  revert y
  rw [rs_forall_fin4]
  decide +kernel

/-- Bool-quintuple bridge for `decide +kernel` checks over `{0,1}⁵` (first proved in
Rk1_R5_halfDense_strictlyNonPolar). -/
theorem rs_forall_fin5 {P : (Fin 5 → Bool) → Prop} :
    (∀ x, P x) ↔ ∀ b0 b1 b2 b3 b4 : Bool, P ![b0, b1, b2, b3, b4] := by
  constructor
  · intro h b0 b1 b2 b3 b4; exact h _
  · intro h x
    have : x = ![x 0, x 1, x 2, x 3, x 4] := by funext i; fin_cases i <;> rfl
    rw [this]; exact h _ _ _ _ _

/-- The 16 points of `R₅`. -/
def rs_r5pts : List (Fin 5 → Bool) :=
  [![true, false, false, false, false],
    ![false, true, true, true, false],
    ![true, true, false, false, false],
    ![false, false, true, true, false],
    ![true, true, true, false, false],
    ![false, false, false, true, false],
    ![true, true, true, true, false],
    ![false, false, false, false, false],
    ![false, false, true, false, true],
    ![false, true, false, false, true],
    ![false, true, false, true, true],
    ![false, true, true, false, true],
    ![true, false, false, true, true],
    ![true, false, true, false, true],
    ![true, false, true, true, true],
    ![true, true, false, true, true]]

theorem rs_mem_R5 (z : Fin 5 → Bool) : z ∈ R5 ↔ z ∈ rs_r5pts := by
  unfold R5
  rw [rs_mem_reflProd_zero (m := 4), rs_mem_rfour]
  revert z
  rw [rs_forall_fin5]
  decide +kernel


/-! ### A unit-propagation checker over 64 Boolean variables (first proved in lemma_5_2) -/

abbrev Lit := ℕ × Bool
abbrev Clause := List Lit

def lsat (f : ℕ → Bool) (c : Clause) : Prop := ∃ l ∈ c, f l.1 = l.2

def isT (s : ℕ × ℕ) (l : Lit) : Bool := (if l.2 then s.1 else s.2).testBit l.1
def isF (s : ℕ × ℕ) (l : Lit) : Bool := (if l.2 then s.2 else s.1).testBit l.1

def setL (l : Lit) (s : ℕ × ℕ) : ℕ × ℕ :=
  if l.2 then (s.1 ||| 2 ^ l.1, s.2) else (s.1, s.2 ||| 2 ^ l.1)

def step (c : Clause) (s : ℕ × ℕ) : Option (ℕ × ℕ) :=
  if c.any (isT s) then some s else
  match c.filter (fun l => !isF s l) with
  | [] => none
  | [l] => some (setL l s)
  | _ => some s

def pass : List Clause → ℕ × ℕ → Option (ℕ × ℕ)
  | [], s => some s
  | c :: cs, s => match step c s with
    | none => none
    | some s' => pass cs s'

def up (cls : List Clause) : ℕ → ℕ × ℕ → Option (ℕ × ℕ)
  | 0, s => some s
  | k + 1, s => match pass cls s with
    | none => none
    | some s' => up cls k s'

def check (cls : List Clause) (goals : List Lit) : List Lit → ℕ × ℕ → Bool
  | [], s => match up cls 40 s with
    | none => true
    | some s' => goals.all (isT s')
  | l :: ls, s => (up cls 40 (setL (l.1, !l.2) s)).isNone && check cls goals ls (setL l s)

def Cons (f : ℕ → Bool) (s : ℕ × ℕ) : Prop :=
  ∀ v, (s.1.testBit v = true → f v = true) ∧ (s.2.testBit v = true → f v = false)

theorem isT_sound {f : ℕ → Bool} {s : ℕ × ℕ} (hs : Cons f s) {l : Lit} (h : isT s l = true) :
    f l.1 = l.2 := by
  obtain ⟨v, b⟩ := l
  cases b <;> simp [isT] at h
  · exact (hs v).2 h
  · exact (hs v).1 h

theorem isF_sound {f : ℕ → Bool} {s : ℕ × ℕ} (hs : Cons f s) {l : Lit} (h : isF s l = true) :
    f l.1 ≠ l.2 := by
  obtain ⟨v, b⟩ := l
  cases b <;> simp [isF] at h
  · simp [(hs v).1 h]
  · simp [(hs v).2 h]

theorem setL_cons {f : ℕ → Bool} {s : ℕ × ℕ} (hs : Cons f s) {l : Lit} (h : f l.1 = l.2) :
    Cons f (setL l s) := by
  obtain ⟨v, b⟩ := l
  intro w
  cases b <;> simp only [setL] <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.testBit_or,
    Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]
  · refine ⟨(hs w).1, ?_⟩
    rintro (h' | rfl)
    · exact (hs w).2 h'
    · exact h
  · refine ⟨?_, (hs w).2⟩
    rintro (h' | rfl)
    · exact (hs w).1 h'
    · exact h

theorem step_sound {f : ℕ → Bool} {s : ℕ × ℕ} (hs : Cons f s) {c : Clause} (hc : lsat f c) :
    ∃ s', step c s = some s' ∧ Cons f s' := by
  unfold step
  split_ifs with h
  · exact ⟨s, rfl, hs⟩
  obtain ⟨l0, hl0, hf⟩ := hc
  have hm : l0 ∈ c.filter (fun l => !isF s l) := by
    rw [List.mem_filter]
    refine ⟨hl0, ?_⟩
    cases h' : isF s l0
    · rfl
    · exact absurd hf (isF_sound hs h')
  generalize c.filter (fun l => !isF s l) = r at hm
  match r, hm with
  | [l], hm =>
    rw [List.mem_singleton] at hm; subst hm
    exact ⟨_, rfl, setL_cons hs hf⟩
  | _ :: _ :: _, _ => exact ⟨s, rfl, hs⟩

theorem pass_sound {f : ℕ → Bool} (cls : List Clause) (hcls : ∀ c ∈ cls, lsat f c) :
    ∀ s, Cons f s → ∃ s', pass cls s = some s' ∧ Cons f s' := by
  induction cls with
  | nil => intro s hs; exact ⟨s, rfl, hs⟩
  | cons c cs ih =>
    intro s hs
    obtain ⟨s1, h1, hs1⟩ := step_sound hs (hcls c (by simp))
    obtain ⟨s2, h2, hs2⟩ := ih (fun c hc => hcls c (by simp [hc])) s1 hs1
    exact ⟨s2, by simp [pass, h1, h2], hs2⟩

theorem up_sound {f : ℕ → Bool} (cls : List Clause) (hcls : ∀ c ∈ cls, lsat f c) :
    ∀ k s, Cons f s → ∃ s', up cls k s = some s' ∧ Cons f s' := by
  intro k
  induction k with
  | zero => intro s hs; exact ⟨s, rfl, hs⟩
  | succ k ih =>
    intro s hs
    obtain ⟨s1, h1, hs1⟩ := pass_sound cls hcls s hs
    obtain ⟨s2, h2, hs2⟩ := ih s1 hs1
    exact ⟨s2, by simp [up, h1, h2], hs2⟩

theorem check_sound {f : ℕ → Bool} (cls : List Clause) (hcls : ∀ c ∈ cls, lsat f c)
    (goals : List Lit) : ∀ ps s, Cons f s → check cls goals ps s = true →
      ∀ g ∈ goals, f g.1 = g.2 := by
  intro ps
  induction ps with
  | nil =>
    intro s hs h
    obtain ⟨s', h1, hs'⟩ := up_sound cls hcls 40 s hs
    simp only [check, h1, List.all_eq_true] at h
    exact fun g hg => isT_sound hs' (h g hg)
  | cons l ls ih =>
    intro s hs h
    simp only [check, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    have hl : f l.1 = l.2 := by
      by_contra hne
      have : f l.1 = !l.2 := by cases hb : l.2 <;> simp_all
      obtain ⟨s', h1, _⟩ := up_sound cls hcls 40 _ (setL_cons (l := (l.1, !l.2)) hs this)
      rw [h.1] at h1; cases h1
    exact ih _ (setL_cons hs hl) h.2

theorem cons_zero (f : ℕ → Bool) : Cons f (0, 0) := by
  intro v; simp

/-! ### The compressed 6-cube of (⋆) (first proved in lemma_5_2)
Code `k < 64`: bits 0–3 flip `c 0, …, c 3`, bit 5 flips `ℓ`, bit 4 flips every other coordinate. -/

def cpt {n : ℕ} (w : Fin n → Bool) (c : Fin 4 → Fin n) (ℓ : Fin n) (k : ℕ) : Fin n → Bool :=
  fun j => xor (w j) (if j = c 0 then k.testBit 0 else if j = c 1 then k.testBit 1 else
    if j = c 2 then k.testBit 2 else if j = c 3 then k.testBit 3 else
    if j = ℓ then k.testBit 5 else k.testBit 4)

def rc {n : ℕ} (c : Fin 4 → Fin n) (ℓ : Fin n) (m : ℕ) : Fin n :=
  if m = 0 then c 0 else if m = 1 then c 1 else if m = 2 then c 2 else if m = 3 then c 3 else ℓ

def realB (m : ℕ) : Bool := m == 0 || m == 1 || m == 2 || m == 3 || m == 5

section
variable {n : ℕ} {c : Fin 4 → Fin n} {ℓ : Fin n}

theorem rc_ne (hc : Function.Injective c) (hcl : ∀ m, c m ≠ ℓ) {p q : ℕ}
    (hp : realB p = true) (hq : realB q = true) (hpq : p ≠ q) : rc c ℓ p ≠ rc c ℓ q := by
  simp only [realB, Bool.or_eq_true, beq_iff_eq] at hp hq
  have h := fun a b : Fin 4 => fun hab : a ≠ b => hc.ne hab
  rcases hp with ((((rfl | rfl) | rfl) | rfl) | rfl) <;>
  rcases hq with ((((rfl | rfl) | rfl) | rfl) | rfl) <;> simp [rc] at hpq ⊢ <;>
  first | exact h _ _ (by decide) | exact hcl _ | exact (hcl _).symm

theorem cpt_flip (hc : Function.Injective c) (hcl : ∀ m, c m ≠ ℓ) (w : Fin n → Bool) (k : ℕ)
    {m : ℕ} (hm : realB m = true) :
    vxor (cpt w c ℓ k) (unitVec (rc c ℓ m)) = cpt w c ℓ (k ^^^ 2 ^ m) := by
  have h := fun a b : Fin 4 => fun hab : a ≠ b => hc.ne hab
  have h01 := h 0 1 (by decide); have h02 := h 0 2 (by decide); have h03 := h 0 3 (by decide)
  have h12 := h 1 2 (by decide); have h13 := h 1 3 (by decide); have h23 := h 2 3 (by decide)
  have l0 := hcl 0; have l1 := hcl 1; have l2 := hcl 2; have l3 := hcl 3
  simp only [realB, Bool.or_eq_true, beq_iff_eq] at hm
  funext j
  by_cases e0 : j = c 0
  · subst e0
    rcases hm with ((((rfl | rfl) | rfl) | rfl) | rfl) <;>
      simp only [cpt, rc, rs_vxor_apply, rs_unitVec_apply, Nat.testBit_xor, Nat.testBit_two_pow] <;>
      simp [ h01, h02, h03, l0, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases e1 : j = c 1
  · subst e1
    rcases hm with ((((rfl | rfl) | rfl) | rfl) | rfl) <;>
      simp only [cpt, rc, rs_vxor_apply, rs_unitVec_apply, Nat.testBit_xor, Nat.testBit_two_pow] <;>
      simp [ h01.symm, h12, h13, l1, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases e2 : j = c 2
  · subst e2
    rcases hm with ((((rfl | rfl) | rfl) | rfl) | rfl) <;>
      simp only [cpt, rc, rs_vxor_apply, rs_unitVec_apply, Nat.testBit_xor, Nat.testBit_two_pow] <;>
      simp [ h02.symm, h12.symm, h23, l2, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases e3 : j = c 3
  · subst e3
    rcases hm with ((((rfl | rfl) | rfl) | rfl) | rfl) <;>
      simp only [cpt, rc, rs_vxor_apply, rs_unitVec_apply, Nat.testBit_xor, Nat.testBit_two_pow] <;>
      simp [ h03.symm, h13.symm, h23.symm, l3, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases el : j = ℓ
  · subst el
    rcases hm with ((((rfl | rfl) | rfl) | rfl) | rfl) <;>
      simp only [cpt, rc, rs_vxor_apply, rs_unitVec_apply, Nat.testBit_xor, Nat.testBit_two_pow] <;>
      simp [ l0.symm, l1.symm, l2.symm, l3.symm, Nat.testBit_xor, Nat.testBit_two_pow]
  rcases hm with ((((rfl | rfl) | rfl) | rfl) | rfl) <;>
    simp only [cpt, rc, rs_vxor_apply, rs_unitVec_apply, Nat.testBit_xor, Nat.testBit_two_pow] <;>
    simp [e0, e1, e2, e3, el, Nat.testBit_xor, Nat.testBit_two_pow]

theorem cpt_cmpl (w : Fin n → Bool) (k : ℕ) : cmpl (cpt w c ℓ k) = cpt w c ℓ (k ^^^ 63) := by
  funext j
  have t0 : Nat.testBit 63 0 = true := rfl
  have t1 : Nat.testBit 63 1 = true := rfl
  have t2 : Nat.testBit 63 2 = true := rfl
  have t3 : Nat.testBit 63 3 = true := rfl
  have t4 : Nat.testBit 63 4 = true := rfl
  have t5 : Nat.testBit 63 5 = true := rfl
  simp only [cpt, rs_cmpl_apply, Nat.testBit_xor]
  split_ifs <;> simp [t0, t1, t2, t3, t4, t5]

theorem cpt_last (hcl : ∀ m, c m ≠ ℓ) (w : Fin n → Bool) (k : ℕ) :
    cpt w c ℓ k ℓ = xor (w ℓ) (k.testBit 5) := by
  simp [cpt, fun m => (hcl m).symm]

end

def K0 : List ℕ := [0, 1, 3, 7, 15, 31, 30, 28, 24, 16]
def GIV : List ℕ := [2, 6, 4, 5]

def l51cls (k : ℕ) : List Clause :=
  [[(k, true), (k ^^^ 32, true)], [(k, false), (k ^^^ 32, false)],
   [(k, true), (k ^^^ 63, true)], [(k, false), (k ^^^ 63, false)],
   [(k, false), (k ^^^ 31, true)], [(k, true), (k ^^^ 31, false)]]

/-- `R₅` membership of the 5-bit code `z` (bit `i` = coordinate `i`). -/
def r5n (z : ℕ) : Bool := rs_r5pts.any fun p => (List.finRange 5).all fun i => p i == z.testBit i

def r5code (y : ℕ) : ℕ := 16 + y % 16 + 32 * (y / 16)

def r5cl : Clause := (List.range 32).map fun y => (r5code y, !r5n (y ^^^ 5))

inductive Ax
  | kinf (k : ℕ) | klift (k : ℕ) | given (k : ℕ) | anti (k : ℕ) | l51 (k j : ℕ)
  | frag (x p q r : ℕ) | r5

def Ax.cl : Ax → Clause
  | .kinf k => [(k, false)]
  | .klift k => [(k ^^^ 32, true)]
  | .given k => [(k, true)]
  | .anti k => [(k, false), (k ^^^ 63, false)]
  | .l51 k j => (l51cls k).getD j []
  | .frag x p q r => [(x, true), (x ^^^ 2 ^ p, true), (x ^^^ 2 ^ q, true), (x ^^^ 2 ^ r, true),
      (x ^^^ 2 ^ p ^^^ 2 ^ q, false), (x ^^^ 2 ^ q ^^^ 2 ^ r, false)]
  | .r5 => r5cl

def Ax.ok : Ax → Bool
  | .kinf k => K0.contains k
  | .klift k => K0.contains k
  | .given k => GIV.contains k
  | .anti _ => true
  | .l51 k j => decide (j < 6) && K0.any fun k' => (List.range 4).any fun m => k == k' ^^^ 2 ^ m
  | .frag _ p q r => realB p && realB q && realB r && p != q && q != r && p != r
  | .r5 => true

def coreAx : List Ax :=
  [.kinf 31, .klift 31, .kinf 30, .klift 30, .kinf 28, .klift 28, .kinf 24, .klift 24, .kinf 16,
   .klift 16, .given 2, .given 6, .given 4, .given 5, .anti 0, .anti 1, .anti 2, .anti 3, .anti 4,
   .anti 5, .anti 6, .anti 10, .anti 11, .anti 12, .anti 15, .anti 19, .l51 2 4, .l51 7 4,
   .l51 8 0, .l51 8 2, .l51 8 3, .l51 8 5, .l51 9 0, .l51 9 2, .l51 9 3, .l51 9 4, .l51 9 5,
   .l51 11 0, .l51 11 4, .l51 11 5, .l51 13 2, .l51 13 3, .l51 13 4, .l51 14 0, .l51 14 2,
   .l51 14 3, .l51 14 5, .frag 1 1 0 3, .frag 3 2 1 3, .frag 8 0 2 3, .frag 8 1 3 2,
   .frag 11 2 0 3, .frag 12 2 1 5, .frag 15 0 3 1, .frag 15 2 0 3, .frag 53 0 3 1,
   .frag 53 2 0 3, .frag 53 3 0 5, .frag 54 0 1 2, .frag 57 1 2 3, .frag 57 1 2 5,
   .frag 57 2 1 3, .frag 58 3 0 5, .frag 59 0 1 3, .frag 59 0 1 5, .frag 59 1 0 3, .r5]

def probes : List Lit := [(8, false), (10, true), (11, false)]

def goalsL : List Lit :=
  [(8, false), (9, false), (11, false), (23, false), (22, false), (20, false),
   (40, true), (41, true), (43, true), (55, true), (54, true), (52, true),
   (10, true), (14, true), (12, true), (13, true)]

theorem core_check : check (coreAx.map Ax.cl) goalsL probes (0, 0) = true := by decide +kernel

theorem core_ok : coreAx.all Ax.ok = true := by decide +kernel

/-- The conclusion of Lemma 5.1 at `u`. -/
def L51P {n : ℕ} (S : Finset (Fin n → Bool)) (ℓ : Fin n) (u : Fin n → Bool) : Prop :=
  (u ∉ S ∧ cmpl (vxor u (unitVec ℓ)) ∉ S ∧ vxor u (unitVec ℓ) ∈ S ∧ cmpl u ∈ S) ∨
    (u ∈ S ∧ cmpl (vxor u (unitVec ℓ)) ∈ S ∧ vxor u (unitVec ℓ) ∉ S ∧ cmpl u ∉ S)

def ynum (z : Fin 5 → Bool) : ℕ :=
  (z 0).toNat + 2 * (z 1).toNat + 4 * (z 2).toNat + 8 * (z 3).toNat + 16 * (z 4).toNat

def t5 : Fin 5 → Bool := fun i => (5 : ℕ).testBit i.val

theorem ynum_bits : ∀ z : Fin 5 → Bool, ynum z < 32 ∧
    (r5code (ynum z)).testBit 0 = z 0 ∧ (r5code (ynum z)).testBit 1 = z 1 ∧
    (r5code (ynum z)).testBit 2 = z 2 ∧ (r5code (ynum z)).testBit 3 = z 3 ∧
    (r5code (ynum z)).testBit 4 = true ∧ (r5code (ynum z)).testBit 5 = z 4 := by
  rw [rs_forall_fin5]; decide +kernel

theorem r5n_iff : ∀ z : Fin 5 → Bool, r5n (ynum (vxor z t5) ^^^ 5) = true ↔ z ∈ R5 := by
  intro z; rw [rs_mem_R5]; revert z; rw [rs_forall_fin5]; decide +kernel

theorem r5_build {n : ℕ} (S : Finset (Fin n → Bool)) (w : Fin n → Bool) {c : Fin 4 → Fin n}
    {ℓ : Fin n} (hc : Function.Injective c) (hcl : ∀ m, c m ≠ ℓ)
    (H : ∀ y < 32, (cpt w c ℓ (r5code y) ∈ S ↔ r5n (y ^^^ 5) = true)) :
    HasRestriction S R5 := by
  let e5 : Fin 5 → Fin n := ![c 0, c 1, c 2, c 3, ℓ]
  have he5 : Function.Injective e5 := by
    have h := fun a b : Fin 4 => fun hab : a ≠ b => hc.ne hab
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [e5] at hab ⊢ <;>
      first | exact h _ _ (by decide) hab | exact hcl _ hab | exact hcl _ hab.symm
  let ι5 : Fin 5 ↪ Fin n := ⟨e5, he5⟩
  let d : Fin 5 → Bool := fun i => w (e5 i)
  have hmem : ∀ y, y ∈ restrict S ι5 (cpt w c ℓ 16) ↔
      cpt w c ℓ (r5code (ynum (vxor y d))) ∈ S := by
    intro y
    obtain ⟨_, b0, b1, b2, b3, b4, b5⟩ := ynum_bits (vxor y d)
    have hX : ∀ X : Fin n → Bool, ((∀ k, X (ι5 k) = y k) ∧
        ∀ j, (∀ k, ι5 k ≠ j) → X j = cpt w c ℓ 16 j) ↔ X = cpt w c ℓ (r5code (ynum (vxor y d))) := by
      intro X
      have h := fun a b : Fin 4 => fun hab : a ≠ b => hc.ne hab
      have h01 := h 0 1 (by decide); have h02 := h 0 2 (by decide); have h03 := h 0 3 (by decide)
      have h12 := h 1 2 (by decide); have h13 := h 1 3 (by decide)
      have h23 := h 2 3 (by decide)
      have l0 := hcl 0; have l1 := hcl 1; have l2 := hcl 2; have l3 := hcl 3
      have v0 : cpt w c ℓ (r5code (ynum (vxor y d))) (c 0) = y 0 := by
        simp [cpt, b0, d, e5]; cases y 0 <;> cases w (c 0) <;> rfl
      have v1 : cpt w c ℓ (r5code (ynum (vxor y d))) (c 1) = y 1 := by
        simp [cpt, b1, d, e5, h01.symm]; cases y 1 <;> cases w (c 1) <;> rfl
      have v2 : cpt w c ℓ (r5code (ynum (vxor y d))) (c 2) = y 2 := by
        simp [cpt, b2, d, e5, h02.symm, h12.symm]; cases y 2 <;> cases w (c 2) <;> rfl
      have v3 : cpt w c ℓ (r5code (ynum (vxor y d))) (c 3) = y 3 := by
        simp [cpt, b3, d, e5, h03.symm, h13.symm, h23.symm]; cases y 3 <;> cases w (c 3) <;> rfl
      have v4 : cpt w c ℓ (r5code (ynum (vxor y d))) ℓ = y 4 := by
        simp [cpt, b5, d, e5, l0.symm, l1.symm, l2.symm, l3.symm]; cases y 4 <;> cases w ℓ <;> rfl
      have vo : ∀ j, (∀ k, e5 k ≠ j) →
          cpt w c ℓ (r5code (ynum (vxor y d))) j = cpt w c ℓ 16 j := by
        intro j hj
        have e0 : j ≠ c 0 := fun h => hj 0 (by simp [e5, h])
        have e1 : j ≠ c 1 := fun h => hj 1 (by simp [e5, h])
        have e2 : j ≠ c 2 := fun h => hj 2 (by simp [e5, h])
        have e3 : j ≠ c 3 := fun h => hj 3 (by simp [e5, h])
        have el : j ≠ ℓ := fun h => hj 4 (by simp [e5, h])
        simp only [cpt, e0, e1, e2, e3, el, if_false, b4]; rfl
      constructor
      · rintro ⟨hag, hout⟩
        funext j
        by_cases hj : ∃ k, e5 k = j
        · obtain ⟨k, rfl⟩ := hj
          rw [show X (e5 k) = y k from hag k]
          fin_cases k
          · exact v0.symm
          · exact v1.symm
          · exact v2.symm
          · exact v3.symm
          · exact v4.symm
        · push_neg at hj
          rw [hout j hj, vo j hj]
      · rintro rfl
        refine ⟨fun k => ?_, fun j hj => vo j hj⟩
        fin_cases k
        · exact v0
        · exact v1
        · exact v2
        · exact v3
        · exact v4
    unfold restrict
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨X, hXS, hX'⟩; rwa [(hX X).1 hX'] at hXS
    · intro h; exact ⟨_, h, (hX _).2 rfl⟩
  refine ⟨by omega, ι5, cpt w c ℓ 16, Equiv.refl _, vxor d t5, ?_⟩
  ext z
  simp only [Equiv.refl_symm, Equiv.refl_apply, Finset.mem_image]
  have key : vxor (vxor z (vxor d t5)) d = vxor z t5 := by
    funext i; simp only [rs_vxor_apply]; cases z i <;> cases d i <;> cases t5 i <;> rfl
  rw [← r5n_iff, ← H _ (ynum_bits _).1]
  constructor
  · intro hz
    refine ⟨vxor z (vxor d t5), ?_, by funext i; simp⟩
    rw [hmem, key]; exact hz
  · rintro ⟨x, hx, rfl⟩
    rw [hmem] at hx
    have : vxor (vxor (fun j => x j) (vxor d t5)) t5 = vxor x d := by
      funext i; simp only [rs_vxor_apply]; cases x i <;> cases d i <;> cases t5 i <;> rfl
    convert hx using 4


theorem ax_sound {n : ℕ} (S : Finset (Fin n → Bool)) (hS : IsResistant S)
    (hanti : ¬ HasAntipodal S) (hR5 : ¬ HasRestriction S R5) (w : Fin n → Bool)
    {c : Fin 4 → Fin n} {ℓ : Fin n} (hc : Function.Injective c) (hcl : ∀ m, c m ≠ ℓ)
    (hK : ∀ k ∈ K0, cpt w c ℓ k ∉ S ∧ cpt w c ℓ (k ^^^ 32) ∈ S)
    (hL : ∀ k ∈ K0, ∀ m < 4, L51P S ℓ (cpt w c ℓ (k ^^^ 2 ^ m)))
    (hG : ∀ k ∈ GIV, cpt w c ℓ k ∈ S) (a : Ax) (ha : a.ok = true) :
    lsat (fun k => decide (cpt w c ℓ k ∈ S)) a.cl := by
  have h5 : rc c ℓ 5 = ℓ := by simp [rc]
  have hfl : ∀ k, vxor (cpt w c ℓ k) (unitVec ℓ) = cpt w c ℓ (k ^^^ 32) := by
    intro k; have := cpt_flip hc hcl w k (m := 5) (by decide); rw [h5] at this; exact this
  cases a with
  | kinf k =>
    simp only [Ax.ok, List.contains_iff_mem] at ha
    simpa [lsat, Ax.cl] using (hK k ha).1
  | klift k =>
    simp only [Ax.ok, List.contains_iff_mem] at ha
    simpa [lsat, Ax.cl] using (hK k ha).2
  | given k =>
    simp only [Ax.ok, List.contains_iff_mem] at ha
    simpa [lsat, Ax.cl] using hG k ha
  | anti k =>
    simp only [lsat, Ax.cl, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, decide_eq_false_iff_not]
    by_contra h
    push_neg at h
    refine hanti ⟨_, h.1, _, h.2, fun i => ?_⟩
    rw [← cpt_cmpl, rs_cmpl_apply]; cases cpt w c ℓ k i <;> decide
  | l51 k j =>
    simp only [Ax.ok, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range,
      beq_iff_eq] at ha
    obtain ⟨hj, k', hk', m, hm, rfl⟩ := ha
    have hP := hL k' hk' m hm
    unfold L51P at hP
    rw [hfl, cpt_cmpl, cpt_cmpl, Nat.xor_assoc,
      show (32 : ℕ) ^^^ 63 = 31 from rfl] at hP
    generalize k' ^^^ 2 ^ m = k at hP ⊢
    interval_cases j <;>
      simp only [lsat, Ax.cl, l51cls, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons,
        List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, decide_eq_true_eq,
        decide_eq_false_iff_not] <;> tauto
  | frag x p q r =>
    simp only [Ax.ok, Bool.and_eq_true, bne_iff_ne, ne_eq] at ha
    obtain ⟨⟨⟨⟨⟨hp, hq⟩, hr⟩, hpq⟩, hqr⟩, hpr⟩ := ha
    simp only [lsat, Ax.cl, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, decide_eq_true_eq, decide_eq_false_iff_not]
    by_contra h
    simp only [not_or, not_not] at h
    obtain ⟨h0, h1, h2, h3, h4, h5'⟩ := h
    refine rs_local_fragile S hS (cpt w c ℓ x) (rc c ℓ p) (rc c ℓ q) (rc c ℓ r)
      (rc_ne hc hcl hp hq hpq) (rc_ne hc hcl hq hr hqr) (rc_ne hc hcl hp hr hpr) h0
      (by rwa [cpt_flip hc hcl w x hp]) (by rwa [cpt_flip hc hcl w x hq])
      (by rwa [cpt_flip hc hcl w x hr]) ?_ ?_
    · rwa [← rs_vxor_assoc, cpt_flip hc hcl w x hp, cpt_flip hc hcl w _ hq]
    · rwa [← rs_vxor_assoc, cpt_flip hc hcl w x hq, cpt_flip hc hcl w _ hr]
  | r5 =>
    by_contra h
    apply hR5
    apply r5_build S w hc hcl
    intro y hy
    have := fun hh => h ⟨_, List.mem_map.2 ⟨y, List.mem_range.2 hy, rfl⟩, hh⟩
    simp only at this
    cases hb : r5n (y ^^^ 5) <;> rw [hb] at this <;> simp at this <;> simpa using this

theorem star_core {n : ℕ} (S : Finset (Fin n → Bool)) (hS : IsResistant S)
    (hanti : ¬ HasAntipodal S) (hR5 : ¬ HasRestriction S R5) (w : Fin n → Bool)
    {c : Fin 4 → Fin n} {ℓ : Fin n} (hc : Function.Injective c) (hcl : ∀ m, c m ≠ ℓ)
    (hK : ∀ k ∈ K0, cpt w c ℓ k ∉ S ∧ cpt w c ℓ (k ^^^ 32) ∈ S)
    (hL : ∀ k ∈ K0, ∀ m < 4, L51P S ℓ (cpt w c ℓ (k ^^^ 2 ^ m)))
    (hG : ∀ k ∈ GIV, cpt w c ℓ k ∈ S) :
    (∀ k ∈ [8, 9, 11, 23, 22, 20], cpt w c ℓ k ∉ S ∧ cpt w c ℓ (k ^^^ 32) ∈ S) ∧
      ∀ k ∈ [10, 14, 12, 13], cpt w c ℓ k ∈ S := by
  have hall : ∀ cl ∈ coreAx.map Ax.cl, lsat (fun k => decide (cpt w c ℓ k ∈ S)) cl := by
    intro cl hcl'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hcl'
    exact ax_sound S hS hanti hR5 w hc hcl hK hL hG a (List.all_eq_true.1 core_ok a ha)
  have h := check_sound _ hall goalsL probes (0, 0) (cons_zero _) core_check
  simp only [goalsL, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, decide_eq_true_eq, decide_eq_false_iff_not] at h
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨⟨⟨g1, g7⟩, ⟨g2, g8⟩, ⟨g3, g9⟩, ⟨g4, g10⟩, ⟨g5, g11⟩, ⟨g6, g12⟩⟩, g13, g14, g15, g16⟩


/-! ### (⋆) for a general circuit `(v : ι)` with the window `ι p, …, ι (p+3)` (lemma_5_2) -/

section circ
variable {n L : ℕ}

def cwin (ι : Fin L → Fin n) (p : ℕ) (hp : p + 3 < L) : Fin 4 → Fin n :=
  fun m => ι ⟨p + m.val, by omega⟩

def tau (p r : ℕ) : ℕ := if r = p then p + 3 else if p < r ∧ r ≤ p + 3 then r - 1 else r
def sig (p q : ℕ) : ℕ := if q = p + 3 then p else if p ≤ q ∧ q < p + 3 then q + 1 else q

/-- The circuit sequence with `ι (p+3)` moved in front of `ι p, ι (p+1), ι (p+2)`. -/
def rot (ι : Fin L → Fin n) (p : ℕ) (hp : p + 3 < L) : Fin L → Fin n :=
  fun r => ι ⟨tau p r.val, by unfold tau; split_ifs <;> omega⟩

theorem cwin_inj {ι : Fin L → Fin n} (hι : Function.Injective ι) (p : ℕ) (hp : p + 3 < L) :
    Function.Injective (cwin ι p hp) := by
  intro a b h
  have := Fin.ext_iff.1 (hι h); simp at this; exact Fin.ext (by omega)

theorem ext_iota {ι : Fin L → Fin n} {ℓ : Fin n}
    (hsurj : ∀ c, c ≠ ℓ → ∃ q, ι q = c) {X Y : Fin n → Bool}
    (h1 : X ℓ = Y ℓ) (h2 : ∀ q, X (ι q) = Y (ι q)) : X = Y := by
  funext j
  by_cases hj : j = ℓ
  · subst hj; exact h1
  · obtain ⟨q, rfl⟩ := hsurj j hj; exact h2 q

theorem pre_iota {ι : Fin L → Fin n} (hι : Function.Injective ι) (v : Fin n → Bool) (j : ℕ)
    (q : Fin L) : vxor v (chi (seqPrefix ι j)) (ι q) = xor (v (ι q)) (decide (q.val < j)) := by
  simp only [rs_vxor_apply, rs_chi_apply, rs_mem_seqPrefix, hι.eq_iff]
  congr 1; simp

theorem suf_iota {ι : Fin L → Fin n} (hι : Function.Injective ι) (v : Fin n → Bool) (j : ℕ)
    (q : Fin L) : vxor v (chi (seqSuffix ι j)) (ι q) = xor (v (ι q)) (decide (j ≤ q.val)) := by
  simp only [rs_vxor_apply, rs_chi_apply, rs_mem_seqSuffix, hι.eq_iff]
  congr 1; simp

theorem pre_last {ι : Fin L → Fin n} {ℓ : Fin n} (hlast : ∀ q, ι q ≠ ℓ) (v : Fin n → Bool)
    (j : ℕ) : vxor v (chi (seqPrefix ι j)) ℓ = v ℓ := by
  simp [rs_mem_seqPrefix, hlast]

theorem suf_last {ι : Fin L → Fin n} {ℓ : Fin n} (hlast : ∀ q, ι q ≠ ℓ) (v : Fin n → Bool)
    (j : ℕ) : vxor v (chi (seqSuffix ι j)) ℓ = v ℓ := by
  simp [rs_mem_seqSuffix, hlast]

theorem rot_pre_iota {ι : Fin L → Fin n} (hι : Function.Injective ι) (p : ℕ) (hp : p + 3 < L)
    (v : Fin n → Bool) (j : ℕ) (q : Fin L) :
    vxor v (chi (seqPrefix (rot ι p hp) j)) (ι q) = xor (v (ι q)) (decide (sig p q.val < j)) := by
  simp only [rs_vxor_apply, rs_chi_apply, rs_mem_seqPrefix, rot, hι.eq_iff, Fin.ext_iff]
  congr 1
  rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨r, hr, he⟩; unfold tau at he; unfold sig; split_ifs at he ⊢ <;> omega
  · intro h
    refine ⟨⟨sig p q.val, by unfold sig; split_ifs <;> omega⟩, h, ?_⟩
    simp only [tau, sig]; split_ifs <;> omega

theorem rot_suf_iota {ι : Fin L → Fin n} (hι : Function.Injective ι) (p : ℕ) (hp : p + 3 < L)
    (v : Fin n → Bool) (j : ℕ) (q : Fin L) :
    vxor v (chi (seqSuffix (rot ι p hp) j)) (ι q) = xor (v (ι q)) (decide (j ≤ sig p q.val)) := by
  simp only [rs_vxor_apply, rs_chi_apply, rs_mem_seqSuffix, rot, hι.eq_iff, Fin.ext_iff]
  congr 1
  rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨r, hr, he⟩; unfold tau at he; unfold sig; split_ifs at he ⊢ <;> omega
  · intro h
    refine ⟨⟨sig p q.val, by unfold sig; split_ifs <;> omega⟩, h, ?_⟩
    simp only [tau, sig]; split_ifs <;> omega

theorem rot_last {ι : Fin L → Fin n} {ℓ : Fin n} (hlast : ∀ q, ι q ≠ ℓ) (p : ℕ)
    (hp : p + 3 < L) : ∀ q, rot ι p hp q ≠ ℓ := fun q => hlast _

/-- `cpt` read along the circuit: block positions are `q < p` (flipped in the base point) and
`q ≥ p + 4`. -/
theorem cpt_iota {ι : Fin L → Fin n} (hι : Function.Injective ι) {ℓ : Fin n}
    (hlast : ∀ q, ι q ≠ ℓ) (p : ℕ) (hp : p + 3 < L) (v : Fin n → Bool) (k : ℕ) (q : Fin L) :
    cpt (vxor v (chi (seqPrefix ι p))) (cwin ι p hp) ℓ k (ι q) =
      xor (v (ι q)) (xor (decide (q.val < p))
        (if p ≤ q.val ∧ q.val < p + 4 then k.testBit (q.val - p) else k.testBit 4)) := by
  have e : ∀ m : Fin 4, (ι q = cwin ι p hp m ↔ q.val = p + m.val) := by
    intro m; rw [cwin, hι.eq_iff, Fin.ext_iff]
  simp only [cpt, e, hlast q, pre_iota hι, Bool.xor_assoc]
  congr 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [h3]
  split_ifs <;> first | rfl | contradiction | omega | (congr 1; omega)

theorem cpt_last' {ι : Fin L → Fin n} (hι : Function.Injective ι) {ℓ : Fin n}
    (hlast : ∀ q, ι q ≠ ℓ) (p : ℕ) (hp : p + 3 < L) (v : Fin n → Bool) (k : ℕ) :
    cpt (vxor v (chi (seqPrefix ι p))) (cwin ι p hp) ℓ k ℓ = xor (v ℓ) (k.testBit 5) := by
  rw [cpt_last (c := cwin ι p hp) (fun m => hlast _), pre_last hlast]


theorem win_of (k p : ℕ) (g : ℕ → Bool) (hlo : ∀ q < p, (!k.testBit 4) = g q)
    (hwin : ∀ d < 4, k.testBit d = g (p + d)) (hhi : ∀ q, p + 4 ≤ q → k.testBit 4 = g q) :
    ∀ q, xor (decide (q < p)) (if p ≤ q ∧ q < p + 4 then k.testBit (q - p) else k.testBit 4) =
      g q := by
  intro q
  by_cases h1 : q < p
  · rw [if_neg (by omega)]; simpa [h1] using hlo q h1
  · by_cases h2 : q < p + 4
    · rw [if_pos (by omega), decide_eq_false h1, Bool.false_xor, hwin _ (by omega)]
      congr 1; omega
    · rw [if_neg (by omega), decide_eq_false h1, Bool.false_xor]; exact hhi q (by omega)

theorem cpt_eq {ι : Fin L → Fin n} (hι : Function.Injective ι) {ℓ : Fin n}
    (hlast : ∀ q, ι q ≠ ℓ) (hsurj : ∀ c, c ≠ ℓ → ∃ q, ι q = c) (p : ℕ) (hp : p + 3 < L)
    (v : Fin n → Bool) (k : ℕ) (hk5 : k.testBit 5 = false) (X : Fin n → Bool) (g : ℕ → Bool)
    (hXl : X ℓ = v ℓ) (hX : ∀ q : Fin L, X (ι q) = xor (v (ι q)) (g q.val))
    (hlo : ∀ q < p, (!k.testBit 4) = g q)
    (hwin : ∀ d < 4, k.testBit d = g (p + d)) (hhi : ∀ q, p + 4 ≤ q → k.testBit 4 = g q) :
    cpt (vxor v (chi (seqPrefix ι p))) (cwin ι p hp) ℓ k = X := by
  refine ext_iota hsurj ?_ fun q => ?_
  · rw [cpt_last' hι hlast, hk5, hXl, Bool.xor_false]
  · rw [cpt_iota hι hlast, hX, win_of k p g hlo hwin hhi]

def sd (d : ℕ) : ℕ := if d = 3 then 0 else d + 1

theorem sig_win (p d : ℕ) (hd : d < 4) : sig p (p + d) = p + sd d := by
  unfold sig sd; split_ifs <;> omega

theorem sig_out (p q : ℕ) (h : q < p ∨ p + 4 ≤ q) : sig p q = q := by
  unfold sig; split_ifs <;> omega

section verts
variable {ι : Fin L → Fin n} (hι : Function.Injective ι) {ℓ : Fin n}
  (hlast : ∀ q, ι q ≠ ℓ) (hsurj : ∀ c, c ≠ ℓ → ∃ q, ι q = c) (p : ℕ) (hp : p + 3 < L)
  (v : Fin n → Bool)
include hι hlast hsurj

theorem cpt_pre (k t : ℕ) (ht : t ≤ 4) (hk : ∀ d < 4, k.testBit d = decide (d < t))
    (h4 : k.testBit 4 = false) (h5 : k.testBit 5 = false) :
    cpt (vxor v (chi (seqPrefix ι p))) (cwin ι p hp) ℓ k = vxor v (chi (seqPrefix ι (p + t))) :=
  cpt_eq hι hlast hsurj p hp v k h5 _ (fun q => decide (q < p + t)) (pre_last hlast v _)
    (pre_iota hι v _) (fun q hq => by simp [h4]; omega)
    (fun d hd => by rw [hk d hd]; simp) (fun q hq => by simp [h4]; omega)

theorem cpt_suf (k t : ℕ) (ht : t ≤ 4) (hk : ∀ d < 4, k.testBit d = decide (t ≤ d))
    (h4 : k.testBit 4 = true) (h5 : k.testBit 5 = false) :
    cpt (vxor v (chi (seqPrefix ι p))) (cwin ι p hp) ℓ k = vxor v (chi (seqSuffix ι (p + t))) :=
  cpt_eq hι hlast hsurj p hp v k h5 _ (fun q => decide (p + t ≤ q)) (suf_last hlast v _)
    (suf_iota hι v _) (fun q hq => by simp [h4]; omega)
    (fun d hd => by rw [hk d hd]; simp) (fun q hq => by simp [h4]; omega)

theorem cpt_rpre (k t : ℕ) (ht : t ≤ 4) (hk : ∀ d < 4, k.testBit d = decide (sd d < t))
    (h4 : k.testBit 4 = false) (h5 : k.testBit 5 = false) :
    cpt (vxor v (chi (seqPrefix ι p))) (cwin ι p hp) ℓ k =
      vxor v (chi (seqPrefix (rot ι p hp) (p + t))) :=
  cpt_eq hι hlast hsurj p hp v k h5 _ (fun q => decide (sig p q < p + t))
    (pre_last (rot_last hlast p hp) v _) (rot_pre_iota hι p hp v _)
    (fun q hq => by simp [h4, sig_out p q (Or.inl hq)]; omega)
    (fun d hd => by rw [hk d hd, sig_win p d hd]; simp)
    (fun q hq => by simp [h4, sig_out p q (Or.inr hq)]; omega)

theorem cpt_rsuf (k t : ℕ) (ht : t ≤ 4) (hk : ∀ d < 4, k.testBit d = decide (t ≤ sd d))
    (h4 : k.testBit 4 = true) (h5 : k.testBit 5 = false) :
    cpt (vxor v (chi (seqPrefix ι p))) (cwin ι p hp) ℓ k =
      vxor v (chi (seqSuffix (rot ι p hp) (p + t))) :=
  cpt_eq hι hlast hsurj p hp v k h5 _ (fun q => decide (p + t ≤ sig p q))
    (suf_last (rot_last hlast p hp) v _) (rot_suf_iota hι p hp v _)
    (fun q hq => by simp [h4, sig_out p q (Or.inl hq)]; omega)
    (fun d hd => by rw [hk d hd, sig_win p d hd]; simp)
    (fun q hq => by simp [h4, sig_out p q (Or.inr hq)]; omega)

theorem rot_pre_out (j : ℕ) (hj : j ≤ p ∨ p + 4 ≤ j) :
    vxor v (chi (seqPrefix (rot ι p hp) j)) = vxor v (chi (seqPrefix ι j)) := by
  refine ext_iota hsurj ?_ fun q => ?_
  · rw [pre_last (rot_last hlast p hp), pre_last hlast]
  · have : (sig p q.val < j ↔ q.val < j) := by unfold sig; split_ifs <;> omega
    rw [rot_pre_iota hι, pre_iota hι]; simp [this]

theorem rot_suf_out (j : ℕ) (hj : j ≤ p ∨ p + 4 ≤ j) :
    vxor v (chi (seqSuffix (rot ι p hp) j)) = vxor v (chi (seqSuffix ι j)) := by
  refine ext_iota hsurj ?_ fun q => ?_
  · rw [suf_last (rot_last hlast p hp), suf_last hlast]
  · have : (j ≤ sig p q.val ↔ j ≤ q.val) := by unfold sig; split_ifs <;> omega
    rw [rot_suf_iota hι, suf_iota hι]; simp [this]

end verts

end circ

theorem cpt_flip_last {n : ℕ} {c : Fin 4 → Fin n} {ℓ : Fin n} (hc : Function.Injective c)
    (hcl : ∀ m, c m ≠ ℓ) (w : Fin n → Bool) (k : ℕ) :
    vxor (cpt w c ℓ k) (unitVec ℓ) = cpt w c ℓ (k ^^^ 32) := by
  have h5 : rc c ℓ 5 = ℓ := by simp [rc]
  have := cpt_flip hc hcl w k (m := 5) (by decide); rw [h5] at this; exact this

theorem K0_bit5 : ∀ k ∈ K0, ∀ m < 4, (k ^^^ 2 ^ m).testBit 5 = false := by decide

/-- (⋆) of Lemma 5.2 for the circuit `(v : ι)` with window `ι p, …, ι (p+3)` (base point
`v △ χ{ι 0, …, ι (p−1)}`): the circuit with `ι (p+3)` moved to the front of the window is
again infeasible with feasible lift, and the four points move by `e_{ι (p+3)}`. -/
theorem star {n L : ℕ} (hLn : L + 1 = n) (hL2 : 2 ≤ L) (S : Finset (Fin n → Bool))
    (hS : IsResistant S) (hanti : ¬ HasAntipodal S) (hR5 : ¬ HasRestriction S R5)
    (v : Fin n → Bool) (ι : Fin L → Fin n) (hι : Function.Injective ι) (ℓ : Fin n)
    (hlast : ∀ q, ι q ≠ ℓ) (hv : v ℓ = false)
    (hKinf : ∀ x ∈ circuitVerts v ι, x ∉ S)
    (hKlift : ∀ x ∈ circuitVerts v ι, vxor x (unitVec ℓ) ∈ S) (p : ℕ) (hp : p + 3 < L)
    (hG : ∀ k ∈ GIV, cpt (vxor v (chi (seqPrefix ι p))) (cwin ι p hp) ℓ k ∈ S) :
    (∀ x ∈ circuitVerts v (rot ι p hp), x ∉ S ∧ vxor x (unitVec ℓ) ∈ S) ∧
      ∀ k ∈ [10, 14, 12, 13], cpt (vxor v (chi (seqPrefix ι p))) (cwin ι p hp) ℓ k ∈ S := by
  have hsurj := rs_seq_surj hι ℓ hlast hLn
  have hc := cwin_inj hι p hp
  have hcl : ∀ m, cwin ι p hp m ≠ ℓ := fun m => hlast _
  have pre_mem : ∀ j ≤ L, vxor v (chi (seqPrefix ι j)) ∈ circuitVerts v ι := fun j hj =>
    Finset.mem_union_left _ (Finset.mem_image.2 ⟨j, Finset.mem_range.2 (by omega), rfl⟩)
  have suf_mem : ∀ j ≤ L, vxor v (chi (seqSuffix ι j)) ∈ circuitVerts v ι := fun j hj =>
    Finset.mem_union_right _ (Finset.mem_image.2 ⟨j, Finset.mem_range.2 (by omega), rfl⟩)
  have hmemK : ∀ k ∈ K0, cpt (vxor v (chi (seqPrefix ι p))) (cwin ι p hp) ℓ k ∈
      circuitVerts v ι := by
    intro k hk
    simp only [K0, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [cpt_pre hι hlast hsurj p hp v 0 0 (by omega) (by decide) (by decide) (by decide)]
      exact pre_mem _ (by omega)
    · rw [cpt_pre hι hlast hsurj p hp v 1 1 (by omega) (by decide) (by decide) (by decide)]
      exact pre_mem _ (by omega)
    · rw [cpt_pre hι hlast hsurj p hp v 3 2 (by omega) (by decide) (by decide) (by decide)]
      exact pre_mem _ (by omega)
    · rw [cpt_pre hι hlast hsurj p hp v 7 3 (by omega) (by decide) (by decide) (by decide)]
      exact pre_mem _ (by omega)
    · rw [cpt_pre hι hlast hsurj p hp v 15 4 (by omega) (by decide) (by decide) (by decide)]
      exact pre_mem _ (by omega)
    · rw [cpt_suf hι hlast hsurj p hp v 31 0 (by omega) (by decide) (by decide) (by decide)]
      exact suf_mem _ (by omega)
    · rw [cpt_suf hι hlast hsurj p hp v 30 1 (by omega) (by decide) (by decide) (by decide)]
      exact suf_mem _ (by omega)
    · rw [cpt_suf hι hlast hsurj p hp v 28 2 (by omega) (by decide) (by decide) (by decide)]
      exact suf_mem _ (by omega)
    · rw [cpt_suf hι hlast hsurj p hp v 24 3 (by omega) (by decide) (by decide) (by decide)]
      exact suf_mem _ (by omega)
    · rw [cpt_suf hι hlast hsurj p hp v 16 4 (by omega) (by decide) (by decide) (by decide)]
      exact suf_mem _ (by omega)
  have hK : ∀ k ∈ K0, cpt (vxor v (chi (seqPrefix ι p))) (cwin ι p hp) ℓ k ∉ S ∧
      cpt (vxor v (chi (seqPrefix ι p))) (cwin ι p hp) ℓ (k ^^^ 32) ∈ S := fun k hk =>
    ⟨hKinf _ (hmemK k hk), by rw [← cpt_flip_last hc hcl]; exact hKlift _ (hmemK k hk)⟩
  have hplane : ∀ x ∈ circuitVerts v ι, x ℓ = false := by
    intro x hx
    unfold circuitVerts at hx
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range] at hx
    rcases hx with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩
    · rw [pre_last hlast, hv]
    · rw [suf_last hlast, hv]
  have hL : ∀ k ∈ K0, ∀ m < 4,
      L51P S ℓ (cpt (vxor v (chi (seqPrefix ι p))) (cwin ι p hp) ℓ (k ^^^ 2 ^ m)) := by
    intro k hk m hm
    have hrm : rc (cwin ι p hp) ℓ m = cwin ι p hp ⟨m, hm⟩ := by interval_cases m <;> rfl
    have hreal : realB m = true := by interval_cases m <;> rfl
    exact rs_straight_circuit hLn S hS hanti v ι ⟨hL2, hι⟩ ℓ hKinf hplane hKlift _
      (by rw [cpt_last' hι hlast, hv, K0_bit5 k hk m hm]; rfl)
      ⟨_, hmemK k hk, cwin ι p hp ⟨m, hm⟩, by rw [← hrm, cpt_flip hc hcl _ k hreal]⟩
  obtain ⟨h1, h2⟩ := star_core S hS hanti hR5 _ hc hcl hK hL hG
  refine ⟨?_, h2⟩
  have hnew : ∀ k ∈ [8, 9, 11, 23, 22, 20], ∀ x,
      cpt (vxor v (chi (seqPrefix ι p))) (cwin ι p hp) ℓ k = x → x ∉ S ∧ vxor x (unitVec ℓ) ∈ S := by
    rintro k hk x rfl
    exact ⟨(h1 k hk).1, by rw [cpt_flip_last hc hcl]; exact (h1 k hk).2⟩
  intro x hx
  unfold circuitVerts at hx
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range] at hx
  rcases hx with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · by_cases hout : j ≤ p ∨ p + 4 ≤ j
    · rw [rot_pre_out hι hlast hsurj p hp v j hout]
      exact ⟨hKinf _ (pre_mem j (by omega)), hKlift _ (pre_mem j (by omega))⟩
    · have : j = p + 1 ∨ j = p + 2 ∨ j = p + 3 := by omega
      rcases this with rfl | rfl | rfl
      · exact hnew 8 (by simp) _
          (cpt_rpre hι hlast hsurj p hp v 8 1 (by omega) (by decide) (by decide) (by decide))
      · exact hnew 9 (by simp) _
          (cpt_rpre hι hlast hsurj p hp v 9 2 (by omega) (by decide) (by decide) (by decide))
      · exact hnew 11 (by simp) _
          (cpt_rpre hι hlast hsurj p hp v 11 3 (by omega) (by decide) (by decide) (by decide))
  · by_cases hout : j ≤ p ∨ p + 4 ≤ j
    · rw [rot_suf_out hι hlast hsurj p hp v j hout]
      exact ⟨hKinf _ (suf_mem j (by omega)), hKlift _ (suf_mem j (by omega))⟩
    · have : j = p + 1 ∨ j = p + 2 ∨ j = p + 3 := by omega
      rcases this with rfl | rfl | rfl
      · exact hnew 23 (by simp) _
          (cpt_rsuf hι hlast hsurj p hp v 23 1 (by omega) (by decide) (by decide) (by decide))
      · exact hnew 22 (by simp) _
          (cpt_rsuf hι hlast hsurj p hp v 22 2 (by omega) (by decide) (by decide) (by decide))
      · exact hnew 20 (by simp) _
          (cpt_rsuf hι hlast hsurj p hp v 20 3 (by omega) (by decide) (by decide) (by decide))



/-! ### Proposition 5.3 (first proved in proposition_5_3) -/

section p53
variable {n L : ℕ}

/-- Rotating the circuit to start at `K_{s₀}`. -/
theorem rs_circVert_rot (v : Fin n → Bool) {ι : Fin L → Fin n} (hι : Function.Injective ι)
    (hL : 0 < L) (s₀ s : ℕ) :
    circVert (circVert v ι s₀) (arcSeq ι hL s₀ L) s = circVert v ι (s₀ + s) := by
  induction s with
  | zero => rw [rs_circVert_zero]; rfl
  | succ s ih =>
    rw [rs_circVert_step _ (rs_arcSeq_injective hι hL s₀ L le_rfl) hL, ih, ← Nat.add_assoc,
      rs_circVert_step _ hι hL]
    simp only [arcSeq]
    congr 3
    simp [Nat.add_mod_mod]

def kq (i p : ℕ) : ℕ := if p < i then p + 3 else if p < i + 3 then p - i else p

def kseqG (ι : Fin L → Fin n) (i : ℕ) (hi : i + 3 ≤ L) : Fin L → Fin n :=
  fun p => ι ⟨kq i p.val, by have := p.isLt; unfold kq; split_ifs <;> omega⟩

theorem kseqG_inj {ι : Fin L → Fin n} (hι : Function.Injective ι) (i : ℕ) (hi : i + 3 ≤ L) :
    Function.Injective (kseqG ι i hi) := by
  intro a b h
  have := Fin.ext_iff.1 (hι h); simp only [kq] at this
  exact Fin.ext (by split_ifs at this <;> omega)

theorem kseqG_zero (ι : Fin L → Fin n) (hi : 3 ≤ L) : kseqG ι 0 (by omega) = ι := by
  funext p; simp only [kseqG]; congr 1; ext; simp only [kq]; split_ifs <;> omega

theorem kseqG_rot (ι : Fin L → Fin n) (i : ℕ) (hi : i + 4 ≤ L) :
    rot (kseqG ι i (by omega)) i (by omega) = kseqG ι (i + 1) (by omega) := by
  funext q; simp only [rot, kseqG]; congr 1; ext; simp only [kq, tau]; split_ifs <;> omega

def gF (i : ℕ) (b0 b1 b2 b3 : Bool) (r : ℕ) : Bool :=
  decide (3 ≤ r ∧ r ≤ 2 + i) || (decide (r = 0) && b0) || (decide (r = 1) && b1) ||
    (decide (r = 2) && b2) || (decide (r = i + 3) && b3)

/-- `v` flipped at `ι 3, …, ι (2+i)` and at those of `ι 0, ι 1, ι 2, ι (i+3)` selected by `b`. -/
def ptF (ι : Fin L → Fin n) (v : Fin n → Bool) (i : ℕ) (b0 b1 b2 b3 : Bool) : Fin n → Bool :=
  fun j => xor (v j) (decide (∃ q : Fin L, ι q = j ∧ gF i b0 b1 b2 b3 q.val = true))

theorem ptF_iota {ι : Fin L → Fin n} (hι : Function.Injective ι) (v : Fin n → Bool)
    (i : ℕ) (b0 b1 b2 b3 : Bool) (q : Fin L) :
    ptF ι v i b0 b1 b2 b3 (ι q) = xor (v (ι q)) (gF i b0 b1 b2 b3 q.val) := by
  simp only [ptF, hι.eq_iff]; congr 1; simp

theorem ptF_last {ι : Fin L → Fin n} {ℓ : Fin n} (hlast : ∀ q, ι q ≠ ℓ) (v : Fin n → Bool)
    (i : ℕ) (b0 b1 b2 b3 : Bool) : ptF ι v i b0 b1 b2 b3 ℓ = v ℓ := by
  simp [ptF, hlast]

theorem ptF_succ (ι : Fin L → Fin n) (v : Fin n → Bool) (i : ℕ) (b0 b1 b2 : Bool) :
    ptF ι v i b0 b1 b2 true = ptF ι v (i + 1) b0 b1 b2 false := by
  have : ∀ r, gF i b0 b1 b2 true r = gF (i + 1) b0 b1 b2 false r := by
    intro r; simp only [gF]
    by_cases h1 : r = i + 3 <;> by_cases h2 : 3 ≤ r ∧ r ≤ 2 + i <;>
      by_cases h3 : 3 ≤ r ∧ r ≤ 2 + (i + 1) <;> simp only [h1, h2, h3, decide_true, decide_false,
        Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false, Bool.true_and, Bool.false_and,
        Bool.and_true, Bool.and_false] <;> first | rfl | omega | skip
    all_goals (cases b0 <;> cases b1 <;> cases b2 <;> simp <;> omega)
  funext j; simp only [ptF, this]

theorem kcpt (hLn : L + 1 = n) {ι : Fin L → Fin n} (hι : Function.Injective ι) {ℓ : Fin n}
    (hlast : ∀ q, ι q ≠ ℓ) (v : Fin n → Bool) (i : ℕ) (hp : i + 3 < L) (k : ℕ)
    (h4 : k.testBit 4 = false) (h5 : k.testBit 5 = false) :
    cpt (vxor v (chi (seqPrefix (kseqG ι i (by omega)) i))) (cwin (kseqG ι i (by omega)) i hp) ℓ k =
      ptF ι v i (k.testBit 0) (k.testBit 1) (k.testBit 2) (k.testBit 3) := by
  have hι' := kseqG_inj hι i (by omega)
  have hl' : ∀ q, kseqG ι i (by omega) q ≠ ℓ := fun q => hlast _
  refine cpt_eq hι' hl' (rs_seq_surj hι' ℓ hl' hLn) i hp v k h5 _
    (fun r => gF i (k.testBit 0) (k.testBit 1) (k.testBit 2) (k.testBit 3) (kq i r))
    (ptF_last hlast v _ _ _ _ _) (fun q => ptF_iota hι v _ _ _ _ _ _) ?_ ?_ ?_
  · intro q hq
    have : 3 ≤ q + 3 ∧ q + 3 ≤ 2 + i := by omega
    simp [gF, kq, hq, this, h4]
  · intro d hd
    interval_cases d <;> simp only [gF, kq] <;> split_ifs <;> simp_all <;> omega
  · intro q hq
    have a1 : ¬ q < i := by omega
    have a2 : ¬ q < i + 3 := by omega
    have a3 : ¬ (3 ≤ q ∧ q ≤ 2 + i) := by omega
    have a4 : q ≠ i + 3 := by omega
    simp [gF, kq, a1, a2, a3, a4, h4, show q ≠ 0 by omega, show q ≠ 1 by omega,
      show q ≠ 2 by omega]

theorem d3_window (hLn : L + 1 = n) (hL : 4 ≤ L) (S : Finset (Fin n → Bool))
    (hS : IsResistant S) (hanti : ¬ HasAntipodal S) (hR5 : ¬ HasRestriction S R5)
    (v : Fin n → Bool) (ι : Fin L → Fin n) (hι : Function.Injective ι) (ℓ : Fin n)
    (hlast : ∀ q, ι q ≠ ℓ) (hv : v ℓ = false)
    (hKinf : ∀ x ∈ circuitVerts v ι, x ∉ S)
    (hKlift : ∀ x ∈ circuitVerts v ι, vxor x (unitVec ℓ) ∈ S)
    (g1 : vxor v (unitVec (ι ⟨1, by omega⟩)) ∈ S)
    (g2 : vxor (vxor v (unitVec (ι ⟨1, by omega⟩))) (unitVec (ι ⟨2, by omega⟩)) ∈ S)
    (g3 : vxor v (unitVec (ι ⟨2, by omega⟩)) ∈ S)
    (g4 : vxor (vxor v (unitVec (ι ⟨0, by omega⟩))) (unitVec (ι ⟨2, by omega⟩)) ∈ S) :
    False := by
  have hsurj := rs_seq_surj hι ℓ hlast hLn
  have base : ∀ b0 b1 b2 : Bool, ptF ι v 0 b0 b1 b2 false =
      vxor (vxor (vxor v (fun j => decide (j = ι ⟨0, by omega⟩) && b0))
        (fun j => decide (j = ι ⟨1, by omega⟩) && b1))
        (fun j => decide (j = ι ⟨2, by omega⟩) && b2) := by
    intro b0 b1 b2
    refine ext_iota hsurj ?_ fun q => ?_
    · have hne : ∀ m (hm : m < L), (ℓ = ι ⟨m, hm⟩) ↔ False :=
        fun m hm => ⟨fun h => hlast _ h.symm, False.elim⟩
      rw [ptF_last hlast]; simp [hne]
    · have hd : ∀ m (hm : m < L), decide (ι q = ι ⟨m, hm⟩) = decide (q.val = m) :=
        fun m hm => decide_eq_decide.2 (hι.eq_iff.trans Fin.ext_iff)
      rw [ptF_iota hι]
      simp only [rs_vxor_apply, hd, gF, Bool.xor_assoc]
      congr 1
      have := q.isLt
      by_cases a0 : q.val = 0 <;> by_cases a1 : q.val = 1 <;> by_cases a2 : q.val = 2 <;>
        simp [a0, a1, a2] <;> first | omega | (cases b0 <;> cases b1 <;> cases b2 <;> simp_all <;> omega)
  have u : ∀ c : Fin n, (fun j => decide (j = c) && true) = unitVec c := by
    intro c; funext j; simp
  have z : (fun j : Fin n => decide (j = ι ⟨0, by omega⟩) && false) = fun _ => false := by
    funext j; simp
  have z1 : (fun j : Fin n => decide (j = ι ⟨1, by omega⟩) && false) = fun _ => false := by
    funext j; simp
  have z2 : (fun j : Fin n => decide (j = ι ⟨2, by omega⟩) && false) = fun _ => false := by
    funext j; simp
  have inv : ∀ i (hi : i + 3 ≤ L),
      (∀ x ∈ circuitVerts v (kseqG ι i hi), x ∉ S ∧ vxor x (unitVec ℓ) ∈ S) ∧
      ptF ι v i false true false false ∈ S ∧ ptF ι v i false true true false ∈ S ∧
      ptF ι v i false false true false ∈ S ∧ ptF ι v i true false true false ∈ S := by
    intro i
    induction i with
    | zero =>
      intro hi
      rw [kseqG_zero ι (by omega), base, base, base, base]
      simp only [u, z, z1, z2, rs_vxor_zero]
      exact ⟨fun x hx => ⟨hKinf x hx, hKlift x hx⟩, g1, g2, g3, g4⟩
    | succ i ih =>
      intro hi
      obtain ⟨hK, p1, p2, p3, p4⟩ := ih (by omega)
      have hp : i + 3 < L := by omega
      have hc := kcpt hLn hι hlast v i hp
      obtain ⟨hK', hout⟩ := star hLn (by omega) S hS hanti hR5 v (kseqG ι i (by omega))
        (kseqG_inj hι i _) ℓ (fun q => hlast _) hv (fun x hx => (hK x hx).1)
        (fun x hx => (hK x hx).2) i hp (by
          intro k hk
          simp only [GIV, List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with rfl | rfl | rfl | rfl <;> rw [hc _ (by decide) (by decide)]
          · exact p1
          · exact p2
          · exact p3
          · exact p4)
      rw [kseqG_rot ι i hi] at hK'
      refine ⟨hK', ?_, ?_, ?_, ?_⟩ <;> rw [← ptF_succ]
      · have := hout 10 (by simp); rwa [hc 10 (by decide) (by decide)] at this
      · have := hout 14 (by simp); rwa [hc 14 (by decide) (by decide)] at this
      · have := hout 12 (by simp); rwa [hc 12 (by decide) (by decide)] at this
      · have := hout 13 (by simp); rwa [hc 13 (by decide) (by decide)] at this
  obtain ⟨-, -, -, p3, -⟩ := inv (L - 3) (by omega)
  have hfin : ptF ι v (L - 3) false false true false = vxor v (chi (seqSuffix ι 2)) := by
    refine ext_iota hsurj ?_ fun q => ?_
    · rw [ptF_last hlast, suf_last hlast]
    · rw [ptF_iota hι, suf_iota hι]
      congr 1
      have := q.isLt
      by_cases a : 2 ≤ q.val <;> simp only [gF, a, decide_true, decide_false] <;>
        by_cases a0 : q.val = 0 <;> by_cases a1 : q.val = 1 <;> by_cases a2 : q.val = 2 <;>
        by_cases a3 : 3 ≤ q.val ∧ q.val ≤ 2 + (L - 3) <;> simp [a0, a1, a2, a3] <;> omega
  rw [hfin] at p3
  exact hKinf _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨2, Finset.mem_range.2 (by omega),
    rfl⟩)) p3

/-- The D3 configuration at `K_{s₀}`: the face spanned by the next three circuit coordinates
has its four other points feasible. Impossible (general-position Proposition 5.3 core). -/
theorem d3_at (hLn : L + 1 = n) (hL : 4 ≤ L) (S : Finset (Fin n → Bool))
    (hS : IsResistant S) (hanti : ¬ HasAntipodal S) (hR5 : ¬ HasRestriction S R5)
    (v : Fin n → Bool) (ι : Fin L → Fin n) (hι : Function.Injective ι) (ℓ : Fin n)
    (hlast : ∀ q, ι q ≠ ℓ) (hv : v ℓ = false)
    (hKinf : ∀ x ∈ circuitVerts v ι, x ∉ S)
    (hKlift : ∀ x ∈ circuitVerts v ι, vxor x (unitVec ℓ) ∈ S) (s₀ : ℕ)
    (g1 : vxor (circVert v ι s₀) (unitVec (ι ⟨(s₀ + 1) % L, Nat.mod_lt _ (by omega)⟩)) ∈ S)
    (g2 : vxor (vxor (circVert v ι s₀) (unitVec (ι ⟨(s₀ + 1) % L, Nat.mod_lt _ (by omega)⟩)))
      (unitVec (ι ⟨(s₀ + 2) % L, Nat.mod_lt _ (by omega)⟩)) ∈ S)
    (g3 : vxor (circVert v ι s₀) (unitVec (ι ⟨(s₀ + 2) % L, Nat.mod_lt _ (by omega)⟩)) ∈ S)
    (g4 : vxor (vxor (circVert v ι s₀) (unitVec (ι ⟨s₀ % L, Nat.mod_lt _ (by omega)⟩)))
      (unitVec (ι ⟨(s₀ + 2) % L, Nat.mod_lt _ (by omega)⟩)) ∈ S) : False := by
  have hL0 : 0 < L := by omega
  have hι' := rs_arcSeq_injective hι hL0 s₀ L le_rfl
  have hsub : ∀ x ∈ circuitVerts (circVert v ι s₀) (arcSeq ι hL0 s₀ L), x ∈ circuitVerts v ι := by
    intro x hx
    obtain ⟨s, rfl⟩ := rs_exists_circVert _ hι' hL0 x hx
    rw [rs_circVert_rot v hι hL0]; exact rs_circVert_mem v hι hL0 _
  have hv' : circVert v ι s₀ ℓ = false := by
    rw [rs_circVert_apply_of_not _ _ _ _ hlast, hv]
  exact d3_window hLn hL S hS hanti hR5 (circVert v ι s₀) (arcSeq ι hL0 s₀ L) hι' ℓ
    (fun q => hlast _) hv' (fun x hx => hKinf x (hsub x hx)) (fun x hx => hKlift x (hsub x hx))
    g1 g2 g3 g4

end p53

end ResistantSets.Common


namespace ResistantSets.Common
open ResistantSets
/-- The point of the 3-face at `a` spanned by `j 0, j 1, j 2` reached by flipping where `d` is true. -/
def facePt {n : ℕ} (a : Fin n → Bool) (j : Fin 3 → Fin n) (d : Fin 3 → Bool) : Fin n → Bool :=
  vxor a (fun i => decide (∃ k, j k = i ∧ d k = true))

/-- Membership in a 3-face restriction is membership of the matching face point. -/
theorem rs_mem_restrict_face {n : ℕ} (S : Finset (Fin n → Bool)) (j : Fin 3 ↪ Fin n)
    (a : Fin n → Bool) (y : Fin 3 → Bool) :
    y ∈ restrict S j a ↔ facePt a j (vxor y (fun k => a (j k))) ∈ S := by
  have hx : ∀ x : Fin n → Bool, ((∀ k, x (j k) = y k) ∧ ∀ i, (∀ k, j k ≠ i) → x i = a i) ↔
      x = facePt a j (vxor y (fun k => a (j k))) := by
    intro x
    constructor
    · rintro ⟨h1, h2⟩
      funext i
      by_cases hi : ∃ k, j k = i
      · obtain ⟨k, rfl⟩ := hi
        simp only [facePt, rs_vxor_apply, h1, j.injective.eq_iff, exists_eq_left]
        cases y k <;> cases a (j k) <;> rfl
      · simp only [not_exists] at hi
        simp [facePt, h2 i hi, hi]
    · rintro rfl
      refine ⟨fun k => ?_, fun i hi => by simp [facePt, hi]⟩
      simp only [facePt, rs_vxor_apply, j.injective.eq_iff, exists_eq_left]
      cases y k <;> cases a (j k) <;> rfl
  unfold restrict
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hxS, hx'⟩; rwa [(hx x).1 hx'] at hxS
  · intro h; exact ⟨_, h, (hx _).2 rfl⟩

theorem rs_mem_Rk1_one (z : Fin 3 → Bool) : z ∈ Rk1 1 ↔ xor (xor (z 0) (z 1)) (z 2) = false := by
  revert z; decide

/-- Witness builder (I) for `R_{1,1}`: a 3-face whose feasible points are those at odd distance
from `a` is an `R_{1,1}` restriction. -/
theorem rs_hasRestriction_R11 {n : ℕ} (S : Finset (Fin n → Bool)) (j : Fin 3 ↪ Fin n)
    (a : Fin n → Bool)
    (h : ∀ d, facePt a j d ∈ S ↔ xor (xor (d 0) (d 1)) (d 2) = true) :
    HasRestriction S (Rk1 1) := by
  refine ⟨by omega, j, a, Equiv.refl _, vxor (fun k => a (j k)) (unitVec 0), ?_⟩
  ext z
  rw [rs_mem_Rk1_one, Finset.mem_image]
  constructor
  · intro hz
    refine ⟨vxor z (vxor (fun k => a (j k)) (unitVec 0)), ?_,
      by simp only [Equiv.refl_symm, Equiv.refl_apply]; exact rs_vxor_vxor_cancel _ _⟩
    rw [rs_mem_restrict_face, h]
    simp only [rs_vxor_apply, rs_unitVec_apply]
    revert hz; generalize z 0 = z0; generalize z 1 = z1; generalize z 2 = z2
    cases z0 <;> cases z1 <;> cases z2 <;> simp
  · rintro ⟨y, hy, rfl⟩
    rw [rs_mem_restrict_face, h] at hy
    simp only [Equiv.refl_symm, Equiv.refl_apply, rs_vxor_apply, rs_unitVec_apply] at hy ⊢
    revert hy; generalize y 0 = z0; generalize y 1 = z1; generalize y 2 = z2
    generalize a (j 0) = a0; generalize a (j 1) = a1; generalize a (j 2) = a2
    cases z0 <;> cases z1 <;> cases z2 <;> cases a0 <;> cases a1 <;> cases a2 <;> simp

/-! ### Straight circuits (first proved in lemma_5_1) -/
end ResistantSets.Common

/-! ### Helpers first proved in lemma_5_4
Route (no induction, standard position): with `S' = S ∩ L0` a face avoiding `0` and `1_ℓ`,
`(⋄)` spreads to `L1 \ A` by 5.1 on rerouted circuits (`reroute`, `d1`), to `A = S' △ e_ℓ` by a
local window (`u1`); `A ∩ S` is all or nothing (`u2`, `conn`); next to `A` the layer `L1` is
infeasible (`u3` for three fixed coordinates, `u4` and `corner` with 5.3 for two); the
closest-pair builder `rk1_build` / `cp_lemma` then pins `S ∩ G` to `S'` or `S' ∪ A`; `S' = ∅` is
plane propagation on the face (`plane_face`). -/

namespace ResistantSets.Common
open ResistantSets

theorem rs_mem_Rk1 (k : ℕ) (z : Fin (k + 2) → Bool) :
    z ∈ Rk1 k ↔ ((∀ i j : Fin (k + 2), i ≠ Fin.last (k + 1) → j ≠ Fin.last (k + 1) → z i = z j) ↔
      z (Fin.last (k + 1)) = false) := by
  unfold Rk1
  rw [rs_mem_reflProd_zero (m := k + 1)]
  apply iff_congr _ Iff.rfl
  have h0 : (0 : Fin (k + 2)) ≠ Fin.last (k + 1) := by
    intro h; have := congrArg Fin.val h; simp at this
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h) i j hi hj
    all_goals
      obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.2 hi
      obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.2 hj
      have h1 := congrFun h i'; have h2 := congrFun h j'
      simp only [Fin.init] at h1 h2
      rw [h1, h2]
  · intro h
    have key : ∀ i : Fin (k + 1), Fin.init z i = z 0 := fun i =>
      h _ _ (Fin.castSucc_lt_last i).ne h0
    cases hz : z 0
    · left; funext i; rw [key, hz]
    · right; funext i; rw [key, hz]

section rk1
variable {n : ℕ}

/-- Closest-pair builder (H): feasible `a, b` agreeing at `c`, with `k + 1` differing
coordinates, no other feasible point of their span, and (⋄)-type lifts at `c` on the span,
give an `R_{k,1}` restriction (first proved in lemma_5_4). -/
theorem rk1_build (S : Finset (Fin n → Bool)) (c : Fin n) (a b : Fin n → Bool) (k : ℕ)
    (hcard : (Finset.univ.filter fun i => a i ≠ b i).card = k + 1)
    (hc : a c = b c) (ha : a ∈ S) (hb : b ∈ S)
    (hmid : ∀ x, (∀ j, a j = b j → x j = a j) → x ≠ a → x ≠ b → x ∉ S)
    (hdia : ∀ x, (∀ j, a j = b j → x j = a j) → (x ∈ S ↔ vxor x (unitVec c) ∉ S)) :
    HasRestriction S (Rk1 k) := by
  set D := Finset.univ.filter fun i => a i ≠ b i with hD
  let f := D.orderEmbOfFin hcard
  have hfD : ∀ q, f q ∈ D := fun q => D.orderEmbOfFin_mem hcard q
  have hcD : c ∉ D := by simp [hD, hc]
  have hfc : ∀ q, f q ≠ c := fun q h => hcD (h ▸ hfD q)
  have hDf : ∀ i ∈ D, ∃ q, f q = i := by
    intro i hi
    have : i ∈ Set.range f := by
      rw [show Set.range f = (D : Set (Fin n)) from D.range_orderEmbOfFin hcard]; exact hi
    exact this
  let ιf : Fin (k + 2) → Fin n := fun q => if h : q.val < k + 1 then f ⟨q.val, h⟩ else c
  have hιl : ιf (Fin.last (k + 1)) = c := by simp [ιf]
  have hιc : ∀ q : Fin (k + 1), ιf q.castSucc = f q := by
    intro q; simp only [ιf, Fin.val_castSucc, dif_pos q.isLt]
  have hιinj : Function.Injective ιf := by
    intro p q hpq
    simp only [ιf] at hpq
    split_ifs at hpq with h1 h2 h2
    · have := f.injective hpq; ext; simpa using this
    · exact absurd hpq (hfc _)
    · exact absurd hpq.symm (hfc _)
    · ext; omega
  let ι : Fin (k + 2) ↪ Fin n := ⟨ιf, hιinj⟩
  let t : Fin (k + 2) → Bool := fun q => a (ιf q)
  refine ⟨by omega, ι, a, Equiv.refl _, t, ?_⟩
  -- pattern points
  let P : (Fin (k + 1) → Bool) → Fin n → Bool :=
    fun w => vxor a (fun j => decide (∃ q, f q = j ∧ w q = true))
  have hPf : ∀ w q, P w (f q) = xor (a (f q)) (w q) := by
    intro w q
    simp only [P, rs_vxor_apply, f.injective.eq_iff, exists_eq_left]
    cases w q <;> rfl
  have hPoff : ∀ w j, j ∉ D → P w j = a j := by
    intro w j hj
    have : ¬ ∃ q, f q = j ∧ w q = true := fun ⟨q, hq, _⟩ => hj (hq ▸ hfD q)
    simp [P, rs_vxor_apply, this]
  have hPspan : ∀ w j, a j = b j → P w j = a j := fun w j hj =>
    hPoff w j (by simp [hD, hj])
  have hPa : ∀ w, P w = a ↔ ∀ q, w q = false := by
    intro w; constructor
    · intro h q; have := hPf w q; rw [h] at this; cases hw : w q <;> simp_all
    · intro h; funext j
      by_cases hj : j ∈ D
      · obtain ⟨q, rfl⟩ := hDf j hj; rw [hPf, h]; simp
      · exact hPoff w j hj
  have hPb : ∀ w, P w = b ↔ ∀ q, w q = true := by
    intro w
    have hbD : ∀ q, b (f q) = !a (f q) := by
      intro q; have := hfD q; simp only [hD, Finset.mem_filter, Finset.mem_univ, true_and] at this
      cases h1 : a (f q) <;> cases h2 : b (f q) <;> simp_all
    constructor
    · intro h q; have := hPf w q; rw [h, hbD] at this; cases hw : w q <;> cases a (f q) <;> simp_all
    · intro h; funext j
      by_cases hj : j ∈ D
      · obtain ⟨q, rfl⟩ := hDf j hj; rw [hPf, h, hbD]; cases a (f q) <;> rfl
      · rw [hPoff w j hj]; simpa [hD] using hj
  -- membership of a code
  have hcode : ∀ z : Fin (k + 2) → Bool, vxor z t ∈ restrict S ι a ↔
      (if z (Fin.last (k + 1)) then vxor (P (Fin.init z)) (unitVec c) else P (Fin.init z)) ∈ S := by
    intro z
    set X := (if z (Fin.last (k + 1)) then vxor (P (Fin.init z)) (unitVec c)
      else P (Fin.init z)) with hX
    have hXι : ∀ q, X (ι q) = vxor z t q := by
      intro q
      show X (ιf q) = xor (z q) (a (ιf q))
      by_cases hq : q.val < k + 1
      · obtain ⟨q', rfl⟩ : ∃ q' : Fin (k + 1), q'.castSucc = q := ⟨⟨q.val, hq⟩, rfl⟩
        rw [hιc]
        have hne : f q' ≠ c := hfc q'
        have : Fin.init z q' = z q'.castSucc := rfl
        cases hz : z (Fin.last (k + 1)) <;>
          simp [hX, hz, rs_vxor_apply, rs_unitVec_apply, hne, hPf, this, Bool.xor_comm]
      · have : q = Fin.last (k + 1) := by ext; simp; omega
        subst this
        rw [hιl]
        have hPc : P (Fin.init z) c = a c := hPoff _ c hcD
        cases hz : z (Fin.last (k + 1)) <;>
          simp [hX, hz, rs_vxor_apply, rs_unitVec_apply, hPc]
    have hXoff : ∀ j, (∀ q, ι q ≠ j) → X j = a j := by
      intro j hj
      have hjc : j ≠ c := fun h => hj (Fin.last _) (by simp [ι, hιl, h])
      have hjD : j ∉ D := by
        intro h; obtain ⟨q, rfl⟩ := hDf j h; exact hj q.castSucc (by simp [ι, hιc])
      cases hz : z (Fin.last (k + 1)) <;>
        simp [hX, hz, rs_vxor_apply, rs_unitVec_apply, hjc, hPoff _ j hjD]
    unfold restrict
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨Y, hYS, hY1, hY2⟩
      have : Y = X := by
        funext j
        by_cases hj : ∃ q, ι q = j
        · obtain ⟨q, rfl⟩ := hj; rw [hY1, hXι]
        · push_neg at hj; rw [hY2 j hj, hXoff j hj]
      rwa [this] at hYS
    · intro h; exact ⟨X, h, hXι, hXoff⟩
  ext z
  rw [rs_mem_Rk1]
  have himg : z ∈ (restrict S ι a).image (fun x => vxor (fun j => x ((Equiv.refl _).symm j)) t)
      ↔ vxor z t ∈ restrict S ι a := by
    simp only [Equiv.refl_symm, Equiv.refl_apply, Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have : vxor (vxor (fun j => y j) t) t = y := by funext j; simp [rs_vxor_apply]
      rwa [this]
    · intro h; exact ⟨_, h, by funext j; simp [rs_vxor_apply]⟩
  rw [himg, hcode]
  have hall : (∀ i j : Fin (k + 2), i ≠ Fin.last (k + 1) → j ≠ Fin.last (k + 1) → z i = z j) ↔
      (P (Fin.init z) = a ∨ P (Fin.init z) = b) := by
    rw [hPa, hPb]
    constructor
    · intro h
      cases h0 : z 0
      · left; intro q
        have := h q.castSucc 0 (Fin.castSucc_lt_last q).ne (by simp)
        simp only [Fin.init]; rw [this, h0]
      · right; intro q
        have := h q.castSucc 0 (Fin.castSucc_lt_last q).ne (by simp)
        simp only [Fin.init]; rw [this, h0]
    · rintro (h | h) i j hi hj
      all_goals
        obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.2 hi
        obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.2 hj
        have h1 := h i'; have h2 := h j'
        simp only [Fin.init] at h1 h2
        rw [h1, h2]
  rw [hall]
  have hS2 : ∀ w, P w ∈ S ↔ (P w = a ∨ P w = b) := by
    intro w; constructor
    · intro h; by_contra hne; push_neg at hne; exact hmid _ (hPspan w) hne.1 hne.2 h
    · rintro (h | h) <;> rw [h] <;> assumption
  cases hz : z (Fin.last (k + 1))
  · simp only [Bool.false_eq_true, if_false, iff_true]; rw [hS2]
  · simp only [if_true, Bool.true_eq_false, iff_false]
    have h := hdia _ (hPspan (Fin.init z))
    rw [hS2] at h
    generalize (P (Fin.init z) = a ∨ P (Fin.init z) = b) = Q at h ⊢
    generalize (vxor (P (Fin.init z)) (unitVec c) ∈ S) = R at h ⊢
    constructor
    · intro hn; by_contra hx; exact hn (h.2 hx)
    · intro hx hq; exact h.1 hq hx
end rk1
end ResistantSets.Common

namespace ResistantSets.Common
open ResistantSets

section cp
variable {n : ℕ}

def hd (a b : Fin n → Bool) : ℕ := (Finset.univ.filter fun i => a i ≠ b i).card

theorem hd_lt {a b x : Fin n → Bool} (hx : ∀ j, a j = b j → x j = a j) (hxa : x ≠ a) :
    hd x b < hd a b := by
  unfold hd
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · obtain ⟨j, hj⟩ : ∃ j, x j ≠ a j := by
      by_contra h; push_neg at h; exact hxa (funext h)
    have hab : a j ≠ b j := fun h => hj (hx j h)
    refine ⟨j, by simpa using hab, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
    cases h1 : x j <;> cases h2 : a j <;> cases h3 : b j <;> simp_all
  · intro j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro h1 h2; exact h1 (by rw [hx j h2, h2])

theorem hd_comm (a b : Fin n → Bool) : hd a b = hd b a := by
  unfold hd; congr 1; ext i; simp [eq_comm]

/-- Closest pair: two families of feasible points whose spans are covered by the families and
satisfy (⋄)-lifts at `c` give an `R_{k,1}` restriction (first proved in lemma_5_4). -/
theorem cp_lemma (S : Finset (Fin n → Bool)) (c : Fin n) (A0 B0 : (Fin n → Bool) → Prop) (M : ℕ)
    (hA0 : ∀ x, A0 x → x ∈ S) (hB0 : ∀ x, B0 x → x ∈ S)
    (hcov : ∀ a b x, A0 a → B0 b → (∀ j, a j = b j → x j = a j) → x ∈ S → A0 x ∨ B0 x)
    (hdist : ∀ a b, A0 a → B0 b → 2 ≤ hd a b ∧ hd a b ≤ M + 1)
    (hc : ∀ a b, A0 a → B0 b → a c = b c)
    (hdia : ∀ a b x, A0 a → B0 b → (∀ j, a j = b j → x j = a j) →
      (x ∈ S ↔ vxor x (unitVec c) ∉ S))
    (hex : ∃ a b, A0 a ∧ B0 b) :
    ∃ k, 1 ≤ k ∧ k ≤ M ∧ HasRestriction S (Rk1 k) := by
  classical
  have hE : ∃ d, ∃ a b, A0 a ∧ B0 b ∧ hd a b = d := by
    obtain ⟨a, b, ha, hb⟩ := hex; exact ⟨_, a, b, ha, hb, rfl⟩
  obtain ⟨a, b, ha, hb, hab⟩ := Nat.find_spec hE
  have hmin : ∀ a' b', A0 a' → B0 b' → Nat.find hE ≤ hd a' b' := fun a' b' h1 h2 =>
    Nat.find_min' hE ⟨a', b', h1, h2, rfl⟩
  obtain ⟨h2, hM⟩ := hdist a b ha hb
  refine ⟨hd a b - 1, by omega, by omega, ?_⟩
  refine rk1_build S c a b (hd a b - 1) (by unfold hd at h2 ⊢; omega) (hc a b ha hb)
    (hA0 a ha) (hB0 b hb) ?_ (fun x => hdia a b x ha hb)
  intro x hx hxa hxb hxS
  rcases hcov a b x ha hb hx hxS with h | h
  · have := hmin x b h hb; have := hd_lt hx hxa; omega
  · have hx' : ∀ j, b j = a j → x j = b j := fun j hj => by rw [hx j hj.symm, hj]
    have := hmin a x ha h
    have := hd_lt hx' hxb
    rw [hd_comm x a, hd_comm b a] at this; omega

end cp
end ResistantSets.Common

namespace ResistantSets.Common
open ResistantSets

section reroute
variable {n : ℕ}

/-- The circuit sequence following `lst` on positions `< lst.length`, standard afterwards. -/
def tauL (n : ℕ) (lst : List ℕ) : Fin (n - 1) → Fin n :=
  fun q => ⟨(lst.getD q.val q.val) % n, Nat.mod_lt _ (by have := q.isLt; omega)⟩

/-- The point with support `lst.take j`. -/
def ptL (n : ℕ) (lst : List ℕ) (j : ℕ) : Fin n → Bool := fun k => decide (k.val ∈ lst.take j)

variable {lst : List ℕ} {r : ℕ}

theorem tauL_val (hr : r ≤ n - 1) (hlen : lst.length = r) (hlt : ∀ x ∈ lst, x < r)
    (q : Fin (n - 1)) : (tauL n lst q).val = if q.val < r then lst.getD q.val q.val else q.val := by
  unfold tauL
  simp only
  split_ifs with h
  · have hm : lst.getD q.val q.val ∈ lst := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    have := hlt _ hm
    exact Nat.mod_eq_of_lt (by omega)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact Nat.mod_eq_of_lt (by have := q.isLt; omega)

theorem tauL_inj (hr : r ≤ n - 1) (hnd : lst.Nodup) (hlen : lst.length = r)
    (hlt : ∀ x ∈ lst, x < r) : Function.Injective (tauL n lst) := by
  intro p q hpq
  have h := congrArg Fin.val hpq
  rw [tauL_val hr hlen hlt, tauL_val hr hlen hlt] at h
  ext
  split_ifs at h with h1 h2 h2
  · rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at h
    exact (hnd.getElem_inj_iff).1 h
  · rw [List.getD_eq_getElem _ _ (by omega)] at h
    have := hlt _ (List.getElem_mem (by omega : p.val < lst.length)); omega
  · rw [List.getD_eq_getElem _ _ (by omega)] at h
    have := hlt _ (List.getElem_mem (by omega : q.val < lst.length)); omega
  · exact h

theorem tauL_last (h0 : 0 < n) (hr : r ≤ n - 1) (hlen : lst.length = r) (hlt : ∀ x ∈ lst, x < r)
    (q : Fin (n - 1)) : tauL n lst q ≠ lastCoord n h0 := by
  intro h
  have h := congrArg Fin.val h
  rw [tauL_val hr hlen hlt] at h
  simp only [lastCoord] at h
  split_ifs at h with h1
  · rw [List.getD_eq_getElem _ _ (by omega)] at h
    have := hlt _ (List.getElem_mem (by omega : q.val < lst.length)); omega
  · have := q.isLt; omega

theorem mem_seqPrefix_tauL (hr : r ≤ n - 1) (hlen : lst.length = r) (hlt : ∀ x ∈ lst, x < r)
    (hnd : lst.Nodup) (j : ℕ) (hj : j ≤ r) (k : Fin n) :
    k ∈ seqPrefix (tauL n lst) j ↔ k.val ∈ lst.take j := by
  rw [rs_mem_seqPrefix]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [tauL_val hr hlen hlt, if_pos (by omega), List.getD_eq_getElem _ _ (by omega)]
    rw [List.mem_iff_getElem]
    exact ⟨q.val, by simp; omega, by simp⟩
  · intro hk
    rw [List.mem_iff_getElem] at hk
    obtain ⟨m, hm, hmk⟩ := hk
    rw [List.length_take] at hm
    have hmj : m < j := by omega
    have hmr : m < r := by omega
    refine ⟨⟨m, by omega⟩, hmj, ?_⟩
    ext
    rw [tauL_val hr hlen hlt, if_pos hmr, List.getD_eq_getElem _ _ (by show m < lst.length; omega)]
    rw [← hmk]; simp

theorem mem_seqPrefix_tauL_ge (hr : r ≤ n - 1) (hlen : lst.length = r) (hlt : ∀ x ∈ lst, x < r)
    (hnd : lst.Nodup) (j : ℕ) (hj : r ≤ j) (k : Fin n) :
    k ∈ seqPrefix (tauL n lst) j ↔ k ∈ seqPrefix (stdSeq n) j := by
  rw [rs_mem_seqPrefix, rs_mem_seqPrefix]
  have hcov : ∀ x < r, x ∈ lst := by
    intro x hx
    by_contra hnot
    have hsub : lst.toFinset ⊆ (Finset.range r).erase x := by
      intro y hy; simp only [List.mem_toFinset] at hy
      simp only [Finset.mem_erase, Finset.mem_range]
      exact ⟨fun h => hnot (h ▸ hy), hlt y hy⟩
    have := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd, Finset.card_erase_of_mem (by simpa using hx)] at this
    simp at this; omega
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨⟨(tauL n lst q).val, ?_⟩, ?_, rfl⟩
    · rw [tauL_val hr hlen hlt]; split_ifs with h
      · rw [List.getD_eq_getElem _ _ (by omega)]
        have := hlt _ (List.getElem_mem (by omega : q.val < lst.length)); omega
      · exact q.isLt
    · rw [tauL_val hr hlen hlt]; split_ifs with h
      · rw [List.getD_eq_getElem _ _ (by omega)]
        have := hlt _ (List.getElem_mem (by omega : q.val < lst.length)); omega
      · omega
  · rintro ⟨q, hq, rfl⟩
    by_cases hqr : q.val < r
    · obtain ⟨m, hm, hmq⟩ := List.mem_iff_getElem.1 (hcov _ hqr)
      have hmr : m < r := by omega
      refine ⟨⟨m, by omega⟩, (by show m < j; omega), ?_⟩
      ext; rw [tauL_val hr hlen hlt, if_pos hmr, List.getD_eq_getElem _ _ hm, hmq]
      rfl
    · refine ⟨q, hq, ?_⟩
      ext; rw [tauL_val hr hlen hlt, if_neg hqr]; rfl

@[simp] theorem zero_vxor (x : Fin n → Bool) : vxor (fun _ => false) x = x := by
  funext j; simp

theorem chi_suffix {L : ℕ} {ι : Fin L → Fin n} (hι : Function.Injective ι) (c : Fin n)
    (hlast : ∀ p, ι p ≠ c) (hLn : L + 1 = n) (j : ℕ) :
    chi (seqSuffix ι j) = cmpl (vxor (chi (seqPrefix ι j)) (unitVec c)) := by
  funext k
  simp only [rs_chi_apply, rs_cmpl_apply, rs_vxor_apply, rs_unitVec_apply]
  by_cases hk : k = c
  · subst hk
    have h1 : k ∉ seqSuffix ι j := by rw [rs_mem_seqSuffix]; rintro ⟨q, _, hq⟩; exact hlast q hq
    have h2 : k ∉ seqPrefix ι j := by rw [rs_mem_seqPrefix]; rintro ⟨q, _, hq⟩; exact hlast q hq
    simp [h1, h2]
  · obtain ⟨p, rfl⟩ := rs_seq_surj hι c hlast hLn k hk
    have h1 : ι p ∈ seqSuffix ι j ↔ j ≤ p.val := by
      rw [rs_mem_seqSuffix]; constructor
      · rintro ⟨q, hq, h⟩; rw [hι h] at hq; exact hq
      · intro h; exact ⟨p, h, rfl⟩
    have h2 : ι p ∈ seqPrefix ι j ↔ p.val < j := by
      rw [rs_mem_seqPrefix]; constructor
      · rintro ⟨q, hq, h⟩; rw [hι h] at hq; exact hq
      · intro h; exact ⟨p, h, rfl⟩
    by_cases hp : j ≤ p.val
    · simp [h1.2 hp, show ¬ ι p ∈ seqPrefix ι j from fun h => by have := h2.1 h; omega, hk]
    · simp [show ¬ ι p ∈ seqSuffix ι j from fun h => hp (h1.1 h), h2.2 (by omega), hk]

theorem ptL_eq (hr : r ≤ n - 1) (hlen : lst.length = r) (hlt : ∀ x ∈ lst, x < r)
    (hnd : lst.Nodup) (j : ℕ) (hj : j ≤ r) :
    vxor (fun _ => false) (chi (seqPrefix (tauL n lst) j)) = ptL n lst j := by
  funext k
  simp only [rs_vxor_apply, rs_chi_apply, Bool.false_xor, ptL]
  exact decide_eq_decide.2 (mem_seqPrefix_tauL hr hlen hlt hnd j hj k)

theorem std_pre_mem (hn : 2 ≤ n) (S : Finset (Fin n → Bool)) (j : ℕ) (hj : j ≤ n - 1) :
    vxor (fun _ => false) (chi (seqPrefix (stdSeq n) j)) ∈
      circuitVerts (fun _ => false) (stdSeq n) :=
  Finset.mem_union_left _ (Finset.mem_image.2 ⟨j, Finset.mem_range.2 (by omega), rfl⟩)

theorem std_suf_mem (hn : 2 ≤ n) (j : ℕ) (hj : j ≤ n - 1) :
    vxor (fun _ => false) (chi (seqSuffix (stdSeq n) j)) ∈
      circuitVerts (fun _ => false) (stdSeq n) :=
  Finset.mem_union_right _ (Finset.mem_image.2 ⟨j, Finset.mem_range.2 (by omega), rfl⟩)

theorem stdSeq_inj (n : ℕ) : Function.Injective (stdSeq n) := by
  intro p q h; ext; have := congrArg Fin.val h; simpa [stdSeq] using this

theorem stdSeq_last (hn : 2 ≤ n) (q : Fin (n - 1)) : stdSeq n q ≠ lastCoord n (by omega) := by
  intro h; have := congrArg Fin.val h; simp [stdSeq, lastCoord] at this; omega

/-- Rerouting (1): the circuit `(0 : lst, r, …, n − 2)` is infeasible with feasible lift when its
prefix points up to `r` are infeasible and satisfy (⋄) (first proved in lemma_5_4). -/
theorem reroute (hn : 3 ≤ n) (S : Finset (Fin n → Bool))
    (hKinf : ∀ w ∈ circuitVerts (fun _ => false) (stdSeq n), w ∉ S)
    (hKlift : ∀ w ∈ circuitVerts (fun _ => false) (stdSeq n),
      vxor w (unitVec (lastCoord n (by omega))) ∈ S)
    (hr : r ≤ n - 1) (hnd : lst.Nodup) (hlen : lst.length = r) (hlt : ∀ x ∈ lst, x < r)
    (hP : ∀ j ≤ r, ptL n lst j ∉ S ∧ Diamond S (lastCoord n (by omega)) (ptL n lst j)) :
    IsStraightCircuit (tauL n lst) ∧
      (∀ w ∈ circuitVerts (fun _ => false) (tauL n lst), w ∉ S) ∧
      (∀ w ∈ circuitVerts (fun _ => false) (tauL n lst), w (lastCoord n (by omega)) = false) ∧
      (∀ w ∈ circuitVerts (fun _ => false) (tauL n lst),
        vxor w (unitVec (lastCoord n (by omega))) ∈ S) := by
  have hinj := tauL_inj hr hnd hlen hlt
  have hlast := tauL_last (n := n) (by omega) hr hlen hlt
  have hLn : n - 1 + 1 = n := by omega
  have hpre_ge : ∀ j, r ≤ j → chi (seqPrefix (tauL n lst) j) = chi (seqPrefix (stdSeq n) j) := by
    intro j hj; funext k; simp only [rs_chi_apply]
    exact decide_eq_decide.2 (mem_seqPrefix_tauL_ge hr hlen hlt hnd j hj k)
  have key : ∀ w ∈ circuitVerts (fun _ => false) (tauL n lst),
      w ∉ S ∧ vxor w (unitVec (lastCoord n (by omega))) ∈ S := by
    intro w hw
    unfold circuitVerts at hw
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range] at hw
    rcases hw with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · by_cases hjr : j ≤ r
      · rw [ptL_eq hr hlen hlt hnd j hjr]
        obtain ⟨h1, h2, h3, h4⟩ := hP j hjr
        refine ⟨h1, ?_⟩
        by_contra h; exact h1 (h2.2 (h3.2 h))
      · rw [hpre_ge j (by omega)]
        exact ⟨hKinf _ (std_pre_mem (by omega) S j (by omega)),
          hKlift _ (std_pre_mem (by omega) S j (by omega))⟩
    · rw [chi_suffix hinj _ hlast hLn]
      by_cases hjr : j ≤ r
      · have hp := ptL_eq hr hlen hlt hnd j hjr
        rw [zero_vxor] at hp ⊢
        rw [hp]
        obtain ⟨h1, h2, h3, h4⟩ := hP j hjr
        have hcm : vxor (cmpl (vxor (ptL n lst j) (unitVec (lastCoord n (by omega)))))
            (unitVec (lastCoord n (by omega))) = cmpl (ptL n lst j) := by
          funext k; simp
        rw [hcm]
        refine ⟨fun h => h1 (h2.2 h), ?_⟩
        have hPe : vxor (ptL n lst j) (unitVec (lastCoord n (by omega))) ∈ S := by
          by_contra h'; exact h1 (h2.2 (h3.2 h'))
        by_contra h; exact (h4.2 h) hPe
      · rw [hpre_ge j (by omega), ← chi_suffix (stdSeq_inj n) _ (stdSeq_last (by omega)) hLn]
        exact ⟨hKinf _ (std_suf_mem (by omega) j (by omega)),
          hKlift _ (std_suf_mem (by omega) j (by omega))⟩
  refine ⟨⟨by omega, hinj⟩, fun w hw => (key w hw).1, ?_, fun w hw => (key w hw).2⟩
  intro w hw
  unfold circuitVerts at hw
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range] at hw
  rcases hw with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · simp only [rs_vxor_apply, rs_chi_apply, Bool.false_xor, decide_eq_false_iff_not,
      rs_mem_seqPrefix]
    rintro ⟨q, _, hq⟩; exact hlast q hq
  · simp only [rs_vxor_apply, rs_chi_apply, Bool.false_xor, decide_eq_false_iff_not,
      rs_mem_seqSuffix]
    rintro ⟨q, _, hq⟩; exact hlast q hq

end reroute
end ResistantSets.Common

namespace ResistantSets.Common
open ResistantSets

section win
variable {n : ℕ}

/-- Clause schemas for the window checker of lemma_5_4. -/
inductive Bx
  | frag (x p q r : ℕ) | anti (k : ℕ) | r11 (x p q r : ℕ) | dia (k j : ℕ) | fact (k : ℕ) (b : Bool)
  | xc (i : ℕ)

def r11cl (x p q r : ℕ) : Clause :=
  (List.range 8).map fun d =>
    (x ^^^ (if d.testBit 0 then 2 ^ p else 0) ^^^ (if d.testBit 1 then 2 ^ q else 0) ^^^
      (if d.testBit 2 then 2 ^ r else 0),
     !(xor (xor (d.testBit 0) (d.testBit 1)) (d.testBit 2)))

def Bx.cl (extra : List Clause) : Bx → Clause
  | .frag x p q r => [(x, true), (x ^^^ 2 ^ p, true), (x ^^^ 2 ^ q, true), (x ^^^ 2 ^ r, true),
      (x ^^^ 2 ^ p ^^^ 2 ^ q, false), (x ^^^ 2 ^ q ^^^ 2 ^ r, false)]
  | .anti k => [(k, false), (k ^^^ 63, false)]
  | .r11 x p q r => r11cl x p q r
  | .dia k j => (l51cls k).getD j []
  | .fact k b => [(k, b)]
  | .xc i => extra.getD i []

def Bx.ok (facts : List Lit) (dias : List ℕ) (ne : ℕ) : Bx → Bool
  | .frag _ p q r => realB p && realB q && realB r && p != q && q != r && p != r
  | .anti _ => true
  | .r11 _ p q r => realB p && realB q && realB r && p != q && q != r && p != r
  | .dia k j => dias.contains k && decide (j < 6)
  | .fact k b => facts.contains (k, b)
  | .xc i => decide (i < ne)

theorem cpt_flip3 {c : Fin 4 → Fin n} {L : Fin n} (hc : Function.Injective c) (hcl : ∀ m, c m ≠ L)
    (w : Fin n → Bool) (x p q r : ℕ) (hp : realB p = true) (hq : realB q = true)
    (hr : realB r = true) (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) (d : Fin 3 → Bool) :
    facePt (cpt w c L x) ![rc c L p, rc c L q, rc c L r] d =
      cpt w c L (x ^^^ (if d 0 then 2 ^ p else 0) ^^^ (if d 1 then 2 ^ q else 0) ^^^
        (if d 2 then 2 ^ r else 0)) := by
  classical
  have step : ∀ (k m : ℕ) (b : Bool), realB m = true →
      cpt w c L (k ^^^ (if b then 2 ^ m else 0)) =
        vxor (cpt w c L k) (fun j => decide (j = rc c L m ∧ b = true)) := by
    intro k m b hm
    cases b
    · simp
    · rw [if_pos rfl, ← cpt_flip hc hcl w k hm]; funext j; simp
  rw [step _ _ _ hr, step _ _ _ hq, step _ _ _ hp]
  have h1 := rc_ne hc hcl hp hq hpq
  have h2 := rc_ne hc hcl hq hr hqr
  have h3 := rc_ne hc hcl hp hr hpr
  funext j
  simp only [facePt, rs_vxor_apply]
  have e : (∃ k : Fin 3, ![rc c L p, rc c L q, rc c L r] k = j ∧ d k = true) ↔
      ((j = rc c L p ∧ d 0 = true) ∨ (j = rc c L q ∧ d 1 = true)) ∨ (j = rc c L r ∧ d 2 = true) := by
    constructor
    · rintro ⟨k, hk, hd⟩
      fin_cases k <;> simp_all
    · rintro ((⟨rfl, h⟩ | ⟨rfl, h⟩) | ⟨rfl, h⟩)
      · exact ⟨0, rfl, h⟩
      · exact ⟨1, rfl, h⟩
      · exact ⟨2, rfl, h⟩
  have e2 : decide (∃ k : Fin 3, ![rc c L p, rc c L q, rc c L r] k = j ∧ d k = true) =
      (decide (j = rc c L p ∧ d 0 = true) || decide (j = rc c L q ∧ d 1 = true) ||
        decide (j = rc c L r ∧ d 2 = true)) := by
    rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, Bool.or_eq_true]; exact e
  rw [e2]
  generalize cpt w c L x j = u
  by_cases a1 : j = rc c L p <;> by_cases a2 : j = rc c L q <;> by_cases a3 : j = rc c L r <;>
    simp_all

theorem bx_sound (S : Finset (Fin n → Bool)) (hS : IsResistant S) (hanti : ¬ HasAntipodal S)
    (hR11 : ¬ HasRestriction S (Rk1 1)) (w : Fin n → Bool) {c : Fin 4 → Fin n} {L : Fin n}
    (hc : Function.Injective c) (hcl : ∀ m, c m ≠ L) (facts : List Lit) (dias : List ℕ)
    (extra : List Clause)
    (hf : ∀ l ∈ facts, decide (cpt w c L l.1 ∈ S) = l.2)
    (hd : ∀ k ∈ dias, L51P S L (cpt w c L k))
    (he : ∀ cl ∈ extra, lsat (fun k => decide (cpt w c L k ∈ S)) cl)
    (a : Bx) (ha : a.ok facts dias extra.length = true) :
    lsat (fun k => decide (cpt w c L k ∈ S)) (a.cl extra) := by
  have h5 : rc c L 5 = L := by simp [rc]
  have hfl : ∀ k, vxor (cpt w c L k) (unitVec L) = cpt w c L (k ^^^ 32) := by
    intro k; have := cpt_flip hc hcl w k (m := 5) (by decide); rw [h5] at this; exact this
  cases a with
  | anti k =>
    simp only [lsat, Bx.cl, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, decide_eq_false_iff_not]
    by_contra h
    push Not at h
    refine hanti ⟨_, h.1, _, h.2, fun i => ?_⟩
    rw [← cpt_cmpl, rs_cmpl_apply]; cases cpt w c L k i <;> decide
  | dia k j =>
    simp only [Bx.ok, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at ha
    obtain ⟨hk, hj⟩ := ha
    have hP := hd k hk
    unfold L51P at hP
    rw [hfl, cpt_cmpl, cpt_cmpl, Nat.xor_assoc, show (32 : ℕ) ^^^ 63 = 31 from rfl] at hP
    interval_cases j <;>
      simp only [lsat, Bx.cl, l51cls, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons,
        List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, decide_eq_true_eq,
        decide_eq_false_iff_not] <;> tauto
  | frag x p q r =>
    simp only [Bx.ok, Bool.and_eq_true, bne_iff_ne, ne_eq] at ha
    obtain ⟨⟨⟨⟨⟨hp, hq⟩, hr⟩, hpq⟩, hqr⟩, hpr⟩ := ha
    simp only [lsat, Bx.cl, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, decide_eq_true_eq, decide_eq_false_iff_not]
    by_contra h
    simp only [not_or, not_not] at h
    obtain ⟨h0, h1, h2, h3, h4, h5'⟩ := h
    refine rs_local_fragile S hS (cpt w c L x) (rc c L p) (rc c L q) (rc c L r)
      (rc_ne hc hcl hp hq hpq) (rc_ne hc hcl hq hr hqr) (rc_ne hc hcl hp hr hpr) h0
      (by rwa [cpt_flip hc hcl w x hp]) (by rwa [cpt_flip hc hcl w x hq])
      (by rwa [cpt_flip hc hcl w x hr]) ?_ ?_
    · rwa [← rs_vxor_assoc, cpt_flip hc hcl w x hp, cpt_flip hc hcl w _ hq]
    · rwa [← rs_vxor_assoc, cpt_flip hc hcl w x hq, cpt_flip hc hcl w _ hr]
  | r11 x p q r =>
    simp only [Bx.ok, Bool.and_eq_true, bne_iff_ne, ne_eq] at ha
    obtain ⟨⟨⟨⟨⟨hp, hq⟩, hr⟩, hpq⟩, hqr⟩, hpr⟩ := ha
    by_contra h
    apply hR11
    have hj : Function.Injective ![rc c L p, rc c L q, rc c L r] := by
      have h1 := rc_ne hc hcl hp hq hpq
      have h2 := rc_ne hc hcl hq hr hqr
      have h3 := rc_ne hc hcl hp hr hpr
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp at hab <;>
        first | rfl | exact absurd hab h1 | exact absurd hab.symm h1 | exact absurd hab h2 |
          exact absurd hab.symm h2 | exact absurd hab h3 | exact absurd hab.symm h3
    refine rs_hasRestriction_R11 S ⟨_, hj⟩ (cpt w c L x) (fun d => ?_)
    show facePt (cpt w c L x) ![rc c L p, rc c L q, rc c L r] d ∈ S ↔ _
    rw [cpt_flip3 hc hcl w x p q r hp hq hr hpq hqr hpr]
    have key : ∀ d' < 8, decide (cpt w c L (x ^^^ (if d'.testBit 0 then 2 ^ p else 0) ^^^
        (if d'.testBit 1 then 2 ^ q else 0) ^^^ (if d'.testBit 2 then 2 ^ r else 0)) ∈ S) =
        xor (xor (d'.testBit 0) (d'.testBit 1)) (d'.testBit 2) := by
      intro d' hd'
      by_contra hne
      apply h
      refine ⟨_, List.mem_map.2 ⟨d', List.mem_range.2 hd', rfl⟩, ?_⟩
      simp only
      revert hne
      generalize decide (cpt w c L _ ∈ S) = u
      cases u <;> cases (xor (xor (d'.testBit 0) (d'.testBit 1)) (d'.testBit 2)) <;> simp
    have := key ((d 0).toNat + 2 * (d 1).toNat + 4 * (d 2).toNat) (by
      cases d 0 <;> cases d 1 <;> cases d 2 <;> decide)
    have b0 : ((d 0).toNat + 2 * (d 1).toNat + 4 * (d 2).toNat).testBit 0 = d 0 := by
      cases d 0 <;> cases d 1 <;> cases d 2 <;> decide
    have b1 : ((d 0).toNat + 2 * (d 1).toNat + 4 * (d 2).toNat).testBit 1 = d 1 := by
      cases d 0 <;> cases d 1 <;> cases d 2 <;> decide
    have b2 : ((d 0).toNat + 2 * (d 1).toNat + 4 * (d 2).toNat).testBit 2 = d 2 := by
      cases d 0 <;> cases d 1 <;> cases d 2 <;> decide
    rw [b0, b1, b2] at this
    rw [← this]; simp
  | fact k b =>
    simp only [Bx.ok, List.contains_iff_mem] at ha
    exact ⟨(k, b), by simp [Bx.cl], hf _ ha⟩
  | xc i =>
    simp only [Bx.ok, decide_eq_true_eq] at ha
    exact he _ (by simp only [Bx.cl]; rw [List.getD_eq_getElem _ _ ha]; exact List.getElem_mem _)

/-- Run the checker on a window: every clause is sound, so the goals hold. -/
theorem win_run (S : Finset (Fin n → Bool)) (hS : IsResistant S) (hanti : ¬ HasAntipodal S)
    (hR11 : ¬ HasRestriction S (Rk1 1)) (w : Fin n → Bool) {c : Fin 4 → Fin n} {L : Fin n}
    (hc : Function.Injective c) (hcl : ∀ m, c m ≠ L) (facts : List Lit) (dias : List ℕ)
    (extra : List Clause)
    (hf : ∀ l ∈ facts, decide (cpt w c L l.1 ∈ S) = l.2)
    (hd : ∀ k ∈ dias, L51P S L (cpt w c L k))
    (he : ∀ cl ∈ extra, lsat (fun k => decide (cpt w c L k ∈ S)) cl)
    (axs : List Bx) (hok : axs.all (Bx.ok facts dias extra.length) = true)
    (goals probes : List Lit) (hchk : check (axs.map (Bx.cl extra)) goals probes (0, 0) = true) :
    ∀ g ∈ goals, decide (cpt w c L g.1 ∈ S) = g.2 := by
  have hall : ∀ cl ∈ axs.map (Bx.cl extra), lsat (fun k => decide (cpt w c L k ∈ S)) cl := by
    intro cl hcl'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hcl'
    exact bx_sound S hS hanti hR11 w hc hcl facts dias extra hf hd he a (List.all_eq_true.1 hok a ha)
  exact check_sound _ hall goals probes (0, 0) (cons_zero _) hchk

end win
end ResistantSets.Common

namespace ResistantSets.Common
open ResistantSets

section wins
variable {n : ℕ}

def w1aF : List Lit := [(0, true), (1, false), (2, false), (3, false), (4, true)]
def w1aD : List ℕ := [0, 1, 2, 5, 6]
def w1aA : List Bx := [.fact 0 true, .fact 1 false, .fact 2 false, .fact 4 true, .dia 0 3, .dia 0 4, .dia 1 2, .dia 2 2, .dia 5 5, .dia 6 0, .anti 4, .anti 5, .anti 6, .anti 25, .anti 27, .frag 27 1 5 0, .frag 59 5 2 0, .frag 59 5 2 1]
def w1aP : List Lit := [(27, true)]
def w1aG : List Lit := [(27, true), (36, false), (59, false)]
theorem w1a_ok : w1aA.all (Bx.ok w1aF w1aD 0) = true := by decide +kernel
theorem w1a_chk : check (w1aA.map (Bx.cl [])) w1aG w1aP (0, 0) = true := by decide +kernel
def w1bF : List Lit := [(0, true), (1, false), (2, false), (3, false), (4, false)]
def w1bD : List ℕ := [0, 1, 2, 5, 6]
def w1bA : List Bx := [.fact 0 true, .fact 1 false, .fact 2 false, .fact 4 false, .dia 0 1, .dia 0 3, .dia 0 4, .dia 1 0, .dia 1 2, .dia 2 0, .dia 2 2, .dia 5 3, .dia 5 4, .dia 5 5, .dia 6 0, .dia 6 3, .dia 6 4, .anti 25, .anti 26, .anti 27, .frag 4 1 5 0, .frag 27 1 5 0, .frag 36 5 2 0, .frag 36 5 2 1, .frag 59 5 2 0, .frag 59 5 2 1]
def w1bP : List Lit := [(27, false), (36, true), (59, true)]
def w1bG : List Lit := [(27, false), (36, true), (59, true)]
theorem w1b_ok : w1bA.all (Bx.ok w1bF w1bD 0) = true := by decide +kernel
theorem w1b_chk : check (w1bA.map (Bx.cl [])) w1bG w1bP (0, 0) = true := by decide +kernel
def w2bF : List Lit := [(0, true), (8, true), (1, false), (2, false), (3, false), (9, false), (10, false), (11, false), (4, false)]
def w2bD : List ℕ := [0, 1, 2, 4, 5, 6, 9, 10]
def w2bA : List Bx := [.fact 0 true, .fact 8 true, .fact 1 false, .fact 2 false, .fact 9 false, .fact 10 false, .fact 4 false, .dia 0 3, .dia 0 4, .dia 1 2, .dia 1 5, .dia 2 2, .dia 2 5, .dia 4 2, .dia 4 5, .dia 5 3, .dia 5 4, .dia 6 3, .dia 6 4, .dia 9 2, .dia 10 2, .anti 8, .anti 12, .anti 13, .anti 14, .frag 5 3 0 2, .frag 6 3 1 2, .frag 51 1 2 0, .r11 57 1 2 5, .r11 58 0 2 5]
def w2bP : List Lit := [(5, false), (6, false), (12, false)]
def w2bG : List Lit := [(12, false)]
theorem w2b_ok : w2bA.all (Bx.ok w2bF w2bD 0) = true := by decide +kernel
theorem w2b_chk : check (w2bA.map (Bx.cl [])) w2bG w2bP (0, 0) = true := by decide +kernel
def w3F : List Lit := [(0, true), (1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, true)]
def w3D : List ℕ := [0, 2, 3, 4, 5]
def w3A : List Bx := [.fact 0 true, .fact 1 false, .fact 2 false, .fact 3 false, .fact 4 false, .fact 5 false, .fact 8 true, .dia 0 3, .dia 2 2, .dia 3 2, .dia 4 2, .dia 5 2, .anti 8, .anti 9, .anti 11, .anti 13, .frag 3 3 1 0, .frag 5 3 2 0, .frag 54 1 3 2, .frag 54 2 0 1, .frag 55 1 3 0, .frag 55 2 3 0]
def w3P : List Lit := [(9, false)]
def w3G : List Lit := [(9, false)]
theorem w3_ok : w3A.all (Bx.ok w3F w3D 0) = true := by decide +kernel
theorem w3_chk : check (w3A.map (Bx.cl [])) w3G w3P (0, 0) = true := by decide +kernel
def w4aF : List Lit := [(0, true), (8, true), (1, false), (2, false), (3, false), (9, false), (10, false), (11, false), (4, true), (12, true), (6, true)]
def w4aD : List ℕ := [2, 14]
def w4aA : List Bx := [.fact 0 true, .fact 2 false, .fact 4 true, .fact 12 true, .fact 6 true, .dia 2 2, .dia 14 2, .anti 0, .anti 4, .anti 6, .anti 12, .frag 59 3 1 2]
def w4aP : List Lit := []
def w4aG : List Lit := [(14, true)]
theorem w4a_ok : w4aA.all (Bx.ok w4aF w4aD 0) = true := by decide +kernel
theorem w4a_chk : check (w4aA.map (Bx.cl [])) w4aG w4aP (0, 0) = true := by decide +kernel
def w4bF : List Lit := [(0, true), (8, true), (1, false), (2, false), (3, false), (9, false), (10, false), (11, false), (4, true), (12, true), (6, false)]
def w4bD : List ℕ := [6, 10]
def w4bA : List Bx := [.fact 8 true, .fact 10 false, .fact 4 true, .fact 12 true, .fact 6 false, .dia 6 2, .dia 10 2, .anti 4, .anti 8, .anti 12, .anti 14, .frag 51 3 1 2]
def w4bP : List Lit := []
def w4bG : List Lit := [(14, false)]
theorem w4b_ok : w4bA.all (Bx.ok w4bF w4bD 0) = true := by decide +kernel
theorem w4b_chk : check (w4bA.map (Bx.cl [])) w4bG w4bP (0, 0) = true := by decide +kernel
def w4cF : List Lit := [(0, true), (8, true), (1, false), (2, false), (3, false), (9, false), (10, false), (11, false), (4, true), (12, true), (5, true)]
def w4cD : List ℕ := [0, 1, 13]
def w4cA : List Bx := [.fact 0 true, .fact 1 false, .fact 4 true, .fact 12 true, .fact 5 true, .dia 0 3, .dia 1 2, .dia 13 2, .anti 4, .anti 5, .anti 12, .frag 59 3 0 2]
def w4cP : List Lit := []
def w4cG : List Lit := [(13, true)]
theorem w4c_ok : w4cA.all (Bx.ok w4cF w4cD 0) = true := by decide +kernel
theorem w4c_chk : check (w4cA.map (Bx.cl [])) w4cG w4cP (0, 0) = true := by decide +kernel
def w4dF : List Lit := [(0, true), (8, true), (1, false), (2, false), (3, false), (9, false), (10, false), (11, false), (4, true), (12, true), (5, false)]
def w4dD : List ℕ := [4, 5, 8, 9, 12, 13]
def w4dA : List Bx := [.fact 8 true, .fact 9 false, .fact 4 true, .fact 12 true, .fact 5 false, .dia 4 3, .dia 5 2, .dia 8 3, .dia 9 2, .dia 12 3, .dia 13 3, .frag 51 3 0 2]
def w4dP : List Lit := []
def w4dG : List Lit := [(13, false)]
theorem w4d_ok : w4dA.all (Bx.ok w4dF w4dD 0) = true := by decide +kernel
theorem w4d_chk : check (w4dA.map (Bx.cl [])) w4dG w4dP (0, 0) = true := by decide +kernel
def w5F : List Lit := [(2, true), (0, false), (1, false), (3, false), (6, true), (7, false)]
def w5D : List ℕ := []
def w5A : List Bx := [.fact 2 true, .fact 0 false, .fact 1 false, .fact 3 false, .xc 0, .frag 1 2 0 1]
def w5P : List Lit := [(4, false)]
def w5G : List Lit := [(4, false)]
theorem w5_ok : w5A.all (Bx.ok w5F w5D 1) = true := by decide +kernel
theorem w5_chk : check (w5A.map (Bx.cl [[(4, false), (5, false)]])) w5G w5P (0, 0) = true := by decide +kernel

theorem l51_codes (S : Finset (Fin n → Bool)) (w : Fin n → Bool) {c : Fin 4 → Fin n} {L : Fin n}
    (hc : Function.Injective c) (hcl : ∀ m, c m ≠ L) (k : ℕ) :
    L51P S L (cpt w c L k) ↔
      (cpt w c L k ∉ S ∧ cpt w c L (k ^^^ 31) ∉ S ∧ cpt w c L (k ^^^ 32) ∈ S ∧
        cpt w c L (k ^^^ 63) ∈ S) ∨
      (cpt w c L k ∈ S ∧ cpt w c L (k ^^^ 31) ∈ S ∧ cpt w c L (k ^^^ 32) ∉ S ∧
        cpt w c L (k ^^^ 63) ∉ S) := by
  have h5 : rc c L 5 = L := by simp [rc]
  have hfl : vxor (cpt w c L k) (unitVec L) = cpt w c L (k ^^^ 32) := by
    have := cpt_flip hc hcl w k (m := 5) (by decide); rw [h5] at this; exact this
  unfold L51P
  rw [hfl, cpt_cmpl, cpt_cmpl, Nat.xor_assoc, show (32 : ℕ) ^^^ 63 = 31 from rfl]

variable (S : Finset (Fin n → Bool)) (hS : IsResistant S) (hanti : ¬ HasAntipodal S)
  (hR11 : ¬ HasRestriction S (Rk1 1)) (w : Fin n → Bool) {c : Fin 4 → Fin n} {L : Fin n}
  (hc : Function.Injective c) (hcl : ∀ m, c m ≠ L)
include hS hanti hR11 hc hcl

theorem winU1 (hb : ∀ l ∈ ([(0, true), (1, false), (2, false), (3, false)] : List Lit),
      decide (cpt w c L l.1 ∈ S) = l.2)
    (hd : ∀ k ∈ w1aD, L51P S L (cpt w c L k)) : L51P S L (cpt w c L 4) := by
  rw [l51_codes S w hc hcl]
  by_cases h4 : cpt w c L 4 ∈ S
  · have hf : ∀ l ∈ w1aF, decide (cpt w c L l.1 ∈ S) = l.2 := by
      intro l hl
      rw [show w1aF = [(0, true), (1, false), (2, false), (3, false)] ++ [(4, true)] from rfl,
        List.mem_append] at hl
      rcases hl with hl | hl
      · exact hb l hl
      · simp only [List.mem_singleton] at hl; subst hl; simpa using h4
    have := win_run S hS hanti hR11 w hc hcl w1aF w1aD [] hf hd (by simp) w1aA w1a_ok w1aG w1aP
      w1a_chk
    simp only [w1aG, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      decide_eq_true_eq, decide_eq_false_iff_not] at this
    exact Or.inr ⟨h4, this.1, this.2.1, this.2.2⟩
  · have hf : ∀ l ∈ w1bF, decide (cpt w c L l.1 ∈ S) = l.2 := by
      intro l hl
      rw [show w1bF = [(0, true), (1, false), (2, false), (3, false)] ++ [(4, false)] from rfl,
        List.mem_append] at hl
      rcases hl with hl | hl
      · exact hb l hl
      · simp only [List.mem_singleton] at hl; subst hl; simpa using h4
    have := win_run S hS hanti hR11 w hc hcl w1bF w1bD [] hf hd (by simp) w1bA w1b_ok w1bG w1bP
      w1b_chk
    simp only [w1bG, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      decide_eq_true_eq, decide_eq_false_iff_not] at this
    exact Or.inl ⟨h4, this.1, this.2.1, this.2.2⟩

theorem winU2 (hb : ∀ l ∈ ([(0, true), (8, true), (1, false), (2, false), (3, false), (9, false),
      (10, false), (11, false)] : List Lit), decide (cpt w c L l.1 ∈ S) = l.2)
    (hd : ∀ k ∈ w2bD, L51P S L (cpt w c L k)) : cpt w c L 4 ∉ S → cpt w c L 12 ∉ S := by
  intro h4
  have hf : ∀ l ∈ w2bF, decide (cpt w c L l.1 ∈ S) = l.2 := by
    intro l hl
    rw [show w2bF = [(0, true), (8, true), (1, false), (2, false), (3, false), (9, false),
      (10, false), (11, false)] ++ [(4, false)] from rfl, List.mem_append] at hl
    rcases hl with hl | hl
    · exact hb l hl
    · simp only [List.mem_singleton] at hl; subst hl; simpa using h4
  have := win_run S hS hanti hR11 w hc hcl w2bF w2bD [] hf hd (by simp) w2bA w2b_ok w2bG w2bP
    w2b_chk
  simpa [w2bG] using this

theorem winU3 (hb : ∀ l ∈ w3F, decide (cpt w c L l.1 ∈ S) = l.2)
    (hd : ∀ k ∈ w3D, L51P S L (cpt w c L k)) : cpt w c L 9 ∉ S := by
  have := win_run S hS hanti hR11 w hc hcl w3F w3D [] hb hd (by simp) w3A w3_ok w3G w3P w3_chk
  simpa [w3G] using this

theorem winU4 (hb : ∀ l ∈ ([(0, true), (8, true), (1, false), (2, false), (3, false), (9, false),
      (10, false), (11, false), (4, true), (12, true)] : List Lit),
      decide (cpt w c L l.1 ∈ S) = l.2)
    (hd : ∀ k ∈ ([0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 13, 14] : List ℕ), L51P S L (cpt w c L k)) :
    (cpt w c L 6 ∈ S ↔ cpt w c L 14 ∈ S) ∧ (cpt w c L 5 ∈ S ↔ cpt w c L 13 ∈ S) := by
  have hd' : ∀ D : List ℕ, D ⊆ [0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 13, 14] →
      ∀ k ∈ D, L51P S L (cpt w c L k) := fun D hD k hk => hd k (hD hk)
  have run : ∀ (F : List Lit) (D : List ℕ) (A : List Bx) (G P : List Lit) (b : ℕ) (v : Bool),
      F = [(0, true), (8, true), (1, false), (2, false), (3, false), (9, false), (10, false),
        (11, false), (4, true), (12, true), (b, v)] → D ⊆ [0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 13, 14] →
      A.all (Bx.ok F D 0) = true → check (A.map (Bx.cl [])) G P (0, 0) = true →
      decide (cpt w c L b ∈ S) = v → ∀ g ∈ G, decide (cpt w c L g.1 ∈ S) = g.2 := by
    intro F D A G P b v hF hD hok hchk hv
    subst hF
    refine win_run S hS hanti hR11 w hc hcl _ D [] ?_ (hd' D hD) (by simp) A hok G P hchk
    intro l hl
    rw [show ([(0, true), (8, true), (1, false), (2, false), (3, false), (9, false), (10, false),
        (11, false), (4, true), (12, true), (b, v)] : List Lit) = [(0, true), (8, true), (1, false),
        (2, false), (3, false), (9, false), (10, false), (11, false), (4, true), (12, true)] ++
        [(b, v)] from rfl, List.mem_append] at hl
    rcases hl with hl | hl
    · exact hb l hl
    · simp only [List.mem_singleton] at hl; subst hl; exact hv
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have := run w4aF w4aD w4aA w4aG w4aP 6 true rfl (by decide) w4a_ok w4a_chk (by simpa using h)
    simpa [w4aG] using this
  · by_contra h'
    have := run w4bF w4bD w4bA w4bG w4bP 6 false rfl (by decide) w4b_ok w4b_chk (by simpa using h')
    simp [w4bG] at this; exact this h
  · have := run w4cF w4cD w4cA w4cG w4cP 5 true rfl (by decide) w4c_ok w4c_chk (by simpa using h)
    simpa [w4cG] using this
  · by_contra h'
    have := run w4dF w4dD w4dA w4dG w4dP 5 false rfl (by decide) w4d_ok w4d_chk (by simpa using h')
    simp [w4dG] at this; exact this h

theorem winU5 (hb : ∀ l ∈ w5F, decide (cpt w c L l.1 ∈ S) = l.2)
    (hx : ¬ (cpt w c L 4 ∈ S ∧ cpt w c L 5 ∈ S)) : cpt w c L 4 ∉ S := by
  have he : ∀ cl ∈ ([[(4, false), (5, false)]] : List Clause),
      lsat (fun k => decide (cpt w c L k ∈ S)) cl := by
    intro cl hcl'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl'
    subst hcl'
    by_contra h
    simp only [lsat, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      decide_eq_false_iff_not, not_or, not_not] at h
    exact hx h
  have := win_run S hS hanti hR11 w hc hcl w5F w5D _ hb (by simp [w5D]) he w5A w5_ok w5G w5P
    w5_chk
  simpa [w5G] using this

end wins
end ResistantSets.Common

namespace ResistantSets.Common
open ResistantSets

section glue
variable {n : ℕ}

theorem cpt_low (w : Fin n → Bool) {c : Fin 4 → Fin n} {L : Fin n} (hc : Function.Injective c)
    (hcl : ∀ m, c m ≠ L) (k : ℕ) (h4 : k.testBit 4 = false) (h5 : k.testBit 5 = false) (j : Fin n) :
    cpt w c L k j = xor (w j) (decide (∃ m : Fin 4, c m = j ∧ k.testBit m.val = true)) := by
  have h := fun a b : Fin 4 => fun hab : a ≠ b => hc.ne hab
  unfold cpt
  by_cases e0 : j = c 0
  · subst e0; simp [hc.eq_iff]
  by_cases e1 : j = c 1
  · subst e1; simp [hc.eq_iff, h 1 0 (by decide)]
  by_cases e2 : j = c 2
  · subst e2; simp [hc.eq_iff, h 2 0 (by decide), h 2 1 (by decide)]
  by_cases e3 : j = c 3
  · subst e3; simp [hc.eq_iff, h 3 0 (by decide), h 3 1 (by decide), h 3 2 (by decide)]
  have hne : ¬ ∃ m : Fin 4, c m = j ∧ k.testBit m.val = true := by
    rintro ⟨m, hm, _⟩; fin_cases m <;> simp_all
  by_cases el : j = L
  · subst el; simp [e0, e1, e2, e3, h5, hne]
  · simp [e0, e1, e2, e3, el, h4, hne]

theorem forall_fin4 {P : Fin 4 → Prop} : (∀ m, P m) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
  constructor
  · intro h; exact ⟨h 0, h 1, h 2, h 3⟩
  · rintro ⟨h0, h1, h2, h3⟩ m; fin_cases m <;> assumption

/-- Window points over a face `{x ∈ L0 : x_I = a_I}` of the plane `L0 = {x_j = 0, j ≥ ℓ}`. -/
theorem win_face (S : Finset (Fin n → Bool)) (ℓ : ℕ) (I : Finset (Fin n)) (a : Fin n → Bool)
    (hface : ∀ x, (∀ j : Fin n, ℓ ≤ j.val → x j = false) → (x ∈ S ↔ ∀ i ∈ I, x i = a i))
    (s : Fin n → Bool) (hs : ∀ j : Fin n, ℓ ≤ j.val → s j = false) (hsS : s ∈ S)
    {c : Fin 4 → Fin n} {L : Fin n} (hc : Function.Injective c) (hcl : ∀ m, c m ≠ L) (k : ℕ)
    (h4 : k.testBit 4 = false) (h5 : k.testBit 5 = false)
    (hlow : ∀ m : Fin 4, k.testBit m.val = true → (c m).val < ℓ) :
    (∀ j : Fin n, ℓ ≤ j.val → cpt s c L k j = false) ∧
      (cpt s c L k ∈ S ↔ ∀ m : Fin 4, k.testBit m.val = true → c m ∉ I) := by
  have hv := cpt_low s hc hcl k h4 h5
  have hsa := (hface s hs).1 hsS
  have hL0 : ∀ j : Fin n, ℓ ≤ j.val → cpt s c L k j = false := by
    intro j hj
    rw [hv, hs j hj]
    simp only [Bool.false_xor, decide_eq_false_iff_not]
    rintro ⟨m, rfl, hm⟩; have := hlow m hm; omega
  refine ⟨hL0, ?_⟩
  rw [hface _ hL0]
  constructor
  · intro h m hm hmI
    have := h _ hmI
    rw [hv, hsa _ hmI] at this
    have hd : decide (∃ m' : Fin 4, c m' = c m ∧ k.testBit m'.val = true) = true :=
      decide_eq_true ⟨m, rfl, hm⟩
    rw [hd] at this; cases a (c m) <;> simp at this
  · intro h i hi
    rw [hv, hsa i hi]
    have : decide (∃ m' : Fin 4, c m' = i ∧ k.testBit m'.val = true) = false := by
      rw [decide_eq_false_iff_not]; rintro ⟨m, rfl, hm⟩; exact h m hm hi
    rw [this, Bool.xor_false]

theorem win_G {ℓ : ℕ} (s : Fin n → Bool) (hs : ∀ j : Fin n, ℓ + 1 ≤ j.val → s j = false)
    {c : Fin 4 → Fin n} {L : Fin n} (hc : Function.Injective c) (hcl : ∀ m, c m ≠ L) (k : ℕ)
    (h4 : k.testBit 4 = false) (h5 : k.testBit 5 = false)
    (hlow : ∀ m : Fin 4, k.testBit m.val = true → (c m).val < ℓ + 1) :
    ∀ j : Fin n, ℓ + 1 ≤ j.val → cpt s c L k j = false := by
  intro j hj
  rw [cpt_low s hc hcl k h4 h5, hs j hj]
  simp only [Bool.false_xor, decide_eq_false_iff_not]
  rintro ⟨m, rfl, hm⟩; have := hlow m hm; omega

theorem cpt_zero' (w : Fin n → Bool) {c : Fin 4 → Fin n} {L : Fin n} (hc : Function.Injective c)
    (hcl : ∀ m, c m ≠ L) : cpt w c L 0 = w := by
  funext j; rw [cpt_low w hc hcl 0 rfl rfl]; simp

theorem dia_of_l51 (S : Finset (Fin n → Bool)) (L : Fin n) (u : Fin n → Bool) :
    L51P S L u ↔ Diamond S L u := by
  unfold L51P Diamond
  constructor
  · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
    · exact ⟨⟨fun h => absurd h h1, fun h => absurd h h2⟩, ⟨fun h => absurd h h2, fun h => absurd h3 h⟩,
        ⟨fun h => absurd h3 h, fun h => absurd h4 h⟩⟩
    · exact ⟨⟨fun _ => h2, fun _ => h1⟩, ⟨fun _ => h3, fun _ => h2⟩, ⟨fun _ => h4, fun _ => h3⟩⟩
  · rintro ⟨h1, h2, h3⟩
    by_cases hu : u ∈ S
    · have a2 := h1.1 hu; have a3 := h2.1 a2; have a4 := h3.1 a3
      exact Or.inr ⟨hu, a2, a3, a4⟩
    · have a2 : cmpl (vxor u (unitVec L)) ∉ S := fun h => hu (h1.2 h)
      have a3 : vxor u (unitVec L) ∈ S := by by_contra h; exact a2 (h2.2 h)
      have a4 : cmpl u ∈ S := by by_contra h; exact (h3.2 h) a3
      exact Or.inl ⟨hu, a2, a3, a4⟩

end glue
end ResistantSets.Common

namespace ResistantSets.Common
open ResistantSets

section plane
variable {n : ℕ}

/-- Span closure on the face `G = {x_j = 0, j ≥ ℓ+1}` when `S ∩ G ⊆ {x_L = 1}`. -/
theorem span_face (S : Finset (Fin n → Bool)) (hS : IsResistant S) (ℓ : ℕ) (L : Fin n)
    (hLℓ : L.val < ℓ + 1)
    (hT : ∀ s ∈ S, (∀ j : Fin n, ℓ + 1 ≤ j.val → s j = false) → s L = true)
    (a b : Fin n → Bool) (ha : a ∈ S) (hb : b ∈ S)
    (haG : ∀ j : Fin n, ℓ + 1 ≤ j.val → a j = false) (hbG : ∀ j : Fin n, ℓ + 1 ≤ j.val → b j = false)
    (z : Fin n → Bool) (hz : ∀ i, a i = b i → z i = a i) : z ∈ S := by
  have haL := hT a ha haG
  have hbL := hT b hb hbG
  have hzL : z L = true := by rw [hz L (by rw [haL, hbL])]; exact haL
  set X := vxor z (unitVec L) with hX
  have haT : vxor a X ∈ twist S X := (rs_mem_twist S X _).2 (by simpa using ha)
  have hbT : vxor b X ∈ twist S X := (rs_mem_twist S X _).2 (by simpa using hb)
  obtain ⟨m, hm, hma⟩ := rs_exists_minimalPoint_le _ _ haT
  obtain ⟨m', hm', hmb⟩ := rs_exists_minimalPoint_le _ _ hbT
  have hLm : ∀ (u p : Fin n → Bool), p ∈ twist S X → (∀ j : Fin n, ℓ + 1 ≤ j.val → u j = false) →
      (∀ i, a i = b i → z i = a i) → (∀ i, p i = true → (vxor u X) i = true) →
      (∀ j : Fin n, ℓ + 1 ≤ j.val → z j = u j) → p L = true := by
    intro u p hp hu _ hpu hzu
    have hpS := (rs_mem_twist S X p).1 hp
    have hG : ∀ j : Fin n, ℓ + 1 ≤ j.val → vxor p X j = false := by
      intro j hj
      have hjL : j ≠ L := by intro h; subst h; omega
      have hpj : p j = false := by
        by_contra h
        have := hpu j (by simpa using h)
        simp [X, hjL, hu j hj, hzu j hj] at this
      simp [X, hjL, hpj, hzu j hj, hu j hj]
    have := hT _ hpS hG
    simpa [X, hzL] using this
  have hza : ∀ j : Fin n, ℓ + 1 ≤ j.val → z j = a j := fun j hj =>
    hz j (by rw [haG j hj, hbG j hj])
  have hzb : ∀ j : Fin n, ℓ + 1 ≤ j.val → z j = b j := fun j hj => by
    rw [hza j hj, haG j hj, hbG j hj]
  have h1 := hLm a m hm.1 haG hz hma hza
  have h2 := hLm b m' hm'.1 hbG hz hmb hzb
  have hmm : m = m' := by
    by_contra h; exact hS X m m' hm hm' h L ⟨h1, h2⟩
  subst hmm
  have hme : m = unitVec L := by
    funext i
    by_cases hi : i = L
    · subst hi; simp [h1]
    · simp only [rs_unitVec_apply, hi, decide_false]
      by_contra hc
      have e1 := hma i (by simpa using hc)
      have e2 := hmb i (by simpa using hc)
      have e3 := hz i
      simp only [X, rs_vxor_apply, rs_unitVec_apply, hi, decide_false, Bool.xor_false] at e1 e2
      revert e1 e2 e3
      cases a i <;> cases b i <;> cases z i <;> simp
  have := (rs_mem_twist S X m).1 hm.1
  rw [hme] at this
  convert this using 1
  funext i; simp only [X, rs_vxor_apply]
  generalize unitVec L i = d; cases d <;> cases z i <;> rfl

/-- A span-closed set is a (possibly empty) hypercube (as in the lemma_4_6 solution). -/
theorem face_of_span (T : Finset (Fin n → Bool))
    (hT : ∀ a ∈ T, ∀ b ∈ T, ∀ z : Fin n → Bool, (∀ i, a i = b i → z i = a i) → z ∈ T) :
    IsHypercube T := by
  rcases T.eq_empty_or_nonempty with hE | ⟨a, ha⟩
  · exact Or.inl hE
  right
  refine ⟨Finset.univ.filter (fun i => ∀ s ∈ T, s i = a i), a, fun x => ⟨?_, ?_⟩⟩
  · intro hx i hi
    exact (Finset.mem_filter.1 hi).2 x hx
  · intro hx
    have key : ∀ k : ℕ, ∀ c ∈ T, (Finset.univ.filter (fun i => c i ≠ x i)).card = k → x ∈ T := by
      intro k
      induction k with
      | zero =>
        intro c hc hk
        have : c = x := by
          funext i
          by_contra h
          have : i ∈ Finset.univ.filter (fun i => c i ≠ x i) := by simp [h]
          rw [Finset.card_eq_zero.1 hk] at this
          simp at this
        exact this ▸ hc
      | succ k ih =>
        intro c hc hk
        obtain ⟨j, hj⟩ := Finset.card_pos.1 (by omega : 0 < (Finset.univ.filter (fun i => c i ≠ x i)).card)
        have hj' : c j ≠ x j := (Finset.mem_filter.1 hj).2
        have hjI : ∃ t ∈ T, t j ≠ c j := by
          by_cases hca : c j = a j
          · by_contra hno
            push Not at hno
            apply hj'
            rw [hca]
            exact (hx j (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun s hs => (hno s hs).trans hca⟩)).symm
          · exact ⟨a, ha, fun h => hca h.symm⟩
        obtain ⟨t, ht, htc⟩ := hjI
        have hc' : vxor c (unitVec j) ∈ T := by
          refine hT c hc t ht _ (fun i hi => ?_)
          by_cases hij : i = j
          · subst hij; exact absurd hi.symm htc
          · simp [hij]
        refine ih _ hc' ?_
        have : Finset.univ.filter (fun i => c i ≠ x i) =
            insert j (Finset.univ.filter (fun i => vxor c (unitVec j) i ≠ x i)) := by
          ext i
          rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_filter]
          by_cases hij : i = j
          · subst hij; simp [hj']
          · simp [hij]
        rw [this, Finset.card_insert_of_notMem] at hk
        · omega
        · rw [Finset.mem_filter]
          simp only [rs_vxor_apply, rs_unitVec_apply, decide_true]
          revert hj'; cases c j <;> cases x j <;> simp
    exact key _ a ha rfl

/-- Plane propagation on the face `G` (Lemma 4.6 for a face, first proved in lemma_5_4). -/
theorem plane_face (S : Finset (Fin n → Bool)) (hS : IsResistant S) (ℓ : ℕ) (L : Fin n)
    (hLℓ : L.val < ℓ + 1)
    (hT : ∀ s ∈ S, (∀ j : Fin n, ℓ + 1 ≤ j.val → s j = false) → s L = true) :
    IsHypercube (S.filter fun x => ∀ j : Fin n, ℓ + 1 ≤ j.val → x j = false) := by
  apply face_of_span
  intro a ha b hb z hz
  rw [Finset.mem_filter] at ha hb ⊢
  refine ⟨span_face S hS ℓ L hLℓ hT a b ha.1 hb.1 ha.2 hb.2 z hz, fun j hj => ?_⟩
  rw [hz j (by rw [ha.2 j hj, hb.2 j hj])]; exact ha.2 j hj

/-- Connectivity of a face along its free coordinates. -/
theorem conn (ℓ : ℕ) (I : Finset (Fin n)) (a : Fin n → Bool) (P : (Fin n → Bool) → Prop)
    (step : ∀ s (m : Fin n), (∀ j : Fin n, ℓ ≤ j.val → s j = false) → (∀ i ∈ I, s i = a i) →
      m.val < ℓ → m ∉ I → P s → P (vxor s (unitVec m))) :
    ∀ d s s', hd s s' = d → (∀ j : Fin n, ℓ ≤ j.val → s j = false) → (∀ i ∈ I, s i = a i) →
      (∀ j : Fin n, ℓ ≤ j.val → s' j = false) → (∀ i ∈ I, s' i = a i) → P s → P s' := by
  intro d
  induction d with
  | zero =>
    intro s s' hd0 _ _ _ _ hP
    have : s = s' := by
      funext i; by_contra h
      have : i ∈ Finset.univ.filter (fun i => s i ≠ s' i) := by simp [h]
      unfold hd at hd0; rw [Finset.card_eq_zero.1 hd0] at this; simp at this
    exact this ▸ hP
  | succ d ih =>
    intro s s' hdd hs hsI hs' hs'I hP
    unfold hd at hdd
    obtain ⟨m, hm⟩ := Finset.card_pos.1 (by omega : 0 < (Finset.univ.filter (fun i => s i ≠ s' i)).card)
    have hm' : s m ≠ s' m := (Finset.mem_filter.1 hm).2
    have hmℓ : m.val < ℓ := by
      by_contra h; exact hm' (by rw [hs m (by omega), hs' m (by omega)])
    have hmI : m ∉ I := fun h => hm' (by rw [hsI m h, hs'I m h])
    have hs1 : ∀ j : Fin n, ℓ ≤ j.val → vxor s (unitVec m) j = false := by
      intro j hj; have : j ≠ m := by intro h; subst h; omega
      simp [this, hs j hj]
    have hs1I : ∀ i ∈ I, vxor s (unitVec m) i = a i := by
      intro i hi; have : i ≠ m := fun h => hmI (h ▸ hi)
      simp [this, hsI i hi]
    refine ih _ s' ?_ hs1 hs1I hs' hs'I (step s m hs hsI hmℓ hmI hP)
    have : Finset.univ.filter (fun i => s i ≠ s' i) =
        insert m (Finset.univ.filter (fun i => vxor s (unitVec m) i ≠ s' i)) := by
      ext i
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_filter]
      by_cases hij : i = m
      · subst hij; simp [hm']
      · simp [hij]
    unfold hd
    rw [this, Finset.card_insert_of_notMem] at hdd
    · omega
    · rw [Finset.mem_filter]
      simp only [rs_vxor_apply, rs_unitVec_apply, decide_true]
      revert hm'; cases s m <;> cases s' m <;> simp

end plane
end ResistantSets.Common

namespace ResistantSets.Common
open ResistantSets

section paths
variable {n : ℕ}

def yb (y : Fin n → Bool) (q : ℕ) : Bool := if h : q < n then y ⟨q, h⟩ else false

def lstA (y : Fin n → Bool) (i ℓ : ℕ) : List ℕ :=
  i :: (((List.range ℓ).filter (fun q => yb y q && q != i)) ++
    (List.range ℓ).filter (fun q => !yb y q))

def lstB (y : Fin n → Bool) (i ℓ : ℕ) : List ℕ :=
  ((List.range ℓ).filter (fun q => yb y q)) ++
    (((List.range ℓ).filter (fun q => !yb y q && q != i)) ++ [i])

theorem len_of_toFinset {lst : List ℕ} {r : ℕ} (hnd : lst.Nodup) (hm : ∀ x, x ∈ lst ↔ x < r) :
    lst.length = r := by
  rw [← List.toFinset_card_of_nodup hnd]
  have : lst.toFinset = Finset.range r := by ext x; simp [hm]
  rw [this, Finset.card_range]

theorem lstA_props (y : Fin n → Bool) (i ℓ : ℕ) (hi : i < ℓ) (hyi : yb y i = true) :
    (lstA y i ℓ).Nodup ∧ (∀ x, x ∈ lstA y i ℓ ↔ x < ℓ) := by
  refine ⟨?_, ?_⟩
  · unfold lstA
    rw [List.nodup_cons, List.nodup_append]
    refine ⟨?_, (List.nodup_range).filter _, (List.nodup_range).filter _, ?_⟩
    · simp [hyi]
    · intro a ha b hb; simp only [List.mem_filter, List.mem_range] at ha hb
      rintro rfl; simp_all
  · intro x; unfold lstA
    simp only [List.mem_cons, List.mem_append, List.mem_filter, List.mem_range]
    constructor
    · rintro (rfl | ⟨h, _⟩ | ⟨h, _⟩) <;> assumption
    · intro hx
      by_cases h1 : x = i
      · exact Or.inl h1
      · cases h2 : yb y x
        · exact Or.inr (Or.inr ⟨hx, by simp⟩)
        · exact Or.inr (Or.inl ⟨hx, by simp [h1]⟩)

theorem lstB_props (y : Fin n → Bool) (i ℓ : ℕ) (hi : i < ℓ) (hyi : yb y i = false) :
    (lstB y i ℓ).Nodup ∧ (∀ x, x ∈ lstB y i ℓ ↔ x < ℓ) := by
  refine ⟨?_, ?_⟩
  · unfold lstB
    rw [List.nodup_append, List.nodup_append]
    refine ⟨(List.nodup_range).filter _, ⟨(List.nodup_range).filter _, by simp, ?_⟩, ?_⟩
    · intro a ha b hb; simp only [List.mem_filter, List.mem_range, List.mem_singleton] at ha hb
      rintro rfl; simp_all
    · intro a ha b hb; simp only [List.mem_filter, List.mem_range, List.mem_append,
        List.mem_singleton] at ha hb
      rintro rfl; rcases hb with hb | hb
      · simp_all
      · subst hb; simp_all
  · intro x; unfold lstB
    simp only [List.mem_append, List.mem_filter, List.mem_range, List.mem_singleton]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | rfl) <;> assumption
    · intro hx
      by_cases h1 : x = i
      · exact Or.inr (Or.inr h1)
      · cases h2 : yb y x
        · exact Or.inr (Or.inl ⟨hx, by simp [h1]⟩)
        · exact Or.inl ⟨hx, rfl⟩

theorem yb_iff (y : Fin n → Bool) (k : Fin n) : yb y k.val = y k := by
  simp [yb, k.isLt]

theorem lstA_take (y : Fin n → Bool) (i ℓ : ℕ) (hyi : yb y i = true)
    (hy : ∀ j : Fin n, ℓ ≤ j.val → y j = false) :
    ptL n (lstA y i ℓ) (1 + ((List.range ℓ).filter (fun q => yb y q && q != i)).length) = y := by
  funext k
  unfold ptL lstA
  rw [Nat.add_comm, List.take_succ_cons, List.take_left' rfl]
  simp only [List.mem_cons, List.mem_filter, List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq]
  rw [← yb_iff y k]
  by_cases hk : k.val = i
  · rw [hk, hyi]; simp
  · simp only [hk, false_or, not_false_eq_true, and_true]
    by_cases hkℓ : k.val < ℓ
    · simp [hkℓ]
    · have := hy k (by omega); rw [yb_iff, this]; simp [hkℓ]

theorem lstB_take (y : Fin n → Bool) (i ℓ : ℕ) (hy : ∀ j : Fin n, ℓ ≤ j.val → y j = false) :
    ptL n (lstB y i ℓ) ((List.range ℓ).filter (fun q => yb y q)).length = y := by
  funext k
  unfold ptL lstB
  rw [List.take_left' rfl]
  simp only [List.mem_filter, List.mem_range]
  rw [← yb_iff y k]
  by_cases hkℓ : k.val < ℓ
  · simp [hkℓ]
  · have := hy k (by omega); rw [yb_iff, this]; simp [hkℓ]

theorem lstB_not (y : Fin n → Bool) (i ℓ : ℕ) (hi : i < ℓ) (hyi : yb y i = false) (t : ℕ)
    (ht : t < ℓ) : i ∉ (lstB y i ℓ).take t := by
  obtain ⟨hnd, hm⟩ := lstB_props y i ℓ hi hyi
  have hlen := len_of_toFinset hnd hm
  have hsplit : lstB y i ℓ = (((List.range ℓ).filter (fun q => yb y q)) ++
      ((List.range ℓ).filter (fun q => !yb y q && q != i))) ++ [i] := by simp [lstB]
  have hl : (((List.range ℓ).filter (fun q => yb y q)) ++
      ((List.range ℓ).filter (fun q => !yb y q && q != i))).length = ℓ - 1 := by
    rw [hsplit] at hlen; simp only [List.length_append, List.length_singleton] at hlen ⊢; omega
  rw [hsplit, List.take_append_of_le_length (by omega)]
  intro h
  have := List.mem_of_mem_take h
  simp only [List.mem_append, List.mem_filter, List.mem_range] at this
  rcases this with ⟨_, h1⟩ | ⟨_, h1⟩ <;> simp_all

end paths
end ResistantSets.Common

namespace ResistantSets.Common
open ResistantSets

section d1
variable {n : ℕ}

theorem std_pre_L (n : ℕ) (j : ℕ) (k : Fin n) :
    vxor (fun _ => false) (chi (seqPrefix (stdSeq n) j)) k = decide (k.val < j ∧ k.val < n - 1) := by
  simp only [zero_vxor, rs_chi_apply, rs_mem_seqPrefix, stdSeq]
  apply decide_eq_decide.2
  constructor
  · rintro ⟨q, hq, rfl⟩; exact ⟨hq, q.isLt⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨k.val, h2⟩, h1, rfl⟩

variable (hn : 5 ≤ n) (S : Finset (Fin n → Bool)) (hS : IsResistant S) (hanti : ¬ HasAntipodal S)
  (hKinf : ∀ w ∈ circuitVerts (fun _ => false) (stdSeq n), w ∉ S)
  (hKlift : ∀ w ∈ circuitVerts (fun _ => false) (stdSeq n),
    vxor w (unitVec (lastCoord n (by omega))) ∈ S)
  (ℓ : ℕ) (hℓ₁ : 2 ≤ ℓ) (hℓ₂ : ℓ ≤ n - 3)
  (hdia : ∀ x : Fin n → Bool, (∀ j : Fin n, ℓ ≤ j.val → x j = false) →
    Diamond S (lastCoord n (by omega)) x)
include hn hS hanti hKinf hKlift hℓ₁ hℓ₂ hdia

/-- (2) of Lemma 5.4: (⋄) at `y △ e_ℓ` for an infeasible `y` of the plane face, when the
feasible points of the face avoid the value `y_i` at some `i < ℓ` (first proved in lemma_5_4). -/
theorem d1 (y : Fin n → Bool) (hy : ∀ j : Fin n, ℓ ≤ j.val → y j = false) (hyS : y ∉ S)
    (i : Fin n) (hi : i.val < ℓ)
    (hsep : ∀ x, (∀ j : Fin n, ℓ ≤ j.val → x j = false) → x ∈ S → x i ≠ y i) :
    Diamond S (lastCoord n (by omega)) (vxor y (unitVec ⟨ℓ, by omega⟩)) := by
  set c := lastCoord n (by omega) with hcdef
  have hr : ℓ ≤ n - 1 := by omega
  have ptL_L0 : ∀ (lst : List ℕ), (∀ x ∈ lst, x < ℓ) → ∀ t,
      ∀ j : Fin n, ℓ ≤ j.val → ptL n lst t j = false := by
    intro lst hlt t j hj
    simp only [ptL, decide_eq_false_iff_not]
    intro h; have := hlt _ (List.mem_of_mem_take h); omega
  -- the circuit through `y`
  obtain ⟨lst, m, hnd, hm, hpre, hym⟩ : ∃ (lst : List ℕ) (m : ℕ), lst.Nodup ∧ (∀ x, x ∈ lst ↔ x < ℓ) ∧
      (∀ t ≤ ℓ, ptL n lst t ∉ S) ∧ m ≤ ℓ ∧ ptL n lst m = y := by
    have hK0 : ∀ (lst : List ℕ), (∀ x, x ∈ lst ↔ x < ℓ) → lst.Nodup → ptL n lst ℓ ∉ S := by
      intro lst hm hnd
      have hlen := len_of_toFinset hnd hm
      have hlt : ∀ x ∈ lst, x < ℓ := fun x hx => (hm x).1 hx
      rw [← ptL_eq hr hlen hlt hnd ℓ le_rfl]
      have : chi (seqPrefix (tauL n lst) ℓ) = chi (seqPrefix (stdSeq n) ℓ) := by
        funext k; simp only [rs_chi_apply]
        exact decide_eq_decide.2 (mem_seqPrefix_tauL_ge hr hlen hlt hnd ℓ le_rfl k)
      rw [this]; exact hKinf _ (std_pre_mem (by omega) S ℓ (by omega))
    cases hyi : y i
    · have hyb : yb y i.val = false := by rw [yb_iff]; exact hyi
      obtain ⟨hnd, hm⟩ := lstB_props y i.val ℓ hi hyb
      refine ⟨_, _, hnd, hm, fun t ht => ?_, ?_, lstB_take y i.val ℓ hy⟩
      · by_cases htl : t = ℓ
        · subst htl; exact hK0 _ hm hnd
        · intro hS'
          have := hsep _ (ptL_L0 _ (fun x hx => (hm x).1 hx) t) hS'
          apply this; rw [hyi]
          simp only [ptL, decide_eq_false_iff_not]
          exact lstB_not y i.val ℓ hi hyb t (by omega)
      · calc _ ≤ (List.range ℓ).length := List.length_filter_le _ _
          _ = ℓ := List.length_range
    · have hyb : yb y i.val = true := by rw [yb_iff]; exact hyi
      obtain ⟨hnd, hm⟩ := lstA_props y i.val ℓ hi hyb
      have hlen := len_of_toFinset hnd hm
      refine ⟨_, _, hnd, hm, fun t ht => ?_, ?_, lstA_take y i.val ℓ hyb hy⟩
      · rcases Nat.eq_zero_or_pos t with rfl | htp
        · have : ptL n (lstA y i.val ℓ) 0 = vxor (fun _ => false) (chi (seqPrefix (stdSeq n) 0)) := by
            funext k; rw [std_pre_L]; simp [ptL]
          rw [this]; exact hKinf _ (std_pre_mem (by omega) S 0 (by omega))
        · intro hS'
          have := hsep _ (ptL_L0 _ (fun x hx => (hm x).1 hx) t) hS'
          apply this; rw [hyi]
          simp only [ptL, decide_eq_true_eq]
          obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
          simp [lstA, List.take_succ_cons]
      · have : (lstA y i.val ℓ).length =
            1 + ((List.range ℓ).filter (fun q => yb y q && q != i.val)).length +
              ((List.range ℓ).filter (fun q => !yb y q)).length := by
          simp [lstA]; omega
        omega
  have hlen := len_of_toFinset hnd hm
  have hlt : ∀ x ∈ lst, x < ℓ := fun x hx => (hm x).1 hx
  obtain ⟨hKs, hKi, hKp, hKl⟩ := reroute (by omega) S hKinf hKlift hr hnd hlen hlt
    (fun t ht => ⟨hpre t ht, hdia _ (ptL_L0 lst hlt t)⟩)
  have hyK : y ∈ circuitVerts (fun _ => false) (tauL n lst) := by
    rw [← hym.2, ← ptL_eq hr hlen hlt hnd m hym.1]
    exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨m, Finset.mem_range.2 (by omega), rfl⟩)
  have hinj := tauL_inj hr hnd hlen hlt
  have hlast := tauL_last (n := n) (by omega) hr hlen hlt
  rw [← dia_of_l51]
  have hne : (⟨ℓ, by omega⟩ : Fin n) ≠ c := by
    intro h; have := congrArg Fin.val h; simp [hcdef, lastCoord] at this; omega
  have hyc : y c = false := hy c (by simp [hcdef, lastCoord]; omega)
  exact rs_straight_circuit (by omega) S hS hanti _ _ hKs c hKi hKp hKl _
    (by simp [hyc, hne.symm]) ⟨y, hyK, _, rfl⟩

end d1
end ResistantSets.Common

namespace ResistantSets.Common
open ResistantSets

section corner
variable {n : ℕ}

/-- The window at `0` spanned by `j, i, e_ℓ` and `e_{ℓ+1}` for the `g = 2` corner. -/
def c4 (j i eL d : Fin n) : Fin 4 → Fin n := ![j, i, eL, d]

theorem c4_inj {j i eL d : Fin n} (h1 : j ≠ i) (h2 : j ≠ eL) (h3 : j ≠ d) (h4 : i ≠ eL) (h5 : i ≠ d)
    (h6 : eL ≠ d) : Function.Injective (c4 j i eL d) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp [c4] at hab <;>
    first | rfl | exact absurd hab h1 | exact absurd hab.symm h1 | exact absurd hab h2 |
      exact absurd hab.symm h2 | exact absurd hab h3 | exact absurd hab.symm h3 |
      exact absurd hab h4 | exact absurd hab.symm h4 | exact absurd hab h5 |
      exact absurd hab.symm h5 | exact absurd hab h6 | exact absurd hab.symm h6

end corner
end ResistantSets.Common

namespace ResistantSets.Common
open ResistantSets

theorem tb (k m : ℕ) : Nat.testBit k m = ((k >>> m) % 2 == 1) := by
  rw [Nat.testBit, Nat.one_and_eq_mod_two]; cases h : (k >>> m) % 2 == 1 <;> simp_all

section units
variable {n : ℕ} (S : Finset (Fin n → Bool)) (hS : IsResistant S) (hanti : ¬ HasAntipodal S)
  (hR11 : ¬ HasRestriction S (Rk1 1)) (ℓ : ℕ) (c : Fin n) (I : Finset (Fin n)) (a : Fin n → Bool)
  (hface : ∀ x, (∀ j : Fin n, ℓ ≤ j.val → x j = false) → (x ∈ S ↔ ∀ i ∈ I, x i = a i))
  (eL d : Fin n) (heL : eL.val = ℓ) (hd : d.val = ℓ + 1) (hc : ℓ + 1 < c.val)
include hS hanti hR11 hface heL hd hc

/-- U1: (⋄) at `s △ e_ℓ` for `s ∈ S'` (window `i, j, e_ℓ, e_{ℓ+1}`). -/
theorem u1 (hdia : ∀ x, (∀ j : Fin n, ℓ ≤ j.val → x j = false) → Diamond S c x)
    (hD1 : ∀ y, (∀ j : Fin n, ℓ ≤ j.val → y j = false) → y ∉ S → Diamond S c (vxor y (unitVec eL)))
    (i j : Fin n) (hiI : i ∈ I) (hjI : j ∈ I) (hi : i.val < ℓ) (hj : j.val < ℓ) (hij : i ≠ j)
    (s : Fin n → Bool) (hs : ∀ t : Fin n, ℓ ≤ t.val → s t = false) (hsS : s ∈ S) :
    Diamond S c (vxor s (unitVec eL)) := by
  have hcc : Function.Injective (c4 i j eL d) := c4_inj hij (Fin.ne_of_val_ne (by omega))
    (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega))
    (Fin.ne_of_val_ne (by omega))
  have hcl : ∀ m, c4 i j eL d m ≠ c := by
    intro m; fin_cases m <;> simp [c4] <;> exact Fin.ne_of_val_ne (by omega)
  have WF := fun k h4 h5 hlow => win_face S ℓ I a hface s hs hsS hcc hcl k h4 h5 hlow
  have low01 : ∀ k, k < 4 → ∀ m : Fin 4, k.testBit m.val = true → (c4 i j eL d m).val < ℓ := by
    intro k hk m hm
    fin_cases m
    · exact hi
    · exact hj
    · exfalso; interval_cases k <;> simp_all [tb]
    · exfalso; interval_cases k <;> simp_all [tb]
  have F : ∀ k, k < 4 → (∀ t : Fin n, ℓ ≤ t.val → cpt s (c4 i j eL d) c k t = false) ∧
      (cpt s (c4 i j eL d) c k ∈ S ↔ k = 0) := by
    intro k hk
    have h4 : k.testBit 4 = false := by interval_cases k <;> rfl
    have h5 : k.testBit 5 = false := by interval_cases k <;> rfl
    obtain ⟨h1, h2⟩ := WF k h4 h5 (low01 k hk)
    refine ⟨h1, ?_⟩
    rw [h2, forall_fin4]
    interval_cases k <;> simp [tb, c4, hiI, hjI]
  have hflipE : ∀ k, vxor (cpt s (c4 i j eL d) c k) (unitVec eL) = cpt s (c4 i j eL d) c (k ^^^ 4) := by
    intro k; exact cpt_flip hcc hcl s k (m := 2) (by decide)
  have h0 : cpt s (c4 i j eL d) c 0 = s := cpt_zero' s hcc hcl
  have hres := winU1 S hS hanti hR11 s hcc hcl (fun l hl => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl
      · simpa using (F 0 (by decide)).2
      · simpa using (F 1 (by decide)).2
      · simpa using (F 2 (by decide)).2
      · simpa using (F 3 (by decide)).2)
    (fun k hk => by
      rw [dia_of_l51]
      simp only [w1aD, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl
      · exact hdia _ (F 0 (by decide)).1
      · exact hdia _ (F 1 (by decide)).1
      · exact hdia _ (F 2 (by decide)).1
      · rw [show (5 : ℕ) = 1 ^^^ 4 from rfl, ← hflipE]
        exact hD1 _ (F 1 (by decide)).1 (fun h => by simpa using (F 1 (by decide)).2.1 h)
      · rw [show (6 : ℕ) = 2 ^^^ 4 from rfl, ← hflipE]
        exact hD1 _ (F 2 (by decide)).1 (fun h => by simpa using (F 2 (by decide)).2.1 h))
  rw [dia_of_l51, show (4 : ℕ) = 0 ^^^ 4 from rfl, ← hflipE, h0] at hres
  exact hres

/-- Window `i, j, e_ℓ, m` at `s ∈ S'` with `i, j ∈ I` and a free `m`. -/
theorem win_ijem (i j m : Fin n) (hiI : i ∈ I) (hjI : j ∈ I) (hmI : m ∉ I) (hi : i.val < ℓ)
    (hj : j.val < ℓ) (hm : m.val < ℓ) (hij : i ≠ j)
    (s : Fin n → Bool) (hs : ∀ t : Fin n, ℓ ≤ t.val → s t = false) (hsS : s ∈ S) :
    Function.Injective (c4 i j eL m) ∧ (∀ k, c4 i j eL m k ≠ c) ∧
    (∀ k ∈ ([0, 8, 1, 2, 3, 9, 10, 11] : List ℕ),
      (∀ t : Fin n, ℓ ≤ t.val → cpt s (c4 i j eL m) c k t = false) ∧
      (cpt s (c4 i j eL m) c k ∈ S ↔ (k = 0 ∨ k = 8))) ∧
    (∀ k < 16, ∀ t : Fin n, ℓ + 1 ≤ t.val → cpt s (c4 i j eL m) c k t = false) := by
  have him : i ≠ m := fun h => hmI (h ▸ hiI)
  have hjm : j ≠ m := fun h => hmI (h ▸ hjI)
  have hcc : Function.Injective (c4 i j eL m) := c4_inj hij (Fin.ne_of_val_ne (by omega)) him
    (Fin.ne_of_val_ne (by omega)) hjm (Fin.ne_of_val_ne (by omega))
  have hcl : ∀ k, c4 i j eL m k ≠ c := by
    intro k; fin_cases k <;> simp [c4] <;> exact Fin.ne_of_val_ne (by omega)
  refine ⟨hcc, hcl, ?_, ?_⟩
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    have h45 : k.testBit 4 = false ∧ k.testBit 5 = false := by
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
    have hlow : ∀ mm : Fin 4, k.testBit mm.val = true → (c4 i j eL m mm).val < ℓ := by
      intro mm hmm
      fin_cases mm
      · exact hi
      · exact hj
      · exfalso; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [tb]
      · exact hm
    obtain ⟨h1, h2⟩ := win_face S ℓ I a hface s hs hsS hcc hcl k h45.1 h45.2 hlow
    refine ⟨h1, ?_⟩
    rw [h2, forall_fin4]
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [tb, c4, hiI, hjI, hmI]
  · intro k hk t ht
    have h4 : k.testBit 4 = false := by interval_cases k <;> rfl
    have h5 : k.testBit 5 = false := by interval_cases k <;> rfl
    refine win_G s (fun t ht => hs t (by omega)) hcc hcl k h4 h5 (fun mm _ => ?_) t ht
    fin_cases mm <;> simp [c4] <;> omega

/-- U2: along a free coordinate `m`, `s △ e_ℓ ∉ S` passes to `s △ e_m △ e_ℓ`. -/
theorem u2 (hdG : ∀ x, (∀ t : Fin n, ℓ + 1 ≤ t.val → x t = false) → Diamond S c x)
    (i j m : Fin n) (hiI : i ∈ I) (hjI : j ∈ I) (hmI : m ∉ I) (hi : i.val < ℓ)
    (hj : j.val < ℓ) (hm : m.val < ℓ) (hij : i ≠ j)
    (s : Fin n → Bool) (hs : ∀ t : Fin n, ℓ ≤ t.val → s t = false) (hsS : s ∈ S) :
    vxor s (unitVec eL) ∉ S → vxor (vxor s (unitVec m)) (unitVec eL) ∉ S := by
  obtain ⟨hcc, hcl, F, G⟩ := win_ijem S hS hanti hR11 ℓ c I a hface eL d heL hd hc i j m hiI hjI hmI
    hi hj hm hij s hs hsS
  have key : ∀ k ∈ ([0, 8, 1, 2, 3, 9, 10, 11] : List ℕ),
      decide (cpt s (c4 i j eL m) c k ∈ S) = decide (k = 0 ∨ k = 8) :=
    fun k hk => decide_eq_decide.2 (F k hk).2
  have h := winU2 S hS hanti hR11 s hcc hcl (fun l hl => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [key])
    (fun k hk => by
      rw [dia_of_l51]; exact hdG _ (G k (by simp [w2bD] at hk; omega)))
  have hf : ∀ k, vxor (cpt s (c4 i j eL m) c k) (unitVec eL) = cpt s (c4 i j eL m) c (k ^^^ 4) :=
    fun k => cpt_flip hcc hcl s k (m := 2) (by decide)
  have hfm : ∀ k, vxor (cpt s (c4 i j eL m) c k) (unitVec m) = cpt s (c4 i j eL m) c (k ^^^ 8) :=
    fun k => cpt_flip hcc hcl s k (m := 3) (by decide)
  have h0 : cpt s (c4 i j eL m) c 0 = s := cpt_zero' s hcc hcl
  rw [show (4 : ℕ) = 0 ^^^ 4 from rfl, ← hf, h0, show (12 : ℕ) = 8 ^^^ 4 from rfl, ← hf,
    show (8 : ℕ) = 0 ^^^ 8 from rfl, ← hfm, h0] at h
  exact h

/-- U4 (`g = 2`): along a free `m`, membership of `s △ e_j △ e_ℓ` and `s △ e_i △ e_ℓ` is constant. -/
theorem u4 (hdG : ∀ x, (∀ t : Fin n, ℓ + 1 ≤ t.val → x t = false) → Diamond S c x)
    (hA : ∀ s, (∀ t : Fin n, ℓ ≤ t.val → s t = false) → s ∈ S → vxor s (unitVec eL) ∈ S)
    (i j m : Fin n) (hiI : i ∈ I) (hjI : j ∈ I) (hmI : m ∉ I) (hi : i.val < ℓ)
    (hj : j.val < ℓ) (hm : m.val < ℓ) (hij : i ≠ j)
    (s : Fin n → Bool) (hs : ∀ t : Fin n, ℓ ≤ t.val → s t = false) (hsS : s ∈ S) :
    (vxor (vxor s (unitVec j)) (unitVec eL) ∈ S ↔
      vxor (vxor (vxor s (unitVec j)) (unitVec eL)) (unitVec m) ∈ S) ∧
    (vxor (vxor s (unitVec i)) (unitVec eL) ∈ S ↔
      vxor (vxor (vxor s (unitVec i)) (unitVec eL)) (unitVec m) ∈ S) := by
  obtain ⟨hcc, hcl, F, G⟩ := win_ijem S hS hanti hR11 ℓ c I a hface eL d heL hd hc i j m hiI hjI hmI
    hi hj hm hij s hs hsS
  have hf : ∀ k, vxor (cpt s (c4 i j eL m) c k) (unitVec eL) = cpt s (c4 i j eL m) c (k ^^^ 4) :=
    fun k => cpt_flip hcc hcl s k (m := 2) (by decide)
  have hfm : ∀ k, vxor (cpt s (c4 i j eL m) c k) (unitVec m) = cpt s (c4 i j eL m) c (k ^^^ 8) :=
    fun k => cpt_flip hcc hcl s k (m := 3) (by decide)
  have hfi : ∀ k, vxor (cpt s (c4 i j eL m) c k) (unitVec i) = cpt s (c4 i j eL m) c (k ^^^ 1) :=
    fun k => cpt_flip hcc hcl s k (m := 0) (by decide)
  have hfj : ∀ k, vxor (cpt s (c4 i j eL m) c k) (unitVec j) = cpt s (c4 i j eL m) c (k ^^^ 2) :=
    fun k => cpt_flip hcc hcl s k (m := 1) (by decide)
  have h0 : cpt s (c4 i j eL m) c 0 = s := cpt_zero' s hcc hcl
  have hs8 : cpt s (c4 i j eL m) c 8 ∈ S := (F 8 (by simp)).2.2 (Or.inr rfl)
  have h8L : ∀ t : Fin n, ℓ ≤ t.val → cpt s (c4 i j eL m) c 8 t = false := (F 8 (by simp)).1
  have key : ∀ k ∈ ([0, 8, 1, 2, 3, 9, 10, 11] : List ℕ),
      decide (cpt s (c4 i j eL m) c k ∈ S) = decide (k = 0 ∨ k = 8) :=
    fun k hk => decide_eq_decide.2 (F k hk).2
  have h4S : cpt s (c4 i j eL m) c 4 ∈ S := by
    rw [show (4 : ℕ) = 0 ^^^ 4 from rfl, ← hf, h0]; exact hA s hs hsS
  have h12S : cpt s (c4 i j eL m) c 12 ∈ S := by
    rw [show (12 : ℕ) = 8 ^^^ 4 from rfl, ← hf]; exact hA _ h8L hs8
  have h := winU4 S hS hanti hR11 s hcc hcl (fun l hl => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [key, h4S, h12S])
    (fun k hk => by
      rw [dia_of_l51]; exact hdG _ (G k (by simp at hk; omega)))
  rw [show (6 : ℕ) = (0 ^^^ 2) ^^^ 4 from rfl, ← hf, ← hfj, h0,
    show (14 : ℕ) = ((0 ^^^ 2) ^^^ 4) ^^^ 8 from rfl, ← hfm, ← hf, ← hfj, h0,
    show (5 : ℕ) = (0 ^^^ 1) ^^^ 4 from rfl, ← hf, ← hfi, h0,
    show (13 : ℕ) = ((0 ^^^ 1) ^^^ 4) ^^^ 8 from rfl, ← hfm, ← hf, ← hfi, h0] at h
  exact h

/-- U3 (`g ≥ 3`): with `s △ e_ℓ ∈ S`, the neighbour `s △ e_p △ e_ℓ` across a fixed `p` is infeasible. -/
theorem u3 (hdia : ∀ x, (∀ j : Fin n, ℓ ≤ j.val → x j = false) → Diamond S c x)
    (p q r : Fin n) (hpI : p ∈ I) (hqI : q ∈ I) (hrI : r ∈ I) (hp : p.val < ℓ) (hq : q.val < ℓ)
    (hr : r.val < ℓ) (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r)
    (s : Fin n → Bool) (hs : ∀ t : Fin n, ℓ ≤ t.val → s t = false) (hsS : s ∈ S)
    (hAs : vxor s (unitVec eL) ∈ S) :
    vxor (vxor s (unitVec p)) (unitVec eL) ∉ S := by
  have hcc : Function.Injective (c4 p q r eL) := c4_inj hpq hpr (Fin.ne_of_val_ne (by omega)) hqr
    (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega))
  have hcl : ∀ k, c4 p q r eL k ≠ c := by
    intro k; fin_cases k <;> simp [c4] <;> exact Fin.ne_of_val_ne (by omega)
  have F : ∀ k, k < 8 → (∀ t : Fin n, ℓ ≤ t.val → cpt s (c4 p q r eL) c k t = false) ∧
      (cpt s (c4 p q r eL) c k ∈ S ↔ k = 0) := by
    intro k hk
    have h4 : k.testBit 4 = false := by interval_cases k <;> rfl
    have h5 : k.testBit 5 = false := by interval_cases k <;> rfl
    have hlow : ∀ mm : Fin 4, k.testBit mm.val = true → (c4 p q r eL mm).val < ℓ := by
      intro mm hmm
      fin_cases mm
      · exact hp
      · exact hq
      · exact hr
      · exfalso; interval_cases k <;> simp_all [tb]
    obtain ⟨h1, h2⟩ := win_face S ℓ I a hface s hs hsS hcc hcl k h4 h5 hlow
    refine ⟨h1, ?_⟩
    rw [h2, forall_fin4]
    interval_cases k <;> simp [tb, c4, hpI, hqI, hrI]
  have hf : ∀ k, vxor (cpt s (c4 p q r eL) c k) (unitVec eL) = cpt s (c4 p q r eL) c (k ^^^ 8) :=
    fun k => cpt_flip hcc hcl s k (m := 3) (by decide)
  have hfp : ∀ k, vxor (cpt s (c4 p q r eL) c k) (unitVec p) = cpt s (c4 p q r eL) c (k ^^^ 1) :=
    fun k => cpt_flip hcc hcl s k (m := 0) (by decide)
  have h0 : cpt s (c4 p q r eL) c 0 = s := cpt_zero' s hcc hcl
  have key : ∀ k, k < 8 → decide (cpt s (c4 p q r eL) c k ∈ S) = decide (k = 0) :=
    fun k hk => decide_eq_decide.2 (F k hk).2
  have h8 : cpt s (c4 p q r eL) c 8 ∈ S := by
    rw [show (8 : ℕ) = 0 ^^^ 8 from rfl, ← hf, h0]; exact hAs
  have h := winU3 S hS hanti hR11 s hcc hcl (fun l hl => by
      simp only [w3F, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [key, h8])
    (fun k hk => by
      rw [dia_of_l51]
      simp only [w3D, List.mem_cons, List.not_mem_nil, or_false] at hk
      exact hdia _ (F k (by omega)).1)
  rwa [show (9 : ℕ) = (0 ^^^ 1) ^^^ 8 from rfl, ← hf, ← hfp, h0] at h

end units
end ResistantSets.Common

namespace ResistantSets.Common
open ResistantSets

section cornerK
variable {n : ℕ}

def lstK (i j ℓ : ℕ) : List ℕ := [j, i, ℓ] ++ (List.range ℓ).filter (fun q => q != i && q != j)

theorem lstK_props (i j ℓ : ℕ) (hi : i < ℓ) (hj : j < ℓ) (hij : i ≠ j) :
    (lstK i j ℓ).Nodup ∧ (∀ x, x ∈ lstK i j ℓ ↔ x < ℓ + 1) := by
  refine ⟨?_, ?_⟩
  · unfold lstK
    rw [List.nodup_append]
    refine ⟨?_, (List.nodup_range).filter _, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        not_false_eq_true, List.nodup_nil, and_true, or_false, not_or]
      omega
    · intro a ha b hb
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
      simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq] at hb
      rintro rfl; omega
  · intro x; unfold lstK
    simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
      List.mem_filter, List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq]
    omega

theorem ptL_lstK (i j ℓ : ℕ) (t : ℕ) (ht : 3 ≤ t) :
    i ∈ (lstK i j ℓ).take t ∧ j ∈ (lstK i j ℓ).take t ∧ ℓ ∈ (lstK i j ℓ).take t := by
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 3 := ⟨t - 3, by omega⟩
  simp [lstK, List.take_succ_cons]

variable (hn : 5 ≤ n) (S : Finset (Fin n → Bool)) (hS : IsResistant S) (hanti : ¬ HasAntipodal S)
  (hR11 : ¬ HasRestriction S (Rk1 1)) (hR5 : ¬ HasRestriction S R5)
  (hKinf : ∀ w ∈ circuitVerts (fun _ => false) (stdSeq n), w ∉ S)
  (hKlift : ∀ w ∈ circuitVerts (fun _ => false) (stdSeq n),
    vxor w (unitVec (lastCoord n (by omega))) ∈ S)
  (ℓ : ℕ) (hℓ₁ : 2 ≤ ℓ) (hℓ₂ : ℓ ≤ n - 3)
include hn hS hanti hR11 hR5 hKinf hKlift hℓ₁ hℓ₂

/-- The `g = 2` corner: `e_ℓ` is infeasible (window at `0`, D3 on `(0 : j, i, ℓ, …)`). -/
theorem corner (i j : Fin n) (hi : i.val < ℓ) (hj : j.val < ℓ) (hij : i ≠ j)
    (hS0 : ∀ x : Fin n → Bool, (∀ t : Fin n, ℓ ≤ t.val → x t = false) →
      (x ∈ S ↔ x i = true ∧ x j = false))
    (hA : ∀ x : Fin n → Bool, (∀ t : Fin n, ℓ ≤ t.val → x t = false) → x ∈ S →
      vxor x (unitVec ⟨ℓ, by omega⟩) ∈ S)
    (hT1 : ∀ x : Fin n → Bool, (∀ t : Fin n, ℓ + 1 ≤ t.val → x t = false) →
      x ⟨ℓ, by omega⟩ = true → x i = true → x j = true → x ∉ S)
    (hdG : ∀ x : Fin n → Bool, (∀ t : Fin n, ℓ + 1 ≤ t.val → x t = false) →
      Diamond S (lastCoord n (by omega)) x) :
    unitVec (⟨ℓ, by omega⟩ : Fin n) ∉ S := by
  set c := lastCoord n (by omega) with hcdef
  set eL : Fin n := ⟨ℓ, by omega⟩ with heL
  have hcv : c.val = n - 1 := rfl
  have hr : ℓ + 1 ≤ n - 1 := by omega
  obtain ⟨hnd, hm⟩ := lstK_props i.val j.val ℓ hi hj (fun h => hij (Fin.ext h))
  have hlen := len_of_toFinset hnd hm
  have hlt : ∀ x ∈ lstK i.val j.val ℓ, x < ℓ + 1 := fun x hx => (hm x).1 hx
  have hiv : i ≠ eL := Fin.ne_of_val_ne (by simp [heL]; omega)
  have hjv : j ≠ eL := Fin.ne_of_val_ne (by simp [heL]; omega)
  have hG : ∀ t, ∀ k : Fin n, ℓ + 1 ≤ k.val → ptL n (lstK i.val j.val ℓ) t k = false := by
    intro t k hk; simp only [ptL, decide_eq_false_iff_not]
    intro h; have := hlt _ (List.mem_of_mem_take h); omega
  have hP : ∀ t ≤ ℓ + 1, ptL n (lstK i.val j.val ℓ) t ∉ S ∧
      Diamond S c (ptL n (lstK i.val j.val ℓ) t) := by
    intro t ht
    refine ⟨?_, hdG _ (hG t)⟩
    by_cases h3 : 3 ≤ t
    · obtain ⟨a1, a2, a3⟩ := ptL_lstK i.val j.val ℓ t h3
      exact hT1 _ (hG t) (by simp [ptL, heL, a3]) (by simp [ptL, a1]) (by simp [ptL, a2])
    · have hL0 : ∀ k : Fin n, ℓ ≤ k.val → ptL n (lstK i.val j.val ℓ) t k = false := by
        intro k hk; simp only [ptL, decide_eq_false_iff_not]
        intro h
        interval_cases t <;> simp [lstK] at h <;> omega
      rw [hS0 _ hL0]
      interval_cases t
      · simp [ptL]
      · have : i.val ≠ j.val := fun h => hij (Fin.ext h)
        simp [ptL, lstK, this]
      · simp [ptL, lstK]
  obtain ⟨hKs, hKi, hKp, hKl⟩ := reroute (by omega) S hKinf hKlift hr hnd hlen hlt hP
  have hinj := tauL_inj hr hnd hlen hlt
  have hlast := tauL_last (n := n) (by omega) hr hlen hlt
  have hpos : ∀ (p : ℕ) (hp : p < n - 1) (v : ℕ) (hvn : v < n),
      (lstK i.val j.val ℓ).getD p p = v → tauL n (lstK i.val j.val ℓ) ⟨p, hp⟩ = ⟨v, hvn⟩ := by
    intro p hp v hvn hv
    ext; rw [tauL_val hr hlen hlt]
    simp only
    split_ifs with h
    · exact hv
    · rw [List.getD_eq_default _ _ (by omega)] at hv; exact hv
  have hn1 : 4 ≤ n - 1 := by omega
  have e0 : tauL n (lstK i.val j.val ℓ) ⟨0 % (n - 1), Nat.mod_lt _ (by omega)⟩ = j := by
    have : (⟨0 % (n - 1), Nat.mod_lt _ (by omega)⟩ : Fin (n - 1)) = ⟨0, by omega⟩ := by
      ext; simp
    rw [this, hpos 0 (by omega) j.val j.isLt (by simp [lstK])]
  have e1 : tauL n (lstK i.val j.val ℓ) ⟨(0 + 1) % (n - 1), Nat.mod_lt _ (by omega)⟩ = i := by
    have : (⟨(0 + 1) % (n - 1), Nat.mod_lt _ (by omega)⟩ : Fin (n - 1)) = ⟨1, by omega⟩ := by
      ext; exact Nat.mod_eq_of_lt (by omega)
    rw [this, hpos 1 (by omega) i.val i.isLt (by simp [lstK])]
  have e2 : tauL n (lstK i.val j.val ℓ) ⟨(0 + 2) % (n - 1), Nat.mod_lt _ (by omega)⟩ = eL := by
    have : (⟨(0 + 2) % (n - 1), Nat.mod_lt _ (by omega)⟩ : Fin (n - 1)) = ⟨2, by omega⟩ := by
      ext; exact Nat.mod_eq_of_lt (by omega)
    rw [this, hpos 2 (by omega) ℓ (by omega) (by simp [lstK])]
  have hv0 : (fun _ => false : Fin n → Bool) c = false := rfl
  have hD3 : ¬ (unitVec eL ∈ S ∧ vxor (unitVec eL) (unitVec j) ∈ S) := by
    rintro ⟨h3, h4⟩
    have hei : vxor (fun _ => false) (unitVec i) ∈ S := by
      rw [zero_vxor, hS0 _ (fun t ht => by simp; intro h; subst h; omega)]
      simp [hij.symm]
    refine d3_at (by omega) hn1 S hS hanti hR5 (fun _ => false) (tauL n (lstK i.val j.val ℓ)) hinj c
      hlast hv0 hKi hKl 0 ?_ ?_ ?_ ?_
    · rw [rs_circVert_zero, e1]; exact hei
    · rw [rs_circVert_zero, e1, e2]
      exact hA _ (fun t ht => by simp; intro h; subst h; omega) hei
    · rw [rs_circVert_zero, e2, zero_vxor]; exact h3
    · rw [rs_circVert_zero, e0, e2, zero_vxor, rs_vxor_comm]; exact h4
  -- the window at `0`
  have hdd : (⟨ℓ + 1, by omega⟩ : Fin n).val = ℓ + 1 := rfl
  have hcc : Function.Injective (c4 j i eL ⟨ℓ + 1, by omega⟩) := c4_inj (Ne.symm hij) hjv
    (Fin.ne_of_val_ne (by simp; omega)) hiv (Fin.ne_of_val_ne (by simp; omega))
    (Fin.ne_of_val_ne (by simp [heL]))
  have hcl : ∀ k, c4 j i eL ⟨ℓ + 1, by omega⟩ k ≠ c := by
    intro k h
    have hv := congrArg Fin.val h
    rw [hcv] at hv
    fin_cases k <;> simp [c4, heL] at hv <;> omega
  set W := c4 j i eL ⟨ℓ + 1, by omega⟩ with hW
  have hf : ∀ (k : ℕ) (m : ℕ), realB m = true →
      vxor (cpt (fun _ => false) W c k) (unitVec (rc W c m)) = cpt (fun _ => false) W c (k ^^^ 2 ^ m) :=
    fun k m hm => cpt_flip hcc hcl _ k hm
  have r0 : rc W c 0 = j := rfl
  have r1 : rc W c 1 = i := rfl
  have r2 : rc W c 2 = eL := rfl
  have h0 : cpt (fun _ => false) W c 0 = fun _ => false := cpt_zero' _ hcc hcl
  have p1 : cpt (fun _ => false) W c 1 = unitVec j := by
    rw [show (1 : ℕ) = 0 ^^^ 2 ^ 0 from rfl, ← hf 0 0 rfl, h0, r0, zero_vxor]
  have p2 : cpt (fun _ => false) W c 2 = unitVec i := by
    rw [show (2 : ℕ) = 0 ^^^ 2 ^ 1 from rfl, ← hf 0 1 rfl, h0, r1, zero_vxor]
  have p3 : cpt (fun _ => false) W c 3 = vxor (unitVec j) (unitVec i) := by
    rw [show (3 : ℕ) = 1 ^^^ 2 ^ 1 from rfl, ← hf 1 1 rfl, p1, r1]
  have p4 : cpt (fun _ => false) W c 4 = unitVec eL := by
    rw [show (4 : ℕ) = 0 ^^^ 2 ^ 2 from rfl, ← hf 0 2 rfl, h0, r2, zero_vxor]
  have p5 : cpt (fun _ => false) W c 5 = vxor (unitVec eL) (unitVec j) := by
    rw [show (5 : ℕ) = 4 ^^^ 2 ^ 0 from rfl, ← hf 4 0 rfl, p4, r0]
  have p6 : cpt (fun _ => false) W c 6 = vxor (unitVec i) (unitVec eL) := by
    rw [show (6 : ℕ) = 2 ^^^ 2 ^ 2 from rfl, ← hf 2 2 rfl, p2, r2]
  have p7 : cpt (fun _ => false) W c 7 = vxor (vxor (unitVec i) (unitVec eL)) (unitVec j) := by
    rw [show (7 : ℕ) = 6 ^^^ 2 ^ 0 from rfl, ← hf 6 0 rfl, p6, r0]
  have hL0u : ∀ (u : Fin n), u.val < ℓ → ∀ t : Fin n, ℓ ≤ t.val → unitVec u t = false := by
    intro u hu t ht; simp; intro h; subst h; omega
  have hres := winU5 S hS hanti hR11 (fun _ => false) hcc hcl (fun l hl => by
      simp only [w5F, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [p2, decide_eq_true_eq]
        rw [hS0 _ (hL0u i hi)]; simp [Ne.symm hij]
      · simp only [h0, decide_eq_false_iff_not]
        rw [hS0 _ (fun t _ => rfl)]; simp
      · simp only [p1, decide_eq_false_iff_not]
        rw [hS0 _ (hL0u j hj)]; simp [Ne.symm hij]
      · simp only [p3, decide_eq_false_iff_not]
        rw [hS0 _ (fun t ht => by simp; constructor <;> (intro h; subst h; omega))]
        simp; exact fun _ h => hij h.symm
      · simp only [p6, decide_eq_true_eq]
        exact hA _ (hL0u i hi) (by rw [hS0 _ (hL0u i hi)]; simp [Ne.symm hij])
      · simp only [p7, decide_eq_false_iff_not]
        refine hT1 _ (fun t ht => ?_) (by simp [hiv.symm, hjv.symm])
          (by simp [hiv, hij, fun h : j = i => hij h.symm]) (by simp [hjv]; try exact fun h => hij h.symm)
        have h1 : t ≠ i := Fin.ne_of_val_ne (by omega)
        have h2 : t ≠ eL := Fin.ne_of_val_ne (by simp [heL]; omega)
        have h3 : t ≠ j := Fin.ne_of_val_ne (by omega)
        simp [h1, h2, h3])
    (by rw [p4, p5]; exact hD3)
  rwa [p4] at hres

end cornerK
end ResistantSets.Common

namespace ResistantSets.Common
open ResistantSets

theorem xc3 {n : ℕ} (x u v w : Fin n → Bool) :
    vxor (vxor (vxor x u) v) w = vxor (vxor (vxor x w) u) v := by
  funext t; simp only [rs_vxor_apply]
  cases x t <;> cases u t <;> cases v t <;> cases w t <;> rfl

theorem xc2 {n : ℕ} (x u v : Fin n → Bool) : vxor (vxor x u) v = vxor (vxor x v) u := by
  funext t; simp only [rs_vxor_apply]
  cases x t <;> cases u t <;> cases v t <;> rfl

theorem hd_le {n : ℕ} (a b : Fin n → Bool) (M : ℕ) (h : ∀ i : Fin n, a i ≠ b i → i.val < M) :
    hd a b ≤ M := by
  unfold hd
  calc (Finset.univ.filter fun i => a i ≠ b i).card ≤ (Finset.range M).card := by
        apply Finset.card_le_card_of_injOn (fun i => i.val)
        · intro i hi; simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hi
          simpa using h i hi
        · intro i _ j _ hij; exact Fin.ext hij
    _ = M := Finset.card_range M

theorem hd_two {n : ℕ} (a b : Fin n → Bool) (e : Fin n) (he : a e ≠ b e)
    (hne : b ≠ vxor a (unitVec e)) : 2 ≤ hd a b := by
  unfold hd
  have hmem : e ∈ Finset.univ.filter fun i => a i ≠ b i := by simp [he]
  by_contra h
  have h1 : (Finset.univ.filter fun i => a i ≠ b i).card = 1 := by
    have := Finset.card_pos.2 ⟨e, hmem⟩; omega
  obtain ⟨x, hx⟩ := Finset.card_eq_one.1 h1
  apply hne; funext i
  by_cases hi : i = e
  · subst hi; simp only [rs_vxor_apply, rs_unitVec_apply, decide_true]
    revert he; cases a i <;> cases b i <;> simp
  · have : i ∉ Finset.univ.filter fun i => a i ≠ b i := by
      rw [hx]; rw [hx] at hmem; simp at hmem ⊢; rw [← hmem]; exact hi
    simp at this; simp [hi, this]

end ResistantSets.Common

namespace ResistantSets.Common
open ResistantSets

theorem main54 {n : ℕ} (hn : 5 ≤ n) (S : Finset (Fin n → Bool)) (hS : IsResistant S)
    (hanti : ¬ HasAntipodal S)
    (hKinf : ∀ w ∈ circuitVerts (fun _ => false) (stdSeq n), w ∉ S)
    (hKlift : ∀ w ∈ circuitVerts (fun _ => false) (stdSeq n),
      vxor w (unitVec (lastCoord n (by omega))) ∈ S)
    (ℓ : ℕ) (hℓ₁ : 2 ≤ ℓ) (hℓ₂ : ℓ ≤ n - 3)
    (hdia : ∀ x : Fin n → Bool, (∀ j : Fin n, ℓ ≤ j.val → x j = false) →
      Diamond S (lastCoord n (by omega)) x)
    (hcube : IsHypercube (S.filter fun x => ∀ j : Fin n, ℓ ≤ j.val → x j = false)) :
    ((∃ k : ℕ, 1 ≤ k ∧ k ≤ ℓ ∧ HasRestriction S (Rk1 k)) ∨ HasRestriction S R5) ∨
      ((∀ x : Fin n → Bool, (∀ j : Fin n, ℓ + 1 ≤ j.val → x j = false) →
          Diamond S (lastCoord n (by omega)) x) ∧
        IsHypercube (S.filter fun x => ∀ j : Fin n, ℓ + 1 ≤ j.val → x j = false)) := by
  by_cases hR : (∃ k : ℕ, 1 ≤ k ∧ k ≤ ℓ ∧ HasRestriction S (Rk1 k)) ∨ HasRestriction S R5
  · exact Or.inl hR
  refine Or.inr ?_
  have hRk : ∀ k, 1 ≤ k → k ≤ ℓ → ¬ HasRestriction S (Rk1 k) :=
    fun k h1 h2 h => hR (Or.inl ⟨k, h1, h2, h⟩)
  have hR5 : ¬ HasRestriction S R5 := fun h => hR (Or.inr h)
  have hR11 := hRk 1 le_rfl (by omega)
  set c := lastCoord n (by omega) with hcdef
  have hcv : c.val = n - 1 := rfl
  set eL : Fin n := ⟨ℓ, by omega⟩ with heLdef
  set dd : Fin n := ⟨ℓ + 1, by omega⟩ with hdd
  have heL : eL.val = ℓ := rfl
  have hddv : dd.val = ℓ + 1 := rfl
  have hc1 : ℓ + 1 < c.val := by rw [hcv]; omega
  -- K vertices
  have hz0 : (fun _ => false : Fin n → Bool) ∉ S := by
    have := hKinf _ (std_pre_mem (by omega) S 0 (by omega))
    have e : (fun _ => false : Fin n → Bool) = vxor (fun _ => false) (chi (seqPrefix (stdSeq n) 0)) := by
      funext k; rw [std_pre_L]; simp
    rw [e]; exact this
  have hone : (fun k : Fin n => decide (k.val < ℓ)) ∉ S := by
    have := hKinf _ (std_pre_mem (by omega) S ℓ (by omega))
    have e : (fun k : Fin n => decide (k.val < ℓ)) =
        vxor (fun _ => false) (chi (seqPrefix (stdSeq n) ℓ)) := by
      funext k; rw [std_pre_L]; apply decide_eq_decide.2; omega
    rw [e]; exact this
  have hone1 : (fun k : Fin n => decide (k.val < ℓ + 1)) ∉ S := by
    have := hKinf _ (std_pre_mem (by omega) S (ℓ + 1) (by omega))
    have e : (fun k : Fin n => decide (k.val < ℓ + 1)) =
        vxor (fun _ => false) (chi (seqPrefix (stdSeq n) (ℓ + 1))) := by
      funext k; rw [std_pre_L]; apply decide_eq_decide.2; omega
    rw [e]; exact this
  -- faces
  have L0G : ∀ x : Fin n → Bool, (∀ j : Fin n, ℓ + 1 ≤ j.val → x j = false) → x eL = false →
      ∀ j : Fin n, ℓ ≤ j.val → x j = false := by
    intro x hx he j hj
    by_cases hjl : j.val = ℓ
    · have : j = eL := Fin.ext hjl
      rw [this]; exact he
    · exact hx j (by omega)
  have L0flip : ∀ x : Fin n → Bool, (∀ j : Fin n, ℓ + 1 ≤ j.val → x j = false) → x eL = true →
      ∀ j : Fin n, ℓ ≤ j.val → vxor x (unitVec eL) j = false := by
    intro x hx he j hj
    by_cases hjl : j.val = ℓ
    · have : j = eL := Fin.ext hjl
      rw [this]; simp [he]
    · have : j ≠ eL := fun h => hjl (by rw [h])
      simp [this, hx j (by omega)]
  have GofL0 : ∀ x : Fin n → Bool, (∀ j : Fin n, ℓ ≤ j.val → x j = false) →
      ∀ j : Fin n, ℓ + 1 ≤ j.val → x j = false := fun x hx j hj => hx j (by omega)
  have GofL0f : ∀ x : Fin n → Bool, (∀ j : Fin n, ℓ ≤ j.val → x j = false) →
      ∀ j : Fin n, ℓ + 1 ≤ j.val → vxor x (unitVec eL) j = false := by
    intro x hx j hj
    have : j ≠ eL := fun h => by rw [h] at hj; simp [heL] at hj
    simp [this, hx j (by omega)]
  have hD1 : ∀ y, (∀ j : Fin n, ℓ ≤ j.val → y j = false) → y ∉ S →
      (∃ i : Fin n, i.val < ℓ ∧ ∀ x, (∀ j : Fin n, ℓ ≤ j.val → x j = false) → x ∈ S → x i ≠ y i) →
      Diamond S c (vxor y (unitVec eL)) := by
    rintro y hy hyS ⟨i, hi, hsep⟩
    exact d1 hn S hS hanti hKinf hKlift ℓ hℓ₁ hℓ₂ hdia y hy hyS i hi hsep
  have hdiaS : ∀ x, Diamond S c x → (x ∈ S ↔ vxor x (unitVec c) ∉ S) :=
    fun x hd => hd.1.trans hd.2.1
  -- `S' = ∅`: plane propagation on the face
  have hEmpty : (∀ x, (∀ j : Fin n, ℓ ≤ j.val → x j = false) → x ∉ S) →
      (∀ x : Fin n → Bool, (∀ j : Fin n, ℓ + 1 ≤ j.val → x j = false) → Diamond S c x) ∧
        IsHypercube (S.filter fun x => ∀ j : Fin n, ℓ + 1 ≤ j.val → x j = false) := by
    intro hE
    refine ⟨fun x hx => ?_, plane_face S hS ℓ eL (by simp [heL]) (fun s hs hsG => ?_)⟩
    · cases hxe : x eL
      · exact hdia x (L0G x hx hxe)
      · have hy := L0flip x hx hxe
        have := hD1 _ hy (hE _ hy) ⟨⟨0, by omega⟩, by simp; omega,
          fun x hx hxS => absurd hxS (hE x hx)⟩
        simpa using this
    · by_contra h
      exact hE s (L0G s hsG (by simpa using h)) hs
  rcases hcube with hE | ⟨I, a, hIa⟩
  · exact hEmpty (fun x hx hxS => by
      have : x ∈ S.filter fun x => ∀ j : Fin n, ℓ ≤ j.val → x j = false :=
        Finset.mem_filter.2 ⟨hxS, hx⟩
      rw [hE] at this; simp at this)
  by_cases hne : ∃ s, (∀ j : Fin n, ℓ ≤ j.val → s j = false) ∧ s ∈ S
  swap
  · push Not at hne; exact hEmpty (fun x hx hxS => hne x hx hxS)
  obtain ⟨s0, hs0, hs0S⟩ := hne
  have hface : ∀ x, (∀ j : Fin n, ℓ ≤ j.val → x j = false) → (x ∈ S ↔ ∀ i ∈ I, x i = a i) := by
    intro x hx; rw [← hIa x, Finset.mem_filter]; exact ⟨fun h => ⟨h, hx⟩, fun h => h.1⟩
  have hsa : ∀ s, (∀ j : Fin n, ℓ ≤ j.val → s j = false) → s ∈ S → ∀ i ∈ I, s i = a i :=
    fun s hs hsS => (hface s hs).1 hsS
  have hIab : ∀ j : Fin n, ℓ ≤ j.val → j ∈ I ∧ a j = false := by
    intro j hj
    by_cases hjI : j ∈ I
    · exact ⟨hjI, by rw [← hsa s0 hs0 hs0S j hjI, hs0 j hj]⟩
    · exfalso
      have h := (hIa (vxor s0 (unitVec j))).2 (fun i hi => by
        have : i ≠ j := fun h => hjI (h ▸ hi)
        simp [this, hsa s0 hs0 hs0S i hi])
      rw [Finset.mem_filter] at h
      have := h.2 j hj
      simp [hs0 j hj] at this
  have hsep : ∀ y, (∀ j : Fin n, ℓ ≤ j.val → y j = false) → y ∉ S →
      ∃ i : Fin n, i.val < ℓ ∧ ∀ x, (∀ j : Fin n, ℓ ≤ j.val → x j = false) → x ∈ S → x i ≠ y i := by
    intro y hy hyS
    have : ¬ ∀ i ∈ I, y i = a i := fun h => hyS ((hface y hy).2 h)
    push Not at this
    obtain ⟨i, hiI, hia⟩ := this
    have hil : i.val < ℓ := by
      by_contra h; exact hia (by rw [hy i (by omega), (hIab i (by omega)).2])
    exact ⟨i, hil, fun x hx hxS h => hia (by rw [← h, hsa x hx hxS i hiI])⟩
  obtain ⟨i1, hi1I, hi1, hai1⟩ : ∃ i ∈ I, i.val < ℓ ∧ a i = true := by
    by_contra h
    push Not at h
    apply hz0; rw [hface _ (fun _ _ => rfl)]
    intro i hi
    by_cases hil : i.val < ℓ
    · have := h i hi hil; cases ha : a i
      · rfl
      · exact absurd ha this
    · rw [(hIab i (by omega)).2]
  obtain ⟨j1, hj1I, hj1, haj1⟩ : ∃ j ∈ I, j.val < ℓ ∧ a j = false := by
    by_contra h
    push Not at h
    apply hone; rw [hface _ (fun j hj => by simp; omega)]
    intro i hi
    by_cases hil : i.val < ℓ
    · have := h i hi hil; simp only [hil, decide_true]; cases ha : a i
      · exact absurd ha this
      · rfl
    · rw [(hIab i (by omega)).2]; simp; omega
  have hij1 : i1 ≠ j1 := fun h => by rw [h] at hai1; rw [hai1] at haj1; exact absurd haj1 (by decide)
  -- (⋄) on `G`
  have hDA : ∀ s, (∀ j : Fin n, ℓ ≤ j.val → s j = false) → s ∈ S →
      Diamond S c (vxor s (unitVec eL)) := fun s hs hsS =>
    u1 S hS hanti hR11 ℓ c I a hface eL dd heL hddv hc1 hdia
      (fun y hy hyS => hD1 y hy hyS (hsep y hy hyS)) i1 j1 hi1I hj1I hi1 hj1 hij1 s hs hsS
  have hDG : ∀ x : Fin n → Bool, (∀ j : Fin n, ℓ + 1 ≤ j.val → x j = false) → Diamond S c x := by
    intro x hx
    cases hxe : x eL
    · exact hdia x (L0G x hx hxe)
    · have hy := L0flip x hx hxe
      have h := if hyS : vxor x (unitVec eL) ∈ S then hDA _ hy hyS
        else hD1 _ hy hyS (hsep _ hy hyS)
      simpa using h
  refine ⟨hDG, ?_⟩
  have hS'iff : ∀ x, (∀ j : Fin n, ℓ ≤ j.val → x j = false) → (∀ i ∈ I, x i = a i) → x ∈ S :=
    fun x hx h => (hface x hx).2 h
  have hfree : ∀ t (m : Fin n), (∀ j : Fin n, ℓ ≤ j.val → t j = false) → (∀ i ∈ I, t i = a i) →
      m.val < ℓ → m ∉ I → (∀ j : Fin n, ℓ ≤ j.val → vxor t (unitVec m) j = false) ∧
        vxor t (unitVec m) ∈ S := by
    intro t m ht htI hm hmI
    have h1 : ∀ j : Fin n, ℓ ≤ j.val → vxor t (unitVec m) j = false := by
      intro j hj; have : j ≠ m := fun h => by rw [h] at hj; omega
      simp [this, ht j hj]
    refine ⟨h1, hS'iff _ h1 (fun i hi => ?_)⟩
    have : i ≠ m := fun h => hmI (h ▸ hi)
    simp [this, htI i hi]
  -- U2 with connectivity: `A ⊆ S` or `A ∩ S = ∅`
  have hAll : (∀ s, (∀ j : Fin n, ℓ ≤ j.val → s j = false) → s ∈ S → vxor s (unitVec eL) ∈ S) ∨
      (∀ s, (∀ j : Fin n, ℓ ≤ j.val → s j = false) → s ∈ S → vxor s (unitVec eL) ∉ S) := by
    by_cases hex : ∃ s, (∀ j : Fin n, ℓ ≤ j.val → s j = false) ∧ s ∈ S ∧ vxor s (unitVec eL) ∈ S
    · left
      obtain ⟨s1, hs1, hs1S, hA1⟩ := hex
      intro s hs hsS
      refine conn ℓ I a (fun s => vxor s (unitVec eL) ∈ S) ?_ _ s1 s rfl hs1 (hsa s1 hs1 hs1S) hs
        (hsa s hs hsS) hA1
      intro t m ht htI hm hmI hP
      by_contra hc
      obtain ⟨ht', ht'S⟩ := hfree t m ht htI hm hmI
      have := u2 S hS hanti hR11 ℓ c I a hface eL dd heL hddv hc1 hDG i1 j1 m hi1I hj1I hmI hi1 hj1
        hm hij1 _ ht' ht'S hc
      simp only [rs_vxor_vxor_cancel] at this
      exact this hP
    · right; intro s hs hsS h; exact hex ⟨s, hs, hsS, h⟩
  -- U3: no feasible point of `L1 \ A` next to `A`
  have hU3 : (∀ s, (∀ j : Fin n, ℓ ≤ j.val → s j = false) → s ∈ S → vxor s (unitVec eL) ∈ S) →
      ∀ s, (∀ j : Fin n, ℓ ≤ j.val → s j = false) → s ∈ S → ∀ p ∈ I, p.val < ℓ →
        vxor (vxor s (unitVec p)) (unitVec eL) ∉ S := by
    intro hA s hs hsS p hpI hp
    by_cases h3 : ∃ k ∈ I, k.val < ℓ ∧ k ≠ i1 ∧ k ≠ j1
    · obtain ⟨k1, hk1I, hk1, hk1i, hk1j⟩ := h3
      have U := fun (q r : Fin n) (hqI : q ∈ I) (hrI : r ∈ I) (hq : q.val < ℓ) (hr : r.val < ℓ)
        (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) =>
        u3 S hS hanti hR11 ℓ c I a hface eL dd heL hddv hc1 hdia p q r hpI hqI hrI hp hq hr hpq hqr
          hpr s hs hsS (hA s hs hsS)
      by_cases hpi : p = i1
      · subst hpi; exact U j1 k1 hj1I hk1I hj1 hk1 hij1 (Ne.symm hk1j) (Ne.symm hk1i)
      by_cases hpj : p = j1
      · subst hpj; exact U i1 k1 hi1I hk1I hi1 hk1 (Ne.symm hij1) (Ne.symm hk1i) (Ne.symm hk1j)
      by_cases hpk : p = k1
      · subst hpk; exact U i1 j1 hi1I hj1I hi1 hj1 hk1i hij1 hk1j
      · exact U i1 j1 hi1I hj1I hi1 hj1 hpi hij1 hpj
    · push Not at h3
      have hS0 : ∀ x, (∀ j : Fin n, ℓ ≤ j.val → x j = false) →
          (x ∈ S ↔ x i1 = true ∧ x j1 = false) := by
        intro x hx; rw [hface x hx]; constructor
        · intro h; exact ⟨(h i1 hi1I).trans hai1, (h j1 hj1I).trans haj1⟩
        · rintro ⟨h1, h2⟩ i hi
          by_cases hil : i.val < ℓ
          · by_cases hii : i = i1
            · subst hii; rw [h1, hai1]
            · have := h3 i hi hil hii; subst this; rw [h2, haj1]
          · rw [hx i (by omega), (hIab i (by omega)).2]
      have hT1s : ∀ s, (∀ j : Fin n, ℓ ≤ j.val → s j = false) → s ∈ S →
          vxor (vxor s (unitVec j1)) (unitVec eL) ∉ S := by
        intro s hs hsS
        set sStar : Fin n → Bool := fun k => decide (k.val < ℓ ∧ k ≠ j1) with hsStar
        have hsL : ∀ j : Fin n, ℓ ≤ j.val → sStar j = false := by
          intro j hj; simp [hsStar]; intro h; omega
        have hsSS : sStar ∈ S := by
          rw [hS0 _ hsL]; simp [hsStar, hi1, hij1, hj1]
        have hP0 : vxor (vxor sStar (unitVec j1)) (unitVec eL) ∉ S := by
          have : vxor (vxor sStar (unitVec j1)) (unitVec eL) = fun k => decide (k.val < ℓ + 1) := by
            funext k
            have hj1e : j1 ≠ eL := Fin.ne_of_val_ne (by simp [heL]; omega)
            simp only [rs_vxor_apply, rs_unitVec_apply, hsStar]
            by_cases hk1 : k = j1
            · subst hk1; simp [hj1e, show k.val < ℓ + 1 by omega]
            · by_cases hk2 : k = eL
              · subst hk2; simp [hk1, heL]
              · have : k.val ≠ ℓ := fun h => hk2 (Fin.ext h)
                simp only [hk1, hk2, decide_false, ne_eq, not_false_eq_true, and_true, Bool.xor_false]
                exact decide_eq_decide.2 (by omega)
          rw [this]; exact hone1
        refine conn ℓ I a (fun s => vxor (vxor s (unitVec j1)) (unitVec eL) ∉ S) ?_ _ sStar s rfl hsL
          (hsa _ hsL hsSS) hs (hsa s hs hsS) hP0
        intro t m ht htI hm hmI hP
        have := (u4 S hS hanti hR11 ℓ c I a hface eL dd heL hddv hc1 hDG hA i1 j1 m hi1I hj1I hmI
          hi1 hj1 hm hij1 t ht ((hface t ht).2 htI)).1
        rw [xc3] at this
        exact fun h => hP (this.2 h)
      have hT2s : ∀ s, (∀ j : Fin n, ℓ ≤ j.val → s j = false) → s ∈ S →
          vxor (vxor s (unitVec i1)) (unitVec eL) ∉ S := by
        intro s hs hsS
        have hiL : ∀ j : Fin n, ℓ ≤ j.val → unitVec i1 j = false := by
          intro j hj; simp; intro h; rw [h] at hj; omega
        have hiS : unitVec i1 ∈ S := by rw [hS0 _ hiL]; simp [Ne.symm hij1]
        have hP0 : vxor (vxor (unitVec i1) (unitVec i1)) (unitVec eL) ∉ S := by
          rw [rs_vxor_self, zero_vxor]
          refine corner hn S hS hanti hR11 hR5 hKinf hKlift ℓ hℓ₁ hℓ₂ i1 j1 hi1 hj1 hij1 hS0 hA
            ?_ hDG
          intro x hxG hxe hxi hxj
          have hy := L0flip x hxG hxe
          have hyj : ∀ j : Fin n, ℓ ≤ j.val →
              vxor (vxor x (unitVec eL)) (unitVec j1) j = false := by
            intro j hj
            have hjj : j ≠ j1 := fun h => by rw [h] at hj; omega
            rw [rs_vxor_apply, hy j hj, rs_unitVec_apply, decide_eq_false hjj]; rfl
          have hyS : vxor (vxor x (unitVec eL)) (unitVec j1) ∈ S := by
            rw [hS0 _ hyj]
            have hi1e : i1 ≠ eL := Fin.ne_of_val_ne (by simp [heL]; omega)
            have hj1e : j1 ≠ eL := Fin.ne_of_val_ne (by simp [heL]; omega)
            simp only [rs_vxor_apply, rs_unitVec_apply, hxi, hxj, decide_eq_false hij1,
              decide_eq_false hi1e, decide_eq_false hj1e, decide_true]
            decide
          have := hT1s _ hyj hyS
          rwa [rs_vxor_vxor_cancel, rs_vxor_vxor_cancel] at this
        refine conn ℓ I a (fun s => vxor (vxor s (unitVec i1)) (unitVec eL) ∉ S) ?_ _ (unitVec i1) s
          rfl hiL (hsa _ hiL hiS) hs (hsa s hs hsS) hP0
        intro t m ht htI hm hmI hP
        have := (u4 S hS hanti hR11 ℓ c I a hface eL dd heL hddv hc1 hDG hA i1 j1 m hi1I hj1I hmI
          hi1 hj1 hm hij1 t ht ((hface t ht).2 htI)).2
        rw [xc3] at this
        exact fun h => hP (this.2 h)
      by_cases hpi : p = i1
      · subst hpi; exact hT2s s hs hsS
      · have := h3 p hpI hp hpi; subst this; exact hT1s s hs hsS
  have hspanG : ∀ (x y z : Fin n → Bool), (∀ j : Fin n, ℓ + 1 ≤ j.val → x j = false) →
      (∀ j : Fin n, ℓ + 1 ≤ j.val → y j = false) → (∀ j, x j = y j → z j = x j) →
      ∀ j : Fin n, ℓ + 1 ≤ j.val → z j = false := by
    intro x y z hx hy hz j hj; rw [hz j (by rw [hx j hj, hy j hj]), hx j hj]
  have hlastG : ∀ x : Fin n → Bool, (∀ j : Fin n, ℓ + 1 ≤ j.val → x j = false) → x c = false :=
    fun x hx => hx c (by omega)
  have hGlt : ∀ x y : Fin n → Bool, (∀ j : Fin n, ℓ + 1 ≤ j.val → x j = false) →
      (∀ j : Fin n, ℓ + 1 ≤ j.val → y j = false) → hd x y ≤ ℓ + 1 := by
    intro x y hx hy
    apply hd_le; intro i hi; by_contra h; exact hi (by rw [hx i (by omega), hy i (by omega)])
  rcases hAll with hA | hA
  · -- `A ⊆ S`: the feasible points of `L1` are exactly `A`
    have hL1 : ∀ b, (∀ j : Fin n, ℓ + 1 ≤ j.val → b j = false) → b eL = true → b ∈ S →
        vxor b (unitVec eL) ∈ S := by
      intro b hbG hbe hbS
      by_contra hb
      obtain ⟨k, hk1, hk2, hk⟩ := cp_lemma S c
        (fun x => (∀ j : Fin n, ℓ + 1 ≤ j.val → x j = false) ∧ x eL = true ∧
          vxor x (unitVec eL) ∈ S)
        (fun x => (∀ j : Fin n, ℓ + 1 ≤ j.val → x j = false) ∧ x eL = true ∧ x ∈ S ∧
          vxor x (unitVec eL) ∉ S) ℓ
        (fun x ⟨hxG, hxe, hxS⟩ => by
          have := hA _ (L0flip x hxG hxe) hxS; rwa [rs_vxor_vxor_cancel] at this)
        (fun x ⟨_, _, hxS, _⟩ => hxS)
        (fun x y z ⟨hxG, hxe, _⟩ ⟨hyG, hye, _⟩ hz hzS => by
          have hzG := hspanG x y z hxG hyG hz
          have hze : z eL = true := by rw [hz eL (by rw [hxe, hye]), hxe]
          by_cases h : vxor z (unitVec eL) ∈ S
          · exact Or.inl ⟨hzG, hze, h⟩
          · exact Or.inr ⟨hzG, hze, hzS, h⟩)
        (fun x y ⟨hxG, hxe, hxA⟩ ⟨hyG, hye, hyS, hyA⟩ => by
          refine ⟨?_, hGlt x y hxG hyG⟩
          have hxy : x ≠ y := fun h => hyA (h ▸ hxA)
          obtain ⟨p, hp⟩ : ∃ p, x p ≠ y p := by
            by_contra h; push Not at h; exact hxy (funext h)
          refine hd_two x y p hp (fun hyx => ?_)
          have hpe : p ≠ eL := fun h => by
            rw [h] at hyx; have := congrFun hyx eL; rw [rs_vxor_apply, hxe, hye] at this; simp at this
          have hpl : p.val < ℓ := by
            by_contra h
            have hpl' : ℓ + 1 ≤ p.val := by
              have : p.val ≠ ℓ := fun h' => hpe (Fin.ext h'); omega
            exact hp (by rw [hxG p hpl', hyG p hpl'])
          have hsL := L0flip x hxG hxe
          have hyA' : vxor y (unitVec eL) = vxor (vxor x (unitVec eL)) (unitVec p) := by
            rw [hyx, xc2]
          by_cases hpI : p ∈ I
          · apply hU3 hA _ hsL hxA p hpI hpl
            rw [← hyA', rs_vxor_vxor_cancel]; exact hyS
          · obtain ⟨_, h2⟩ := hfree _ p hsL (hsa _ hsL hxA) hpl hpI
            rw [← hyA'] at h2; exact hyA h2)
        (fun x y ⟨hxG, _⟩ ⟨hyG, _⟩ => by rw [hlastG x hxG, hlastG y hyG])
        (fun x y z ⟨hxG, _⟩ ⟨hyG, _⟩ hz => hdiaS z (hDG z (hspanG x y z hxG hyG hz)))
        ⟨vxor s0 (unitVec eL), b, ⟨GofL0f s0 hs0, by simp [hs0 eL (by simp [heL])],
          by rw [rs_vxor_vxor_cancel]; exact hs0S⟩,
          hbG, hbe, hbS, hb⟩
      exact hRk k hk1 hk2 hk
    right
    refine ⟨I.erase eL, a, fun x => ?_⟩
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hxS, hxG⟩ i hi
      rw [Finset.mem_erase] at hi
      cases hxe : x eL
      · exact hsa x (L0G x hxG hxe) hxS i hi.2
      · have hy := L0flip x hxG hxe
        have := hsa _ hy (hL1 x hxG hxe hxS) i hi.2
        simpa [hi.1] using this
    · intro h
      have hxG : ∀ j : Fin n, ℓ + 1 ≤ j.val → x j = false := by
        intro j hj
        have hjI := hIab j (by omega)
        have hje : j ≠ eL := fun h' => by rw [h'] at hj; simp [heL] at hj
        rw [h j (Finset.mem_erase.2 ⟨hje, hjI.1⟩), hjI.2]
      refine ⟨?_, hxG⟩
      have haE := (hIab eL (by simp [heL])).2
      cases hxe : x eL
      · refine hS'iff x (L0G x hxG hxe) (fun i hi => ?_)
        by_cases hie : i = eL
        · rw [hie, hxe, haE]
        · exact h i (Finset.mem_erase.2 ⟨hie, hi⟩)
      · have hy := L0flip x hxG hxe
        have hyS : vxor x (unitVec eL) ∈ S := hS'iff _ hy (fun i hi => by
          by_cases hie : i = eL
          · rw [hie, hy eL (by simp [heL]), haE]
          · simp [hie, h i (Finset.mem_erase.2 ⟨hie, hi⟩)])
        have := hA _ hy hyS
        rwa [rs_vxor_vxor_cancel] at this
  · -- `A ∩ S = ∅`: no feasible point in `L1`
    have hL1 : ∀ b, (∀ j : Fin n, ℓ + 1 ≤ j.val → b j = false) → b eL = true → b ∉ S := by
      intro b hbG hbe hbS
      obtain ⟨k, hk1, hk2, hk⟩ := cp_lemma S c
        (fun x => (∀ j : Fin n, ℓ ≤ j.val → x j = false) ∧ x ∈ S)
        (fun x => (∀ j : Fin n, ℓ + 1 ≤ j.val → x j = false) ∧ x eL = true ∧ x ∈ S) ℓ
        (fun x h => h.2) (fun x h => h.2.2)
        (fun x y z ⟨hx, _⟩ ⟨hyG, _⟩ hz hzS => by
          have hzG := hspanG x y z (GofL0 x hx) hyG hz
          by_cases hze : z eL = true
          · exact Or.inr ⟨hzG, hze, hzS⟩
          · exact Or.inl ⟨L0G z hzG (by simpa using hze), hzS⟩)
        (fun x y ⟨hx, hxS⟩ ⟨hyG, hye, hyS⟩ => by
          refine ⟨hd_two x y eL (by rw [hx eL (by simp [heL]), hye]; simp) (fun hyx => ?_),
            hGlt x y (GofL0 x hx) hyG⟩
          exact hA x hx hxS (hyx ▸ hyS))
        (fun x y ⟨hx, _⟩ ⟨hyG, _⟩ => by rw [hlastG x (GofL0 x hx), hlastG y hyG])
        (fun x y z ⟨hx, _⟩ ⟨hyG, _⟩ hz => hdiaS z (hDG z (hspanG x y z (GofL0 x hx) hyG hz)))
        ⟨s0, b, ⟨hs0, hs0S⟩, hbG, hbe, hbS⟩
      exact hRk k hk1 hk2 hk
    right
    refine ⟨I, a, fun x => ?_⟩
    rw [Finset.mem_filter, ← hIa x, Finset.mem_filter]
    constructor
    · rintro ⟨hxS, hxG⟩
      refine ⟨hxS, L0G x hxG ?_⟩
      by_contra h; exact hL1 x hxG (by simpa using h) hxS
    · rintro ⟨hxS, hx⟩; exact ⟨hxS, GofL0 x hx⟩

end ResistantSets.Common


namespace ResistantSets.Common
open ResistantSets

section t55
variable {n : ℕ}

theorem std_suf_L (n : ℕ) (j : ℕ) (k : Fin n) :
    vxor (fun _ => false) (chi (seqSuffix (stdSeq n) j)) k = decide (j ≤ k.val ∧ k.val < n - 1) := by
  simp only [zero_vxor, rs_chi_apply, rs_mem_seqSuffix, stdSeq]
  apply decide_eq_decide.2
  constructor
  · rintro ⟨q, hq, rfl⟩; exact ⟨hq, q.isLt⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨k.val, h2⟩, h1, rfl⟩

theorem cc_id (x u : Fin n → Bool) : cmpl (vxor (cmpl (vxor x u)) u) = x := by
  funext k; simp only [rs_cmpl_apply, rs_vxor_apply]; cases x k <;> cases u k <;> rfl

theorem dia_K (S : Finset (Fin n → Bool)) (c : Fin n) (w w' : Fin n → Bool)
    (hw : w ∉ S) (hwl : vxor w (unitVec c) ∈ S) (hw' : w' ∉ S) (hwl' : vxor w' (unitVec c) ∈ S)
    (he : w' = cmpl (vxor w (unitVec c))) : Diamond S c w := by
  have e2 : cmpl w = vxor w' (unitVec c) := by
    rw [he]; funext k; simp only [rs_cmpl_apply, rs_vxor_apply]
    cases w k <;> cases unitVec c k <;> rfl
  refine ⟨⟨fun h => absurd h hw, fun h => absurd (by rw [he]; exact h) hw'⟩,
    ⟨fun h => absurd (by rw [he]; exact h) hw', fun h => absurd hwl h⟩,
    ⟨fun h => absurd hwl h, fun h => absurd (by rw [e2]; exact hwl') h⟩⟩

/-- Closing step of Theorem 5.5: (⋄) and the hypercube property on `{x_{n-1} = x_n = 0}` give
an `R_{k,1}` restriction, `k ≤ n − 2` (first proved in theorem_5_5). -/
theorem final55 (hn : 4 ≤ n) (S : Finset (Fin n → Bool)) (hnp : ¬ IsPolar S)
    (hz : (fun _ => false : Fin n → Bool) ∉ S)
    (hdF : ∀ x : Fin n → Bool, (∀ j : Fin n, n - 2 ≤ j.val → x j = false) →
      Diamond S (lastCoord n (by omega)) x)
    (hcube : IsHypercube (S.filter fun x => ∀ j : Fin n, n - 2 ≤ j.val → x j = false)) :
    ∃ k, 1 ≤ k ∧ k ≤ n - 2 ∧ HasRestriction S (Rk1 k) := by
  classical
  set c := lastCoord n (by omega) with hcdef
  set d : Fin n := ⟨n - 2, by omega⟩ with hddef
  have hcv : c.val = n - 1 := rfl
  have hdv : d.val = n - 2 := rfl
  have hdc : d ≠ c := fun h => by have := congrArg Fin.val h; rw [hcv, hdv] at this; omega
  have hF : ∀ x : Fin n → Bool, x d = false → x c = false →
      ∀ j : Fin n, n - 2 ≤ j.val → x j = false := by
    intro x h1 h2 j hj
    rcases (show j.val = n - 2 ∨ j.val = n - 1 by have := j.isLt; omega) with h | h
    · rw [show j = d from Fin.ext h]; exact h1
    · rw [show j = c from Fin.ext h]; exact h2
  have hB : ∀ x : Fin n → Bool, x c = false → x d = true →
      (∀ j : Fin n, n - 2 ≤ j.val → cmpl (vxor x (unitVec c)) j = false) ∧
        (x ∈ S ↔ cmpl (vxor x (unitVec c)) ∈ S) ∧ (x ∈ S ↔ vxor x (unitVec c) ∉ S) := by
    intro x hxc hxd
    have hzF := hF (cmpl (vxor x (unitVec c))) (by simp [hxd, hdc]) (by simp [hxc])
    refine ⟨hzF, ?_⟩
    obtain ⟨h1, h2, h3⟩ := hdF _ hzF
    have e2 : cmpl (cmpl (vxor x (unitVec c))) = vxor x (unitVec c) := by funext k; simp
    rw [cc_id] at h1 h2; rw [e2] at h3
    exact ⟨h1.symm, h2.trans h3⟩
  have hA : ∀ x : Fin n → Bool, x d = false → x c = false →
      (x ∈ S ↔ cmpl (vxor x (unitVec c)) ∈ S) ∧ (x ∈ S ↔ vxor x (unitVec c) ∉ S) := by
    intro x h1 h2
    have := hdF x (hF x h1 h2)
    exact ⟨this.1, this.1.trans this.2.1⟩
  refine cp_lemma S c (fun x => x ∈ S ∧ x d = false ∧ x c = false)
    (fun x => x ∈ S ∧ x d = true ∧ x c = false) (n - 2) (fun x h => h.1) (fun x h => h.1)
    ?_ ?_ (fun a b ha hb => ha.2.2.trans hb.2.2.symm) ?_ ?_
  ·
    intro a b x ha hb hx hxS
    have hxc : x c = false := by rw [hx c (ha.2.2.trans hb.2.2.symm)]; exact ha.2.2
    cases hxd : x d
    · exact Or.inl ⟨hxS, rfl, hxc⟩
    · exact Or.inr ⟨hxS, rfl, hxc⟩
  ·
    intro a b ha hb
    have hne : b ≠ vxor a (unitVec d) := by
      intro hb'
      have hzS := ((hB b hb.2.2 hb.2.1).2.1).1 hb.1
      have hzF := (hB b hb.2.2 hb.2.1).1
      rcases hcube with hE | ⟨I, α, hI⟩
      · have : a ∈ S.filter fun x => ∀ j : Fin n, n - 2 ≤ j.val → x j = false :=
          Finset.mem_filter.2 ⟨ha.1, hF a ha.2.1 ha.2.2⟩
        rw [hE] at this; simp at this
      have haI := (hI a).1 (Finset.mem_filter.2 ⟨ha.1, hF a ha.2.1 ha.2.2⟩)
      have hzI := (hI _).1 (Finset.mem_filter.2 ⟨hzS, hzF⟩)
      have h0 := (hI (fun _ => false)).2 (fun i hi => by
        by_cases hi2 : n - 2 ≤ i.val
        · rw [← haI i hi, hF a ha.2.1 ha.2.2 i hi2]
        · exfalso
          have h1 := haI i hi; have h2 := hzI i hi
          have hic : i ≠ c := fun h => by rw [h, hcv] at hi2; omega
          have hid : i ≠ d := fun h => by rw [h, hdv] at hi2; omega
          have e : cmpl (vxor b (unitVec c)) i = !(a i) := by rw [hb']; simp [hic, hid]
          rw [e] at h2
          have := h1.trans h2.symm
          cases h : a i <;> simp [h] at this)
      exact hz (Finset.mem_filter.1 h0).1
    refine ⟨hd_two a b d (by rw [ha.2.1, hb.2.1]; decide) hne, ?_⟩
    have := hd_le a b (n - 1) (fun i hi => by
      by_contra h
      have : i = c := Fin.ext (by have := i.isLt; rw [hcv]; omega)
      rw [this] at hi; exact hi (ha.2.2.trans hb.2.2.symm))
    omega
  ·
    intro a b x ha hb hx
    have hxc : x c = false := by rw [hx c (ha.2.2.trans hb.2.2.symm)]; exact ha.2.2
    cases hxd : x d
    · exact (hA x hxd hxc).2
    · exact (hB x hxc hxd).2.2
  ·
    obtain ⟨s, hs, hsc⟩ : ∃ s ∈ S, s c = false := by
      by_contra h; push Not at h
      exact hnp (Or.inr ⟨c, fun a ha b hb => by
        simp only [ne_eq, Bool.not_eq_false] at h; rw [h a ha, h b hb]⟩)
    cases hsd : s d
    · refine ⟨s, cmpl (vxor s (unitVec c)), ⟨hs, hsd, hsc⟩, ?_, by simp [hsd, hdc], by simp [hsc]⟩
      exact (hA s hsd hsc).1.1 hs
    · have h := hB s hsc hsd
      refine ⟨cmpl (vxor s (unitVec c)), s, ⟨h.2.1.1 hs, ?_, ?_⟩, ⟨hs, hsd, hsc⟩⟩
      · exact h.1 d (by rw [hdv])
      · exact h.1 c (by rw [hcv]; omega)

/-- Theorem 5.5 with `K = (0 : 1, 2, …, n − 1)` (first proved in theorem_5_5). -/
theorem std55 (hn : 4 ≤ n) (S : Finset (Fin n → Bool)) (hS : IsResistant S) (hnp : ¬ IsPolar S)
    (hKinf : ∀ w ∈ circuitVerts (fun _ => false) (stdSeq n), w ∉ S)
    (hKlift : ∀ w ∈ circuitVerts (fun _ => false) (stdSeq n),
      vxor w (unitVec (lastCoord n (by omega))) ∈ S) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ n - 2 ∧ HasRestriction S (Rk1 k)) ∨ HasRestriction S R5 := by
  classical
  have hanti : ¬ HasAntipodal S := fun h => hnp (Or.inl h)
  set c := lastCoord n (by omega) with hcdef
  have hcv : c.val = n - 1 := rfl
  have hplane : ∀ w ∈ circuitVerts (fun _ => false) (stdSeq n), w c = false := by
    intro w hw
    simp only [circuitVerts, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hw
    rcases hw with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩
    · rw [std_pre_L]; simp [hcv]
    · rw [std_suf_L]; simp [hcv]
  have hanti_std : ∀ j, cmpl (vxor (vxor (fun _ => false) (chi (seqPrefix (stdSeq n) j)))
      (unitVec c)) = vxor (fun _ => false) (chi (seqSuffix (stdSeq n) j)) := by
    intro j; funext k
    rw [rs_cmpl_apply, rs_vxor_apply, std_pre_L, std_suf_L, rs_unitVec_apply]
    by_cases hk : k.val = n - 1
    · have : k = c := Fin.ext (by rw [hk, hcv])
      simp [this, hcv]
    · have hkc : k ≠ c := fun h => hk (by rw [h, hcv])
      have : k.val < n - 1 := by have := k.isLt; omega
      by_cases hkj : (k : ℕ) < j <;> simp [hkc, this, hkj] <;> omega
  have hkd : ∀ w ∈ circuitVerts (fun _ => false) (stdSeq n), Diamond S c w := by
    intro w hw
    have hw' := hw
    simp only [circuitVerts, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hw'
    rcases hw' with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · have hm := std_suf_mem (n := n) (by omega) j (by omega)
      exact dia_K S c _ _ (hKinf _ hw) (hKlift _ hw) (hKinf _ hm) (hKlift _ hm) (hanti_std j).symm
    · have hm := std_pre_mem (n := n) (by omega) S j (by omega)
      have e : cmpl (vxor (vxor (fun _ => false) (chi (seqSuffix (stdSeq n) j))) (unitVec c)) =
          vxor (fun _ => false) (chi (seqPrefix (stdSeq n) j)) := by rw [← hanti_std j, cc_id]
      exact dia_K S c _ _ (hKinf _ hw) (hKlift _ hw) (hKinf _ hm) (hKlift _ hm) e.symm
  -- the face `{x_3 = ⋯ = x_n = 0}`
  set e1 : Fin n → Bool := vxor (vxor (fun _ => false) (chi (seqPrefix (stdSeq n) 0)))
    (unitVec ⟨1, by omega⟩) with he1
  have hface : ∀ x y : Fin n → Bool, (∀ j : Fin n, 2 ≤ j.val → x j = false) →
      (∀ j : Fin n, 2 ≤ j.val → y j = false) → x ⟨0, by omega⟩ = y ⟨0, by omega⟩ →
      x ⟨1, by omega⟩ = y ⟨1, by omega⟩ → x = y := by
    intro x y hx hy h0 h1
    funext ⟨k, hk⟩
    rcases k with _ | _ | k
    · exact h0
    · exact h1
    · rw [hx _ (by simp), hy _ (by simp)]
  have hP2 : ∀ j ≤ 2, ∀ i : Fin n, 2 ≤ i.val →
      vxor (fun _ => false) (chi (seqPrefix (stdSeq n) j)) i = false := by
    intro j hj i hi; rw [std_pre_L]; simp; omega
  have face2 : ∀ x : Fin n → Bool, (∀ j : Fin n, 2 ≤ j.val → x j = false) →
      x ∈ circuitVerts (fun _ => false) (stdSeq n) ∨ x = e1 := by
    intro x hx
    have he1F : ∀ i : Fin n, 2 ≤ i.val → e1 i = false := by
      intro i hi
      have : i ≠ ⟨1, by omega⟩ := fun h => by rw [h] at hi; simp at hi
      simp [he1, this, std_pre_L, rs_mem_seqPrefix]
    cases h0 : x ⟨0, by omega⟩ <;> cases h1 : x ⟨1, by omega⟩
    · left; rw [hface x _ hx (hP2 0 (by omega)) (by rw [h0, std_pre_L]; simp <;> omega)
        (by rw [h1, std_pre_L]; simp <;> omega)]; exact std_pre_mem (by omega) S 0 (by omega)
    · right; exact hface x _ hx he1F (by rw [h0]; simp [he1, std_pre_L, rs_mem_seqPrefix])
        (by rw [h1]; simp [he1, std_pre_L, rs_mem_seqPrefix])
    · left; rw [hface x _ hx (hP2 1 (by omega)) (by rw [h0, std_pre_L]; simp <;> omega)
        (by rw [h1, std_pre_L]; simp <;> omega)]; exact std_pre_mem (by omega) S 1 (by omega)
    · left; rw [hface x _ hx (hP2 2 (by omega)) (by rw [h0, std_pre_L]; simp <;> omega)
        (by rw [h1, std_pre_L]; simp <;> omega)]; exact std_pre_mem (by omega) S 2 (by omega)
  have hdia2 : ∀ x : Fin n → Bool, (∀ j : Fin n, 2 ≤ j.val → x j = false) → Diamond S c x := by
    intro x hx
    rcases face2 x hx with h | rfl
    · exact hkd x h
    · rw [← dia_of_l51]
      have hne : (⟨1, by omega⟩ : Fin n) ≠ c := fun h => by
        have := congrArg Fin.val h; rw [hcv] at this; simp at this; omega
      exact rs_straight_circuit (L := n - 1) (by omega) S hS hanti _ _
        ⟨by omega, stdSeq_inj n⟩ c hKinf hplane hKlift _
        (by simp [he1, hne.symm, std_pre_L, rs_mem_seqPrefix]) ⟨_, std_pre_mem (by omega) S 0 (by omega), _, rfl⟩
  have hcube2 : IsHypercube (S.filter fun x => ∀ j : Fin n, 2 ≤ j.val → x j = false) := by
    by_cases hS1 : e1 ∈ S
    · right
      refine ⟨Finset.univ, e1, fun x => ?_⟩
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨hxS, hx⟩ i _
        rcases face2 x hx with h | rfl
        · exact absurd hxS (hKinf x h)
        · rfl
      · intro h
        have : x = e1 := funext fun i => h i (Finset.mem_univ _)
        subst this
        refine ⟨hS1, fun i hi => ?_⟩
        have : i ≠ ⟨1, by omega⟩ := fun h => by rw [h] at hi; simp at hi
        simp [he1, this, std_pre_L, rs_mem_seqPrefix]
    · left
      ext x
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hxS hx
      rcases face2 x hx with h | rfl
      · exact hKinf x h hxS
      · exact hS1 hxS
  have iter : ∀ m, 2 + m ≤ n - 2 →
      ((∃ k : ℕ, 1 ≤ k ∧ k ≤ n - 2 ∧ HasRestriction S (Rk1 k)) ∨ HasRestriction S R5) ∨
      ((∀ x : Fin n → Bool, (∀ j : Fin n, 2 + m ≤ j.val → x j = false) → Diamond S c x) ∧
        IsHypercube (S.filter fun x => ∀ j : Fin n, 2 + m ≤ j.val → x j = false)) := by
    intro m
    induction m with
    | zero => intro _; exact Or.inr ⟨hdia2, hcube2⟩
    | succ m ih =>
      intro hm
      rcases ih (by omega) with h | ⟨hd, hc⟩
      · exact Or.inl h
      rcases main54 (by omega) S hS hanti hKinf hKlift (2 + m) (by omega) (by omega) hd hc with
        (⟨k, h1, h2, h3⟩ | h) | h
      · exact Or.inl (Or.inl ⟨k, h1, by omega, h3⟩)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
  rcases iter (n - 4) (by omega) with h | ⟨hd, hc⟩
  · exact h
  have e : 2 + (n - 4) = n - 2 := by omega
  rw [e] at hd hc
  have hz : (fun _ => false : Fin n → Bool) ∉ S := by
    have := hKinf _ (std_pre_mem (by omega) S 0 (by omega))
    have e : vxor (fun _ => false) (chi (seqPrefix (stdSeq n) 0)) = (fun _ => false : Fin n → Bool) := by
      funext k; rw [std_pre_L]; simp
    rwa [e] at this
  exact Or.inl (final55 hn S hnp hz hd hc)

end t55
end ResistantSets.Common

namespace ResistantSets.Common
open ResistantSets

section tr55
variable {n : ℕ}

/-- Isomorphic images of a resistant set are resistant. -/
theorem rs_iso_resistant {n m : ℕ} {A : Finset (Fin n → Bool)} {B : Finset (Fin m → Bool)}
    (h : IsIso A B) (hA : IsResistant A) : IsResistant B := by
  obtain ⟨e, t, rfl⟩ := h
  have key : ∀ (y : Fin m → Bool) (c : Fin m → Bool),
      c ∈ twist (A.image fun x => vxor (fun j => x (e.symm j)) t) y ↔
        (fun i => c (e i)) ∈ twist A (fun i => xor (y (e i)) (t (e i))) := by
    intro y c
    rw [rs_mem_twist, rs_mem_twist, Finset.mem_image]
    constructor
    · rintro ⟨s, hs, hse⟩
      convert hs using 1
      funext i
      have := congrFun hse (e i)
      simp only [rs_vxor_apply, Equiv.symm_apply_apply] at this
      simp only [rs_vxor_apply]
      revert this
      cases s i <;> cases t (e i) <;> cases y (e i) <;> cases c (e i) <;> simp
    · intro hs
      refine ⟨_, hs, ?_⟩
      funext j
      simp only [rs_vxor_apply, Equiv.apply_symm_apply]
      cases c j <;> cases t j <;> cases y j <;> rfl
  have minT : ∀ (y : Fin m → Bool) (a : Fin m → Bool),
      IsMinimalPoint (twist (A.image fun x => vxor (fun j => x (e.symm j)) t) y) a →
        IsMinimalPoint (twist A (fun i => xor (y (e i)) (t (e i)))) (fun i => a (e i)) := by
    intro y a ⟨ha, hmin⟩
    refine ⟨(key y a).1 ha, fun c' hc' hle => ?_⟩
    have hc : (fun j => c' (e.symm j)) ∈ twist (A.image fun x => vxor (fun j => x (e.symm j)) t) y :=
      (key y _).2 (by simpa using hc')
    have := hmin _ hc (fun j hj => by simpa using hle (e.symm j) hj)
    funext i
    have := congrFun this (e i)
    simpa using this
  intro y a b ha hb hab i ⟨hai, hbi⟩
  refine hA _ _ _ (minT y a ha) (minT y b hb) ?_ (e.symm i) ⟨by simpa using hai, by simpa using hbi⟩
  intro h
  apply hab
  funext j
  have := congrFun h (e.symm j)
  simpa using this


/-- A restriction of a relabeled and twisted copy of `S` is (up to isomorphism) a restriction
of `S` (first proved in theorem_5_5). -/
theorem hasRestriction_pull {m : ℕ} (S : Finset (Fin n → Bool)) (σ : Fin n → Fin n)
    (hσ : Function.Bijective σ) (t : Fin n → Bool) (T : Finset (Fin m → Bool))
    (h : HasRestriction (S.image fun x => vxor (fun j => x (σ j)) t) T) : HasRestriction S T := by
  classical
  obtain ⟨hm, κ, a, f, s, hT⟩ := h
  set E := Equiv.ofBijective σ hσ with hE
  have hEσ : ∀ j, E j = σ j := fun j => rfl
  let κ' : Fin m ↪ Fin n := ⟨fun k => σ (κ k), hσ.1.comp κ.injective⟩
  let a' : Fin n → Bool := fun i => xor (a (E.symm i)) (t (E.symm i))
  let u : Fin m → Bool := fun k => t (κ k)
  have hR : restrict (S.image fun x => vxor (fun j => x (σ j)) t) κ a =
      (restrict S κ' a').image (fun y => vxor y u) := by
    ext y
    simp only [restrict, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, h1, h2⟩
      refine ⟨vxor y u, ⟨x, hx, fun k => ?_, fun j hj => ?_⟩, ?_⟩
      · have := h1 k; simp only [rs_vxor_apply, u] at this ⊢
        show x (σ (κ k)) = _
        rw [← this]; cases x (σ (κ k)) <;> cases t (κ k) <;> rfl
      · obtain ⟨j', rfl⟩ := hσ.2 j
        have := h2 j' (fun k h => hj k (by show σ (κ k) = σ j'; rw [h]))
        simp only [rs_vxor_apply] at this
        simp only [a']
        rw [show E.symm (σ j') = j' from E.symm_apply_apply j', ← this]
        cases x (σ j') <;> cases t j' <;> rfl
      · funext k; simp only [rs_vxor_apply]; cases y k <;> cases u k <;> rfl
    · rintro ⟨y0, ⟨x, hx, h1, h2⟩, rfl⟩
      refine ⟨_, ⟨x, hx, rfl⟩, fun k => ?_, fun j hj => ?_⟩
      · have := h1 k
        simp only [rs_vxor_apply, u]
        rw [show x (σ (κ k)) = y0 k from this]
      · have := h2 (σ j) (fun k h => hj k (hσ.1 h))
        simp only [rs_vxor_apply]
        rw [this]; simp only [a']
        rw [show E.symm (σ j) = j from E.symm_apply_apply j]
        cases a j <;> cases t j <;> rfl
  refine ⟨hm, κ', a', f, fun j => xor (u (f.symm j)) (s j), ?_⟩
  rw [hT, hR, Finset.image_image]
  apply Finset.image_congr
  intro y _
  funext j
  simp only [Function.comp, rs_vxor_apply]
  cases y (f.symm j) <;> cases u (f.symm j) <;> cases s j <;> rfl

/-- Theorem 5.5 for a circuit `(v₀ : ι)` avoiding an arbitrary coordinate `c` (first proved in
theorem_5_5). -/
theorem gen55 (hn : 4 ≤ n) (S : Finset (Fin n → Bool)) (hS : IsResistant S) (hnp : ¬ IsPolar S)
    (v₀ : Fin n → Bool) (ι : Fin (n - 1) → Fin n) (hι : Function.Injective ι) (c : Fin n)
    (hc : ∀ p, ι p ≠ c)
    (hKinf : ∀ w ∈ circuitVerts v₀ ι, w ∉ S)
    (hKlift : ∀ w ∈ circuitVerts v₀ ι, vxor w (unitVec c) ∈ S) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ n - 2 ∧ HasRestriction S (Rk1 k)) ∨ HasRestriction S R5 := by
  classical
  set L := lastCoord n (by omega) with hLdef
  have hLv : L.val = n - 1 := rfl
  let σ : Fin n → Fin n := fun j => if h : j.val < n - 1 then ι ⟨j.val, h⟩ else c
  have hσL : σ L = c := by simp [σ, hLv]
  have hσs : ∀ q, σ (stdSeq n q) = ι q := by
    intro q; simp [σ, stdSeq, q.isLt]
  have hσi : Function.Injective σ := by
    intro j k h
    simp only [σ] at h
    split_ifs at h with h1 h2 h2
    · exact Fin.ext (by have := congrArg Fin.val (hι h); simpa using this)
    · exact absurd h (hc _)
    · exact absurd h.symm (hc _)
    · exact Fin.ext (by have := j.isLt; have := k.isLt; omega)
  have hσ : Function.Bijective σ := Finite.injective_iff_bijective.1 hσi
  set E := Equiv.ofBijective σ hσ with hE
  have hEσ : ∀ j, E j = σ j := fun j => rfl
  let t : Fin n → Bool := fun j => v₀ (σ j)
  let φ : (Fin n → Bool) → (Fin n → Bool) := fun x => vxor (fun j => x (σ j)) t
  let ψ : (Fin n → Bool) → (Fin n → Bool) := fun y i => xor (y (E.symm i)) (v₀ i)
  have hφψ : ∀ y, φ (ψ y) = y := by
    intro y; funext j
    simp only [φ, ψ, t, rs_vxor_apply]
    rw [show E.symm (σ j) = j from E.symm_apply_apply j]
    cases y j <;> cases v₀ (σ j) <;> rfl
  have hψφ : ∀ x, ψ (φ x) = x := by
    intro x; funext i
    obtain ⟨k, rfl⟩ := hσ.2 i
    simp only [φ, ψ, t, rs_vxor_apply]
    rw [show E.symm (σ k) = k from E.symm_apply_apply k]
    cases x (σ k) <;> cases v₀ (σ k) <;> rfl
  set S' := S.image φ with hS'
  have hmem : ∀ y, y ∈ S' ↔ ψ y ∈ S := by
    intro y; constructor
    · intro hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy; rwa [hψφ]
    · intro hy; exact Finset.mem_image.2 ⟨_, hy, hφψ y⟩
  have hpre : ∀ j k, (k ∈ seqPrefix (stdSeq n) j ↔ σ k ∈ seqPrefix ι j) := by
    intro j k; rw [rs_mem_seqPrefix, rs_mem_seqPrefix]
    constructor
    · rintro ⟨q, hq, rfl⟩; exact ⟨q, hq, (hσs q).symm⟩
    · rintro ⟨q, hq, h⟩; exact ⟨q, hq, hσi (by rw [hσs, h])⟩
  have hsuf : ∀ j k, (k ∈ seqSuffix (stdSeq n) j ↔ σ k ∈ seqSuffix ι j) := by
    intro j k; rw [rs_mem_seqSuffix, rs_mem_seqSuffix]
    constructor
    · rintro ⟨q, hq, rfl⟩; exact ⟨q, hq, (hσs q).symm⟩
    · rintro ⟨q, hq, h⟩; exact ⟨q, hq, hσi (by rw [hσs, h])⟩
  have hψK : ∀ w ∈ circuitVerts (fun _ => false) (stdSeq n), ψ w ∈ circuitVerts v₀ ι := by
    intro w hw
    simp only [circuitVerts, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hw ⊢
    rcases hw with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · refine Or.inl ⟨j, hj, ?_⟩
      funext i; obtain ⟨k, rfl⟩ := hσ.2 i
      simp only [ψ, rs_vxor_apply, rs_chi_apply]
      rw [show E.symm (σ k) = k from E.symm_apply_apply k]
      simp only [hpre j k]; cases v₀ (σ k) <;> simp
    · refine Or.inr ⟨j, hj, ?_⟩
      funext i; obtain ⟨k, rfl⟩ := hσ.2 i
      simp only [ψ, rs_vxor_apply, rs_chi_apply]
      rw [show E.symm (σ k) = k from E.symm_apply_apply k]
      simp only [hsuf j k]; cases v₀ (σ k) <;> simp
  have hψL : ∀ w, ψ (vxor w (unitVec L)) = vxor (ψ w) (unitVec c) := by
    intro w; funext i; obtain ⟨k, rfl⟩ := hσ.2 i
    simp only [ψ, rs_vxor_apply, rs_unitVec_apply]
    rw [show E.symm (σ k) = k from E.symm_apply_apply k]
    have : (k = L) ↔ (σ k = c) := ⟨fun h => h ▸ hσL, fun h => hσi (h.trans hσL.symm)⟩
    rw [decide_eq_decide.2 this]
    cases w k <;> cases v₀ (σ k) <;> cases decide (σ k = c) <;> rfl
  have hS'r : IsResistant S' := rs_iso_resistant ⟨E.symm, t, rfl⟩ hS
  have hnp' : ¬ IsPolar S' := by
    rintro (⟨a, ha, b, hb, hab⟩ | ⟨i, hi⟩)
    · apply hnp; left
      refine ⟨_, (hmem a).1 ha, _, (hmem b).1 hb, fun k h => hab (E.symm k) ?_⟩
      simp only [ψ] at h; revert h; cases a (E.symm k) <;> cases b (E.symm k) <;> simp
    · apply hnp; right
      refine ⟨σ i, fun x hx y hy => ?_⟩
      have := hi (φ x) (Finset.mem_image.2 ⟨x, hx, rfl⟩) (φ y) (Finset.mem_image.2 ⟨y, hy, rfl⟩)
      simp only [φ, rs_vxor_apply] at this
      revert this; cases x (σ i) <;> cases y (σ i) <;> simp
  have hKinf' : ∀ w ∈ circuitVerts (fun _ => false) (stdSeq n), w ∉ S' := fun w hw h =>
    hKinf _ (hψK w hw) ((hmem w).1 h)
  have hKlift' : ∀ w ∈ circuitVerts (fun _ => false) (stdSeq n), vxor w (unitVec L) ∈ S' :=
    fun w hw => (hmem _).2 (by rw [hψL]; exact hKlift _ (hψK w hw))
  rcases std55 hn S' hS'r hnp' hKinf' hKlift' with ⟨k, h1, h2, h3⟩ | h
  · exact Or.inl ⟨k, h1, h2, hasRestriction_pull S σ hσ t _ h3⟩
  · exact Or.inr (hasRestriction_pull S σ hσ t _ h)

end tr55
end ResistantSets.Common


namespace ResistantSets.Common
open ResistantSets

theorem rs_cmpl_eq_vxor {n : ℕ} (x : Fin n → Bool) : cmpl x = vxor x (fun _ => true) := by
  funext j; simp

/-- Without antipodal points, the antipode of a straight feasible path is a straight infeasible path. -/
theorem rs_isip_cmpl {n ℓ : ℕ} (S : Finset (Fin n → Bool)) (hanti : ¬ HasAntipodal S)
    (c : Fin n → Bool) (κ : Fin ℓ → Fin n) (hκ : Function.Injective κ)
    (h : ∀ k ≤ ℓ, pathVertex c κ k ∈ S) : IsStraightInfeasiblePath S (cmpl c) κ := by
  refine ⟨hκ, fun k hk hin => hanti ⟨_, h k hk, _, hin, fun i => ?_⟩⟩
  rw [rs_cmpl_eq_vxor, rs_pathVertex_vxor]; simp

/-- A longest straight infeasible path exists once `S` has an infeasible point. -/
theorem rs_exists_longest_path {n : ℕ} (S : Finset (Fin n → Bool)) (hne : ∃ a, a ∉ S) :
    ∃ (m : ℕ) (a : Fin n → Bool) (ι : Fin m → Fin n), IsStraightInfeasiblePath S a ι ∧
      ∀ (a' : Fin n → Bool) (ι' : Fin (m + 1) → Fin n), ¬ IsStraightInfeasiblePath S a' ι' := by
  classical
  let L : ℕ → Prop := fun ℓ => ∃ (a : Fin n → Bool) (ι : Fin ℓ → Fin n),
    IsStraightInfeasiblePath S a ι
  have hbound : ∀ ℓ, L ℓ → ℓ ≤ n := by
    rintro ℓ ⟨a, ι, hP⟩
    simpa using Fintype.card_le_of_injective ι hP.1
  have h0 : L 0 := by
    obtain ⟨a, ha⟩ := hne
    refine ⟨a, fun q => q.elim0, fun q => q.elim0, fun k hk => ?_⟩
    obtain rfl : k = 0 := by omega
    rw [rs_pathVertex_zero]; exact ha
  have hspec : L (Nat.findGreatest L n) := Nat.findGreatest_spec (Nat.zero_le n) h0
  obtain ⟨a, ι, hP⟩ := hspec
  refine ⟨_, a, ι, hP, fun a' ι' hP' => ?_⟩
  have h1 : L (Nat.findGreatest L n + 1) := ⟨a', ι', hP'⟩
  have := Nat.le_findGreatest (hbound _ h1) h1
  omega


theorem prop61 {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n → Bool)) (hS : IsResistant S)
    (hanti : ¬ HasAntipodal S)
    (hpath : ∀ (ℓ : ℕ) (a : Fin n → Bool) (ι : Fin ℓ → Fin n),
      IsStraightInfeasiblePath S a ι → ℓ ≤ n - 2) :
    HasRestriction S (Rk1 1) := by
  classical
  have hne : ∃ a, a ∉ S := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hanti ⟨fun _ => false, h _, fun _ => true, h _, fun i => by simp⟩
  obtain ⟨m, a, ι, hP, hmax⟩ := rs_exists_longest_path S hne
  have hm : m ≤ n - 2 := hpath m a ι hP
  -- maximality: both ends lift feasibly in every unused direction
  have hfront : ∀ j, (∀ q, ι q ≠ j) → vxor a (unitVec j) ∈ S := fun j hj => by
    by_contra h; exact hmax _ _ (rs_isip_cons S a ι hP j hj h)
  have hback : ∀ j, (∀ q, ι q ≠ j) → vxor (pathVertex a ι m) (unitVec j) ∈ S := fun j hj => by
    by_contra h; exact hmax _ _ (rs_isip_snoc S a ι hP j hj h)
  have hprop : ∀ j, (∀ q, ι q ≠ j) → ∀ k ≤ m, vxor (pathVertex a ι k) (unitVec j) ∈ S :=
    fun j hj => rs_path_propagation S hS a ι hP j hj (hfront j hj) (hback j hj)
  -- a△e_{j1}△e_{j2} feasible would start a feasible straight path of length m + 1
  have hpair : ∀ j1 j2, (∀ q, ι q ≠ j1) → (∀ q, ι q ≠ j2) →
      vxor (vxor a (unitVec j1)) (unitVec j2) ∉ S := by
    intro j1 j2 h1 h2 hin
    refine hmax _ _ (rs_isip_cmpl S hanti (vxor (vxor a (unitVec j1)) (unitVec j2))
      (Fin.cons j2 ι) (Fin.cons_injective_iff.2 ⟨by rintro ⟨q, hq⟩; exact h2 q hq, hP.1⟩) ?_)
    intro k hk
    cases k with
    | zero => rw [rs_pathVertex_zero]; exact hin
    | succ k =>
      rw [rs_pathVertex_cons _ _ _ h2, rs_pathVertex_vxor, rs_vxor_vxor_cancel,
        rs_pathVertex_vxor]
      exact hprop j1 h1 k (by omega)
  -- the unused directions
  let U : Finset (Fin n) := Finset.univ.filter fun j => ∀ q, ι q ≠ j
  have hU : ∀ j ∈ U, ∀ q, ι q ≠ j := fun j hj => (Finset.mem_filter.1 hj).2
  have hcard : U.card + m = n := by
    have h1 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (fun j => ∀ q, ι q ≠ j)
    have h2 : (Finset.univ.filter fun j : Fin n => ¬ ∀ q, ι q ≠ j) = Finset.univ.image ι := by
      ext j; simp
    rw [h2, Finset.card_image_of_injective _ hP.1] at h1
    simpa using h1
  rcases Nat.lt_or_ge 2 U.card with h3 | h2
  · obtain ⟨j1, hj1, j2, hj2, j3, hj3, h12, h13, h23⟩ := Finset.two_lt_card.1 h3
    have hpt : ∀ x : Fin n → Bool, ∀ u v w : Fin n → Bool,
        vxor (vxor x (vxor (vxor u v) w)) u = vxor (vxor x v) w := by
      intro x u v w; funext i; simp only [rs_vxor_apply]
      cases x i <;> cases u i <;> cases v i <;> cases w i <;> rfl
    have h0 : a ∉ S := by simpa [rs_pathVertex_zero] using hP.2 0 (by omega)
    -- the triple flip is feasible, by the local fragile lemma at x := a△e1△e2△e3
    have htriple : vxor a (vxor (vxor (unitVec j1) (unitVec j2)) (unitVec j3)) ∈ S := by
      by_contra hx
      refine rs_local_fragile S hS _ j1 j2 j3 h12 h23 h13 hx ?_ ?_ ?_ ?_ ?_
      · rw [hpt]; exact hpair _ _ (hU _ hj2) (hU _ hj3)
      · have : vxor (vxor a (vxor (vxor (unitVec j1) (unitVec j2)) (unitVec j3))) (unitVec j2) =
            vxor (vxor a (unitVec j1)) (unitVec j3) := by
          funext i; simp only [rs_vxor_apply]
          cases a i <;> cases unitVec j1 i <;> cases unitVec j2 i <;> cases unitVec j3 i <;> rfl
        rw [this]; exact hpair _ _ (hU _ hj1) (hU _ hj3)
      · have : vxor (vxor a (vxor (vxor (unitVec j1) (unitVec j2)) (unitVec j3))) (unitVec j3) =
            vxor (vxor a (unitVec j1)) (unitVec j2) := by
          funext i; simp only [rs_vxor_apply]
          cases a i <;> cases unitVec j1 i <;> cases unitVec j2 i <;> cases unitVec j3 i <;> rfl
        rw [this]; exact hpair _ _ (hU _ hj1) (hU _ hj2)
      · have : vxor (vxor a (vxor (vxor (unitVec j1) (unitVec j2)) (unitVec j3)))
            (vxor (unitVec j1) (unitVec j2)) = vxor a (unitVec j3) := by
          funext i; simp only [rs_vxor_apply]
          cases a i <;> cases unitVec j1 i <;> cases unitVec j2 i <;> cases unitVec j3 i <;> rfl
        rw [this]; exact hfront _ (hU _ hj3)
      · have : vxor (vxor a (vxor (vxor (unitVec j1) (unitVec j2)) (unitVec j3)))
            (vxor (unitVec j2) (unitVec j3)) = vxor a (unitVec j1) := by
          funext i; simp only [rs_vxor_apply]
          cases a i <;> cases unitVec j1 i <;> cases unitVec j2 i <;> cases unitVec j3 i <;> rfl
        rw [this]; exact hfront _ (hU _ hj1)
    -- the 3-face table
    let J : Fin 3 → Fin n := ![j1, j2, j3]
    have hJ : Function.Injective J := by
      intro p q hpq
      fin_cases p <;> fin_cases q <;> simp [J] at hpq ⊢ <;> simp_all [eq_comm]
    have hz : ∀ x : Fin n → Bool, vxor (fun _ => false) x = x := fun x => by funext i; simp
    have hface : ∀ b0 b1 b2 : Bool, facePt a J ![b0, b1, b2] = vxor a (vxor (vxor
        (if b0 then unitVec j1 else fun _ => false) (if b1 then unitVec j2 else fun _ => false))
        (if b2 then unitVec j3 else fun _ => false)) := by
      intro b0 b1 b2
      funext i
      simp only [facePt, rs_vxor_apply, Fin.exists_fin_succ, J]
      by_cases i1 : i = j1
      · subst i1; cases b0 <;> cases b1 <;> cases b2 <;> simp [h12, h13, Ne.symm h12, Ne.symm h13]
      · by_cases i2 : i = j2
        · subst i2; cases b0 <;> cases b1 <;> cases b2 <;> simp [h23, Ne.symm h23, h12, Ne.symm h12, i1, Ne.symm i1]
        · by_cases i3 : i = j3
          · subst i3; cases b0 <;> cases b1 <;> cases b2 <;> simp [h13, h23, Ne.symm h13, Ne.symm h23, i1, i2, Ne.symm i1, Ne.symm i2]
          · cases b0 <;> cases b1 <;> cases b2 <;>
              simp [Ne.symm i1, Ne.symm i2, Ne.symm i3, i1, i2, i3]
    refine rs_hasRestriction_R11 S ⟨J, hJ⟩ a fun d => ?_
    obtain ⟨b0, b1, b2, rfl⟩ : ∃ b0 b1 b2, d = ![b0, b1, b2] :=
      ⟨d 0, d 1, d 2, by funext k; fin_cases k <;> rfl⟩
    change facePt a J _ ∈ S ↔ xor (xor b0 b1) b2 = true
    rw [hface]
    cases b0 <;> cases b1 <;> cases b2 <;>
      simp only [if_true, if_false, Bool.false_eq_true, rs_vxor_zero, hz, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Bool.xor_false, Bool.false_xor,
        Bool.xor_true, Bool.not_true, Bool.not_false, iff_true, iff_false]
    · exact h0
    · exact hfront _ (hU _ hj3)
    · exact hfront _ (hU _ hj2)
    · rw [← rs_vxor_assoc]; exact hpair _ _ (hU _ hj2) (hU _ hj3)
    · exact hfront _ (hU _ hj1)
    · rw [← rs_vxor_assoc]; exact hpair _ _ (hU _ hj1) (hU _ hj3)
    · rw [← rs_vxor_assoc]; exact hpair _ _ (hU _ hj1) (hU _ hj2)
    · exact htriple
  · -- exactly two unused directions: their lifts at the two ends are antipodal
    have hU2 : U.card = 2 := by omega
    obtain ⟨j1, j2, h12, hUe⟩ := Finset.card_eq_two.1 hU2
    have hj1 : j1 ∈ U := by rw [hUe]; simp
    have hj2 : j2 ∈ U := by rw [hUe]; simp
    exfalso
    refine hanti ⟨_, hfront j1 (hU _ hj1), _, hback j2 (hU _ hj2), fun i => ?_⟩
    have hpre : i ∈ seqPrefix ι m ↔ ∃ q, ι q = i := by
      rw [rs_mem_seqPrefix]; exact ⟨fun ⟨q, _, h⟩ => ⟨q, h⟩, fun ⟨q, h⟩ => ⟨q, q.isLt, h⟩⟩
    simp only [pathVertex, rs_vxor_apply, rs_chi_apply, rs_unitVec_apply, hpre]
    by_cases hi : ∃ q, ι q = i
    · obtain ⟨q, rfl⟩ := hi
      have n1 := hU _ hj1 q; have n2 := hU _ hj2 q
      simp [n1, n2]
    · have hiU : i ∈ U := Finset.mem_filter.2 ⟨Finset.mem_univ _, fun q hq => hi ⟨q, hq⟩⟩
      rw [hUe] at hiU
      simp only [Finset.mem_insert, Finset.mem_singleton] at hiU
      rcases hiU with rfl | rfl
      · simp [hi, h12]
      · simp [hi, Ne.symm h12]


end ResistantSets.Common

open ResistantSets ResistantSets.Common in
theorem ResistantSets.Common.rs_thm62 {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n → Bool)) (hS : IsResistant S)
    (hnp : ¬ IsPolar S)
    (hpath : ∀ (ℓ : ℕ) (a : Fin n → Bool) (ι : Fin ℓ → Fin n),
      IsStraightInfeasiblePath S a ι → ℓ ≤ n - 1) :
    (∃ k : ℕ, 1 ≤ k ∧ HasRestriction S (Rk1 k)) ∨ HasRestriction S R5 := by
  classical
  have hanti : ¬ HasAntipodal S := fun h => hnp (Or.inl h)
  have hcm : ∀ x, x ∈ S → cmpl x ∉ S := fun x hx h =>
    hanti ⟨x, hx, cmpl x, h, fun i => by simp⟩
  by_cases hlong : ∃ (a : Fin n → Bool) (ι : Fin (n - 1) → Fin n), IsStraightInfeasiblePath S a ι
  swap
  · refine Or.inl ⟨1, le_rfl, prop61 hn S hS hanti (fun ℓ a ι hP => ?_)⟩
    have := hpath ℓ a ι hP
    by_contra h
    obtain rfl : ℓ = n - 1 := by omega
    exact hlong ⟨a, ι, hP⟩
  obtain ⟨a, ι, hP⟩ := hlong
  obtain ⟨c, hc⟩ : ∃ c, ∀ q, ι q ≠ c := by
    by_contra h
    push Not at h
    have := Fintype.card_le_of_surjective ι h
    simp at this; omega
  have hsurj : ∀ i, i ≠ c → ∃ q, ι q = i := by
    have hsub : Finset.univ.image ι ⊆ Finset.univ.erase c := by
      intro i hi; obtain ⟨q, _, rfl⟩ := Finset.mem_image.1 hi; simp [hc q]
    have heq := Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_image_of_injective _ hP.1, Finset.card_erase_of_mem (Finset.mem_univ _)]
      simp)
    intro i hi
    have : i ∈ Finset.univ.image ι := by rw [heq]; simp [hi]
    simpa using this
  have hext : ∀ f g : Fin n → Bool, f c = g c → (∀ q, f (ι q) = g (ι q)) → f = g := by
    intro f g h1 h2; funext i
    by_cases hi : i = c
    · rw [hi]; exact h1
    · obtain ⟨q, rfl⟩ := hsurj i hi; exact h2 q
  have hpv : ∀ (a' : Fin n → Bool) j q,
      vxor a' (chi (seqPrefix ι j)) (ι q) = xor (a' (ι q)) (decide (q.val < j)) := by
    intro a' j q; simp [rs_mem_seqPrefix, hP.1.eq_iff]
  have hpc : ∀ (a' : Fin n → Bool) j, vxor a' (chi (seqPrefix ι j)) c = a' c := by
    intro a' j; simp [rs_mem_seqPrefix, hc]
  have hsv : ∀ j q,
      vxor a (chi (seqSuffix ι j)) (ι q) = xor (a (ι q)) (decide (j ≤ q.val)) := by
    intro j q; simp [rs_mem_seqSuffix, hP.1.eq_iff]
  have hsc : ∀ j, vxor a (chi (seqSuffix ι j)) c = a c := by
    intro j; simp [rs_mem_seqSuffix, hc]
  set b := pathVertex a ι (n - 1) with hb
  have hQ : ∀ j, pathVertex b ι j = vxor a (chi (seqSuffix ι j)) := by
    intro j
    refine hext _ _ (by rw [pathVertex, hpc, hsc, hb, pathVertex, hpc]) (fun q => ?_)
    rw [pathVertex, hpv, hsv, hb, pathVertex, hpv, decide_eq_true (show q.val < n - 1 from q.isLt)]
    by_cases h : q.val < j
    · rw [decide_eq_true h, decide_eq_false (by omega)]; cases a (ι q) <;> rfl
    · rw [decide_eq_false h, decide_eq_true (by omega)]; cases a (ι q) <;> rfl
  have hQ2 : ∀ j, cmpl (vxor (pathVertex a ι j) (unitVec c)) = vxor a (chi (seqSuffix ι j)) := by
    intro j
    refine hext _ _ ?_ (fun q => ?_)
    · rw [hsc, rs_cmpl_apply, rs_vxor_apply, pathVertex, hpc]; simp
    · rw [hsv, rs_cmpl_apply, rs_vxor_apply, pathVertex, hpv]
      simp only [rs_unitVec_apply, hc q, decide_false, Bool.xor_false]
      by_cases h : q.val < j
      · rw [decide_eq_true h, decide_eq_false (by omega)]; cases a (ι q) <;> rfl
      · rw [decide_eq_false h, decide_eq_true (by omega)]; cases a (ι q) <;> rfl
  have hfront : vxor a (unitVec c) ∈ S := by
    by_contra h; have := hpath _ _ _ (rs_isip_cons S a ι hP c hc h); omega
  have hback : vxor b (unitVec c) ∈ S := by
    by_contra h; have := hpath _ _ _ (rs_isip_snoc S a ι hP c hc h); omega
  have hprop := rs_path_propagation S hS a ι hP c hc hfront hback
  have hQP : IsStraightInfeasiblePath S b ι :=
    ⟨hP.1, fun j hj => by rw [hQ, ← hQ2]; exact hcm _ (hprop j hj)⟩
  have hsufa : vxor a (chi (seqSuffix ι (n - 1))) = a := by
    funext i; simp only [rs_vxor_apply, rs_chi_apply, rs_mem_seqSuffix]
    rw [decide_eq_false (by rintro ⟨q, hq, _⟩; have := q.isLt; omega)]; simp
  have hpropQ := rs_path_propagation S hS b ι hQP c hc (by simpa [rs_pathVertex_zero] using hback)
    (by rw [hQ, hsufa]; exact hfront)
  have hKinf : ∀ w ∈ circuitVerts a ι, w ∉ S := by
    intro w hw
    simp only [circuitVerts, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hw
    rcases hw with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · exact hP.2 j (by omega)
    · rw [← hQ2]; exact hcm _ (hprop j (by omega))
  have hKlift : ∀ w ∈ circuitVerts a ι, vxor w (unitVec c) ∈ S := by
    intro w hw
    simp only [circuitVerts, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hw
    rcases hw with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · exact hprop j (by omega)
    · rw [← hQ]; exact hpropQ j (by omega)
  rcases Nat.lt_or_ge n 4 with h3 | h4
  · -- n = 3: the circuit is the whole plane `x_c = a_c`, so `S` is polar
    exfalso
    have hn3 : n = 3 := by omega
    have q0 : (0 : ℕ) < n - 1 := by omega
    have q1 : (1 : ℕ) < n - 1 := by omega
    have hq : ∀ q : Fin (n - 1), q = ⟨0, q0⟩ ∨ q = ⟨1, q1⟩ := by
      intro q; have := q.isLt
      rcases (show q.val = 0 ∨ q.val = 1 by omega) with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    have hpre : ∀ j, j ≤ n - 1 → vxor a (chi (seqPrefix ι j)) ∈ circuitVerts a ι := fun j hj =>
      Finset.mem_union_left _ (Finset.mem_image.2 ⟨j, Finset.mem_range.2 (by omega), rfl⟩)
    have hsuf : ∀ j, j ≤ n - 1 → vxor a (chi (seqSuffix ι j)) ∈ circuitVerts a ι := fun j hj =>
      Finset.mem_union_right _ (Finset.mem_image.2 ⟨j, Finset.mem_range.2 (by omega), rfl⟩)
    have hplane : ∀ y : Fin n → Bool, y c = a c → y ∈ circuitVerts a ι := by
      intro y hy
      cases h0 : xor (y (ι ⟨0, q0⟩)) (a (ι ⟨0, q0⟩)) <;>
        cases h1 : xor (y (ι ⟨1, q1⟩)) (a (ι ⟨1, q1⟩))
      · convert hpre 0 (by omega) using 1
        refine hext _ _ (by rw [hpc]; exact hy) (fun q => ?_)
        rw [hpv]
        rcases hq q with rfl | rfl <;> simp <;> [revert h0; revert h1] <;>
          cases y (ι _) <;> cases a (ι _) <;> simp
      · convert hsuf 1 (by omega) using 1
        refine hext _ _ (by rw [hsc]; exact hy) (fun q => ?_)
        rw [hsv]
        rcases hq q with rfl | rfl <;> simp <;> [revert h0; revert h1] <;>
          cases y (ι _) <;> cases a (ι _) <;> simp
      · convert hpre 1 (by omega) using 1
        refine hext _ _ (by rw [hpc]; exact hy) (fun q => ?_)
        rw [hpv]
        rcases hq q with rfl | rfl <;> simp <;> [revert h0; revert h1] <;>
          cases y (ι _) <;> cases a (ι _) <;> simp
      · convert hpre 2 (by omega) using 1
        refine hext _ _ (by rw [hpc]; exact hy) (fun q => ?_)
        rw [hpv]
        rcases hq q with rfl | rfl <;> simp <;> [revert h0; revert h1] <;>
          cases y (ι _) <;> cases a (ι _) <;> simp
    apply hnp; right
    refine ⟨c, fun x hx y hy => ?_⟩
    have ex : x c ≠ a c := fun h => hKinf x (hplane x h) hx
    have ey : y c ≠ a c := fun h => hKinf y (hplane y h) hy
    revert ex ey; cases x c <;> cases y c <;> cases a c <;> simp
  rcases gen55 h4 S hS hnp a ι hP.1 c hc hKinf hKlift with ⟨k, h1, _, h3⟩ | h
  · exact Or.inl ⟨k, h1, h3⟩
  · exact Or.inr h


namespace ResistantSets.HD
open ResistantSets

@[simp] theorem rs_cmpl_apply {n : ℕ} (x : Fin n → Bool) (j : Fin n) : cmpl x j = !x j := rfl

/-- Membership in `S₁ ∗ {0}`. -/
theorem rs_mem_reflProd_zero {m : ℕ} (S₁ : Finset (Fin m → Bool)) (z : Fin (m + 1) → Bool) :
    z ∈ reflProd (n₂ := 1) S₁ {fun _ => false} ↔ (Fin.init z ∈ S₁ ↔ z (Fin.last m) = false) := by
  unfold reflProd
  have hl : (fun j : Fin 1 => z (Fin.natAdd m j)) ∈ ({fun _ => false} : Finset (Fin 1 → Bool)) ↔
      z (Fin.last m) = false := by
    rw [Finset.mem_singleton]
    constructor
    · intro h; exact congrFun h 0
    · intro h; funext j; rw [Subsingleton.elim j 0]; exact h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hl]
  change ((Fin.init z ∈ S₁ ∧ _) ∨ (Fin.init z ∉ S₁ ∧ ¬ _)) ↔ _
  tauto

theorem rs_snoc_mem_reflProd_zero {m : ℕ} (S₁ : Finset (Fin m → Bool)) (x : Fin m → Bool)
    (b : Bool) :
    (Fin.snoc x b : Fin (m + 1) → Bool) ∈ reflProd (n₂ := 1) S₁ {fun _ => false} ↔
      (x ∈ S₁ ↔ b = false) := by
  rw [rs_mem_reflProd_zero, Fin.init_snoc, Fin.snoc_last]

/-- `S₁ ∗ {0}` has `2ᵐ` points: each `x` has exactly one last bit (first proved in
Rk1_R5_halfDense_strictlyNonPolar). -/
theorem rs_card_reflProd_zero {m : ℕ} (S₁ : Finset (Fin m → Bool)) :
    (reflProd (n₂ := 1) S₁ {fun _ => false}).card = 2 ^ m := by
  have h : (reflProd (n₂ := 1) S₁ {fun _ => false}).card =
      (Finset.univ : Finset (Fin m → Bool)).card := by
    refine Finset.card_bij' (fun z _ => Fin.init z)
      (fun x _ => (Fin.snoc x (decide (x ∉ S₁)) : Fin (m + 1) → Bool)) ?_ ?_ ?_ ?_
    · intros; exact Finset.mem_univ _
    · intro x _
      rw [rs_snoc_mem_reflProd_zero]
      by_cases hx : x ∈ S₁ <;> simp [hx]
    · intro z hz
      rw [rs_mem_reflProd_zero] at hz
      conv_rhs => rw [← Fin.snoc_init_self z]
      congr 1
      by_cases hx : Fin.init z ∈ S₁
      · simp [hx, hz.1 hx]
      · have : z (Fin.last m) = true := by
          cases h : z (Fin.last m)
          · exact absurd (hz.2 h) hx
          · rfl
        simp [hx, this]
    · intro x _; exact Fin.init_snoc _ _
  rw [h, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

theorem rs_halfDense_reflProd_zero {m : ℕ} (S₁ : Finset (Fin m → Bool)) :
    IsHalfDense (reflProd (n₂ := 1) S₁ {fun _ => false}) := by
  unfold IsHalfDense
  rw [rs_card_reflProd_zero, pow_succ]; ring

/-- `S₁ ∗ {0}` is non-polar when `S₁` is closed under complement and contains `0`, `1` and
misses some point (first proved in Rk1_R5_halfDense_strictlyNonPolar). -/
theorem rs_reflProd_zero_nonpolar {m : ℕ} (S₁ : Finset (Fin m → Bool))
    (hc : ∀ x, cmpl x ∈ S₁ ↔ x ∈ S₁) (h0 : (fun _ => false) ∈ S₁) (h1 : (fun _ => true) ∈ S₁)
    (hx : ∃ x, x ∉ S₁) : ¬ IsPolar (reflProd (n₂ := 1) S₁ {fun _ => false}) := by
  rintro (⟨a, ha, b, hb, hab⟩ | ⟨i, hi⟩)
  · rw [rs_mem_reflProd_zero] at ha hb
    have hinit : Fin.init b = cmpl (Fin.init a) := by
      funext j; have := hab j.castSucc
      simp only [Fin.init, rs_cmpl_apply]
      cases h : a j.castSucc <;> cases h' : b j.castSucc <;> simp_all
    have hl : b (Fin.last m) = !a (Fin.last m) := by
      have := hab (Fin.last m)
      cases h : a (Fin.last m) <;> cases h' : b (Fin.last m) <;> simp_all
    rw [hinit, hc, hl] at hb
    cases h : a (Fin.last m) <;> simp_all
  · obtain ⟨x, hx⟩ := hx
    induction i using Fin.lastCases with
    | last =>
      have := hi (Fin.snoc (fun _ => false) false)
        ((rs_snoc_mem_reflProd_zero S₁ (fun _ => false) false).2 (by simp [h0]))
        (Fin.snoc x true) ((rs_snoc_mem_reflProd_zero S₁ x true).2 (by simp [hx]))
      rw [Fin.snoc_last, Fin.snoc_last] at this
      exact Bool.false_ne_true this
    | cast i =>
      have := hi (Fin.snoc (fun _ => false) false)
        ((rs_snoc_mem_reflProd_zero S₁ (fun _ => false) false).2 (by simp [h0]))
        (Fin.snoc (fun _ => true) false)
        ((rs_snoc_mem_reflProd_zero S₁ (fun _ => true) false).2 (by simp [h1]))
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at this
      exact Bool.false_ne_true this

/-- Polarity of a restriction, read off on `S`: the kept coordinates are `K`, the fixed ones
take the values of `a` (first proved in Rk1_R5_halfDense_strictlyNonPolar). -/
def PolarAt {n : ℕ} (S : Finset (Fin n → Bool)) (K a : Fin n → Bool) : Prop :=
  (∃ x ∈ S, ∃ y ∈ S, (∀ j, K j = false → x j = a j ∧ y j = a j) ∧ ∀ j, K j = true → x j ≠ y j) ∨
  ∃ c, K c = true ∧ ∀ x ∈ S, ∀ y ∈ S, (∀ j, K j = false → x j = a j ∧ y j = a j) → x c = y c

theorem rs_polar_restrict_of {n m : ℕ} (S : Finset (Fin n → Bool)) (ι : Fin m ↪ Fin n)
    (a : Fin n → Bool) (h : PolarAt S (fun j => decide (∃ k, ι k = j)) a) :
    IsPolar (restrict S ι a) := by
  have hoff : ∀ j, (∀ k, ι k ≠ j) ↔ decide (∃ k, ι k = j) = false := by
    intro j; simp
  rcases h with ⟨x, hx, y, hy, hag, hxy⟩ | ⟨c, hc, hall⟩
  · left
    refine ⟨fun k => x (ι k), ?_, fun k => y (ι k), ?_, fun k => hxy (ι k) (by simp)⟩
    · simp only [restrict, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨x, hx, fun _ => rfl, fun j hj => (hag j ((hoff j).1 hj)).1⟩
    · simp only [restrict, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨y, hy, fun _ => rfl, fun j hj => (hag j ((hoff j).1 hj)).2⟩
  · right
    obtain ⟨k0, rfl⟩ : ∃ k, ι k = c := by simpa using hc
    refine ⟨k0, fun p hp q hq => ?_⟩
    simp only [restrict, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    obtain ⟨x, hx, hxp, hxa⟩ := hp
    obtain ⟨y, hy, hyq, hya⟩ := hq
    rw [← hxp, ← hyq]
    exact hall x hx y hy fun j hj => ⟨hxa j ((hoff j).2 hj), hya j ((hoff j).2 hj)⟩

/-- If two kept points of `S` that differ at `c₀` differ at every kept coordinate, the
restriction is polar. -/
theorem rs_polarAt_of_split {n : ℕ} (S : Finset (Fin n → Bool)) (K a : Fin n → Bool) (c₀ : Fin n)
    (hc₀ : K c₀ = true)
    (h : ∀ x ∈ S, ∀ y ∈ S, (∀ j, K j = false → x j = a j ∧ y j = a j) → x c₀ ≠ y c₀ →
      ∀ j, K j = true → x j ≠ y j) : PolarAt S K a := by
  by_cases hall : ∀ x ∈ S, ∀ y ∈ S, (∀ j, K j = false → x j = a j ∧ y j = a j) → x c₀ = y c₀
  · exact Or.inr ⟨c₀, hc₀, hall⟩
  · push_neg at hall
    obtain ⟨x, hx, y, hy, hag, hne⟩ := hall
    exact Or.inl ⟨x, hx, y, hy, hag, h x hx y hy hag hne⟩

/-! ### `R_{k,1}` -/

theorem rs_mem_Rk1 (k : ℕ) (z : Fin (k + 2) → Bool) :
    z ∈ Rk1 k ↔ ((∀ i j : Fin (k + 2), i ≠ Fin.last (k + 1) → j ≠ Fin.last (k + 1) → z i = z j) ↔
      z (Fin.last (k + 1)) = false) := by
  unfold Rk1
  rw [rs_mem_reflProd_zero (m := k + 1)]
  apply iff_congr _ Iff.rfl
  have h0 : (0 : Fin (k + 2)) ≠ Fin.last (k + 1) := by
    intro h; have := congrArg Fin.val h; simp at this
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h) i j hi hj
    all_goals
      obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.2 hi
      obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.2 hj
      have h1 := congrFun h i'; have h2 := congrFun h j'
      simp only [Fin.init] at h1 h2
      rw [h1, h2]
  · intro h
    have key : ∀ i : Fin (k + 1), Fin.init z i = z 0 := fun i =>
      h _ _ (Fin.castSucc_lt_last i).ne h0
    cases hz : z 0
    · left; funext i; rw [key, hz]
    · right; funext i; rw [key, hz]

theorem rs_Rk1_polarAt (k : ℕ) (hk : 1 ≤ k) (K a : Fin (k + 2) → Bool)
    (hKf : ∃ j, K j = false) (hKt : ∃ j, K j = true) : PolarAt (Rk1 k) K a := by
  set L := Fin.last (k + 1) with hLdef
  by_cases hKL : K L = false
  · obtain ⟨c₀, hc₀⟩ := hKt
    have hc₀L : c₀ ≠ L := by rintro rfl; simp [hKL] at hc₀
    by_cases haL : a L = false
    · refine rs_polarAt_of_split _ K a c₀ hc₀ fun x hx y hy hag hne j hj => ?_
      have hjL : j ≠ L := by rintro rfl; simp [hKL] at hj
      rw [rs_mem_Rk1] at hx hy
      have hxc := hx.2 ((hag L hKL).1.trans haL)
      have hyc := hy.2 ((hag L hKL).2.trans haL)
      rw [hxc _ _ hjL hc₀L, hyc _ _ hjL hc₀L]; exact hne
    · have haL' : a L = true := by simpa using haL
      by_cases hc₁ : ∃ c₁, K c₁ = true ∧ c₁ ≠ c₀
      · obtain ⟨c₁, hc₁, hc₁₀⟩ := hc₁
        have hc₁L : c₁ ≠ L := by rintro rfl; simp [hKL] at hc₁
        left
        refine ⟨fun j => if K j = true then decide (j = c₀) else a j, ?_,
          fun j => if K j = true then !decide (j = c₀) else a j, ?_, ?_, ?_⟩
        · rw [rs_mem_Rk1, ← hLdef]
          simp only [hKL, haL', Bool.false_eq_true, Bool.true_eq_false, if_false, iff_false, not_forall]
          exact ⟨c₀, c₁, hc₀L, hc₁L, by simp [hc₀, hc₁, hc₁₀]⟩
        · rw [rs_mem_Rk1, ← hLdef]
          simp only [hKL, haL', Bool.false_eq_true, Bool.true_eq_false, if_false, iff_false, not_forall]
          exact ⟨c₀, c₁, hc₀L, hc₁L, by simp [hc₀, hc₁, hc₁₀]⟩
        · intro j hj; simp [hj]
        · intro j hj; simp [hj]
      · push_neg at hc₁
        exact rs_polarAt_of_split _ K a c₀ hc₀ fun x _ y _ _ hne j hj => by
          rw [hc₁ j hj]; exact hne
  · have hKL' : K L = true := by simpa using hKL
    obtain ⟨j₀, hj₀⟩ := hKf
    have hj₀L : j₀ ≠ L := by rintro rfl; simp [hKL'] at hj₀
    -- a kept point with last bit `0` is constant off `L`, so equal to `a j₀` there
    have hlow : ∀ x ∈ Rk1 k, (∀ j, K j = false → x j = a j) → x L = false →
        ∀ j, j ≠ L → x j = a j₀ := by
      intro x hx hag hxL j hj
      rw [rs_mem_Rk1] at hx
      rw [hx.2 hxL j j₀ hj hj₀L, hag j₀ hj₀]
    by_cases hconst : (∃ c₁, K c₁ = true ∧ c₁ ≠ L) ∧ ∀ j, K j = false → a j = a j₀
    · obtain ⟨⟨c₁, hc₁, hc₁L⟩, hac⟩ := hconst
      left
      refine ⟨fun j => if j = L then false else a j₀, ?_,
        fun j => if K j = true then (if j = L then true else !a j₀) else a j, ?_, ?_, ?_⟩
      · rw [rs_mem_Rk1, ← hLdef]
        simp only [if_true, iff_true]
        intro i j hi hj; simp [hi, hj]
      · rw [rs_mem_Rk1, ← hLdef]
        simp only [hKL', if_true, Bool.true_eq_false, iff_false, not_forall]
        exact ⟨j₀, c₁, hj₀L, hc₁L, by simp [hj₀, hc₁, hc₁L]⟩
      · intro j hj
        have hjL : j ≠ L := by rintro rfl; simp [hKL'] at hj
        simp [hj, hjL, hac j hj]
      · intro j hj
        by_cases hjL : j = L <;> simp [hj, hjL, hKL']
    · by_cases hsing : ∃ c₁, K c₁ = true ∧ c₁ ≠ L
      · have hj₁ : ∃ j₁, K j₁ = false ∧ a j₁ ≠ a j₀ := by
          by_contra hno; push_neg at hno; exact hconst ⟨hsing, hno⟩
        obtain ⟨j₁, hj₁, haj₁⟩ := hj₁
        have hj₁L : j₁ ≠ L := by rintro rfl; simp [hKL'] at hj₁
        right
        refine ⟨L, hKL', fun x hx y hy hag => ?_⟩
        have top : ∀ x ∈ Rk1 k, (∀ j, K j = false → x j = a j) → x L = true := by
          intro x hx hxa
          by_contra hxL
          have := hlow x hx hxa (by simpa using hxL) j₁ hj₁L
          rw [hxa j₁ hj₁] at this; exact haj₁ this
        rw [top x hx fun j hj => (hag j hj).1, top y hy fun j hj => (hag j hj).2]
      · push_neg at hsing
        exact rs_polarAt_of_split _ K a L hKL' fun x _ y _ _ hne j hj => by
          rw [hsing j hj]; exact hne

/-! ### `R₅` -/

def rs_rfourB (y : Fin 4 → Bool) : Bool :=
  let c0 := y 0 != y 1; let c1 := y 1 != y 2; let c2 := y 2 != y 3
  !(c0 && c1) && !(c0 && c2) && !(c1 && c2)

theorem rs_forall_fin4 {P : (Fin 4 → Bool) → Prop} :
    (∀ x, P x) ↔ ∀ b0 b1 b2 b3 : Bool, P ![b0, b1, b2, b3] := by
  constructor
  · intro h b0 b1 b2 b3; exact h _
  · intro h x
    have : x = ![x 0, x 1, x 2, x 3] := by funext i; fin_cases i <;> rfl
    rw [this]; exact h _ _ _ _

theorem rs_mem_rfour (y : Fin 4 → Bool) : y ∈ Rfour ↔ rs_rfourB y = true := by
  simp only [Rfour, Finset.mem_filter, Finset.mem_univ, true_and]
  revert y
  rw [rs_forall_fin4]
  decide +kernel

/-- Bool-quintuple bridge for `decide +kernel` checks over `{0,1}⁵` (first proved in
Rk1_R5_halfDense_strictlyNonPolar). -/
theorem rs_forall_fin5 {P : (Fin 5 → Bool) → Prop} :
    (∀ x, P x) ↔ ∀ b0 b1 b2 b3 b4 : Bool, P ![b0, b1, b2, b3, b4] := by
  constructor
  · intro h b0 b1 b2 b3 b4; exact h _
  · intro h x
    have : x = ![x 0, x 1, x 2, x 3, x 4] := by funext i; fin_cases i <;> rfl
    rw [this]; exact h _ _ _ _ _

/-- The 16 points of `R₅`. -/
def rs_r5pts : List (Fin 5 → Bool) :=
  [![true, false, false, false, false],
    ![false, true, true, true, false],
    ![true, true, false, false, false],
    ![false, false, true, true, false],
    ![true, true, true, false, false],
    ![false, false, false, true, false],
    ![true, true, true, true, false],
    ![false, false, false, false, false],
    ![false, false, true, false, true],
    ![false, true, false, false, true],
    ![false, true, false, true, true],
    ![false, true, true, false, true],
    ![true, false, false, true, true],
    ![true, false, true, false, true],
    ![true, false, true, true, true],
    ![true, true, false, true, true]]

theorem rs_mem_R5 (z : Fin 5 → Bool) : z ∈ R5 ↔ z ∈ rs_r5pts := by
  unfold R5
  rw [rs_mem_reflProd_zero (m := 4), rs_mem_rfour]
  revert z
  rw [rs_forall_fin5]
  decide +kernel

/-- Polarity checker for the restrictions of `R₅`: kept coordinates `K`, fixed values `a`. -/
def rs_chkR5 (K a : Fin 5 → Bool) : Bool :=
  let sub := rs_r5pts.filter fun x => (List.finRange 5).all fun j => K j || (x j == a j)
  (sub.any fun x => sub.any fun y => (List.finRange 5).all fun j => !K j || (x j != y j)) ||
  (List.finRange 5).any fun c => K c && sub.all fun x => sub.all fun y => x c == y c

theorem rs_chkR5_sound (K a : Fin 5 → Bool) (h : rs_chkR5 K a = true) : PolarAt R5 K a := by
  simp only [rs_chkR5, Bool.or_eq_true, List.any_eq_true, List.all_eq_true, List.mem_filter,
    List.mem_finRange, true_and, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
    Bool.not_eq_true', bne_iff_ne, ne_eq] at h
  rcases h with ⟨x, ⟨hx, hxa⟩, y, ⟨hy, hya⟩, hxy⟩ | ⟨c, hc, hall⟩
  · left
    refine ⟨x, (rs_mem_R5 x).2 hx, y, (rs_mem_R5 y).2 hy, fun j hj => ?_, fun j hj => ?_⟩
    · have h1 := hxa j; have h2 := hya j; simp [hj] at h1 h2; exact ⟨h1, h2⟩
    · have := hxy j; simp [hj] at this; exact this
  · right
    refine ⟨c, hc, fun x hx y hy hag => hall x ⟨(rs_mem_R5 x).1 hx, fun j => ?_⟩ y
      ⟨(rs_mem_R5 y).1 hy, fun j => ?_⟩⟩
    · cases hj : K j
      · simp [(hag j hj).1]
      · simp
    · cases hj : K j
      · simp [(hag j hj).2]
      · simp

theorem rs_chkR5_all : ∀ K a : Fin 5 → Bool, (∃ j, K j = false) → (∃ j, K j = true) →
    rs_chkR5 K a = true := by
  rw [rs_forall_fin5]
  intro b0 b1 b2 b3 b4
  rw [rs_forall_fin5]
  revert b0 b1 b2 b3 b4
  decide +kernel

/-- A proper restriction keeps some coordinate and fixes another. -/
theorem rs_kept_fixed {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) (ι : Fin m ↪ Fin n) :
    (∃ j, decide (∃ k, ι k = j) = false) ∧ ∃ j, decide (∃ k, ι k = j) = true := by
  refine ⟨?_, ⟨ι ⟨0, hm⟩, decide_eq_true ⟨_, rfl⟩⟩⟩
  by_contra h
  push_neg at h
  have hs : Function.Surjective ι := fun j => by simpa using h j
  have := Fintype.card_le_of_surjective ι hs
  simp at this; omega

theorem rs_strictlyNonPolar_of {n : ℕ} (S : Finset (Fin n → Bool)) (hnp : ¬ IsPolar S)
    (h : ∀ K a : Fin n → Bool, (∃ j, K j = false) → (∃ j, K j = true) → PolarAt S K a) :
    IsStrictlyNonPolar S := by
  refine ⟨hnp, fun m hm hmn ι a => rs_polar_restrict_of S ι a ?_⟩
  obtain ⟨h1, h2⟩ := rs_kept_fixed hm hmn ι
  exact h _ a h1 h2

end ResistantSets.HD

open ResistantSets ResistantSets.HD in
theorem ResistantSets.HD.main :
    (∀ k : ℕ, 1 ≤ k → ResistantSets.IsHalfDense (ResistantSets.Rk1 k) ∧
        ResistantSets.IsStrictlyNonPolar (ResistantSets.Rk1 k)) ∧
      ResistantSets.IsHalfDense ResistantSets.R5 ∧ ResistantSets.IsStrictlyNonPolar ResistantSets.R5 := by
  refine ⟨fun k hk => ⟨rs_halfDense_reflProd_zero (m := k + 1) _, ?_⟩,
    rs_halfDense_reflProd_zero (m := 4) _, ?_⟩
  · refine rs_strictlyNonPolar_of _ ?_ (rs_Rk1_polarAt k hk)
    refine rs_reflProd_zero_nonpolar (m := k + 1) _ ?_ (by simp) (by simp) ?_
    · intro x
      simp only [Finset.mem_insert, Finset.mem_singleton, funext_iff, rs_cmpl_apply,
        Bool.not_eq_eq_eq_not, Bool.not_false, Bool.not_true]
      tauto
    · refine ⟨fun j => decide (j = 0), ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, funext_iff, not_or, not_forall]
      refine ⟨⟨0, by simp⟩, ⟨⟨1, by omega⟩, ?_⟩⟩
      simp [Fin.ext_iff]
  · refine rs_strictlyNonPolar_of _ ?_ (fun K a h1 h2 => rs_chkR5_sound K a (rs_chkR5_all K a h1 h2))
    refine rs_reflProd_zero_nonpolar (m := 4) _ ?_ ?_ ?_ ⟨![false, true, false, false], ?_⟩
    · simp only [rs_mem_rfour]; rw [rs_forall_fin4]; decide +kernel
    · rw [rs_mem_rfour]; decide +kernel
    · rw [rs_mem_rfour]; decide +kernel
    · rw [rs_mem_rfour]; decide +kernel


/-!
Remark 2.8: `R_{k,1}` (`k ≥ 1`) and `R₅` are resistant.

Lemma P: if `S₁ ⊆ {0,1}ᵐ` and its complement are resistant, so is `T = S₁ ∗ {0}`.
Twist by `X = (u, t)`. If `X ∈ T`, `0` is the only minimal point of `T △ X`. Otherwise
`e_last ∈ T △ X`, so a minimal point with last coordinate `1` is `e_last`; a minimal point with
last coordinate `0` is `(y, 0)` with `y` minimal in `S' △ u`, where `S' = S₁` (`t = 0`) or
`S̄₁` (`t = 1`). Two distinct minimal points meeting in a coordinate are then both of the second
kind and contradict resistance of `S'`.
`{0, 1} △ u = {u, ū}`: distinct points are disjoint. Its complement twisted by `u` contains `0`
unless `u ∈ {0, 1}`, and then it contains every `eᵢ` (`m ≥ 2`), so each minimal point is a
unit vector. `R` and `R̄` (in `{0,1}⁴`) are resistant by a kernel check over Bool quadruples.
-/

namespace ResistantSets.R28
open ResistantSets

theorem rs_mem_twist {n : ℕ} (S : Finset (Fin n → Bool)) (x y : Fin n → Bool) :
    y ∈ twist S x ↔ vxor y x ∈ S := by
  unfold twist
  constructor
  · intro h
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
    have : vxor (vxor z x) x = z := by funext j; simp [vxor]
    rwa [this]
  · intro h
    exact Finset.mem_image.2 ⟨vxor y x, h, by funext j; simp [vxor]⟩

@[simp] theorem rs_vxor_apply {n : ℕ} (x y : Fin n → Bool) (j : Fin n) :
    vxor x y j = xor (x j) (y j) := rfl

@[simp] theorem rs_unitVec_apply {n : ℕ} (i j : Fin n) : unitVec i j = decide (j = i) := rfl

theorem rs_isMinimalPoint_twist {n : ℕ} (S : Finset (Fin n → Bool)) (x a : Fin n → Bool) :
    IsMinimalPoint (twist S x) a ↔
      vxor a x ∈ S ∧ ∀ c, vxor c x ∈ S → (∀ i, c i = true → a i = true) → c = a := by
  unfold IsMinimalPoint
  simp only [rs_mem_twist]

/-- If `0 ∈ S △ x`, a minimal point of `S △ x` is `0`. -/
theorem rs_minimalPoint_eq_zero {n : ℕ} (S : Finset (Fin n → Bool)) (x a : Fin n → Bool)
    (h0 : x ∈ S) (ha : IsMinimalPoint (twist S x) a) : a = fun _ => false := by
  rw [rs_isMinimalPoint_twist] at ha
  exact (ha.2 (fun _ => false) (by convert h0 using 1; funext j; simp) (by simp)).symm

/-- Membership in `S₁ ∗ {0}`. -/
theorem rs_mem_reflProd_zero {m : ℕ} (S₁ : Finset (Fin m → Bool)) (z : Fin (m + 1) → Bool) :
    z ∈ reflProd (n₂ := 1) S₁ {fun _ => false} ↔ (Fin.init z ∈ S₁ ↔ z (Fin.last m) = false) := by
  unfold reflProd
  have hl : (fun j : Fin 1 => z (Fin.natAdd m j)) ∈ ({fun _ => false} : Finset (Fin 1 → Bool)) ↔
      z (Fin.last m) = false := by
    rw [Finset.mem_singleton]
    constructor
    · intro h; exact congrFun h 0
    · intro h; funext j; rw [Subsingleton.elim j 0]; exact h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hl]
  change ((Fin.init z ∈ S₁ ∧ _) ∨ (Fin.init z ∉ S₁ ∧ ¬ _)) ↔ _
  tauto

/-- Lemma P: if `S₁` and its complement are resistant, so is the reflective product `S₁ ∗ {0}`
(first proved in remark_2_8). -/
theorem rs_reflProd_zero_resistant {m : ℕ} (S₁ : Finset (Fin m → Bool))
    (h₁ : IsResistant S₁) (h₂ : IsResistant S₁ᶜ) :
    IsResistant (reflProd (n₂ := 1) S₁ {fun _ => false}) := by
  intro X a b ha hb hab i hi
  by_cases hX : X ∈ reflProd (n₂ := 1) S₁ {fun _ => false}
  · have := congrFun (rs_minimalPoint_eq_zero _ X a hX ha) i
    simp [this] at hi
  have hT : ∀ c : Fin (m + 1) → Bool, c (Fin.last m) = false →
      (vxor c X ∈ reflProd (n₂ := 1) S₁ {fun _ => false} ↔
        (vxor (Fin.init c) (Fin.init X) ∈ S₁ ↔ X (Fin.last m) = false)) := by
    intro c hc
    rw [rs_mem_reflProd_zero]
    have : Fin.init (vxor c X) = vxor (Fin.init c) (Fin.init X) := rfl
    rw [this]; simp [hc]
  have hXT : ¬ (Fin.init X ∈ S₁ ↔ X (Fin.last m) = false) := by
    rwa [rs_mem_reflProd_zero] at hX
  have he : vxor (unitVec (Fin.last m)) X ∈ reflProd (n₂ := 1) S₁ {fun _ => false} := by
    rw [rs_mem_reflProd_zero]
    have h1 : Fin.init (vxor (unitVec (Fin.last m)) X) = Fin.init X := by
      funext j; simp [Fin.init, (Fin.castSucc_lt_last j).ne]
    rw [h1]; simp only [rs_vxor_apply, rs_unitVec_apply, decide_true]
    cases ht : X (Fin.last m) <;> simp_all
  -- a minimal point with last coordinate true is `e_last`
  have hlast : ∀ p, IsMinimalPoint (twist (reflProd (n₂ := 1) S₁ {fun _ => false}) X) p →
      p (Fin.last m) = true → p = unitVec (Fin.last m) := by
    intro p hp hpL
    rw [rs_isMinimalPoint_twist] at hp
    refine (hp.2 _ he ?_).symm
    intro j hj; simp at hj; subst hj; exact hpL
  have hfalse : ∀ p, IsMinimalPoint (twist (reflProd (n₂ := 1) S₁ {fun _ => false}) X) p →
      p i = true → p (Fin.last m) = false := by
    intro p hp hpi
    by_contra h
    have hpe := hlast p hp (by simpa using h)
    have hiL : i = Fin.last m := by rw [hpe] at hpi; simpa using hpi
    subst hiL
    exact hab ((hlast a ha hi.1).trans (hlast b hb hi.2).symm)
  have haL := hfalse a ha hi.1
  have hbL := hfalse b hb hi.2
  have hiL : i ≠ Fin.last m := by intro h; rw [h] at hi; simp [haL] at hi
  obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.2 hiL
  obtain ⟨S', hS', hS'res⟩ : ∃ S' : Finset (Fin m → Bool),
      (∀ y, y ∈ S' ↔ (y ∈ S₁ ↔ X (Fin.last m) = false)) ∧ IsResistant S' := by
    cases X (Fin.last m)
    · exact ⟨S₁, by simp, h₁⟩
    · exact ⟨S₁ᶜ, by simp, h₂⟩
  have hres : ∀ p, IsMinimalPoint (twist (reflProd (n₂ := 1) S₁ {fun _ => false}) X) p →
      p (Fin.last m) = false → IsMinimalPoint (twist S' (Fin.init X)) (Fin.init p) := by
    intro p hp hpL
    rw [rs_isMinimalPoint_twist] at hp ⊢
    refine ⟨(hS' _).2 ((hT p hpL).1 hp.1), fun c' hc' hle => ?_⟩
    have hcL : (Fin.snoc c' false : Fin (m + 1) → Bool) (Fin.last m) = false := by simp
    have := hp.2 (Fin.snoc c' false) ((hT _ hcL).2 (by simpa using (hS' _).1 hc')) (by
      intro j hj
      refine Fin.lastCases ?_ (fun j' hj' => ?_) j hj
      · intro h; simp at h
      · exact hle j' (by simpa using hj'))
    rw [← this]; simp
  exact hS'res (Fin.init X) _ _ (hres a ha haL) (hres b hb hbL) (by
    intro h; apply hab
    rw [← Fin.snoc_init_self a, ← Fin.snoc_init_self b, h, haL, hbL]) i' hi

/-- `{0, 1}` is resistant: distinct points of `{0, 1} △ x = {x, x̄}` are disjoint. -/
theorem rs_zeroOne_resistant {m : ℕ} :
    IsResistant ({fun _ => false, fun _ => true} : Finset (Fin m → Bool)) := by
  intro x a b ha hb hab i hi
  have key : ∀ p, IsMinimalPoint (twist {fun _ => false, fun _ => true} x) p →
      (∀ j, p j = x j) ∨ (∀ j, p j = !x j) := by
    intro p hp
    rw [rs_isMinimalPoint_twist] at hp
    rcases Finset.mem_insert.1 hp.1 with h | h
    · left; intro j; have := congrFun h j; cases hpj : p j <;> cases hxj : x j <;> simp_all
    · right; intro j; have := congrFun (Finset.mem_singleton.1 h) j
      cases hpj : p j <;> cases hxj : x j <;> simp_all
  rcases key a ha with h1 | h1 <;> rcases key b hb with h2 | h2
  · exact hab (funext fun j => (h1 j).trans (h2 j).symm)
  · have := hi.1; have := hi.2; rw [h1 i] at *; rw [h2 i] at *; simp_all
  · have := hi.1; have := hi.2; rw [h1 i] at *; rw [h2 i] at *; simp_all
  · exact hab (funext fun j => (h1 j).trans (h2 j).symm)

/-- The complement of `{0, 1}` in `{0,1}ᵐ`, `m ≥ 2`, is resistant: twisted by `x`, it contains
`0` unless `x ∈ {0, 1}`, and then it contains every unit vector. -/
theorem rs_zeroOne_compl_resistant {m : ℕ} (hm : 2 ≤ m) :
    IsResistant ({fun _ => false, fun _ => true} : Finset (Fin m → Bool))ᶜ := by
  intro x a b ha hb hab i hi
  by_cases h0 : x ∈ ({fun _ => false, fun _ => true} : Finset (Fin m → Bool))ᶜ
  · have := congrFun (rs_minimalPoint_eq_zero _ x a h0 ha) i
    simp [this] at hi
  have hx : (∀ j, x j = false) ∨ (∀ j, x j = true) := by
    rw [Finset.mem_compl, not_not, Finset.mem_insert, Finset.mem_singleton] at h0
    rcases h0 with h | h
    · left; intro j; exact congrFun h j
    · right; intro j; exact congrFun h j
  obtain ⟨j, hj⟩ : ∃ j : Fin m, j ≠ i := by
    by_cases h : i.val = 0
    · exact ⟨⟨1, by omega⟩, fun e => by rw [← e] at h; simp at h⟩
    · exact ⟨⟨0, by omega⟩, fun e => by rw [← e] at h; simp at h⟩
  have he : vxor (unitVec i) x ∈ ({fun _ => false, fun _ => true} : Finset (Fin m → Bool))ᶜ := by
    rw [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h) <;> have h1 := congrFun h i <;> have h2 := congrFun h j <;>
      rcases hx with hx | hx <;> simp [hx, hj] at h1 h2
  have hunit : ∀ p, IsMinimalPoint
      (twist ({fun _ => false, fun _ => true} : Finset (Fin m → Bool))ᶜ x) p → p i = true → p = unitVec i := by
    intro p hp hpi
    rw [rs_isMinimalPoint_twist] at hp
    refine (hp.2 _ he ?_).symm
    intro k hk; simp at hk; subst hk; exact hpi
  exact hab ((hunit a ha hi.1).trans (hunit b hb hi.2).symm)

/-- `R` as a Bool function of a point of `{0,1}⁴`: at most one change between neighbours. -/
def rs_rfourB (y : Fin 4 → Bool) : Bool :=
  let c0 := y 0 != y 1; let c1 := y 1 != y 2; let c2 := y 2 != y 3
  !(c0 && c1) && !(c0 && c2) && !(c1 && c2)

theorem rs_forall_fin4 {P : (Fin 4 → Bool) → Prop} :
    (∀ x, P x) ↔ ∀ b0 b1 b2 b3 : Bool, P ![b0, b1, b2, b3] := by
  constructor
  · intro h b0 b1 b2 b3; exact h _
  · intro h x
    have : x = ![x 0, x 1, x 2, x 3] := by funext i; fin_cases i <;> rfl
    rw [this]; exact h _ _ _ _

theorem rs_mem_rfour (y : Fin 4 → Bool) : y ∈ Rfour ↔ rs_rfourB y = true := by
  simp only [Rfour, Finset.mem_filter, Finset.mem_univ, true_and]
  revert y
  rw [rs_forall_fin4]
  decide +kernel

theorem rs_rfour_resistant : IsResistant Rfour := by
  unfold IsResistant
  simp only [rs_isMinimalPoint_twist, rs_mem_rfour]
  simp only [rs_forall_fin4]
  decide +kernel

theorem rs_rfour_compl_resistant : IsResistant Rfourᶜ := by
  unfold IsResistant
  simp only [rs_isMinimalPoint_twist, Finset.mem_compl, rs_mem_rfour]
  simp only [rs_forall_fin4]
  decide +kernel

end ResistantSets.R28

open ResistantSets ResistantSets.R28 in
theorem ResistantSets.R28.main :
    (∀ k : ℕ, 1 ≤ k → ResistantSets.IsResistant (ResistantSets.Rk1 k)) ∧
      ResistantSets.IsResistant ResistantSets.R5 :=
  ⟨fun k hk => rs_reflProd_zero_resistant _ rs_zeroOne_resistant
      (rs_zeroOne_compl_resistant (by omega)),
    rs_reflProd_zero_resistant _ rs_rfour_resistant rs_rfour_compl_resistant⟩

/-!
Theorem 1.17. (⇒) A half-dense non-polar `S` holds exactly one of `x`, `1 − x` for every `x`
(`compl_mem`), so a straight infeasible path of length `n` (ends `a`, `1 − a`) is impossible and
every such path has length at most `n − 1` (`path_bound`). For `n ≤ 2` every half-dense set is
polar (`small_polar`), so `n ≥ 3` and Theorem 6.2 gives a restriction isomorphic to `R_{k,1}` or
`R₅`. Those are non-polar while proper restrictions of `S` are polar, so the restriction keeps
every coordinate and `S` itself is isomorphic to it (`iso_of_hasRestriction`).
(⇐) Half-density, resistance and non-polarity transport along an isomorphism; a proper
restriction of `S` is isomorphic to a proper restriction of `T` (`hasRestriction_pull`), which
is polar (`back`).
-/

namespace ResistantSets.Root
open ResistantSets

theorem iso_refl {n : ℕ} (A : Finset (Fin n → Bool)) : IsIso A A := by
  refine ⟨Equiv.refl _, fun _ => false, ?_⟩
  convert (Finset.image_id (s := A)).symm using 2
  funext x i; simp [vxor]

theorem iso_symm {n m : ℕ} {A : Finset (Fin n → Bool)} {B : Finset (Fin m → Bool)}
    (h : IsIso A B) : IsIso B A := by
  obtain ⟨e, t, rfl⟩ := h
  refine ⟨e.symm, fun i => t (e i), ?_⟩
  rw [Finset.image_image]
  symm
  convert Finset.image_id (s := A) using 2
  funext x
  funext i
  simp [vxor]

theorem iso_polar {n m : ℕ} {A : Finset (Fin n → Bool)} {B : Finset (Fin m → Bool)}
    (h : IsIso A B) (hA : IsPolar A) : IsPolar B := by
  obtain ⟨e, t, rfl⟩ := h
  rcases hA with ⟨x, hx, y, hy, hxy⟩ | ⟨i, hi⟩
  · left
    refine ⟨_, Finset.mem_image_of_mem _ hx, _, Finset.mem_image_of_mem _ hy, fun j => ?_⟩
    have := hxy (e.symm j)
    simp only [vxor]
    revert this; cases x (e.symm j) <;> cases y (e.symm j) <;> cases t j <;> simp
  · right
    refine ⟨e i, ?_⟩
    simp only [Finset.mem_image]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    simp [vxor, hi x hx y hy]

theorem iso_card {n m : ℕ} {A : Finset (Fin n → Bool)} {B : Finset (Fin m → Bool)}
    (h : IsIso A B) : B.card = A.card := by
  obtain ⟨e, t, rfl⟩ := h
  refine Finset.card_image_of_injective _ (fun x y hxy => funext fun i => ?_)
  have := congrFun hxy (e i)
  simp only [vxor, Equiv.symm_apply_apply] at this
  revert this; cases x i <;> cases y i <;> cases t (e i) <;> simp

theorem restrict_surj {n m : ℕ} (S : Finset (Fin n → Bool)) (ι : Fin m ↪ Fin n)
    (a : Fin n → Bool) (hs : Function.Surjective ι) :
    restrict S ι a = S.image (fun x k => x (ι k)) := by
  ext y
  simp only [restrict, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, h1, -⟩; exact ⟨x, hx, funext h1⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x, hx, fun _ => rfl, fun j hj => ?_⟩
    obtain ⟨k, hk⟩ := hs j
    exact absurd hk (hj k)

theorem iso_of_restrict_full {n m p : ℕ} (S : Finset (Fin n → Bool)) (ι : Fin m ↪ Fin n)
    (a : Fin n → Bool) (hs : Function.Surjective ι) {T : Finset (Fin p → Bool)}
    (h : IsIso (restrict S ι a) T) : IsIso S T := by
  obtain ⟨e, t, rfl⟩ := h
  let E : Fin m ≃ Fin n := Equiv.ofBijective ι ⟨ι.injective, hs⟩
  refine ⟨E.symm.trans e, t, ?_⟩
  rw [restrict_surj S ι a hs, Finset.image_image]
  rfl

theorem iso_of_hasRestriction {n m : ℕ} (S : Finset (Fin n → Bool)) (hS : IsStrictlyNonPolar S)
    {T : Finset (Fin m → Bool)} (hT : ¬ IsPolar T) (h : HasRestriction S T) : IsIso S T := by
  obtain ⟨hm, ι, a, hiso⟩ := h
  have hle : m ≤ n := by simpa using Fintype.card_le_of_injective ι ι.injective
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact absurd (iso_polar hiso (hS.2 m hm hlt ι a)) hT
  · refine iso_of_restrict_full S ι a ?_ hiso
    exact ((Fintype.bijective_iff_injective_and_card ι).2 ⟨ι.injective, by simp [heq]⟩).2

theorem compl_mem {n : ℕ} (S : Finset (Fin n → Bool)) (hhd : IsHalfDense S) (hnp : ¬ IsPolar S)
    (x : Fin n → Bool) (hx : x ∉ S) : cmpl x ∈ S := by
  classical
  have hcm : ∀ y ∈ S, cmpl y ∉ S := fun y hy h =>
    hnp (Or.inl ⟨y, hy, cmpl y, h, fun i => by simp [cmpl]⟩)
  have hinj : Function.Injective (cmpl : (Fin n → Bool) → _) := fun u v h => funext fun i => by
    have := congrFun h i; simpa [cmpl] using this
  have hdisj : Disjoint S (S.image cmpl) := by
    rw [Finset.disjoint_left]; intro y hy hy'
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy'; exact hcm z hz hy
  have hcard : (S ∪ S.image cmpl).card = Fintype.card (Fin n → Bool) := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj]
    unfold IsHalfDense at hhd
    simp [Fintype.card_fun]; omega
  have huniv := Finset.eq_univ_of_card _ hcard
  have : cmpl x ∈ S ∪ S.image cmpl := huniv ▸ Finset.mem_univ _
  rcases Finset.mem_union.1 this with h | h
  · exact h
  · obtain ⟨z, hz, hzx⟩ := Finset.mem_image.1 h
    exact absurd (hinj hzx ▸ hz) hx

theorem path_bound {n : ℕ} (S : Finset (Fin n → Bool)) (hhd : IsHalfDense S) (hnp : ¬ IsPolar S)
    (ℓ : ℕ) (a : Fin n → Bool) (ι : Fin ℓ → Fin n) (hP : IsStraightInfeasiblePath S a ι) :
    ℓ ≤ n - 1 := by
  have hle : ℓ ≤ n := by simpa using Fintype.card_le_of_injective ι hP.1
  by_contra hlt
  obtain rfl : ℓ = n := by omega
  have hsurj : Function.Surjective ι :=
    ((Fintype.bijective_iff_injective_and_card ι).2 ⟨hP.1, by simp⟩).2
  have hend : pathVertex a ι ℓ = cmpl a := by
    funext i
    obtain ⟨q, rfl⟩ := hsurj i
    have : ι q ∈ seqPrefix ι ℓ := by
      simp only [seqPrefix, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨q, q.isLt, rfl⟩
    simp [pathVertex, vxor, chi, cmpl, this]
  have h0 : a ∉ S := by
    have := hP.2 0 (Nat.zero_le _)
    have hz : pathVertex a ι 0 = a := by
      funext i; simp [pathVertex, vxor, chi, seqPrefix]
    rwa [hz] at this
  have h1 := hP.2 ℓ le_rfl
  rw [hend] at h1
  exact h1 (compl_mem S hhd hnp a h0)

theorem small_polar {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ 2) (S : Finset (Fin n → Bool))
    (hhd : IsHalfDense S) : IsPolar S := by
  unfold IsHalfDense at hhd
  interval_cases n
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 (by omega : S.card = 1)
    exact Or.inr ⟨0, by simp⟩
  · obtain ⟨x, y, -, rfl⟩ := Finset.card_eq_two.1 (by omega : S.card = 2)
    by_cases h0 : x 0 = y 0
    · exact Or.inr ⟨0, by simp [h0]⟩
    by_cases h1 : x 1 = y 1
    · exact Or.inr ⟨1, by simp [h1]⟩
    exact Or.inl ⟨x, by simp, y, by simp, fun i => by fin_cases i <;> assumption⟩

theorem back {n : ℕ} {S T : Finset (Fin n → Bool)} (h : IsIso S T) (hhd : IsHalfDense T)
    (hsnp : IsStrictlyNonPolar T) (hres : IsResistant T) :
    IsHalfDense S ∧ IsStrictlyNonPolar S ∧ IsResistant S := by
  have h' := iso_symm h
  refine ⟨?_, ⟨fun hp => hsnp.1 (iso_polar h hp), fun m hm hmn ι a => ?_⟩,
    Common.rs_iso_resistant h' hres⟩
  · unfold IsHalfDense at *; rw [← iso_card h]; exact hhd
  · obtain ⟨e, t, hS⟩ := h'
    have hr : HasRestriction (T.image fun x => vxor (fun j => x (e.symm j)) t)
        (restrict S ι a) := by
      rw [← hS]; exact ⟨hm, ι, a, iso_refl _⟩
    obtain ⟨-, κ, b, hiso⟩ :=
      Common.hasRestriction_pull T (fun j => e.symm j) e.symm.bijective t _ hr
    exact iso_polar hiso (hsnp.2 m hm hmn κ b)

end ResistantSets.Root

open ResistantSets ResistantSets.Root in
theorem solution {n : ℕ} (hn : 1 ≤ n)
    (S : Finset (Fin n → Bool)) :
    (IsHalfDense S ∧ IsStrictlyNonPolar S ∧ IsResistant S) ↔
      ((∃ k : ℕ, 1 ≤ k ∧ IsIso S (Rk1 k)) ∨ IsIso S R5) := by
  constructor
  · rintro ⟨hhd, hsnp, hres⟩
    have hn3 : 3 ≤ n := by
      by_contra h; exact hsnp.1 (small_polar hn (by omega) S hhd)
    rcases Common.rs_thm62 hn3 S hres hsnp.1
        (fun ℓ a ι hP => path_bound S hhd hsnp.1 ℓ a ι hP) with ⟨k, hk, h⟩ | h
    · exact Or.inl ⟨k, hk, iso_of_hasRestriction S hsnp (HD.main.1 k hk).2.1 h⟩
    · exact Or.inr (iso_of_hasRestriction S hsnp HD.main.2.2.1 h)
  · rintro (⟨k, hk, h⟩ | h)
    · obtain rfl : n = k + 2 := by
        obtain ⟨e, -, -⟩ := h; simpa using Fintype.card_congr e
      exact back h (HD.main.1 k hk).1 (HD.main.1 k hk).2 (R28.main.1 k hk)
    · obtain rfl : n = 5 := by
        obtain ⟨e, -, -⟩ := h; simpa using Fintype.card_congr e
      exact back h HD.main.2.1 HD.main.2.2 R28.main.2
