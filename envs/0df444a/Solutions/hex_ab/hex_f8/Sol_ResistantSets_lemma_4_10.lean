-- Prove2me | solution 1 for ResistantSets.lemma_4_10
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T16:38:34.811021+00:00
-- url     : https://prove2.me/submissions/41866904-04b2-4ea0-a7f5-a71076583dab

import Mathlib
import Definitions.hex_18.hex_c0.Def_ResistantSets_twist
import Definitions.hex_95.hex_c9.Def_ResistantSets_IsResistant
import Definitions.hex_26.hex_91.Def_ResistantSets_IsStraightInfeasiblePath
import Definitions.hex_ad.hex_bb.Def_ResistantSets_IsValidPair

/-!
Informal proof. Write v_j for the path's vertices and e = e_c with c the last coordinate.
Invariant at step j: v_j sees p_j △ v_j, where c ∈ supp p_j ⊆ {c} ∪ {ι 0, …, ι (j−1)}.
Start: p_0 = e (a sees a △ e since a ∉ S, a △ e ∈ S). Step j → j+1 by Sight Propagation
(Lemma 4.8) at i = ι j: p_j has i-coordinate 0, and p_{j+1} is p_j or p_j △ e_i, so
p_j ≤ p_{j+1}. At b = v_ℓ, both p_ℓ and e are minimal points of S △ b with coordinate c,
so resistance forces p_ℓ = e. Hence e ≤ p_j ≤ p_ℓ = e, so v_j sees v_j △ e, which is feasible.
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

theorem rs_cmpl_eq_vxor {n : ℕ} (x : Fin n → Bool) : cmpl x = vxor x (fun _ => true) := by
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

end ResistantSets.Common

open ResistantSets ResistantSets.Common in
theorem solution {n ℓ : ℕ} (hn : 1 ≤ n) (S : Finset (Fin n → Bool)) (hS : IsResistant S)
    (a : Fin n → Bool) (ι : Fin ℓ → Fin n) (hP : IsStraightInfeasiblePath S a ι)
    (hplane : ∀ j ≤ ℓ, pathVertex a ι j (lastCoord n (by omega)) = false)
    (ha : vxor a (unitVec (lastCoord n (by omega))) ∈ S)
    (hb : vxor (pathVertex a ι ℓ) (unitVec (lastCoord n (by omega))) ∈ S) :
    ∀ j ≤ ℓ, vxor (pathVertex a ι j) (unitVec (lastCoord n (by omega))) ∈ S := by
  refine rs_path_propagation S hS a ι hP _ (fun q hq => ?_) ha hb
  have h1 := hplane q.val (by omega)
  have h2 := hplane (q.val + 1) (by omega)
  rw [rs_pathVertex_succ a hP.1 q] at h2
  simp [hq, h1] at h2
