-- Prove2me | solution 1 for ResistantSets.proposition_6_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T16:56:21.077319+00:00
-- url     : https://prove2.me/submissions/ed139c4f-4048-4b45-80a5-7b960b52dd44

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
/-!
Proposition 6.1 (Abdi, Cornuéjols, Lee). Informal proof:
1. S ≠ {0,1}ⁿ (else 0 and 1 are antipodal feasible points), so straight infeasible paths exist;
   their lengths are ≤ n, so take a longest one P = (a, ι) of length m ≤ n − 2.
2. Maximality: for an unused direction j, a△e_j and b△e_j (b the end of P) are feasible,
   else P extends at the front or back. Path propagation in direction j: P△e_j is feasible.
3. For unused j₁ ≠ j₂, a△e_{j₁}△e_{j₂} is infeasible: otherwise it starts a straight feasible
   path of length m + 1 (then P△e_{j₁}), whose antipode is a longer straight infeasible path.
4. Exactly two unused directions: a△e_{j₁} and b△e_{j₂} are antipodal feasible points.
5. At least three j₁, j₂, j₃: the 3-face at a has feasible points exactly at odd distance from a
   (the triple flip by the local fragile lemma at a△e₁△e₂△e₃); this face is ≅ R_{1,1}.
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

/-- A minimal point of a minor's twist `minor S ι a J △ x'` is the kept part of a minimal point
of `S △ X`, where `X = extend ι x' a`. -/
theorem rs_minor_minimalPoint_lift {n m : ℕ} (S : Finset (Fin n → Bool)) (ι : Fin m ↪ Fin n)
    (a : Fin n → Bool) (J : Finset (Fin n)) (x' c : Fin m → Bool)
    (hc : IsMinimalPoint (twist (minor S ι a J) x') c) :
    ∃ b, IsMinimalPoint (twist S (Function.extend ι x' a)) b ∧ ∀ k, b (ι k) = c k := by
  set X := Function.extend ι x' a with hXdef
  have hXk : ∀ k, X (ι k) = x' k := fun k => ι.injective.extend_apply x' a k
  have hXj : ∀ j, (∀ k, ι k ≠ j) → X j = a j := fun j hj =>
    Function.extend_apply' x' a j (fun ⟨k, hk⟩ => hj k hk)
  rw [rs_isMinimalPoint_twist] at hc
  obtain ⟨hcT, hcmin⟩ := hc
  unfold minor at hcT
  obtain ⟨x, hxS, hxk, hxj⟩ := (Finset.mem_filter.1 hcT).2
  have hw : vxor (vxor x X) X ∈ S := by
    rw [show vxor (vxor x X) X = x by funext j; simp]; exact hxS
  obtain ⟨b, hbmin, hble⟩ := rs_exists_minimalPoint_le (twist S X) (vxor x X)
    ((rs_mem_twist S X _).2 hw)
  refine ⟨b, hbmin, ?_⟩
  have hbS : vxor b X ∈ S := (rs_mem_twist S X b).1 hbmin.1
  have hbfix : ∀ j, (∀ k, ι k ≠ j) → j ∉ J → b j = false := by
    intro j hj hjJ
    by_contra hb
    have := hble j (by simpa using hb)
    simp [hxj j hj hjJ, hXj j hj] at this
  have hmem : vxor (fun k => b (ι k)) x' ∈ minor S ι a J := by
    unfold minor
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, vxor b X, hbS, ?_, ?_⟩
    · intro k; simp [hXk]
    · intro j hj hjJ; simp [hbfix j hj hjJ, hXj j hj]
  have hle : ∀ k, b (ι k) = true → c k = true := by
    intro k hk
    have := hble (ι k) hk
    have h2 := hxk k
    simp only [rs_vxor_apply, hXk] at this h2
    rw [h2] at this
    simpa using this
  have := hcmin (fun k => b (ι k)) hmem hle
  intro k; exact congrFun this k

/-- If all points of `S △ X` share a true coordinate, `S △ X` has at most one minimal point. -/
theorem rs_minimalPoint_unique_of_common {n : ℕ} (S : Finset (Fin n → Bool))
    (hS : IsResistant S) (X : Fin n → Bool) (L : Fin n)
    (hL : ∀ p ∈ twist S X, p L = true) (a b : Fin n → Bool)
    (ha : IsMinimalPoint (twist S X) a) (hb : IsMinimalPoint (twist S X) b) : a = b := by
  by_contra h
  exact hS X a b ha hb h L ⟨hL a ha.1, hL b hb.1⟩

/-- Span closure: if every point of a resistant `S` has coordinate `L` true, then with
`a, b ∈ S`, every `z` agreeing with `a` wherever `a` and `b` agree is in `S`. -/
theorem rs_span_closed {n : ℕ} (S : Finset (Fin n → Bool)) (hS : IsResistant S) (L : Fin n)
    (hSL : ∀ s ∈ S, s L = true) (a b : Fin n → Bool) (ha : a ∈ S) (hb : b ∈ S)
    (z : Fin n → Bool) (hz : ∀ i, a i = b i → z i = a i) : z ∈ S := by
  have hzL : z L = true := by rw [hz L (by rw [hSL a ha, hSL b hb])]; exact hSL a ha
  set X := vxor z (unitVec L) with hX
  have hL : ∀ p ∈ twist S X, p L = true := by
    intro p hp
    have := hSL _ ((rs_mem_twist S X p).1 hp)
    simpa [X, hzL] using this
  have haT : vxor a X ∈ twist S X := (rs_mem_twist S X _).2 (by simpa using ha)
  have hbT : vxor b X ∈ twist S X := (rs_mem_twist S X _).2 (by simpa using hb)
  obtain ⟨m, hm, hma⟩ := rs_exists_minimalPoint_le _ _ haT
  obtain ⟨m', hm', hmb⟩ := rs_exists_minimalPoint_le _ _ hbT
  have hmm := rs_minimalPoint_unique_of_common S hS X L hL m m' hm hm'
  subst hmm
  have hme : m = unitVec L := by
    funext i
    by_cases hi : i = L
    · subst hi; simp [hL m hm.1]
    · simp only [rs_unitVec_apply, hi, decide_false]
      by_contra hc
      have h1 := hma i (by simpa using hc)
      have h2 := hmb i (by simpa using hc)
      have h3 := hz i
      simp only [X, rs_vxor_apply, rs_unitVec_apply, hi, decide_false, Bool.xor_false] at h1 h2
      revert h1 h2 h3
      cases a i <;> cases b i <;> cases z i <;> simp
  have := (rs_mem_twist S X m).1 hm.1
  rw [hme] at this
  convert this using 1
  funext i; simp only [X, rs_vxor_apply]
  generalize unitVec L i = d; cases d <;> cases z i <;> rfl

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

end ResistantSets.Common

open ResistantSets ResistantSets.Common in
theorem solution {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n → Bool)) (hS : IsResistant S)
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
