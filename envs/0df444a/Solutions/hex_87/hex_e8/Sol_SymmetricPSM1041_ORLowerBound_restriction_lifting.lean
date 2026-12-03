-- Prove2me | solution 1 for SymmetricPSM1041.ORLowerBound.restriction_lifting
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:31:37.976529+00:00
-- url     : https://prove2.me/submissions/7a7d7cce-9f49-45c7-884f-34ea4739e427

import Definitions.hex_8b.hex_ba.Def_SymmetricPSM1041_ORLowerBound_CostsRestrictions
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Push
import Mathlib.Tactic.Convert

set_option autoImplicit false
open SymmetricPSM1041.ORLowerBound
open scoped BigOperators

private theorem short_alphabet_bound (T : Finset (List Bool)) (k : ℕ)
    (hT : ∀ w ∈ T, w.length < k) : T.card < 2 ^ k := by
  classical
  have hsplit : T.card = ∑ j ∈ Finset.range k, (T.filter (fun w => w.length = j)).card :=
    Finset.card_eq_sum_card_fiberwise (fun w hw => Finset.mem_range.mpr (hT w hw))
  have hbound : T.card ≤ ∑ j ∈ Finset.range k, 2 ^ j := by
    rw [hsplit]
    apply Finset.sum_le_sum
    intro j hj
    simpa using (Finset.card_filter_length_eq_le (T := T) (s := j))
  have hgeom (m : ℕ) : (∑ j ∈ Finset.range m, 2 ^ j) + 1 = 2 ^ m := by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega
  have hk := hgeom k
  omega

private theorem alphabet_has_long {ι : Type*} (P : PSM ι) (i : ι) (k : ℕ)
    (hcard : 2 ^ k ≤ (localAlphabet P i).card) :
    ∃ b r, k ≤ ((P.message i b r).val).length := by
  classical
  by_contra h
  push_neg at h
  have hh := short_alphabet_bound (localAlphabet P i) k (by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨⟨b, r⟩, hbr, rfl⟩
    exact h b r)
  omega

private theorem privacy_support {ι : Type*} (P : PSM ι) (f : (ι → Bool) → Bool)
    (ρ : PrivacyClass) (hp : HasPrivacy ρ P f) : SupportPrivate P f := by
  classical
  cases ρ with
  | support => exact hp
  | perfect =>
    change PerfectPrivate P f at hp
    intro x y hxy
    ext v
    have hmem (z : ι → Bool) : v ∈ transcriptSupport P z ↔
        0 < (Finset.univ.filter (fun r => transcript P z r = v)).card := by
      constructor
      · rintro ⟨r, hr⟩
        exact Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
      · intro hv
        rcases Finset.card_pos.mp hv with ⟨r, hr⟩
        exact ⟨r, (Finset.mem_filter.mp hr).2⟩
    rw [hmem x, hmem y, hp x y hxy v]

private theorem lower_bound_surjective {ι : Type*} (f : (ι → Bool) → Bool)
    (ρ : PrivacyClass) (B : ℕ) (hf : IndividualLowerBound ρ f (B + 1)) :
    ∀ b : Bool, ∃ x, f x = b := by
  classical
  intro b
  by_contra hb
  push_neg at hb
  have hconstant : ∀ x, f x = !b := by
    intro x
    have := hb x
    cases b <;> cases h : f x <;> simp_all
  let Q : PSM ι := {
    seedCount := 1
    seedCount_pos := by decide
    alphabet := fun _ => {[]}
    message := fun _ _ _ => ⟨[], by simp⟩
    decode := fun _ => !b }
  have hcorrect : PerfectCorrect Q f := by
    intro x r
    exact (hconstant x).symm
  have hprivate : HasPrivacy ρ Q f := by
    cases ρ with
    | support => intro x y hxy; rfl
    | perfect => intro x y hxy v; rfl
  obtain ⟨i, hi⟩ := hf Q hcorrect hprivate
  have hcard : (localAlphabet Q i).card = 1 := by
    have hset : localAlphabet Q i = {[]} := by
      ext w
      constructor
      · intro hw
        rcases Finset.mem_image.mp hw with ⟨br, hbr, rfl⟩
        exact Finset.mem_singleton.mpr rfl
      · intro hw
        have hw' : w = [] := Finset.mem_singleton.mp hw
        subst w
        exact Finset.mem_image.mpr
          ⟨(false, ⟨0, Nat.zero_lt_one⟩), Finset.mem_univ _, rfl⟩
    rw [hset]
    exact Finset.card_singleton _
  rw [hcard, pow_succ] at hi
  have hpow : 0 < (2 : ℕ) ^ B := Nat.two_pow_pos B
  omega

private noncomputable def extendInput {n : ℕ} (I : Finset (Fin n))
    (z : Fin n → Bool) (y : I → Bool) : Fin n → Bool := by
  classical
  exact fun i => if h : i ∈ I then y ⟨i, h⟩ else z i

private theorem restrict_eq_extend {n : ℕ} (f : (Fin n → Bool) → Bool)
    (I : Finset (Fin n)) (z : Fin n → Bool) (y : I → Bool) :
    restrictFunction f I z y = f (extendInput I z y) := by
  classical
  unfold restrictFunction extendInput
  apply congrArg f
  funext i
  by_cases hi : i ∈ I
  · simp only [dif_pos hi]
  · simp only [dif_neg hi]

private theorem conditional_restriction {n : ℕ} (P : PSM (Fin n))
    (f : (Fin n → Bool) → Bool) (ρ : PrivacyClass)
    (hcorrect : PerfectCorrect P f) (hprivate : HasPrivacy ρ P f)
    (I : Finset (Fin n)) (z : Fin n → Bool) (v : Transcript P)
    (hseed : ∃ r : Fin P.seedCount, ∀ i, i ∉ I → P.message i (z i) r = v i) :
    ∃ Q : PSM I,
      PerfectCorrect Q (restrictFunction f I z) ∧
      HasPrivacy ρ Q (restrictFunction f I z) ∧
      ∀ (y : I → Bool) (r : Fin Q.seedCount), ∃ r₀ : Fin P.seedCount,
        (∀ i : I, (P.message i.val (y i) r₀).val = (Q.message i (y i) r).val) ∧
        (∀ i, i ∉ I → P.message i (z i) r₀ = v i) := by
  classical
  let R := {r : Fin P.seedCount // ∀ i, i ∉ I → P.message i (z i) r = v i}
  have hR : Nonempty R := by
    rcases hseed with ⟨r, hr⟩
    exact ⟨⟨r, hr⟩⟩
  let e : Fin (Fintype.card R) ≃ R := (Fintype.equivFin R).symm
  let fill : ((i : I) → {w : Message // w ∈ P.alphabet i.val}) → Transcript P :=
    fun u i => if h : i ∈ I then u ⟨i, h⟩ else v i
  let Q : PSM I := {
    seedCount := Fintype.card R
    seedCount_pos := Fintype.card_pos_iff.mpr hR
    alphabet := fun i => P.alphabet i.val
    message := fun i b r => P.message i.val b (e r).val
    decode := fun u => P.decode (fill u) }
  have hfill_inj : Function.Injective fill := by
    intro u w huw
    funext i
    have hh := congrFun huw i.val
    simpa [fill, i.property] using hh
  have htrans (y : I → Bool) (r : Fin Q.seedCount) :
      transcript P (extendInput I z y) (e r).val = fill (transcript Q y r) := by
    funext i
    by_cases hi : i ∈ I
    · simp [transcript, extendInput, fill, Q, hi]
    · simpa [transcript, extendInput, fill, hi] using (e r).property i hi
  have hseed_of (y : I → Bool) (u : Transcript Q) (r : Fin P.seedCount)
      (hr : transcript P (extendInput I z y) r = fill u) :
      ∀ i, i ∉ I → P.message i (z i) r = v i := by
    intro i hi
    simpa [transcript, extendInput, fill, hi] using congrFun hr i
  have hsmall_eq (y : I → Bool) (u : Transcript Q) (r : Fin P.seedCount)
      (hr : transcript P (extendInput I z y) r = fill u) :
      transcript Q y (e.symm ⟨r, hseed_of y u r hr⟩) = u := by
    apply hfill_inj
    rw [← htrans]
    simpa using hr
  have hcount (y : I → Bool) (u : Transcript Q) :
      (Finset.univ.filter (fun r => transcript Q y r = u)).card =
      (Finset.univ.filter (fun r => transcript P (extendInput I z y) r = fill u)).card := by
    apply Finset.card_bij (fun r _ => (e r).val)
    · intro r hr
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [htrans, (Finset.mem_filter.mp hr).2]
    · intro r hr s hs hrs
      exact e.injective (Subtype.ext hrs)
    · intro r hr
      have heq := (Finset.mem_filter.mp hr).2
      refine ⟨e.symm ⟨r, hseed_of y u r heq⟩, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsmall_eq y u r heq⟩
      · simp
  have hsupport (y : I → Bool) (u : Transcript Q) :
      u ∈ transcriptSupport Q y ↔ fill u ∈ transcriptSupport P (extendInput I z y) := by
    constructor
    · rintro ⟨r, hr⟩
      exact ⟨(e r).val, (htrans y r).trans (congrArg fill hr)⟩
    · rintro ⟨r, hr⟩
      exact ⟨e.symm ⟨r, hseed_of y u r hr⟩, hsmall_eq y u r hr⟩
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro y r
    rw [restrict_eq_extend]
    change P.decode (fill (transcript Q y r)) = f (extendInput I z y)
    rw [← htrans]
    exact hcorrect _ _
  · cases ρ with
    | perfect =>
      change PerfectPrivate Q (restrictFunction f I z)
      intro x y hxy u
      simp only [restrict_eq_extend] at hxy
      have hfull :
          (Finset.univ.filter (fun r => transcript P (extendInput I z x) r = fill u)).card =
          (Finset.univ.filter (fun r => transcript P (extendInput I z y) r = fill u)).card := by
        convert hprivate (extendInput I z x) (extendInput I z y) hxy (fill u) using 1 <;>
          congr 1 <;> ext r <;> simp
      convert (hcount x u).trans (hfull.trans (hcount y u).symm) using 1 <;>
        congr 1 <;> ext r <;> simp
    | support =>
      change SupportPrivate Q (restrictFunction f I z)
      intro x y hxy
      simp only [restrict_eq_extend] at hxy
      ext u
      rw [hsupport, hsupport, hprivate (extendInput I z x) (extendInput I z y) hxy]
  · intro y r
    exact ⟨(e r).val, fun _ => rfl, (e r).property⟩

theorem solution {n : ℕ} (f : (Fin n → Bool) → Bool)
    (ρ : PrivacyClass) (s B : ℕ) (hs : 1 ≤ s) (hsn : s ≤ n)
    (hrestr : ∀ I : Finset (Fin n), s ≤ I.card → ∃ z : Fin n → Bool,
      IndividualLowerBound ρ (restrictFunction f I z) (B + 1)) :
    ∀ P : PSM (Fin n), PerfectCorrect P f → HasPrivacy ρ P f →
      ∃ (x : Fin n → Bool) (r : Fin P.seedCount),
        (B + 1) * (n - s + 1) ≤ transcriptLength P x r := by
  classical
  intro P hcorrect hprivate
  let long : ((Fin n → Bool) × Fin P.seedCount) → Finset (Fin n) :=
    fun xr => Finset.univ.filter (fun i => B + 1 ≤ ((P.message i (xr.1 i) xr.2).val).length)
  obtain ⟨xr, hxr, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun xr => (long xr).card)
    (show (Finset.univ : Finset ((Fin n → Bool) × Fin P.seedCount)).Nonempty from
      ⟨⟨fun _ => false, ⟨0, P.seedCount_pos⟩⟩, Finset.mem_univ _⟩)
  have hlarge : n - s + 1 ≤ (long xr).card := by
    by_contra hlarge
    have hsmall : (long xr).card ≤ n - s := by omega
    let I : Finset (Fin n) := Finset.univ \ long xr
    have hI : s ≤ I.card := by
      dsimp [I]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin]
      omega
    obtain ⟨z, hz⟩ := hrestr I hI
    obtain ⟨y, hy⟩ := lower_bound_surjective (restrictFunction f I z) ρ B hz (f xr.1)
    rw [restrict_eq_extend] at hy
    have hp := privacy_support P f ρ hprivate
    have hv : transcript P xr.1 xr.2 ∈ transcriptSupport P (extendInput I z y) := by
      rw [← hp xr.1 (extendInput I z y) hy.symm]
      exact ⟨xr.2, rfl⟩
    obtain ⟨r₀, hr₀⟩ := hv
    have hseed : ∃ r : Fin P.seedCount,
        ∀ i, i ∉ I → P.message i (z i) r = transcript P xr.1 xr.2 i := by
      refine ⟨r₀, ?_⟩
      intro i hi
      simpa [transcript, extendInput, hi] using congrFun hr₀ i
    obtain ⟨Q, hQc, hQp, hQl⟩ :=
      conditional_restriction P f ρ hcorrect hprivate I z (transcript P xr.1 xr.2) hseed
    obtain ⟨i, hi⟩ := hz Q hQc hQp
    obtain ⟨b, r, hr⟩ := alphabet_has_long Q i (B + 1) hi
    let y' : I → Bool := fun _ => b
    obtain ⟨r', hinside, houtside⟩ := hQl y' r
    let x' : Fin n → Bool := extendInput I z y'
    have hsubset : long xr ⊆ long (x', r') := by
      intro j hj
      have hjI : j ∉ I := by simp [I, hj]
      have hlen := (Finset.mem_filter.mp hj).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      have hmsg := congrArg Subtype.val (houtside j hjI)
      change (P.message j (z j) r').val = (P.message j (xr.1 j) xr.2).val at hmsg
      simpa only [x', extendInput, dif_neg hjI, hmsg] using hlen
    have hinew : i.val ∈ long (x', r') := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      have heq := hinside i
      change (P.message i.val b r').val = (Q.message i b r).val at heq
      simpa only [x', extendInput, dif_pos i.property, y', heq] using hr
    have hinot : i.val ∉ long xr := by
      exact (Finset.mem_sdiff.mp i.property).2
    have hstrict : (long xr).card < (long (x', r')).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsubset, by
        intro heq
        exact hinot (heq.symm ▸ hinew)⟩)
    have hle := hmax (x', r') (Finset.mem_univ _)
    omega
  refine ⟨xr.1, xr.2, ?_⟩
  calc
    (B + 1) * (n - s + 1) ≤ (B + 1) * (long xr).card := Nat.mul_le_mul_left _ hlarge
    _ = ∑ _i ∈ long xr, (B + 1) := by simp [Nat.mul_comm]
    _ ≤ ∑ i ∈ long xr, ((P.message i (xr.1 i) xr.2).val).length := by
      apply Finset.sum_le_sum
      intro i hi
      exact (Finset.mem_filter.mp hi).2
    _ ≤ transcriptLength P xr.1 xr.2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

#print axioms solution
