-- Prove2me | solution 1 for WatsonPseudodeterminism.MASeparation.LB.preprocess
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:38:16.33991+00:00
-- url     : https://prove2.me/submissions/5b9b8b41-1936-4a21-95a2-9e7ed8d9ebee

import Theorems.hex_3b.hex_8e.Thm_WatsonPseudodeterminism_MASeparation_LB_decompose
import Theorems.hex_37.hex_28.Thm_WatsonPseudodeterminism_MASeparation_ambient_balanced

open WatsonPseudodeterminism.MASeparation WatsonPseudodeterminism.MASeparation.LB

namespace FINALPre

theorem gp_fixed {h n : ℕ} (s : GadgetStructure h n) (p : BlockInput h n × BlockInput h n)
    (hp : p ∈ rectPoints s.rectangle) (i : Fin n) (b : Bool) (hc : s.c i = some b) :
    gadgetPower p.1 p.2 i = b := by
  rcases s.consistent i with ⟨_, _, hci⟩ | ⟨x, y, ha, hb, hc'⟩
  · rw [hci] at hc; cases hc
  · unfold rectPoints GadgetStructure.rectangle at hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have h1 := hp.1 i x ha
    have h2 := hp.2 i y hb
    rw [hc] at hc'
    simp only [Option.some.injEq] at hc'
    simp [gadgetPower, h1, h2, hc']

theorem agrees_flip {h n : ℕ} (s : GadgetStructure h n) (z : Fin n → Bool) (hz : s.Agrees z)
    (j : Fin n) (hj : s.c j = none) : s.Agrees (flipSet z {j}) := by
  intro i b hb
  by_cases hij : i = j
  · subst hij; rw [hj] at hb; cases hb
  · simp [flipSet, hij]; exact hz i b hb

theorem bal_cmp {h n : ℕ} (Q : GadgetRectangle h n) (s : GadgetStructure h n)
    (hQ : StructureBalanced Q s) (z1 z2 : Fin n → Bool) (h1 : s.Agrees z1) (h2 : s.Agrees z2) :
    ((slice Q z1).card : ℝ) ≤ 1.0201 * ((slice Q z2).card : ℝ) := by
  obtain ⟨_, hb⟩ := hQ
  have a1 := (hb z1 h1).2
  have a2 := (hb z2 h2).1
  have : ((rectPoints Q).card : ℝ) / (2 : ℝ) ^ (n - s.width) ≤ 1.01 * (slice Q z2).card := by
    rw [div_le_iff₀ (by norm_num)] at a2; linarith
  linarith

theorem bal_cmp' {h n : ℕ} (Q : GadgetRectangle h n) (hQ : Balanced Q) (z1 z2 : Fin n → Bool) :
    ((slice Q z1).card : ℝ) ≤ 1.0201 * ((slice Q z2).card : ℝ) := by
  have a1 := (hQ z1).2
  have a2 := (hQ z2).1
  have : ((rectPoints Q).card : ℝ) / (2 : ℝ) ^ n ≤ 1.01 * (slice Q z2).card := by
    rw [div_le_iff₀ (by norm_num)] at a2; linarith
  linarith

theorem flip_inj {n : ℕ} (z : Fin n → Bool) (j j' : Fin n) (h : flipSet z {j} = flipSet z {j'}) :
    j = j' := by
  by_contra hne
  have := congrFun h j
  simp [flipSet, hne] at this

theorem card_multiSlice_flip {h n : ℕ} [inst : DecidableEq (Fin n → Bool)] (Q : GadgetRectangle h n)
    (z : Fin n → Bool) (J : Finset (Fin n)) :
    (multiSlice Q (J.image (fun j => flipSet z {j}))).card =
      ∑ j ∈ J, (slice Q (flipSet z {j})).card := by
  classical
  have e : multiSlice Q (J.image (fun j => flipSet z {j})) =
      J.biUnion (fun j => slice Q (flipSet z {j})) := by
    ext p
    simp only [multiSlice, slice, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨hp, j, hj, he⟩; exact ⟨j, hj, hp, he.symm⟩
    · rintro ⟨j, hj, hp, he⟩; exact ⟨hp, j, hj, he.symm⟩
  rw [e, Finset.card_biUnion]
  intro j _ j' _ hne
  show Disjoint _ _
  rw [Finset.disjoint_left]
  intro p h1 h2
  simp only [slice, Finset.mem_filter] at h1 h2
  exact hne (flip_inj z j j' (h1.2.symm.trans h2.2))

theorem multiSlice_right_eq {h n : ℕ} [inst : DecidableEq (Fin n → Bool)] (Q : GadgetRectangle h n)
    (s : GadgetStructure h n) (hQ : Subrectangle Q s.rectangle) (z : Fin n → Bool)
    (hz : s.Agrees z) :
    multiSlice Q ((Finset.univ.filter (fun j : Fin n => n / 2 ≤ j.val)).image
      (fun j => flipSet z {j})) = multiSlice Q (flipJ z s) := by
  classical
  ext p
  simp only [multiSlice, flipJ, rightFree, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨hp, j, hj, he⟩
    refine ⟨hp, j, ⟨hj, ?_⟩, he⟩
    cases hc : s.c j with
    | none => rfl
    | some b =>
      exfalso
      have g1 := gp_fixed s p (hQ hp) j b hc
      have g2 := hz j b hc
      rw [← he] at g1
      simp [flipSet] at g1
      rw [g2] at g1; cases b <;> simp at g1
  · rintro ⟨hp, j, ⟨hj, _⟩, he⟩
    exact ⟨hp, j, hj, he⟩

theorem card_right (n : ℕ) :
    (Finset.univ.filter (fun j : Fin n => n / 2 ≤ j.val)).card = n - n / 2 := by
  have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun j : Fin n => (j : ℕ) < n / 2)
  have h2 : (Finset.univ.filter (fun j : Fin n => (j : ℕ) < n / 2)).card = n / 2 := by
    rw [Fin.card_filter_val_lt]; omega
  simp only [Finset.card_univ, Fintype.card_fin, not_lt] at h1
  omega

theorem card_left (n : ℕ) :
    (Finset.univ.filter (fun j : Fin n => (j : ℕ) < n / 2)).card = n / 2 := by
  rw [Fin.card_filter_val_lt]; omega

theorem card_rightFree {h n : ℕ} (s : GadgetStructure h n) :
    n - n / 2 ≤ (rightFree s).card + s.width := by
  classical
  have hw : s.width = (Finset.univ.filter (fun i => s.c i ≠ none)).card := by
    simp [GadgetStructure.width]
  have hrf : rightFree s = Finset.univ.filter (fun j : Fin n => n / 2 ≤ j.val ∧ s.c j = none) := by
    simp [rightFree]
  rw [hw, hrf, ← card_right n]
  calc (Finset.univ.filter (fun j : Fin n => n / 2 ≤ j.val)).card
      ≤ (Finset.univ.filter (fun j : Fin n => n / 2 ≤ j.val ∧ s.c j = none) ∪
          Finset.univ.filter (fun i => s.c i ≠ none)).card := by
        apply Finset.card_le_card
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hj ⊢
        by_cases hc : s.c j = none
        · exact Or.inl ⟨hj, hc⟩
        · exact Or.inr hc
    _ ≤ _ := Finset.card_union_le _ _

theorem empty_rect (h n : ℕ) : (emptyStructure h n).rectangle = fullRectangle h n := by
  unfold GadgetStructure.rectangle fullRectangle emptyStructure
  simp

theorem empty_width (h n : ℕ) : (emptyStructure h n).width = 0 := by
  simp [GadgetStructure.width, emptyStructure]

theorem rightWeight_flip_pos {n : ℕ} (z : Fin n → Bool) (hz : rightWeight z = 0) (j : Fin n)
    (hj : n / 2 ≤ j.val) : 0 < rightWeight (flipSet z {j}) := by
  unfold rightWeight at *
  have hzj : z j = false := by
    by_contra hc
    have : j ∈ Finset.univ.filter (fun i : Fin n => n / 2 ≤ i.val ∧ z i = true) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hj, by simpa using hc⟩
    rw [Finset.card_eq_zero] at hz
    simp [hz] at this
  apply Finset.card_pos.mpr
  refine ⟨j, ?_⟩
  simp [flipSet, hj, hzj]

theorem rightWeight_z0 (n : ℕ) : rightWeight (zeroOne n) = 0 := by
  unfold rightWeight
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  simp [zeroOne]

theorem leftWeight_z0 (n : ℕ) : leftWeight (zeroOne n) = n / 2 := by
  unfold leftWeight
  have heq : Finset.univ.filter (fun i : Fin n => i.val < n / 2 ∧ zeroOne n i = true) =
      Finset.univ.filter (fun j : Fin n => (j : ℕ) < n / 2) := by
    ext i; simp [zeroOne]
  exact (congrArg Finset.card heq).trans (card_left n)

theorem rpow_d4 (d : ℕ) : (2 : ℝ) ^ (-((d : ℝ) + 4)) = (2 : ℝ) ^ (-(d : ℝ)) / 16 := by
  rw [show -((d : ℝ) + 4) = -(d : ℝ) + -((4 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num) ((4 : ℕ) : ℝ), Real.rpow_natCast]
  norm_num; ring

theorem preprocess_gen (n d : ℕ) (hn : 2 ^ 10 ≤ n) (heven : n % 2 = 0)
    (hnum : 2 * (d : ℝ) ^ 2 + d + 12 ≤ 0.0003 * (n : ℝ))
    (F' : BlockInput (gadgetLength n) n → BlockInput (gadgetLength n) n → Bool)
    (hdense : (2 : ℝ) ^ (-(d : ℝ)) *
        ((slice (fullRectangle (gadgetLength n) n) (zeroOne n)).card : ℝ) ≤
      (((slice (fullRectangle (gadgetLength n) n) (zeroOne n)).filter
        (fun p => F' p.1 p.2 = true)).card : ℝ))
    (hB : GoodApprox (2 * d ^ 2) F' (ValidSet n) (0.01 * (2 : ℝ) ^ (-(d : ℝ)))) :
    ∃ (s : GadgetStructure (gadgetLength n) n) (R : GadgetRectangle (gadgetLength n) n) (k : ℝ),
      s.Agrees (zeroOne n) ∧ StructureBalanced R s ∧
      (2 : ℝ) ^ (-k) * ((slice s.rectangle (zeroOne n)).card : ℝ) ≤ ((slice R (zeroOne n)).card : ℝ) ∧
      (0.7 : ℝ) * ((multiSlice R (flipJ (zeroOne n) s)).card : ℝ) ≤
        (((multiSlice R (flipJ (zeroOne n) s)).filter (fun p => F' p.1 p.2 = true)).card : ℝ) ∧
      k + (s.width : ℝ) / 2 ≤ 2 * (d : ℝ) ^ 2 + d + 12 := by
  classical
  set S := fullRectangle (gadgetLength n) n with hS
  set z0 := zeroOne n with hz0
  set Right := Finset.univ.filter (fun j : Fin n => n / 2 ≤ j.val) with hRight
  set Z0 := Right.image (fun j => flipSet z0 {j}) with hZ0
  set T1 := slice S z0 with hT1
  set T2 := multiSlice S Z0 with hT2
  have hrw : rightWeight z0 = 0 := rightWeight_z0 n
  have hlw : leftWeight z0 = n / 2 := leftWeight_z0 n
  have hhalf : ((n / 2 : ℕ) : ℝ) = (n : ℝ) / 2 := by
    rw [Nat.cast_div (Nat.dvd_of_mod_eq_zero heven) (by norm_num)]; norm_num
  -- validity
  have hV1 : (↑T1 : Set _) ⊆ ValidSet n := by
    intro p hp
    simp only [hT1, slice, Finset.coe_filter, Set.mem_ofPred_eq] at hp
    show liftedFn n p.1 p.2 ≠ none
    unfold liftedFn outerFn
    rw [hp.2, if_pos (Or.inl (by rw [hlw, hhalf]))]; simp
  have hV2 : (↑T2 : Set _) ⊆ ValidSet n := by
    intro p hp
    simp only [hT2, hZ0, hRight, multiSlice, Finset.coe_filter, Set.mem_ofPred_eq,
      Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨_, j, hj, hjz⟩ := hp
    show liftedFn n p.1 p.2 ≠ none
    unfold liftedFn outerFn
    rw [← hjz, if_pos (Or.inr (rightWeight_flip_pos z0 hrw j hj))]; simp
  obtain ⟨P, hPd, e1, e2⟩ := hB T1 T2 hV1 hV2
  -- decomposition
  have hRe : Subrectangle S (emptyStructure (gadgetLength n) n).rectangle := by
    rw [empty_rect]; intro p hp; exact hp
  have hze : (emptyStructure (gadgetLength n) n).Agrees z0 := by
    intro i b hb; simp [emptyStructure] at hb
  have hke : (2 : ℝ) ^ (-(0 : ℝ)) *
      ((slice (emptyStructure (gadgetLength n) n).rectangle z0).card : ℝ) ≤
      ((slice S z0).card : ℝ) := by rw [empty_rect]; simp [hS]
  obtain ⟨qs, hsub, hPtrue, hdisj, hsum, hstruct⟩ :=
    decompose n hn (emptyStructure (gadgetLength n) n) S hRe z0 hze 0 hke P (2 * d ^ 2) d hPd true
  have hbalS : Balanced S := ambient_balanced n n (by omega) le_rfl
  have hS0 : (0 : ℝ) < ((rectPoints S).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨(fun _ _ => false, fun _ _ => false), by
      simp [rectPoints, hS, fullRectangle]⟩
  have hT1pos : (0 : ℝ) < (T1.card : ℝ) := by
    have h1 := (hbalS z0).1
    have : (0 : ℝ) < ((rectPoints S).card : ℝ) / (2 : ℝ) ^ n / 1.01 := by positivity
    rw [hT1]; linarith
  set x : ℝ := (2 : ℝ) ^ (-(d : ℝ)) * (T1.card : ℝ) with hx
  have h2d : (0 : ℝ) < (2 : ℝ) ^ (-(d : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hxpos : 0 < x := mul_pos h2d hT1pos
  set N2 : ℝ := ((n - n / 2 : ℕ) : ℝ) with hN2def
  have hN2 : (n : ℝ) ≤ 2 * N2 := by
    have hnat : n ≤ 2 * (n - n / 2) := by omega
    rw [hN2def]; exact_mod_cast hnat
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hN2pos : 0 < N2 := by linarith
  -- (iv) mass of the packing on z0
  have hP1 : ((T1.filter (fun p => F' p.1 p.2 = true)).card : ℝ) ≤
      ((T1.filter (fun p => P.eval p.1 p.2 = true)).card : ℝ) + (errCount P F' T1 : ℝ) := by
    have : T1.filter (fun p => F' p.1 p.2 = true) ⊆
        T1.filter (fun p => P.eval p.1 p.2 = true) ∪ T1.filter (fun p => P.eval p.1 p.2 ≠ F' p.1 p.2) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_union] at hp ⊢
      by_cases hq : P.eval p.1 p.2 = true
      · exact Or.inl ⟨hp.1, hq⟩
      · right; refine ⟨hp.1, ?_⟩; rw [hp.2]; exact hq
    have h := (Finset.card_le_card this).trans (Finset.card_union_le _ _)
    unfold errCount; exact_mod_cast h
  have e1' : (errCount P F' T1 : ℝ) ≤ 0.02 * x := by
    calc (errCount P F' T1 : ℝ) ≤ _ := e1
      _ = 0.02 * x := by rw [hx]; ring
  have hsum' := hsum
  rw [rpow_d4] at hsum'
  have hsumc : 0.908 * x ≤ ∑ Q ∈ qs, ((slice Q z0).card : ℝ) := by
    have : (2 : ℝ) ^ (-(d : ℝ)) / 16 * (T1.card : ℝ) = x / 16 := by rw [hx]; ring
    have hd' : x ≤ ((T1.filter (fun p => F' p.1 p.2 = true)).card : ℝ) := hdense
    rw [this] at hsum'
    linarith
  -- (ii) size of T2
  have hT2le : (T2.card : ℝ) ≤ N2 * (1.0201 * (T1.card : ℝ)) := by
    have e : ((T2.card : ℕ) : ℝ) = ∑ j ∈ Right, ((slice S (flipSet z0 {j})).card : ℝ) := by
      rw [hT2, hZ0, card_multiSlice_flip]; push_cast; rfl
    rw [e]
    calc ∑ j ∈ Right, ((slice S (flipSet z0 {j})).card : ℝ)
        ≤ ∑ j ∈ Right, 1.0201 * (T1.card : ℝ) :=
          Finset.sum_le_sum (fun j _ => bal_cmp' S hbalS _ z0)
      _ = N2 * (1.0201 * (T1.card : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hRight, card_right n]
  -- (iii) per-rectangle mass on the right flips
  have haQ : ∀ Q ∈ qs, 0.979 * N2 * ((slice Q z0).card : ℝ) ≤ ((multiSlice Q Z0).card : ℝ) := by
    intro Q hQ
    obtain ⟨s', _, hag, hbal, hwid, _⟩ := hstruct Q hQ
    have eq1 := multiSlice_right_eq Q s' hbal.1 z0 hag
    have hcount : ((multiSlice Q Z0).card : ℝ) =
        ∑ j ∈ rightFree s', ((slice Q (flipSet z0 {j})).card : ℝ) := by
      rw [hZ0, eq1]; unfold flipJ; rw [card_multiSlice_flip]; push_cast; rfl
    have hle : ((rightFree s').card : ℝ) * ((slice Q z0).card : ℝ) ≤
        1.0201 * ((multiSlice Q Z0).card : ℝ) := by
      rw [hcount, Finset.mul_sum]
      calc ((rightFree s').card : ℝ) * ((slice Q z0).card : ℝ)
          = ∑ j ∈ rightFree s', ((slice Q z0).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro j hj
          have hjf : s'.c j = none := by simp [rightFree] at hj; exact hj.2
          exact bal_cmp Q s' hbal z0 _ hag (agrees_flip s' z0 hag j hjf)
    have hcr := card_rightFree s'
    have hcr' : N2 ≤ ((rightFree s').card : ℝ) + (s'.width : ℝ) := by
      rw [hN2def]; exact_mod_cast hcr
    rw [empty_width] at hwid
    push_cast at hwid
    have hcard : 0.9994 * N2 ≤ ((rightFree s').card : ℝ) := by linarith
    have hc0 : (0 : ℝ) ≤ ((slice Q z0).card : ℝ) := by positivity
    have := mul_le_mul_of_nonneg_right hcard hc0
    nlinarith
  -- (i) errors
  have hsumb : (∑ Q ∈ qs, (((multiSlice Q Z0).filter (fun p => ¬ F' p.1 p.2 = true)).card : ℝ)) ≤
      (errCount P F' T2 : ℝ) := by
    have hdj : ∀ Q ∈ qs, ∀ Q' ∈ qs, Q ≠ Q' →
        Disjoint ((multiSlice Q Z0).filter (fun p => ¬ F' p.1 p.2 = true))
          ((multiSlice Q' Z0).filter (fun p => ¬ F' p.1 p.2 = true)) := by
      intro Q hQ Q' hQ' hne
      have hd := hdisj Q hQ Q' hQ' hne
      unfold DisjointRectangles at hd
      refine Disjoint.mono ?_ ?_ hd <;>
      · intro p hp
        simp only [multiSlice, Finset.mem_filter] at hp
        exact hp.1.1
    have hc := Finset.card_biUnion (s := qs)
      (t := fun Q => (multiSlice Q Z0).filter (fun p => ¬ F' p.1 p.2 = true))
      (by intro Q hQ Q' hQ' hne; exact hdj Q hQ Q' hQ' hne)
    have hsubset : qs.biUnion (fun Q => (multiSlice Q Z0).filter (fun p => ¬ F' p.1 p.2 = true)) ⊆
        T2.filter (fun p => P.eval p.1 p.2 ≠ F' p.1 p.2) := by
      intro p hp
      simp only [Finset.mem_biUnion, Finset.mem_filter] at hp
      obtain ⟨Q, hQ, hpm, hF⟩ := hp
      simp only [multiSlice, Finset.mem_filter] at hpm
      simp only [Finset.mem_filter, hT2, multiSlice]
      refine ⟨⟨hsub Q hQ hpm.1, hpm.2⟩, ?_⟩
      rw [hPtrue Q hQ p hpm.1]
      intro h; exact hF h.symm
    have := Finset.card_le_card hsubset
    rw [hc] at this
    unfold errCount
    exact_mod_cast this
  -- choose a good rectangle
  have hex : ∃ Q ∈ qs, (((multiSlice Q Z0).filter (fun p => ¬ F' p.1 p.2 = true)).card : ℝ) ≤
      0.3 * ((multiSlice Q Z0).card : ℝ) := by
    by_contra hc
    push Not at hc
    have h1 : ∑ Q ∈ qs, 0.3 * ((multiSlice Q Z0).card : ℝ) ≤
        ∑ Q ∈ qs, (((multiSlice Q Z0).filter (fun p => ¬ F' p.1 p.2 = true)).card : ℝ) :=
      Finset.sum_le_sum (fun Q hQ => (hc Q hQ).le)
    have h2 : ∑ Q ∈ qs, 0.979 * N2 * ((slice Q z0).card : ℝ) ≤
        ∑ Q ∈ qs, ((multiSlice Q Z0).card : ℝ) := Finset.sum_le_sum haQ
    rw [← Finset.mul_sum] at h1 h2
    have h3 : N2 * (0.908 * x) ≤ N2 * ∑ Q ∈ qs, ((slice Q z0).card : ℝ) :=
      mul_le_mul_of_nonneg_left hsumc hN2pos.le
    have e2' : (errCount P F' T2 : ℝ) ≤ 0.02 * ((2 : ℝ) ^ (-(d : ℝ)) * (T2.card : ℝ)) := by
      calc (errCount P F' T2 : ℝ) ≤ _ := e2
        _ = _ := by ring
    have h4 : (2 : ℝ) ^ (-(d : ℝ)) * (T2.card : ℝ) ≤
        (2 : ℝ) ^ (-(d : ℝ)) * (N2 * (1.0201 * (T1.card : ℝ))) :=
      mul_le_mul_of_nonneg_left hT2le h2d.le
    have h5 : (2 : ℝ) ^ (-(d : ℝ)) * (N2 * (1.0201 * (T1.card : ℝ))) = 1.0201 * (N2 * x) := by
      rw [hx]; ring
    have hy : 0 < N2 * x := mul_pos hN2pos hxpos
    nlinarith
  obtain ⟨Q, hQ, hbQ⟩ := hex
  obtain ⟨s', _, hag, hbal, hwid, hdens⟩ := hstruct Q hQ
  refine ⟨s', Q, (0 : ℝ) + ((2 * d ^ 2 : ℕ) : ℝ) + (d : ℝ) + 12 -
      ((s'.width : ℝ) - ((emptyStructure (gadgetLength n) n).width : ℝ)), hag, hbal, hdens, ?_, ?_⟩
  · have eq1 := multiSlice_right_eq Q s' hbal.1 z0 hag
    rw [← eq1]
    have hsplit := Finset.card_filter_add_card_filter_not (s := multiSlice Q Z0)
      (fun p => F' p.1 p.2 = true)
    have hsplit' : (((multiSlice Q Z0).filter (fun p => F' p.1 p.2 = true)).card : ℝ) +
        (((multiSlice Q Z0).filter (fun p => ¬ F' p.1 p.2 = true)).card : ℝ) =
        ((multiSlice Q Z0).card : ℝ) := by exact_mod_cast hsplit
    rw [← hZ0]
    linarith
  · rw [empty_width]
    push_cast
    have : (0 : ℝ) ≤ s'.width := by positivity
    linarith

end FINALPre

open FINALPre in
theorem solution (r d : ℕ) (hr : 10 ^ 4 ≤ r) (hreven : Even r) (hd1 : 24 ≤ d) (hd2 : (d : ℝ) ≤ r / 100)
    (F' : BlockInput (gadgetLength (r * r)) (r * r) → BlockInput (gadgetLength (r * r)) (r * r) → Bool)
    (hdense : (2 : ℝ) ^ (-(d : ℝ)) *
        ((slice (fullRectangle (gadgetLength (r * r)) (r * r)) (zeroOne (r * r))).card : ℝ) ≤
      (((slice (fullRectangle (gadgetLength (r * r)) (r * r)) (zeroOne (r * r))).filter
        (fun p => F' p.1 p.2 = true)).card : ℝ))
    (hB : GoodApprox (2 * d ^ 2) F' (ValidSet (r * r)) (0.01 * (2 : ℝ) ^ (-(d : ℝ)))) :
    ∃ (s : GadgetStructure (gadgetLength (r * r)) (r * r))
      (R : GadgetRectangle (gadgetLength (r * r)) (r * r)) (k : ℝ),
      IterInv r d F' 0 (zeroOne (r * r)) s R k := by
  have hr0 : (10000 : ℝ) ≤ r := by exact_mod_cast hr
  have hn : 2 ^ 10 ≤ r * r := by nlinarith
  have heven : (r * r) % 2 = 0 := Nat.even_iff.mp (Nat.even_mul.mpr (Or.inl hreven))
  have hnR : ((r * r : ℕ) : ℝ) = (r : ℝ) * r := by push_cast; ring
  have hnum : 2 * (d : ℝ) ^ 2 + d + 12 ≤ 0.0003 * ((r * r : ℕ) : ℝ) := by
    have hd0 : (0 : ℝ) ≤ d := by positivity
    have : (d : ℝ) ^ 2 ≤ (r / 100) ^ 2 := pow_le_pow_left₀ hd0 hd2 2
    rw [hnR]; nlinarith
  obtain ⟨s, R, k, h1, h2, h3, h4, h5⟩ := preprocess_gen (r * r) d hn heven hnum F' hdense hB
  refine ⟨s, R, k, rightWeight_z0 _, ?_, h1, h2, h3, h4, by simpa using h5⟩
  rw [leftWeight_z0]; simp
