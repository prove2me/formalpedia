-- Prove2me | solution 1 for APFB06.family_charge_of_record_bill
-- status  : ACCEPTED   (prove)
-- author  : @FiniteUniverse
-- created : 2026-12-01T03:05:33.35625+00:00
-- url     : https://prove2.me/submissions/9b8935b3-efee-40b0-9546-697a49ba229f

import Theorems.hex_9c.hex_98.Thm_APFB05_novel_chain_bound_stagewise
import Theorems.hex_d0.hex_a4.Thm_APFB06_marginalFloor_of_recordBill
set_option autoImplicit false
open APFPaper1.Continuation APFPaper1.Source
open APFB06

theorem solution
    {Context : Type*} {Frag : Context → Context → Type*} {Raw R Record : Context → Type*}
    [∀ g, DecidableEq (Record g)]
    (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
    (resource : (g : Context) → WordFrom Frag g → R g)
    (calibration : (g : Context) → R g → NNReal) (C : Context → NNReal)
    (D : (g : Context) → Set (APFB01.PhysicalState (Cont step resource calibration C g) → Bool))
    [∀ g, DecidableEq (Task (Cont step resource calibration C g) (D g))]
    (protocols : (g : Context) → Set (WordFrom Frag g))
    (J : (g : Context) → Finset (Task (Cont step resource calibration C g) (D g)) →
      Set {p // p ∈ protocols g})
    (actualJoint : Set (Sigma fun g => OriginalAlignment (Cont step resource calibration C g) (D g)))
    (keptFrag : (g h k : Context) → Frag h k → Finset (Record g))
    (sufficient : (g : Context) → {p // p ∈ protocols g} → Set (Record g) →
      Task (Cont step resource calibration C g) (D g) → Prop)
    (usesToRealize : (g : Context) → {p // p ∈ protocols g} →
      Task (Cont step resource calibration C g) (D g) → Set (Record g) → Prop)
    (epsilon : Context → ℝ)
    (hB06 : OccupancyAndRecordBill step resource calibration C D protocols J actualJoint keptFrag epsilon)
    (g : Context) (n : ℕ) (S : ℕ → Finset (Task (Cont step resource calibration C g) (D g)))
    (d : ℕ → Task (Cont step resource calibration C g) (D g)) (h0 : S 0 = ∅)
    (hstep : ∀ i < n, S (i + 1) = insert (d i) (S i))
    (hnovel : ∀ i < n, supportNovel (fun (p : {q // q ∈ protocols g}) => resource g p.val) (calibration g)
      (fun (p : {q // q ∈ protocols g}) => (↑(keptByFragments keptFrag g p.val.2) : Set (Record g)))
      (sufficient g) (usesToRealize g) (S i) (d i))
    (hadm : ∀ i ≤ n, familyAdmissible (fun (p : {q // q ∈ protocols g}) => resource g p.val) (calibration g)
      (fun (p : {q // q ∈ protocols g}) => (↑(keptByFragments keptFrag g p.val.2) : Set (Record g)))
      (sufficient g) (usesToRealize g) (C g) (S i)) :
    ((S n).card : ℝ) * epsilon g ≤ (C g : ℝ) := by
  have hF := APFB06.marginalFloor_of_recordBill step resource calibration C D protocols J actualJoint keptFrag sufficient usesToRealize epsilon hB06
  obtain ⟨hcost, _⟩ := APFB05.novel_chain_bound_stagewise _ _ _ _ _ _ _ _ hF g n S d hstep (fun _ _ => True.intro) hnovel hadm
  have hcard : (S n).card ≤ n := by
    have key : ∀ k : ℕ, k ≤ n → (S k).card ≤ k := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [h0, Finset.card_empty]
      | succ k ih =>
        intro hk
        have hk' : k < n := hk
        rw [hstep k hk']
        exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (ih (Nat.le_of_lt hk')))
    exact key n le_rfl
  have hc : ((S n).card : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hcard
  exact ((mul_le_mul_of_nonneg_right hc (hF g).1.le).trans hcost).trans (hadm n le_rfl).2
