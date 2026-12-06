-- Prove2me | solution 1 for ssc_d1_coded_children
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:03.207048+00:00
-- url     : https://prove2.me/submissions/95b469ba-8866-45ee-b61d-1ec93d92ffd0

import Definitions.hex_61.hex_d2.Def_SscModeCodes
import Theorems.hex_56.hex_04.Thm_ssc_d1_weighted_children


theorem solution {R : Type} [CommSemiring R] {r : ℕ} {b : Fin r → ℕ} {m : Fin r → Fin r → ℕ}
    (P : Ssc.D1.Rows (R := R) b m) (L : Ssc.D1.SourceForms (R := R) b m)
    (w : ∀ t s, Fin (m t s) → ℕ) (positive : ∀ t s z, 0 < w t s z)
    (p : ℕ) (precision : (2:R)^p = 0) :
    Ssc.D1.groupsValue P (fun t s z v => (2:R)^(w t s z)*L t s z v) =
      (Finset.univ.filter (fun code : Ssc.D1.ModeCode m p => Ssc.D1.codeWeight w code < p)).sum
        (fun code => (2:R)^(Ssc.D1.codeWeight w code) * Finset.univ.prod (Ssc.D1.codedChild P L code)) := by
  classical
  let old := Finset.univ.filter (fun β : Ssc.D1.Tuple P => Ssc.D1.tupleWeight w β < p)
  let domain := Finset.univ.filter (fun code : Ssc.D1.ModeCode m p => Ssc.D1.codeWeight w code < p)
  let supported := domain.filter (fun code => ∀ t, Ssc.D1.codeMonomial code t ∈ Ssc.D1.possibleModes P t)
  have cap (β : Ssc.D1.Tuple P) (hβ : β ∈ old) (t s : Fin r) (z : Fin (m t s)) :
      (β t).val ⟨s,z⟩ < p+1 := by
    have largest := (Finset.mem_filter.mp hβ).2
    have a := Finset.single_le_sum (f := fun y : Fin (m t s) => w t s y * (β t).val ⟨s,y⟩)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ z)
    have a' := Finset.single_le_sum (f := fun t => Finset.univ.sum
      (fun y : Fin (m t s) => w t s y*(β t).val ⟨s,y⟩)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
    have a'' := Finset.single_le_sum (f := Ssc.D1.sourceWeight w β)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
    exact ((Nat.le_mul_of_pos_left _ (positive t s z)).trans (a.trans (a'.trans a''))).trans_lt
      (Nat.lt_trans largest (Nat.lt_succ_self p))
  let encode := fun (β : Ssc.D1.Tuple P) (hβ : β ∈ old) (t : Fin r) (z : Ssc.D1.Incoming m t) =>
    (⟨(β t).val z, cap β hβ t z.1 z.2⟩ : Fin (p+1))
  have mono (β : Ssc.D1.Tuple P) (hβ : β ∈ old) (t : Fin r) :
      Ssc.D1.codeMonomial (encode β hβ) t = (β t).val := by ext; rfl
  have weight (β : Ssc.D1.Tuple P) (hβ : β ∈ old) :
      Ssc.D1.codeWeight w (encode β hβ) = Ssc.D1.tupleWeight w β := rfl
  let term := fun code : Ssc.D1.ModeCode m p => (2:R)^(Ssc.D1.codeWeight w code) *
    Finset.univ.prod (Ssc.D1.codedChild P L code)
  rw [ssc_d1_weighted_children P L w p precision]
  change old.sum _ = domain.sum term
  calc
    _ = supported.sum term := by
      apply Finset.sum_bij encode
      · intro β hβ
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,?_⟩
        · rw [weight β hβ]; exact (Finset.mem_filter.mp hβ).2
        · intro t
          rw [mono β hβ t]
          exact (β t).property
      · intro β hβ γ hγ same
        funext t
        apply Subtype.ext
        ext z
        exact congrArg Fin.val (congrFun (congrFun same t) z)
      · intro code hc
        obtain ⟨hd,hs⟩ := Finset.mem_filter.mp hc
        let β : Ssc.D1.Tuple P := fun t => ⟨Ssc.D1.codeMonomial code t,hs t⟩
        have hβ : β ∈ old := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hd).2⟩
        exact ⟨β,hβ,by funext t z; apply Fin.ext; rfl⟩
      · intro β hβ
        rw [weight β hβ]
        congr 1
        apply Finset.prod_congr rfl
        intro t _
        unfold Ssc.D1.childValue Ssc.D1.codedChild
        rw [mono β hβ t]
    _ = _ := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro code hd outside
      have missing : ¬∀ t, Ssc.D1.codeMonomial code t ∈ Ssc.D1.possibleModes P t :=
        fun h => outside (Finset.mem_filter.mpr ⟨hd,h⟩)
      obtain ⟨t,ht⟩ := not_forall.mp missing
      have zeroChild : Ssc.D1.codedChild P L code t = 0 := by
        apply Finset.sum_eq_zero
        intro v _
        have absent : Ssc.D1.codeMonomial code t ∉ (P t v).support := fun h =>
          ht (Finset.mem_biUnion.mpr ⟨v,Finset.mem_univ _,h⟩)
        have zero := mt MvPolynomial.mem_support_iff.mpr absent
        rw [not_not] at zero
        rw [zero,zero_mul]
      change (2:R)^(Ssc.D1.codeWeight w code) * Finset.univ.prod (Ssc.D1.codedChild P L code) = 0
      rw [Finset.prod_eq_zero (Finset.mem_univ t) zeroChild, mul_zero]
