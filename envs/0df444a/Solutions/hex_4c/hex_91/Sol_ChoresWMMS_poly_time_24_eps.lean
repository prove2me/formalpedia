-- Prove2me | solution 1 for ChoresWMMS.poly_time_24_eps
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:47:43.004021+00:00
-- url     : https://prove2.me/submissions/dbfef489-36a5-4047-96b4-3cb2fc18a58c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_48.hex_bf.Thm_ChoresWMMS_theorem_2
import Theorems.hex_4c.hex_92.Thm_ChoresWMMS_exists_twelve_wmms
import Theorems.hex_a3.hex_6e.Thm_SetCoverThreshold_SetCover_SCT_mealy_polyTime
import Theorems.hex_80.hex_c3.Thm_CookPvsNP_polyTimeComputable_tagged_pair
import Theorems.hex_02.hex_8c.Thm_CookPvsNP_polyTimeComputable_comp

set_option autoImplicit false

namespace ChoresWMMS.PT24

open SetCoverThreshold.SetCover.SCT

/-- Mealy transducer for the identity. -/
def idδ : Unit → Bool → Unit × List Bool := fun _ b => ((), [b])

/-- Mealy transducer emitting `s` on the first symbol and nothing afterwards. -/
def constδ (s : List Bool) : Bool → Bool → Bool × List Bool :=
  fun q _ => (true, if q then [] else s)

/-- Mealy transducer erasing the tags of a tagged pair. -/
def untagδ : Unit → Option (Bool ⊕ Bool) → Unit × List Bool
  | _, none => ((), [])
  | _, some (Sum.inl b) => ((), [b])
  | _, some (Sum.inr b) => ((), [b])

theorem mealy_id (x : List Bool) : mealy idδ () x = x := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [mealy, idδ, ih]

theorem mealy_const_true (s x : List Bool) : mealy (constδ s) true x = [] := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [mealy, constδ, ih]

theorem mealy_const (s : List Bool) (b : Bool) (x : List Bool) :
    mealy (constδ s) false (b :: x) = s := by
  simp [mealy, constδ, mealy_const_true]

theorem mealy_untag_inl (x l : List Bool) :
    mealy untagδ () (x.map (some ∘ Sum.inl) ++ l.map (some ∘ Sum.inr)) = x ++ l := by
  induction x with
  | nil =>
    simp only [List.map_nil, List.nil_append]
    induction l with
    | nil => rfl
    | cons b l ih => simp [mealy, untagδ, ih]
  | cons b x ih => simp [mealy, untagδ, ih]

theorem mealy_untag (x y : List Bool) :
    mealy untagδ () (x.map (some ∘ Sum.inl) ++ none :: y.map (some ∘ Sum.inr)) = x ++ y := by
  induction x with
  | nil =>
    simp only [List.map_nil, List.nil_append]
    show (untagδ () none).2 ++ mealy untagδ (untagδ () none).1 _ = _
    simp only [untagδ, List.nil_append]
    have := mealy_untag_inl [] y
    simpa using this
  | cons b x ih => simp [mealy, untagδ, ih]

/-- `x ↦ x ++ s` on nonempty inputs, as a composition of Mealy transducers. -/
def appendConst (s : List Bool) : List Bool → List Bool :=
  mealy untagδ () ∘ fun x =>
    (mealy idδ () x).map (some ∘ Sum.inl) ++ none :: (mealy (constδ s) false x).map (some ∘ Sum.inr)

theorem appendConst_poly (s : List Bool) : CookPvsNP.PolyTimeComputable (appendConst s) := by
  apply CookPvsNP.polyTimeComputable_comp
  · exact CookPvsNP.polyTimeComputable_tagged_pair _ _ (mealy_polyTime idδ ())
      (mealy_polyTime (constδ s) false)
  · exact mealy_polyTime untagδ ()

theorem appendConst_eq (s : List Bool) (b : Bool) (x : List Bool) :
    appendConst s (b :: x) = (b :: x) ++ s := by
  simp only [appendConst, Function.comp]
  rw [mealy_id, mealy_const, mealy_untag]

theorem encNat_ne_nil (a : ℕ) : RatInstance.encNat a ≠ [] := by
  simp [RatInstance.encNat]

theorem code_ne_nil (I : RatInstance) : I.code ≠ [] := by
  simp only [RatInstance.code]
  intro h
  simp only [List.append_eq_nil_iff] at h
  exact encNat_ne_nil _ h.1.1.1

end ChoresWMMS.PT24

open ChoresWMMS ChoresWMMS.RatInstance in
theorem solution (ϵ : ℝ) (hϵ : 0 < ϵ) :
    ∃ F : List Bool → List Bool, CookPvsNP.PolyTimeComputable F ∧
      ∀ I : RatInstance, I.toInstance.Valid →
        ∃ A : Fin I.m → Fin (I.nPred + 1), F I.code = allocationCode A ∧
          IsApproxWMMS I.toInstance (24 + ϵ) A := by
  obtain ⟨F, hF, hFspec⟩ := ChoresWMMS.theorem_2 ϵ hϵ
  refine ⟨F ∘ PT24.appendConst (encRat (12 : ℚ)), CookPvsNP.polyTimeComputable_comp _ _
    (PT24.appendConst_poly _) hF, ?_⟩
  intro I hI
  obtain ⟨A0, hA0⟩ := ChoresWMMS.exists_twelve_wmms (Fin (I.nPred + 1)) (Fin I.m) I.toInstance hI
  have hex : ∃ A : Fin I.m → Fin (I.nPred + 1), IsApproxWMMS I.toInstance (((12 : ℚ) : ℝ)) A :=
    ⟨A0, by norm_num; exact hA0⟩
  obtain ⟨A, hAF, hAw⟩ := hFspec I 12 hI (by norm_num) hex
  refine ⟨A, ?_, ?_⟩
  · have hne := PT24.code_ne_nil I
    obtain ⟨b, x, hbx⟩ := List.exists_cons_of_ne_nil hne
    simp only [Function.comp]
    rw [hbx, PT24.appendConst_eq, ← hbx]
    exact hAF
  · have h24 : (2 : ℝ) * (((12 : ℚ) : ℝ)) + ϵ = 24 + ϵ := by norm_num
    rw [h24] at hAw
    exact hAw
