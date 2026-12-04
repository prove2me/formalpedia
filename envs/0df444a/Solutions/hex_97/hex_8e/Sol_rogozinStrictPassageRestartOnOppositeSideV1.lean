-- Prove2me | solution 1 for rogozinStrictPassageRestartOnOppositeSideV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T21:57:52.753141+00:00
-- url     : https://prove2.me/submissions/947f8135-b1b4-4a4a-aa2e-c1c9ad8e4b27

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (f : NNReal → ℝ) (a x : ℝ) (r : NNReal)
    (hEarly : ∀ t : NNReal, 0 < t → t ≤ r → x + f t ≤ a) :
    let T := firstEntranceTime (fun t (_ : Unit) => f t) x (Ioi a) ()
    let U := firstEntranceTime (fun s (_ : Unit) => f (r+s)-f r) (x+f r) (Ioi a) ()
    (T ≠ ⊤ ↔ U ≠ ⊤) ∧ (T ≠ ⊤ → T.untopD 0 = r + U.untopD 0) := by
  let H := {t : NNReal | 0 < t ∧ a < x + f t}
  let K := {s : NNReal | 0 < s ∧ a < x + f (r+s)}
  let i : NNReal → WithTop NNReal := fun t => ↑t
  let T := sInf (i '' H)
  let U := sInf (i '' K)
  have hDef : firstEntranceTime (fun s (_ : Unit) => f (r+s)-f r) (x+f r) (Ioi a) () = U := by
    unfold firstEntranceTime U
    apply congrArg (fun S : Set NNReal => sInf (i '' S))
    ext s
    change (0 < s ∧ a < x+f r+(f (r+s)-f r)) ↔ (0 < s ∧ a < x+f (r+s))
    rw [show x+f r+(f (r+s)-f r) = x+f (r+s) by ring]
  change (T ≠ ⊤ ↔ _ ≠ ⊤) ∧ (T ≠ ⊤ → T.untopD 0 = r + _)
  rw [hDef]
  have hRight {t : NNReal} (ht : t ∈ H) : r < t := by
    by_contra! hr
    exact (hEarly t ht.1 hr).not_gt ht.2
  have hHK {t : NNReal} (ht : t ∈ H) : t-r ∈ K := by
    have hr := hRight ht
    exact ⟨tsub_pos_of_lt hr, by simpa only [add_tsub_cancel_of_le hr.le] using ht.2⟩
  have hKH {s : NNReal} (hs : s ∈ K) : r+s ∈ H :=
    ⟨hs.1.trans_le (le_add_of_nonneg_left (zero_le : (0:NNReal) ≤ r)), hs.2⟩
  have hTfin : T ≠ ⊤ ↔ H.Nonempty := by
    constructor
    · intro h
      by_contra he
      have hn : H = ∅ := Set.not_nonempty_iff_eq_empty.mp he
      exact h (by simp [T,hn])
    · rintro ⟨t,ht⟩
      exact ne_top_of_le_ne_top WithTop.coe_ne_top (sInf_le (mem_image_of_mem _ ht))
  have hUfin : U ≠ ⊤ ↔ K.Nonempty := by
    constructor
    · intro h
      by_contra he
      have hn : K = ∅ := Set.not_nonempty_iff_eq_empty.mp he
      exact h (by simp [U,hn])
    · rintro ⟨t,ht⟩
      exact ne_top_of_le_ne_top WithTop.coe_ne_top (sInf_le (mem_image_of_mem _ ht))
  have hFin : T ≠ ⊤ ↔ U ≠ ⊤ := by
    rw [hTfin,hUfin]
    exact ⟨fun ⟨t,ht⟩ => ⟨t-r,hHK ht⟩,fun ⟨s,hs⟩ => ⟨r+s,hKH hs⟩⟩
  refine ⟨hFin, fun hT => ?_⟩
  let t := T.untopD 0
  let u := U.untopD 0
  have ht : (t:WithTop NNReal) = T := by
    cases h : T
    · exact (hT h).elim
    · unfold t
      rw [h,WithTop.untopD,WithTop.recTopCoe_coe]
      rfl
  have hu : (u:WithTop NNReal) = U := by
    cases h : U
    · exact ((hFin.mp hT) h).elim
    · unfold u
      rw [h,WithTop.untopD,WithTop.recTopCoe_coe]
      rfl
  change t = r+u
  have hrt : r ≤ t := by
    apply WithTop.coe_le_coe.mp
    rw [ht]
    apply le_sInf
    rintro _ ⟨v,hv,rfl⟩
    exact WithTop.coe_le_coe.mpr (hRight hv).le
  apply le_antisymm
  · have htU : t-r ≤ u := by
      apply WithTop.coe_le_coe.mp
      rw [hu]
      apply le_sInf
      rintro _ ⟨s,hs,rfl⟩
      apply WithTop.coe_le_coe.mpr
      have hs' : t ≤ r+s := by
        apply WithTop.coe_le_coe.mp
        rw [ht]
        exact sInf_le (mem_image_of_mem _ (hKH hs))
      exact (tsub_le_iff_right).2 (by simpa only [add_comm] using hs')
    have ht' := add_le_add_left htU r
    simpa only [tsub_add_cancel_of_le hrt,add_comm u r] using ht'
  · apply WithTop.coe_le_coe.mp
    rw [ht]
    apply le_sInf
    rintro _ ⟨v,hv,rfl⟩
    apply WithTop.coe_le_coe.mpr
    have hv' : u ≤ v-r := by
      apply WithTop.coe_le_coe.mp
      rw [hu]
      exact sInf_le (mem_image_of_mem _ (hHK hv))
    have hv'' := add_le_add_left hv' r
    simpa only [tsub_add_cancel_of_le (hRight hv).le,add_comm u r] using hv''
