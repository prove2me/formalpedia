-- Prove2me | solution 1 for actualLadderLeftCoordinatesAtNewChronologicalRecordV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T00:01:40.34052+00:00
-- url     : https://prove2.me/submissions/7dd9556b-a290-473a-906d-dd9c2b4f4c0f

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Theorems.hex_e6.hex_54.Thm_strictClockPrelevelDetectsOpenMaximumContactsV1
import Theorems.hex_7e.hex_d1.Thm_intermediateLevelFirstStrictPassageIsMaximumContactV1
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

open Set Kyprianou.Ch06
open scoped NNReal
set_option autoImplicit false
open Set Filter Kyprianou.Ch06
open scoped NNReal Topology

private theorem inverseClockLeftAtStrictRecordEqualsLastContactV1
    {Ω : Type} (L : NNReal → Ω → NNReal) (w : Ω) (C : NNReal → Prop)
    (s t : NNReal) (ht : 0 < t) (hC0 : C 0) (hs : 0 < s)
    (hm : Monotone (fun u => L u w)) (hTop : s ≤ L t w)
    (hSupp : ∀ a : NNReal, a < t →
      (L a w < s ↔ ∃ u : NNReal, a < u ∧ u < t ∧ C u)) :
    inverseLocalTimeLeft L s w =
      ((sSup {u : NNReal | u < t ∧ C u} : NNReal) : WithTop NNReal) := by
  classical
  let E : Set NNReal := {u | u < t ∧ C u}
  let g := sSup E
  have hEB : BddAbove E := ⟨t,fun u hu => hu.1.le⟩
  have hEN : E.Nonempty := ⟨0,ht,hC0⟩
  have hgt : g ≤ t := csSup_le hEN (fun u hu => hu.1.le)
  let R : Set (WithTop NNReal) :=
    (fun r : NNReal => inverseLocalTime L r w) '' {r | r < s}
  change inverseLocalTimeLeft L s w = (g : WithTop NNReal)
  rw [inverseLocalTimeLeft,if_neg hs.ne']
  change sSup R = (g : WithTop NNReal)
  have hinvle (r u : NNReal) (h : r < L u w) : inverseLocalTime L r w ≤ (u : WithTop NNReal) :=
    sInf_le ⟨u,h,rfl⟩
  have hinvge (r u : NNReal) (h : L u w ≤ r) : (u : WithTop NNReal) ≤ inverseLocalTime L r w := by
    apply le_sInf
    rintro _ ⟨v,hv,rfl⟩
    exact WithTop.coe_le_coe.mpr (le_of_not_gt (fun hbad => (not_lt_of_ge (h.trans' (hm hbad.le))) hv))
  have hflat (u : NNReal) (hgu : g < u) (hut : u < t) : s ≤ L u w := by
    apply le_of_not_gt
    intro hbad
    obtain ⟨v,huv,hvt,hv⟩ := (hSupp u hut).1 hbad
    exact (not_lt_of_ge (le_csSup hEB (show v ∈ E from ⟨hvt,hv⟩))) (hgu.trans huv)
  refine le_antisymm ?_ ?_
  · apply sSup_le
    rintro _ ⟨r,hr,rfl⟩
    by_cases hEq : g = t
    · rw [hEq]; exact hinvle r t (hr.trans_le hTop)
    · by_contra! h
      have hg' : (g : WithTop NNReal) < min (t : WithTop NNReal) (inverseLocalTime L r w) :=
        lt_min (WithTop.coe_lt_coe.mpr (lt_of_le_of_ne hgt hEq)) h
      obtain ⟨a,ha,hb⟩ := exists_between hg'
      obtain ⟨v,rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt ((hb.trans_le (min_le_left _ _)).trans (WithTop.coe_lt_top _)))
      have hgV : g < v := WithTop.coe_lt_coe.mp ha
      have hVt : v < t := WithTop.coe_lt_coe.mp (hb.trans_le (min_le_left _ _))
      have hrv : r < L v w := hr.trans_le (hflat v hgV hVt)
      exact (not_lt_of_ge (hinvle r v hrv)) (hb.trans_le (min_le_right _ _))
  · by_contra! hq
    obtain ⟨u,hu,hug⟩ := exists_between hq
    obtain ⟨v,rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (hug.trans (WithTop.coe_lt_top _)))
    obtain ⟨a,ha,hva⟩ := exists_lt_of_lt_csSup hEN (WithTop.coe_lt_coe.mp hug)
    have hvt : v < t := hva.trans ha.1
    have h := (hSupp v hvt).2 ⟨a,hva,ha.1,ha.2⟩
    have hsup : inverseLocalTime L (L v w) w ≤ sSup R := le_sSup ⟨L v w,h,rfl⟩
    exact (not_lt_of_ge ((hinvge (L v w) v le_rfl).trans hsup)) hu

private theorem strictPrefixMaximumFromCofinalInverseClockAndNoUnseenRecordV1
    {Ω : Type} (X : NNReal → Ω → ℝ) (w : Ω)
    (τ : NNReal → NNReal) (s g t : NNReal) (hs : 0 < s) (hgt : g ≤ t)
    (hBound : ∀ t : NNReal, BddAbove ((fun u => X u w) '' Icc 0 t))
    (hτ : ∀ u < s, τ u < t)
    (hC : ∀ a < g, ∃ r < s, a ≤ τ r)
    (hFlat : ∀ a, g ≤ a → a < t → runningMaximum X a w = runningMaximum X g w)
    (hAt : g < t → 0 < g →
      (∃ r < s, τ r = g) ∨ (∀ b : ℝ, b < runningMaximum X g w →
        ∃ a < g, b < runningMaximum X a w)) :
    sSup {y : ℝ | ∃ u < s, y = runningMaximum X (τ u) w} =
      sSup {y : ℝ | ∃ a < t, y = X a w} := by
  classical
  let M := fun a : NNReal => runningMaximum X a w
  let A : Set ℝ := {y | ∃ u < s, y = M (τ u)}
  let B : Set ℝ := {y | ∃ a < t, y = X a w}
  have ht : 0 < t := (zero_le : 0 ≤ τ 0).trans_lt (hτ 0 hs)
  have hBn : B.Nonempty := ⟨X 0 w, 0, ht, rfl⟩
  have hAb : A.Nonempty := ⟨M (τ 0),0,hs,rfl⟩
  have hb : BddAbove B := (hBound t).mono (by rintro y ⟨a,ha,rfl⟩; exact ⟨a,⟨zero_le,ha.le⟩,rfl⟩)
  have hN (v : NNReal) : ((fun u => X u w) '' Icc 0 v).Nonempty :=
    ⟨X 0 w,0,⟨le_rfl,zero_le⟩,rfl⟩
  have hMode (a b : NNReal) (hab : a ≤ b) : M a ≤ M b := by
    apply csSup_le_csSup (hBound b) (hN a)
    exact image_mono (Icc_subset_Icc_right hab)
  have hMbound (a : NNReal) (ha : a < t) : M a ≤ sSup B := by
    apply csSup_le (hN a)
    rintro _ ⟨v,hv,rfl⟩
    exact le_csSup hb ⟨v,hv.2.trans_lt ha,rfl⟩
  have hAu : ∀ y ∈ A, y ≤ sSup B := by
    rintro _ ⟨u,hu,rfl⟩
    exact hMbound (τ u) (hτ u hu)
  have hAbdd : BddAbove A := ⟨sSup B,hAu⟩
  have hL (a : NNReal) (ha : a < g) : M a ≤ sSup A := by
    obtain ⟨r,hr,har⟩ := hC a ha
    exact (hMode a (τ r) har).trans (le_csSup hAbdd ⟨r,hr,rfl⟩)
  have hXa (a : NNReal) : X a w ≤ M a :=
    le_csSup (hBound a) ⟨a,⟨zero_le,le_rfl⟩,rfl⟩
  have hMg (h : g < t) : M g ≤ sSup A := by
    by_cases hgo : g = 0
    · rw [hgo]
      exact (hMode 0 (τ 0) zero_le).trans (le_csSup hAbdd ⟨0,hs,rfl⟩)
    · have hg : 0 < g := pos_of_ne_zero hgo
      rcases hAt h hg with ⟨r,hr,he⟩|hh
      · exact le_csSup hAbdd ⟨r,hr,congrArg M he.symm⟩
      · by_contra! hn
        obtain ⟨a,ha,hLa⟩ := hh _ hn
        exact (not_lt_of_ge (hL a ha)) hLa
  change sSup A = sSup B
  refine le_antisymm (csSup_le hAb hAu) (csSup_le hBn ?_)
  rintro _ ⟨a,ha,rfl⟩
  rcases lt_or_ge a g with h | h
  · exact (hXa a).trans (hL a h)
  · exact (hXa a).trans ((hFlat a h ha).le.trans (hMg (h.trans_lt ha)))

private theorem coeUntopDAtFiniteAux (d : NNReal) {z : WithTop NNReal}
    (hz : z ≠ ⊤) : (↑(z.untopD d : NNReal) : WithTop NNReal) = z := by
  obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp hz
  rw [← hv,WithTop.untopD_coe]


/-- Fix one finite own ladder-time label, with its chronological inverse
time first sampled at that label. The preceding chronological maximum
contact and the preceding height are exactly the two left coordinates of
the same bivariate ladder path. -/
theorem solution
    {Ω : Type} (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal) (w : Ω)
    (s t : NNReal) (hs : 0 < s) (ht : 0 < t)
    (hX0 : X 0 w = 0)
    (hR : ∀ t : NNReal, ContinuousWithinAt (fun u => X u w) (Ici t) t)
    (hB : ∀ t : NNReal, BddAbove ((fun u => X u w) '' Icc 0 t))
    (hm : Monotone (fun u => L u w)) (hSupp : HasLocalTimeSupportAtMaximum X L w)
    (hLabel : s = sSup ((fun u => L u w) '' Iio t))
    (hEarlier : ∀ r < s, inverseLocalTime L r w < (t:WithTop NNReal)) :
    let g := sSup {u : NNReal | u < t ∧ X u w = runningMaximum X u w}
    (g < t → 0 < g →
      (∃ r < s, inverseLocalTime L r w = (g:WithTop NNReal)) ∨
        (∀ b : ℝ, b < runningMaximum X g w →
          ∃ a < g, b < runningMaximum X a w)) →
    inverseLocalTimeLeft L s w = (g:WithTop NNReal) ∧
    sSup {y : ℝ | ∃ r < s,
      y = runningMaximum X ((inverseLocalTime L r w).untopD 0) w} =
      sSup {y : ℝ | ∃ a < t, y = X a w} := by
  classical
  dsimp only
  intro hAt
  let M (u : NNReal) := runningMaximum X u w
  let C : Set NNReal := {u : NNReal | u < t ∧ X u w = M u}
  let g := sSup C
  have hAt0 : X 0 w = M 0 := by simp [M,runningMaximum]
  have hCN : C.Nonempty := ⟨0,ht,hAt0⟩
  have hCB : BddAbove C := ⟨t,fun u h => h.1.le⟩
  have hg : g ≤ t := csSup_le hCN (fun u h => h.1.le)
  have hTime :
      inverseLocalTimeLeft L s w = (g:WithTop NNReal) := by
    have h := strictClockPrelevelDetectsOpenMaximumContactsV1 X L w t ht hm hSupp
    rw [← hLabel] at h
    exact inverseClockLeftAtStrictRecordEqualsLastContactV1 L w
      (fun u => X u w = M u) s t ht hAt0 hs hm h.1 h.2
  let τ (r : NNReal) := (inverseLocalTime L r w).untopD 0
  have hTau (r : NNReal) (hr : r < s) : (τ r:WithTop NNReal) = inverseLocalTime L r w :=
    coeUntopDAtFiniteAux _ (ne_top_of_lt ((hEarlier r hr).trans (WithTop.coe_lt_top _)))
  have htau (r : NNReal) (hr : r < s) : τ r < t :=
    WithTop.coe_lt_coe.mp (by simpa only [hTau r hr] using hEarlier r hr)
  have hSup : (sSup ((fun r : NNReal => inverseLocalTime L r w) '' Iio s) :
      WithTop NNReal) = (g:WithTop NNReal) := by
    simpa only [inverseLocalTimeLeft,if_neg hs.ne',Set.Iio] using hTime
  have hC (a : NNReal) (ha : a < g) : ∃ r < s, a ≤ τ r := by
    by_contra! hn
    have hUp : sSup ((fun r : NNReal => inverseLocalTime L r w) '' Iio s) ≤
        (a:WithTop NNReal) := by
      apply sSup_le
      rintro _ ⟨r,hr,rfl⟩
      change inverseLocalTime L r w ≤ (a:WithTop NNReal)
      rw [← hTau r hr,WithTop.coe_le_coe]
      exact (hn r hr).le
    rw [hSup,WithTop.coe_le_coe] at hUp
    exact ha.not_ge hUp
  have hFlat (a : NNReal) (hga : g ≤ a) (hat : a < t) : M a = M g := by
    have hMono : M g ≤ M a := by
      apply csSup_le_csSup (hB a) (show ((fun u => X u w) '' Icc 0 g).Nonempty from
        ⟨X 0 w,0,⟨le_rfl,zero_le⟩,rfl⟩)
      exact image_mono (Icc_subset_Icc_right hga)
    refine le_antisymm ?_ hMono
    by_contra! hlt
    obtain ⟨c,hgc,hca⟩ := exists_between hlt
    obtain ⟨hgt,hTa,_,hCt⟩ := intermediateLevelFirstStrictPassageIsMaximumContactV1
      X w hR hB g a c hgc hca
    exact hgt.not_ge (le_csSup hCB ⟨hTa.trans_lt hat,hCt⟩)
  exact ⟨hTime,strictPrefixMaximumFromCofinalInverseClockAndNoUnseenRecordV1
    X w τ s g t hs hg hB htau hC hFlat fun hgt hg =>
      (hAt hgt hg).imp (fun ⟨r,hr,he⟩ => ⟨r,hr,by dsimp [τ]; rw [he,WithTop.untopD_coe]⟩) id⟩
