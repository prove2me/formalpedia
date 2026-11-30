-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.terminalLiveInverseMeshEpochLimitV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T23:20:16.91168+00:00
-- url     : https://prove2.me/submissions/05275f9c-d3bf-4ef4-9b41-6c6b4d1274a8

import Theorems.hex_6a.hex_b5.Thm_Kyprianou_Ch06_terminalLiveMeshRewardLimit
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- The terminal live inverse mesh approaches the last strict-prior maximum contact. -/
theorem solution {Omega : Type} (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal) (w : Omega) (t : NNReal)
    (ht : 0 < t) (h0 : inverseLocalTime L 0 w = 0)
    (hm : Monotone (fun u => L u w))
    (hL : HasLocalTimeSupportAtMaximum X L w) :
    Tendsto (fun h : Real => ∑' n : Nat,
      if inverseLocalTime L (h.toNNReal*(n:NNReal)) w < (t:WithTop NNReal) ∧
        ¬ inverseLocalTime L (h.toNNReal*((n+1:Nat):NNReal)) w < (t:WithTop NNReal)
      then (t:Real)-((((inverseLocalTime L (h.toNNReal*(n:NNReal)) w).untopD 0):NNReal):Real)
      else 0) (nhdsWithin 0 (Ioi 0))
      (nhds ((t:Real)-(lastEpochAtRunningMaximum X t w:Real))) := by
  let S : Set NNReal := {s | inverseLocalTime L s w < (t:WithTop NNReal)}
  let W (s : NNReal) := (t:Real)-((((inverseLocalTime L s w).untopD 0):NNReal):Real)
  let C := insert (0:NNReal) {u : NNReal | u < t ∧ X u w = runningMaximum X u w}
  let g := sSup C
  have hCne : C.Nonempty := ⟨0,mem_insert _ _⟩
  have hCbd : BddAbove C := ⟨t,by
    intro u hu
    rcases mem_insert_iff.mp hu with rfl | hu
    · exact zero_le
    · exact hu.1.le⟩
  have hgt : g ≤ t := csSup_le hCne (fun u hu => by
    rcases mem_insert_iff.mp hu with rfl | hu
    · exact zero_le
    · exact hu.1.le)
  have hlive (s : NNReal) : s ∈ S ↔ ∃ u < t, s < L u w := by
    change inverseLocalTime L s w < (t:WithTop NNReal) ↔ _
    unfold inverseLocalTime
    constructor
    · intro h
      obtain ⟨_,⟨u,hu,rfl⟩,hut⟩ := sInf_lt_iff.mp h
      exact ⟨u,WithTop.coe_lt_coe.mp hut,hu⟩
    · rintro ⟨u,hut,hu⟩
      exact (sInf_le (show (u:WithTop NNReal) ∈ (fun v : NNReal => (v:WithTop NNReal)) ''
        {v | s < L v w} from ⟨u,hu,rfl⟩)).trans_lt (WithTop.coe_lt_coe.mpr hut)
  have hz : 0 ∈ S := by
    change inverseLocalTime L 0 w < (t:WithTop NNReal)
    rw [h0]
    exact_mod_cast ht
  have hd (a b : NNReal) (hab : a ≤ b) (hbs : b ∈ S) : a ∈ S := by
    obtain ⟨u,hut,hu⟩ := (hlive b).mp hbs
    exact (hlive a).mpr ⟨u,hut,hab.trans_lt hu⟩
  have hbound : ∃ B : NNReal, ∀ s ∈ S, s ≤ B := by
    refine ⟨L t w,fun s hs => ?_⟩
    obtain ⟨u,hut,hu⟩ := (hlive s).mp hs
    exact hu.le.trans (hm hut.le)
  have hnext (s : NNReal) (hs : s ∈ S) : ∃ r ∈ S, s < r := by
    obtain ⟨u,hut,hu⟩ := (hlive s).mp hs
    obtain ⟨r,hr,hrt⟩ := exists_between hu
    exact ⟨r,(hlive r).mpr ⟨u,hut,hrt⟩,hr⟩
  have hfin (s : NNReal) (hs : s ∈ S) :
      inverseLocalTime L s w = (↑((inverseLocalTime L s w).untopD 0 : NNReal) : WithTop NNReal) := by
    have hn : inverseLocalTime L s w ≠ ⊤ := ne_of_lt (hs.trans_le le_top)
    obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hn
    rw [← hu,WithTop.untopD_coe]
  have hAnti : AntitoneOn W S := by
    intro a ha b hb hab
    have hle : inverseLocalTime L a w ≤ inverseLocalTime L b w := by
      unfold inverseLocalTime
      exact sInf_le_sInf (image_mono fun u hu => hab.trans_lt hu)
    have hh : (↑((inverseLocalTime L a w).untopD 0 : NNReal) : WithTop NNReal) ≤
        (↑((inverseLocalTime L b w).untopD 0 : NNReal) : WithTop NNReal) :=
      (hfin a ha).symm.trans_le (hle.trans_eq (hfin b hb))
    exact sub_le_sub_left (NNReal.coe_le_coe.mpr (WithTop.coe_le_coe.mp hh)) _
  have hpos : ∀ s ∈ S, 0 ≤ W s := by
    intro s hs
    change inverseLocalTime L s w < (t:WithTop NNReal) at hs
    have hh := (hfin s (show s ∈ S from hs)).symm.trans_lt hs
    exact sub_nonneg.mpr (NNReal.coe_le_coe.mpr (WithTop.coe_lt_coe.mp hh).le)
  obtain ⟨f,hf,hSupport⟩ := hL
  let m := f.measure + ENNReal.ofReal (L 0 w:Real) • Measure.dirac (0:NNReal)
  have hsup : m.support = closure (MaximumContactTimes X w) := hSupport
  have hno : Disjoint (Ioo g t) (MaximumContactTimes X w) := by
    apply disjoint_left.mpr
    intro u hu hc
    have hmem : u ∈ C := mem_insert_of_mem _ ⟨hu.2,hc⟩
    exact (not_le_of_gt hu.1) (le_csSup hCbd hmem)
  have hconst (v u : NNReal) (hgv : g < v) (hvu : v ≤ u) (hut : u < t) :
      L u w = L v w := by
    have hs : Ioc v u ⊆ m.supportᶜ := by
      intro a ha
      rw [hsup,mem_compl_iff]
      intro hac
      have hn : Ioo g t ∈ 𝓝 a := Ioo_mem_nhds (hgv.trans ha.1) (ha.2.trans_lt hut)
      obtain ⟨z,hz,hc⟩ := mem_closure_iff_nhds.mp hac _ hn
      exact disjoint_left.mp hno hz hc
    have hzero := measure_mono_null hs m.measure_compl_support
    change (f.measure + _ ) (Ioc v u) = 0 at hzero
    rw [Measure.add_apply] at hzero
    have hh := (add_eq_zero.mp hzero).1
    rw [f.measure_Ioc] at hh
    have hle := ENNReal.ofReal_eq_zero.mp hh
    exact_mod_cast (show (L u w:Real) = (L v w:Real) by
      simpa only [hf] using le_antisymm (sub_nonpos.mp hle) (f.mono hvu))
  have hUpper (s : NNReal) (hs : s ∈ S) :
      (inverseLocalTime L s w).untopD 0 ≤ g := by
    by_contra! hlt
    let r := (inverseLocalTime L s w).untopD 0
    have hrt : r < t := by
      change inverseLocalTime L s w < (t:WithTop NNReal) at hs
      exact WithTop.coe_lt_coe.mp ((hfin s (show s ∈ S from hs)).symm.trans_lt hs)
    obtain ⟨v,hgv,hvr⟩ := exists_between hlt
    obtain ⟨u,hut,hsu⟩ := (hlive s).mp hs
    have hru : r ≤ u := by
      have hh : inverseLocalTime L s w ≤ (u:WithTop NNReal) :=
        sInf_le ⟨u,hsu,rfl⟩
      exact WithTop.coe_le_coe.mp ((hfin s hs).symm.trans_le hh)
    have hsv : L v w ≤ s := by
      by_contra! hh
      have hle : inverseLocalTime L s w ≤ (v:WithTop NNReal) :=
        sInf_le ⟨v,hh,rfl⟩
      exact (not_le_of_gt hvr) (WithTop.coe_le_coe.mp ((hfin s hs).symm.trans_le hle))
    exact (not_lt_of_ge (by rw [hconst v u hgv (hvr.le.trans hru) hut]; exact hsv)) hsu
  have hLower (r : NNReal) (hr : r < g) :
      ∃ s ∈ S, r ≤ (inverseLocalTime L s w).untopD 0 := by
    obtain ⟨c,hc,hrc⟩ := (lt_csSup_iff hCbd hCne).mp hr
    rcases mem_insert_iff.mp hc with hc | hc
    · subst c
      exact (not_lt_of_ge (show 0 ≤ r from zero_le) hrc).elim
    obtain ⟨u,hcu,hut⟩ := exists_between hc.1
    have hcs : c ∈ m.support := by
      rw [hsup]
      exact subset_closure hc.2
    have hmass : 0 < m (Ioc r u) :=
      (Measure.mem_support_iff_forall c |>.mp hcs _ (mem_of_superset
        (Ioo_mem_nhds hrc hcu) Ioo_subset_Ioc_self))
    have hdirac : (ENNReal.ofReal (L 0 w:Real) • Measure.dirac (0:NNReal)) (Ioc r u) = 0 := by
      rw [Measure.smul_apply,Measure.dirac_apply' _ measurableSet_Ioc]
      simp [show ¬ (0:NNReal) ∈ Ioc r u from fun h => not_lt_of_ge (show 0 ≤ r from zero_le) h.1]
    change 0 < (f.measure + _) (Ioc r u) at hmass
    rw [Measure.add_apply,hdirac,add_zero,f.measure_Ioc,ENNReal.ofReal_pos] at hmass
    have hclock : L r w < L u w := by
      exact_mod_cast (show (L r w:Real) < (L u w:Real) by
        simpa only [hf] using sub_pos.mp hmass)
    let s := L r w
    have hs : s ∈ S := (hlive s).mpr ⟨u,hut,hclock⟩
    refine ⟨s,hs,?_⟩
    have hle : (r:WithTop NNReal) ≤ inverseLocalTime L s w := by
      apply le_sInf
      rintro _ ⟨v,hv,rfl⟩
      apply WithTop.coe_le_coe.mpr
      by_contra! h
      exact not_lt_of_ge (hm h.le) hv
    exact WithTop.coe_le_coe.mp (hle.trans_eq (hfin s hs))
  have hwne : (W '' S).Nonempty := ⟨W 0,0,hz,rfl⟩
  have hwb : BddBelow (W '' S) := ⟨0,by rintro _ ⟨s,hs,rfl⟩; exact hpos s hs⟩
  have heq : sInf (W '' S) = (t:Real)-(g:Real) := by
    apply le_antisymm
    · by_contra! h
      have hle := csInf_le hwb (show W 0 ∈ W '' S from ⟨0,hz,rfl⟩)
      have hW0 : W 0 = (t:Real) := by simp [W,h0]
      rw [hW0] at hle
      have hgpos : (0:Real) < (g:Real) := by linarith
      let r : NNReal := (max 0 ((t:Real)-sInf (W '' S))/2 + (g:Real)/2).toNNReal
      have hrnon : 0 ≤ max 0 ((t:Real)-sInf (W '' S))/2 + (g:Real)/2 := by positivity
      have hrco : (r:Real) = max 0 ((t:Real)-sInf (W '' S))/2 + (g:Real)/2 :=
        Real.coe_toNNReal _ hrnon
      have hh : max 0 ((t:Real)-sInf (W '' S)) < (g:Real) := max_lt hgpos (by linarith)
      have hrg : r < g := NNReal.coe_lt_coe.mp (by rw [hrco]; linarith)
      obtain ⟨s,hs,hrs⟩ := hLower r hrg
      have hle' := csInf_le hwb (show W s ∈ W '' S from ⟨s,hs,rfl⟩)
      have hval := NNReal.coe_le_coe.mpr hrs
      rw [hrco] at hval
      change sInf (W '' S) ≤ (t:Real)-((((inverseLocalTime L s w).untopD 0):NNReal):Real) at hle'
      have hh' := le_max_right 0 ((t:Real)-sInf (W '' S))
      linarith
    · apply le_csInf hwne
      rintro _ ⟨s,hs,rfl⟩
      exact sub_le_sub_left (NNReal.coe_le_coe.mpr (hUpper s hs)) _
  change Tendsto (fun h : Real => ∑' n : Nat, if h.toNNReal*(n:NNReal) ∈ S ∧
    h.toNNReal*((n+1:Nat):NNReal) ∉ S then W (h.toNNReal*(n:NNReal)) else 0)
    (nhdsWithin 0 (Ioi 0)) (nhds ((t:Real)-(g:Real)))
  rw [← heq]
  apply (terminalLiveMeshRewardLimit S W hz hd hbound hnext hAnti hpos).congr
  intro h
  apply tsum_congr
  intro n
  split_ifs <;> rfl
