-- Prove2me | solution 1 for cross_layer_five_point_minimum_count_and_orbit
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T07:36:55.402561+00:00
-- url     : https://prove2.me/submissions/b1847f26-78e5-40f0-94df-590e2dced203

import Definitions.hex_15.hex_fa.Def_B66P0302Schedules1
import Definitions.hex_68.hex_ea.Def_B66P0302Schedules2
import Definitions.hex_72.hex_2e.Def_B66P0302Schedules3
import Definitions.hex_a3.hex_93.Def_B66P0302Schedules4
import Definitions.hex_e7.hex_f7.Def_B66P0302Schedules5
import Definitions.hex_55.hex_48.Def_B66P0302Schedules6
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Range
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Dedup
import Mathlib.Data.Fintype.Powerset

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

namespace P0302

private def scheduledCases : List ScheduledPattern := [case_5_0, case_4_0, case_4_1, case_4_2, case_4_3, case_4_4, case_4_5, case_4_6, case_4_7, case_4_8, case_4_9, case_4_10, case_4_11, case_3_0, case_4_12, case_3_1, case_3_2, case_3_3, case_3_4, case_4_13, case_3_5, case_3_6, case_3_7, case_3_8, case_4_14, case_3_9, case_3_10, case_3_11, case_3_12, case_4_15, case_3_13, case_3_14, case_3_15, case_3_16, case_3_17, case_2_0, case_2_1, case_4_16, case_3_18, case_3_19, case_3_20, case_3_21, case_2_2, case_2_3, case_1_0]

private theorem layoutsCorrect : scheduledCases = ((patterns 5).filter orderedPattern).map
      (fun p=>(p,tabulateSchedule (compileSchedules p))) := by
  have keys : scheduledCases.map Prod.fst = (patterns 5).filter orderedPattern := by
    decide +kernel
  change scheduledCases = ((patterns 5).filter orderedPattern).map fillSchedule
  rw [←keys,List.map_map]
  simp only [scheduledCases,List.map_cons,List.map_nil,Function.comp_apply,
    layout_5_0,layout_4_0,layout_4_1,layout_4_2,layout_4_3,layout_4_4,layout_4_5,
    layout_4_6,layout_4_7,layout_4_8,layout_4_9,layout_4_10,layout_4_11,layout_3_0,
    layout_4_12,layout_3_1,layout_3_2,layout_3_3,layout_3_4,layout_4_13,layout_3_5,
    layout_3_6,layout_3_7,layout_3_8,layout_4_14,layout_3_9,layout_3_10,layout_3_11,
    layout_3_12,layout_4_15,layout_3_13,layout_3_14,layout_3_15,layout_3_16,layout_3_17,
    layout_2_0,layout_2_1,layout_4_16,layout_3_18,layout_3_19,layout_3_20,layout_3_21,
    layout_2_2,layout_2_3,layout_1_0]

private theorem allScheduledCases : scheduledCases.all (fun t=>prunedCheck t.1 t.2)=true := by
  simp only [scheduledCases,List.all_cons,List.all_nil,Bool.true_and,check_5_0, check_4_0, check_4_1, check_4_2, check_4_3, check_4_4, check_4_5, check_4_6, check_4_7, check_4_8, check_4_9, check_4_10, check_4_11, check_3_0, check_4_12, check_3_1, check_3_2, check_3_3, check_3_4, check_4_13, check_3_5, check_3_6, check_3_7, check_3_8, check_4_14, check_3_9, check_3_10, check_3_11, check_3_12, check_4_15, check_3_13, check_3_14, check_3_15, check_3_16, check_3_17, check_2_0, check_2_1, check_4_16, check_3_18, check_3_19, check_3_20, check_3_21, check_2_2, check_2_3, check_1_0]

private theorem checked_ingress (p : Pattern) (P : p∈patterns 5) (O : orderedPattern p=true) :
    prunedCheck p (tabulateSchedule (compileSchedules p))=true := by
  have H : (p,tabulateSchedule (compileSchedules p))∈scheduledCases := by
    rw [layoutsCorrect]
    exact List.mem_map.2 ⟨p,List.mem_filter.2 ⟨P,O⟩,rfl⟩
  exact List.all_eq_true.1 allScheduledCases _ H

end P0302

namespace P0302

/-- A five-point set is analyzed after an occupancy-ordered enumeration;
the row calculation still includes every zero-sum four-element subset. -/
private theorem five_repair_classification (xs : List RawPoint) (X : ∀ p∈xs,p.1<16 ∧ 0<p.2)
    (N : xs.Nodup) (L : xs.length=5) (O : layerBlockOrder (xs.map Prod.snd)=true) :
    crossRepairs xs=goodSupportShape xs := by
  obtain ⟨r,F,ys,Y,E⟩ := normalize_list xs X
  have B (p : RawPoint) (P : p∈ys) : p.2<2^r := ((normalized_bounded Y).2 p P).2.2
  have D : ys.Nodup := List.Nodup.of_map F.decode (E.symm ▸ N)
  have K : ys.length=5 := by rw [←E,List.length_map] at L; exact L
  have U : layerBlockOrder (ys.map Prod.snd)=true := by
    rw [←layerOrder_normalized F ys B,E]
    exact O
  obtain ⟨p,P,W⟩ := normalized_pattern Y
  have W' : orderedPattern (r,p)=true := (payload_ordered (r,p) ys W).symm.trans U
  have Certificate := checked_ingress (r,p) (K ▸ P) W'
  rw [←E,crossRepairs_normalized F ys B,goodShape_normalized F ys B]
  exact prunedCheck_valid (r,p) _ rfl Certificate ys W D

private theorem raw_exterior {q : ℕ} (xs : List (Ambient q)) (X : ∀ p∈xs,p.2≠zeroLayer q) :
    ∀ p∈xs.map rawAmbient,p.1<16 ∧ 0<p.2 := by
  intro p P
  obtain ⟨a,A,rfl⟩ := List.mem_map.1 P
  exact ⟨a.1.isLt,Nat.pos_of_ne_zero (fun eq=>X a A (Fin.ext eq))⟩

private theorem family_exact (q : ℕ) : fiveRepairSupports q=(quotientCoordinates q).image externalSupport := by
  classical
  ext s
  constructor
  · intro H
    have ⟨card,⟨xs,E,N,X,O,R⟩⟩ : s.card=5 ∧ CrossRepairSupport s := (Finset.mem_filter.1 H).2
    have L : (xs.map rawAmbient).length=5 := by
      rw [List.length_map,←List.toFinset_card_of_nodup N,E,card]
    have T := five_repair_classification (xs.map rawAmbient) (raw_exterior xs X) (N.map rawAmbient_inj) L O
    rw [←E]
    exact shape_to_counted N X (T.symm.trans R)
  · intro H
    obtain ⟨w,W,E⟩ := Finset.mem_image.1 H
    obtain ⟨xs,T,N,L,X,O,S⟩ := shape_of_counted w W
    have C : s.card=5 := E ▸ external_support_has_five w W
    have R := five_repair_classification (xs.map rawAmbient) (raw_exterior xs X) (N.map rawAmbient_inj)
      (by simpa only [List.length_map] using L) O
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,C,⟨xs,T.trans E,N,X,O,R.trans S⟩⟩

private theorem crossed_lower {q : ℕ} (s : Finset (Ambient q)) (S : CrossRepairSupport s) : 5≤s.card := by
  obtain ⟨xs,E,N,X,_,C⟩ := S
  by_contra! h
  have L : (xs.map rawAmbient).length<5 := by
    rw [List.length_map,←List.toFinset_card_of_nodup N,E]
    exact h
  have U := no_short_cross_repair (xs.map rawAmbient) (raw_exterior xs X) (N.map rawAmbient_inj) L
  rw [C] at U
  contradiction

end P0302

open P0302

/-- The minimum is attained, the number counts unordered five-point sets,
and the whole minimum family is a single base-preserving affine orbit. -/
theorem solution (q : ℕ) (hq : 2 ≤ q) :
    (∀ s : Finset (Ambient q), CrossRepairSupport s → 5 ≤ s.card) ∧
    (∃ s : Finset (Ambient q), CrossRepairSupport s ∧ s.card = 5) ∧
    (fiveRepairSupports q).card = 11520 * (2^q - 1) * (2^q - 2) ∧
    (∀ s ∈ fiveRepairSupports q, ∀ t ∈ fiveRepairSupports q,
      ∃ e : Equiv.Perm (Ambient q), IsAmbientAffine e ∧
        (baseSupport q).image e = baseSupport q ∧ s.image e = t) := by
  classical
  have Eq := family_exact q
  have pairCount : matchingDifferencePairs.card=90 := by decide +kernel
  refine ⟨crossed_lower,?_,?_,?_⟩
  · let w := referenceCoordinates q hq
    have W := reference_mem q hq
    have H : externalSupport w∈fiveRepairSupports q := by
      rw [Eq]
      exact Finset.mem_image.2 ⟨w,W,rfl⟩
    exact ⟨externalSupport w,(Finset.mem_filter.1 H).2.2,external_support_has_five w W⟩
  · rw [Eq,external_support_count q pairCount]
  · intro s HS t HT
    rw [Eq] at HS HT
    obtain ⟨w,W,rfl⟩ := Finset.mem_image.1 HS
    obtain ⟨v,V,rfl⟩ := Finset.mem_image.1 HT
    exact counted_support_orbit hq w v W V
