-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_cost_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-15T22:03:12.742621+00:00
-- url     : https://prove2.me/submissions/cba9a537-0749-4943-a8b7-a253ac0d8b7c

import Definitions.hex_29.hex_28.Def_AdaptiveRefresh_Main_Reduction_SchedulerCosts
import Theorems.hex_5f.hex_4d.Thm_AdaptiveRefresh_Main_Reduction_piece_batch_specifications

set_option autoImplicit false

open private graphIDs from Definitions.hex_29.hex_28.Def_AdaptiveRefresh_Main_Reduction_SchedulerCosts

namespace AdaptiveRefresh.Main.Reduction

theorem batches_pieceEditRecords_sum_of_decode : (∀ {fuel : ℕ} {rows : Graph} {edits : List PieceEdit}
    (h : decodeEdits fuel rows = some edits),
    (edits.map pieceEditRecords).sum = rows.length) :=
  piece_batch_specifications.2.2.2.2.2.2.2.2.2

theorem ChildWorkAccount.work_le_records (a : ChildWorkAccount) {initRate deletionRate : ℕ}
    (hInit : a.startupWork ≤ initRate * a.creationRecords)
    (hIdle : a.deletions = 0 → a.deletionWork = 0)
    (hDelete : a.deletionWork ≤ deletionRate * (a.deletions + 1)) :
    a.work ≤ max initRate (2 * deletionRate) * a.records := by
  let rate := max initRate (2 * deletionRate)
  have hStartup : a.startupWork ≤ rate * a.creationRecords :=
    hInit.trans (Nat.mul_le_mul_right _ (le_max_left _ _))
  have hUpdate : a.deletionWork ≤ rate * a.deletions := by
    by_cases hZero : a.deletions = 0
    · simp [hIdle hZero, hZero]
    · calc
        _ ≤ deletionRate * (a.deletions + 1) := hDelete
        _ ≤ deletionRate * (2 * a.deletions) := Nat.mul_le_mul_left _ (by omega)
        _ = (2 * deletionRate) * a.deletions := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (le_max_right _ _)
  unfold ChildWorkAccount.work ChildWorkAccount.records
  rw [Nat.mul_add]
  exact Nat.add_le_add hStartup hUpdate

theorem scheduler_child_work_bound (accounts : List ChildWorkAccount)
    {initRate deletionRate budget : ℕ}
    (hRecords : (accounts.map ChildWorkAccount.records).sum ≤ budget)
    (hChild : ∀ a ∈ accounts,
      a.startupWork ≤ initRate * a.creationRecords ∧
      (a.deletions = 0 → a.deletionWork = 0) ∧
      a.deletionWork ≤ deletionRate * (a.deletions + 1)) :
    (accounts.map ChildWorkAccount.work).sum ≤ max initRate (2 * deletionRate) * budget := by
  apply le_trans _ (Nat.mul_le_mul_left _ hRecords)
  clear hRecords
  induction accounts with
  | nil => simp
  | cons a as ih =>
    obtain ⟨hi, hz, hd⟩ := hChild a (by simp)
    have hHead := a.work_le_records hi hz hd
    have hTail := ih (fun b hb => hChild b (List.mem_cons_of_mem a hb))
    simpa only [List.map_cons, List.sum_cons, Nat.mul_add] using Nat.add_le_add hHead hTail

theorem scheduler_child_callback_charge {bits regs virtual stores gap ticks : ℕ}
    (writes : stores ≤ virtual)
    (bound : ticks ≤ (virtual*(4*bits+18)+2)+(regs*(4*bits+11)+24)+
      (12*bits+46+gap*(3+(28*bits+197))+stores*(23+2*(1+(bits+4)*(11+4*(bits+4)))+(28*bits+197)))) :
    ticks ≤ 768*(regs+1)*(bits+1)^2*(virtual+gap+1) := by
  have rate : 4*bits+18 + (3+(28*bits+197)) +
      (23+2*(1+(bits+4)*(11+4*(bits+4)))+(28*bits+197)) ≤ 768*(bits+1)^2 := by nlinarith
  have fixed : 2+(regs*(4*bits+11)+24)+(12*bits+46) ≤ 768*(regs+1)*(bits+1)^2 := by
    have width : 4*bits+11 ≤ 768*(bits+1)^2 := by nlinarith
    have constant : 2+24+(12*bits+46) ≤ 768*(bits+1)^2 := by nlinarith
    calc
      _ = regs*(4*bits+11)+(2+24+(12*bits+46)) := by ring
      _ ≤ regs*(768*(bits+1)^2)+768*(bits+1)^2 := Nat.add_le_add (Nat.mul_le_mul_left _ width) constant
      _ = _ := by ring
  have variableWork : virtual*(4*bits+18)+gap*(3+(28*bits+197))+
      stores*(23+2*(1+(bits+4)*(11+4*(bits+4)))+(28*bits+197)) ≤
      (virtual+gap)*(768*(bits+1)^2) := by
    calc
      _ ≤ (virtual+gap)*(4*bits+18)+(virtual+gap)*(3+(28*bits+197))+
          virtual*(23+2*(1+(bits+4)*(11+4*(bits+4)))+(28*bits+197)) :=
        Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega)))
          (Nat.mul_le_mul_right _ writes)
      _ ≤ (virtual+gap)*(4*bits+18)+(virtual+gap)*(3+(28*bits+197))+
          (virtual+gap)*(23+2*(1+(bits+4)*(11+4*(bits+4)))+(28*bits+197)) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
      _ ≤ _ := by simpa only [Nat.mul_add] using Nat.mul_le_mul_left (virtual+gap) rate
  have enlarged := Nat.mul_le_mul_left (virtual+gap) (show 768*(bits+1)^2 ≤ 768*(regs+1)*(bits+1)^2 by
    calc
      _ = 768*1*(bits+1)^2 := by rw [Nat.mul_one]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
  rw [Nat.mul_add,Nat.mul_one]
  have swapped : 768*(regs+1)*(bits+1)^2*(virtual+gap) = (virtual+gap)*(768*(regs+1)*(bits+1)^2) := Nat.mul_comm _ _
  rw [swapped]
  omega

theorem scheduler_child_birth_charge {bits regs parents edges virtual ticks : ℕ}
    (bound : ticks ≤ 4*bits+48+(((regs+1)*(4*bits+11)+4)+((12*bits+45)+(7*parents+26*edges+43)))+
      768*(regs+1)*(bits+1)^2*(virtual+edges+1)) :
    ticks ≤ 1024*(regs+1)*(bits+1)^2*(virtual+(2+parents+edges)) := by
  let scale := (regs+1)*(bits+1)^2
  have positive : 1 ≤ scale := by
    have h : 0 < scale := by dsimp [scale]; positivity
    exact h
  have width : bits ≤ scale := by dsimp [scale]; nlinarith
  have saving : (regs+1)*(4*bits+11) ≤ 11*scale := by
    dsimp [scale]
    calc
      _ ≤ (regs+1)*(11*(bits+1)^2) := Nat.mul_le_mul_left _ (by nlinarith)
      _ = _ := by ring
  have fixed : 4*bits+48+(((regs+1)*(4*bits+11)+4)+((12*bits+45)+43)) ≤ 167*scale := by
    omega
  have parentWork : 7*parents ≤ (256*scale)*parents := Nat.mul_le_mul_right _ (by omega)
  have edgeWork : 26*edges ≤ (256*scale)*edges := Nat.mul_le_mul_right _ (by omega)
  have callback : 768*(regs+1)*(bits+1)^2*(virtual+edges+1) ≤
      (768*scale)*(virtual+(2+parents+edges)) := by
    rw [show 768*(regs+1)*(bits+1)^2 = 768*scale by dsimp [scale]; ring]
    exact Nat.mul_le_mul_left _ (by omega)
  have admin : 4*bits+48+(((regs+1)*(4*bits+11)+4)+((12*bits+45)+(7*parents+26*edges+43))) ≤
      (256*scale)*(virtual+(2+parents+edges)) := by
    have budget : 167*scale ≤ (256*scale)*(virtual+2) := by nlinarith
    calc
      _ ≤ 167*scale+7*parents+26*edges := by omega
      _ ≤ (256*scale)*(virtual+2)+(256*scale)*parents+(256*scale)*edges :=
        Nat.add_le_add (Nat.add_le_add budget parentWork) edgeWork
      _ = _ := by ring
  apply bound.trans
  calc
    _ ≤ (256*scale)*(virtual+(2+parents+edges))+(768*scale)*(virtual+(2+parents+edges)) :=
      Nat.add_le_add admin callback
    _ = _ := by dsimp [scale]; ring

theorem scheduler_child_birth_records {physical virtual records machineRate childRate : ℕ}
    (ram : physical ≤ machineRate*(virtual+records)) (sampler : virtual ≤ childRate*records) :
    physical ≤ (machineRate*(childRate+1))*records := by
  calc
    physical ≤ machineRate*(childRate*records+records) :=
      ram.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right sampler _))
    _ = _ := by ring

theorem scheduler_frame_administrative_charge {bits rows edits retired scanWork total : ℕ}
    (editCount : edits ≤ rows) (retiredCount : retired ≤ rows+1)
    (scan : scanWork ≤ (28*bits+158)*edits+(8*bits+75)*retired+(8*bits+25))
    (gates : total ≤ scanWork+9) :
    total ≤ (36*bits+267)*(rows+1) := by
  have editCost := Nat.mul_le_mul_left (28*bits+158) editCount
  have retireCost := Nat.mul_le_mul_left (8*bits+75) retiredCount
  have combined := Nat.add_le_add editCost retireCost
  have upper : total ≤ (28*bits+158)*rows+(8*bits+75)*(rows+1)+(8*bits+34) := by omega
  refine upper.trans ?_
  calc
    _ ≤ (28*bits+158)*(rows+1)+(8*bits+75)*(rows+1)+34 := by
      rw [show (28*bits+158)*(rows+1) = (28*bits+158)*rows+(28*bits+158) by ring]
      omega
    _ ≤ (36*bits+267)*(rows+1) := by
      have spare : 34 ≤ 34*(rows+1) := by nlinarith
      calc
        _ ≤ (28*bits+158)*(rows+1)+(8*bits+75)*(rows+1)+34*(rows+1) :=
          Nat.add_le_add_left spare _
        _ = _ := by ring

theorem scheduler_root_update_charge {bits regs branches native ticks : ℕ} (add : Bool)
    (bound : ticks ≤ (2*branches+3)+(3+((if add then 41 else 24)+
        (24+regs*(4*bits+11)+((if add then 7 else 3)+1))))+
        (native*(4*bits+18)+2+(regs*(4*bits+11)+24+(2*(4*bits+6)+8)+3))) :
    ticks ≤ 128*(regs+branches+1)*(bits+1)*(native+1) := by
  have fixed : (2*branches+3)+(3+((if add then 41 else 24)+
        (24+regs*(4*bits+11)+((if add then 7 else 3)+1))))+
        (2+(regs*(4*bits+11)+24+(2*(4*bits+6)+8)+3)) ≤
      128*(regs+branches+1)*(bits+1) := by
    cases add <;> simp <;> nlinarith
  have work : native*(4*bits+18) ≤ (128*(regs+branches+1)*(bits+1))*native := by
    rw [Nat.mul_comm native]
    apply Nat.mul_le_mul_right
    nlinarith
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem scheduler_first_frame_charge {bits rows rawEdits rebased startupRate normalize replay restore total : ℕ}
    (rawSize : rawEdits ≤ rows) (normalizedSize : rebased ≤ rows)
    (normalizeCost : normalize ≤ 4*bits+24+7*(3*rows+1)+((8*bits+54)*rawEdits+2)+7+
      ((8*bits+60)*rows+2)+7)
    (replayCost : replay ≤ (28*bits+158)*rebased+(8*bits+25)+startupRate*rebased)
    (restoreCost : restore ≤ 6+(12*bits+46+7*(3*rows+1)))
    (charged : total ≤ normalize+replay+restore+1) :
    total ≤ (startupRate+64*bits+400)*(rows+1) := by
  have rawWork := Nat.mul_le_mul_left (8*bits+54) rawSize
  have rebasedWork := Nat.mul_le_mul_left (28*bits+158) normalizedSize
  have sampleWork := Nat.mul_le_mul_left startupRate normalizedSize
  rw [Nat.mul_add,Nat.mul_one]
  nlinarith

theorem scheduler_output_height_charge (height credit : ℕ → ℕ) (steps : ℕ)
    (growth : ∀ i < steps, height (i+1) ≤ height i+credit i) :
    ((List.range steps).map fun i => max (height i) (height (i+1))-min (height i) (height (i+1))).sum+
      height steps ≤ height 0+2*((List.range steps).map credit).sum := by
  induction steps with
  | zero => simp
  | succ k ih =>
    have priorGrowth := ih (fun i hi => growth i (by omega))
    have last := growth k (by omega)
    have lastChange : max (height k) (height (k+1))-min (height k) (height (k+1))+height (k+1) ≤
        height k+2*credit k := by
      rcases le_total (height k) (height (k+1)) with inc | dec
      · rw [max_eq_right inc,min_eq_left inc]
        omega
      · rw [max_eq_left dec,min_eq_right dec]
        omega
    simp only [List.range_succ,List.map_append,List.map_singleton,List.sum_append,List.sum_singleton]
    omega

theorem ChildDeletionCharge.work_le_budget {callbackRate virtualRate : ℕ}
    (account : ChildDeletionCharge callbackRate)
    (samplerBudget : account.virtual ≤ virtualRate*(account.deletions+1)) :
    account.physical ≤ (callbackRate*(3*virtualRate+1))*(account.deletions+1) := by
  calc
    account.physical ≤ callbackRate*(3*account.virtual+account.deletions) := account.paid
    _ ≤ callbackRate*(3*(virtualRate*(account.deletions+1))+(account.deletions+1)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ samplerBudget) (by omega))
    _ = _ := by ring

theorem ChildDeletionCharge.toWorkAccount_bounds {callbackRate virtualRate loadRate : ℕ}
    (account : ChildDeletionCharge callbackRate) (creationRecords startupWork : ℕ)
    (startup : startupWork ≤ loadRate*creationRecords)
    (samplerBudget : account.virtual ≤ virtualRate*(account.deletions+1)) :
    let a := account.toWorkAccount creationRecords startupWork
    a.startupWork ≤ loadRate*a.creationRecords ∧ (a.deletions = 0 → a.deletionWork = 0) ∧
      a.deletionWork ≤ (callbackRate*(3*virtualRate+1))*(a.deletions+1) :=
  ⟨startup,account.idle,account.work_le_budget samplerBudget⟩

theorem scheduler_accounted_prefix_work (accounts : List ChildWorkAccount)
    {loadRate eraseRate adminRate rootRate rows frames rootWork administrative total : ℕ}
    (hRecords : (accounts.map ChildWorkAccount.records).sum ≤ rows)
    (hChild : ∀ a ∈ accounts, a.startupWork ≤ loadRate*a.creationRecords ∧
      (a.deletions = 0 → a.deletionWork = 0) ∧ a.deletionWork ≤ eraseRate*(a.deletions+1))
    (root : rootWork ≤ rootRate*(rows+frames))
    (admin : administrative ≤ adminRate*(rows+frames))
    (charge : total ≤ rootWork+administrative+(accounts.map ChildWorkAccount.work).sum) :
    total ≤ (rootRate+adminRate+max loadRate (2*eraseRate))*(rows+frames) := by
  have children := scheduler_child_work_bound accounts hRecords hChild
  have childWork := children.trans (Nat.mul_le_mul_left _ (Nat.le_add_right rows frames))
  apply charge.trans
  simpa only [Nat.add_mul] using Nat.add_le_add (Nat.add_le_add root admin) childWork

theorem SchedulerPrefixCharge.after_first_account
    {roots administrative loads erases slots index : ℕ} (allocated : index < slots) :
    (SchedulerPrefixCharge.after_first_frame roots administrative loads erases slots).accounts[index]? =
      some (⟨0,0,0,0⟩ : ChildWorkAccount) := by
  simp [SchedulerPrefixCharge.after_first_frame,List.getElem?_replicate,allocated]

theorem SchedulerPrefixCharge.bound {rootRate administrativeRate loadRate eraseRate rows sourceWork frames total : ℕ}
    (prefixCharge : SchedulerPrefixCharge rootRate administrativeRate loadRate eraseRate rows sourceWork frames total) :
    total ≤ (rootRate+administrativeRate+max loadRate (2*eraseRate))*(rows+sourceWork+frames) :=
  scheduler_accounted_prefix_work prefixCharge.accounts
    (prefixCharge.records.trans (Nat.le_add_right rows sourceWork)) prefixCharge.samplers
    (prefixCharge.rootBound.trans (Nat.mul_le_mul_left _ (by omega)))
    (prefixCharge.administrativeBound.trans (Nat.mul_le_mul_left _ (by omega))) prefixCharge.charged

theorem creation_count_le_edit_records (edits : List PieceEdit) :
    edits.countP PieceEdit.creates ≤ (edits.map pieceEditRecords).sum := by
  induction edits with
  | nil => simp
  | cons edit edits ih =>
    cases edit <;> simp [List.countP_cons, PieceEdit.creates, pieceEditRecords] <;> omega

theorem creation_count_le_decoded_rows {fuel : ℕ} {rows : Graph} {edits : List PieceEdit}
    (h : decodeEdits fuel rows = some edits) :
    edits.countP PieceEdit.creates ≤ rows.length :=
  (creation_count_le_edit_records edits).trans_eq (batches_pieceEditRecords_sum_of_decode h)

theorem retired_edges_le_recreated_and_deleted {prior next retired kept fresh : Finset ℕ}
    {deletions : ℕ} (hRetired : retired ⊆ prior) (hDisjoint : Disjoint retired kept)
    (hNext : next ⊆ kept ∪ fresh) (hDeleted : (prior \ next).card ≤ deletions) :
    retired.card ≤ fresh.card + deletions := by
  classical
  have hSubset : retired ⊆ fresh ∪ (prior \ next) := by
    intro id hid
    by_cases hLive : id ∈ next
    · rcases Finset.mem_union.mp (hNext hLive) with hKept | hFresh
      · exact False.elim (Finset.disjoint_left.mp hDisjoint hid hKept)
      · exact Finset.mem_union_left _ hFresh
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hRetired hid, hLive⟩)
  exact (Finset.card_le_card hSubset).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hDeleted _))

theorem parent_update_loses_at_most_one_id {n m : ℕ} {G H : Graph} {msg : EncodedUpdate}
    (h : deliver n m 0 false G msg = some H) :
    (graphIDs G \ graphIDs H).card ≤ 1 := by
  classical
  have hInsert (added : Graph) : (graphIDs G \ graphIDs (G ++ added)).card ≤ 1 := by
    have hSub : graphIDs G ⊆ graphIDs (G ++ added) := by simp [graphIDs]
    rw [Finset.sdiff_eq_empty_iff_subset.mpr hSub]
    simp
  have hDelete (id : ℕ) :
      (graphIDs G \ graphIDs (G.filter fun e => decide (e.id ≠ id))).card ≤ 1 := by
    have hSub : graphIDs G \ graphIDs (G.filter fun e => decide (e.id ≠ id)) ⊆ {id} := by
      intro k hk
      obtain ⟨hOld, hNew⟩ := Finset.mem_sdiff.mp hk
      simp only [graphIDs, List.mem_toFinset, List.mem_map] at hOld hNew
      obtain ⟨e, he, rfl⟩ := hOld
      by_contra heid
      exact hNew ⟨e, List.mem_filter.mpr ⟨he, by simpa using heid⟩, rfl⟩
    simpa using Finset.card_le_card hSub
  simp only [deliver] at h
  split at h
  · split at h
    · rw [← Option.some.inj h]
      exact hInsert _
    · contradiction
  · split at h
    · rw [← Option.some.inj h]
      exact hDelete _
    · contradiction
  · contradiction

theorem scheduler_prefix_work_transfer {L E D F rows decomposerWork total : ℝ}
    {j a δ : ℕ} (hL : 1 ≤ L) (hE : 1 ≤ E) (hF : 0 ≤ F)
    (hRows : rows ≤ D * (j + 1) * L ^ 19)
    (hDecomposer : decomposerWork ≤ D * (j + 1) * L ^ 19)
    (hTotal : total ≤ F * L ^ δ * E ^ a * (rows + decomposerWork + (j + 1))) :
    total ≤ F * (2 * D + 1) * (j + 1) * L ^ (19 + δ) * E ^ a := by
  have hCount : 0 ≤ (j : ℝ) + 1 := by positivity
  have hL19 : 1 ≤ L ^ (19 : ℕ) := one_le_pow₀ hL
  have hWorkScale : 0 ≤ F * L ^ δ * E ^ a := by
    exact mul_nonneg (mul_nonneg hF (pow_nonneg (by linarith) _)) (pow_nonneg (by linarith) _)
  have hUpdate : (j : ℝ) + 1 ≤ (j + 1) * L ^ (19 : ℕ) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hL19 hCount
  have hSum : rows + decomposerWork + (j + 1) ≤
      (2 * D + 1) * (j + 1) * L ^ (19 : ℕ) := by
    calc
      _ ≤ D * (j + 1) * L ^ (19 : ℕ) + D * (j + 1) * L ^ (19 : ℕ) +
          (j + 1) * L ^ (19 : ℕ) := add_le_add (add_le_add hRows hDecomposer) hUpdate
      _ = _ := by ring
  calc
    _ ≤ F * L ^ δ * E ^ a * ((2 * D + 1) * (j + 1) * L ^ (19 : ℕ)) :=
      hTotal.trans (mul_le_mul_of_nonneg_left hSum hWorkScale)
    _ = _ := by rw [pow_add]; ring

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

theorem solution :
  (∀ (a : ChildWorkAccount) {initRate deletionRate : ℕ}
    (hInit : a.startupWork ≤ initRate * a.creationRecords)
    (hIdle : a.deletions = 0 → a.deletionWork = 0)
    (hDelete : a.deletionWork ≤ deletionRate * (a.deletions + 1)),
    a.work ≤ max initRate (2 * deletionRate) * a.records) ∧
  (∀ (accounts : List ChildWorkAccount)
    {initRate deletionRate budget : ℕ}
    (hRecords : (accounts.map ChildWorkAccount.records).sum ≤ budget)
    (hChild : ∀ a ∈ accounts,
      a.startupWork ≤ initRate * a.creationRecords ∧
      (a.deletions = 0 → a.deletionWork = 0) ∧
      a.deletionWork ≤ deletionRate * (a.deletions + 1)),
    (accounts.map ChildWorkAccount.work).sum ≤ max initRate (2 * deletionRate) * budget) ∧
  (∀ {bits regs virtual stores gap ticks : ℕ}
    (writes : stores ≤ virtual)
    (bound : ticks ≤ (virtual*(4*bits+18)+2)+(regs*(4*bits+11)+24)+
      (12*bits+46+gap*(3+(28*bits+197))+stores*(23+2*(1+(bits+4)*(11+4*(bits+4)))+(28*bits+197)))),
    ticks ≤ 768*(regs+1)*(bits+1)^2*(virtual+gap+1)) ∧
  (∀ {bits regs parents edges virtual ticks : ℕ}
    (bound : ticks ≤ 4*bits+48+(((regs+1)*(4*bits+11)+4)+((12*bits+45)+(7*parents+26*edges+43)))+
      768*(regs+1)*(bits+1)^2*(virtual+edges+1)),
    ticks ≤ 1024*(regs+1)*(bits+1)^2*(virtual+(2+parents+edges))) ∧
  (∀ {physical virtual records machineRate childRate : ℕ}
    (ram : physical ≤ machineRate*(virtual+records)) (sampler : virtual ≤ childRate*records),
    physical ≤ (machineRate*(childRate+1))*records) ∧
  (∀ {bits rows edits retired scanWork total : ℕ}
    (editCount : edits ≤ rows) (retiredCount : retired ≤ rows+1)
    (scan : scanWork ≤ (28*bits+158)*edits+(8*bits+75)*retired+(8*bits+25))
    (gates : total ≤ scanWork+9),
    total ≤ (36*bits+267)*(rows+1)) ∧
  (∀ {bits regs branches native ticks : ℕ} (add : Bool)
    (bound : ticks ≤ (2*branches+3)+(3+((if add then 41 else 24)+
        (24+regs*(4*bits+11)+((if add then 7 else 3)+1))))+
        (native*(4*bits+18)+2+(regs*(4*bits+11)+24+(2*(4*bits+6)+8)+3))),
    ticks ≤ 128*(regs+branches+1)*(bits+1)*(native+1)) ∧
  (∀ {bits rows rawEdits rebased startupRate normalize replay restore total : ℕ}
    (rawSize : rawEdits ≤ rows) (normalizedSize : rebased ≤ rows)
    (normalizeCost : normalize ≤ 4*bits+24+7*(3*rows+1)+((8*bits+54)*rawEdits+2)+7+
      ((8*bits+60)*rows+2)+7)
    (replayCost : replay ≤ (28*bits+158)*rebased+(8*bits+25)+startupRate*rebased)
    (restoreCost : restore ≤ 6+(12*bits+46+7*(3*rows+1)))
    (charged : total ≤ normalize+replay+restore+1),
    total ≤ (startupRate+64*bits+400)*(rows+1)) ∧
  (∀ (height credit : ℕ → ℕ) (steps : ℕ)
    (growth : ∀ i < steps, height (i+1) ≤ height i+credit i),
    ((List.range steps).map fun i => max (height i) (height (i+1))-min (height i) (height (i+1))).sum+
      height steps ≤ height 0+2*((List.range steps).map credit).sum) ∧
  (∀ {callbackRate virtualRate : ℕ}
    (account : ChildDeletionCharge callbackRate)
    (samplerBudget : account.virtual ≤ virtualRate*(account.deletions+1)),
    account.physical ≤ (callbackRate*(3*virtualRate+1))*(account.deletions+1)) ∧
  (∀ {callbackRate virtualRate loadRate : ℕ}
    (account : ChildDeletionCharge callbackRate) (creationRecords startupWork : ℕ)
    (startup : startupWork ≤ loadRate*creationRecords)
    (samplerBudget : account.virtual ≤ virtualRate*(account.deletions+1)),
    let a := account.toWorkAccount creationRecords startupWork
    a.startupWork ≤ loadRate*a.creationRecords ∧ (a.deletions = 0 → a.deletionWork = 0) ∧
      a.deletionWork ≤ (callbackRate*(3*virtualRate+1))*(a.deletions+1)) ∧
  (∀ (accounts : List ChildWorkAccount)
    {loadRate eraseRate adminRate rootRate rows frames rootWork administrative total : ℕ}
    (hRecords : (accounts.map ChildWorkAccount.records).sum ≤ rows)
    (hChild : ∀ a ∈ accounts, a.startupWork ≤ loadRate*a.creationRecords ∧
      (a.deletions = 0 → a.deletionWork = 0) ∧ a.deletionWork ≤ eraseRate*(a.deletions+1))
    (root : rootWork ≤ rootRate*(rows+frames))
    (admin : administrative ≤ adminRate*(rows+frames))
    (charge : total ≤ rootWork+administrative+(accounts.map ChildWorkAccount.work).sum),
    total ≤ (rootRate+adminRate+max loadRate (2*eraseRate))*(rows+frames)) ∧
  (∀ {roots administrative loads erases slots index : ℕ} (allocated : index < slots),
    (SchedulerPrefixCharge.after_first_frame roots administrative loads erases slots).accounts[index]? =
      some (⟨0,0,0,0⟩ : ChildWorkAccount)) ∧
  (∀ {rootRate administrativeRate loadRate eraseRate rows sourceWork frames total : ℕ}
    (prefixCharge : SchedulerPrefixCharge rootRate administrativeRate loadRate eraseRate rows sourceWork frames total),
    total ≤ (rootRate+administrativeRate+max loadRate (2*eraseRate))*(rows+sourceWork+frames)) ∧
  (∀ (edits : List PieceEdit),
    edits.countP PieceEdit.creates ≤ (edits.map pieceEditRecords).sum) ∧
  (∀ {fuel : ℕ} {rows : Graph} {edits : List PieceEdit}
    (h : decodeEdits fuel rows = some edits),
    edits.countP PieceEdit.creates ≤ rows.length) ∧
  (∀ {prior next retired kept fresh : Finset ℕ}
    {deletions : ℕ} (hRetired : retired ⊆ prior) (hDisjoint : Disjoint retired kept)
    (hNext : next ⊆ kept ∪ fresh) (hDeleted : (prior \ next).card ≤ deletions),
    retired.card ≤ fresh.card + deletions) ∧
  (∀ {n m : ℕ} {G H : Graph} {msg : EncodedUpdate}
    (h : deliver n m 0 false G msg = some H),
    (graphIDs G \ graphIDs H).card ≤ 1) ∧
  (∀ {L E D F rows decomposerWork total : ℝ}
    {j a δ : ℕ} (hL : 1 ≤ L) (hE : 1 ≤ E) (hF : 0 ≤ F)
    (hRows : rows ≤ D * (j + 1) * L ^ 19)
    (hDecomposer : decomposerWork ≤ D * (j + 1) * L ^ 19)
    (hTotal : total ≤ F * L ^ δ * E ^ a * (rows + decomposerWork + (j + 1))),
    total ≤ F * (2 * D + 1) * (j + 1) * L ^ (19 + δ) * E ^ a) :=
  ⟨@ChildWorkAccount.work_le_records,
    @scheduler_child_work_bound,
    @scheduler_child_callback_charge,
    @scheduler_child_birth_charge,
    @scheduler_child_birth_records,
    @scheduler_frame_administrative_charge,
    @scheduler_root_update_charge,
    @scheduler_first_frame_charge,
    @scheduler_output_height_charge,
    @ChildDeletionCharge.work_le_budget,
    @ChildDeletionCharge.toWorkAccount_bounds,
    @scheduler_accounted_prefix_work,
    @SchedulerPrefixCharge.after_first_account,
    @SchedulerPrefixCharge.bound,
    @creation_count_le_edit_records,
    @creation_count_le_decoded_rows,
    @retired_edges_le_recreated_and_deleted,
    @parent_update_loses_at_most_one_id,
    @scheduler_prefix_work_transfer⟩

#print axioms solution
