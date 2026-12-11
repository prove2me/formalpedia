-- Prove2me | solution 1 for AdaptiveRefresh.Main.RAMImplementation.exactStorage_ready_from_dispatch
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-11T21:11:36.333356+00:00
-- url     : https://prove2.me/submissions/b9405a91-fe0a-4272-b59e-3c778413a234

import Definitions.hex_72.hex_0a.Def_AdaptiveRefresh_Main_RAMExactState

open VehicleRoutingSurvey.Routing AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

namespace ExactStorageProofs

def exactOutputHead (i : ℕ) : ℕ := i + i + i + 1

theorem exactOutputHead_eq (i : ℕ) : exactOutputHead i = 3 * i + 1 := by
  unfold exactOutputHead
  omega

def inputEdgeField (n m : ℕ) (G : Graph) (i field : ℕ) : ℕ :=
  ((initialNatInput n m G)[exactOutputHead i + 2 + field]?).getD 0

def exactCopyNatural (nm : ℕ → ℕ) (n m : ℕ) (G : Graph) (i : ℕ) : ℕ → ℕ :=
  let head := exactOutputHead i
  let base := 3 * G.length + 1
  let id := inputEdgeField n m G i 0
  Function.update (Function.update (Function.update (Function.update nm head id)
    (base + id) (i + 1)) (head + 1) (inputEdgeField n m G i 1))
    (head + 1 + 1) (inputEdgeField n m G i 2)

theorem exactStorageCopyEdge_correct (n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy)
    (ω : ℕ → ℝ) (s : InteractionState) (i : ℕ) (hi : i < G.length)
    (hq : s.machine.pc = exactStorageInit.length)
    (h0 : s.machine.nr 0 = 0) (h1 : s.machine.nr 1 = 1) (h31 : s.machine.nr 31 = 2)
    (h2 : s.machine.nr 2 = 3 * G.length + 1) (h4 : s.machine.nr 4 = G.length)
    (h20 : s.machine.nr 20 = i) (h21 : s.machine.nr 21 = i+1)
    (hdone : s.done = false) (hhalt : s.machine.halted = false) :
    let s' := (onlineStep exactStorageOnlineProgram n m 0 T η G true S ω)^[22] s
    s'.machine.pc = exactStorageInit.length ∧
      s'.machine.nm = exactCopyNatural s.machine.nm n m G i ∧
      s'.machine.rm = Function.update s.machine.rm i 1 ∧
      s'.machine.nr 0 = 0 ∧ s'.machine.nr 1 = 1 ∧ s'.machine.nr 31 = 2 ∧
      s'.machine.nr 2 = 3 * G.length + 1 ∧ s'.machine.nr 4 = G.length ∧
      s'.machine.nr 20 = i+1 ∧ s'.machine.nr 21 = i+2 ∧
      s'.machine.halted = false ∧ s'.done = false ∧
      s'.work = s.work + 22 ∧ s'.G = s.G ∧ s'.outputs = s.outputs := by
  have hle := Nat.succ_le_of_lt hi
  simp [Function.iterate_succ_apply', onlineStep, exactStorageOnlineProgram,
    exactStorageYieldAddress, exactStorageCopyEdge, exactStorageInit, exactDeleteKernel,
    arithmeticStep, exactCopyNatural, inputEdgeField, exactOutputHead,
    hq, h0, h1, h31, h2, h4, h20, h21, hdone, hhalt, hle, Function.update_apply]

private theorem edge_field_cells (G : Graph) (i : ℕ) :
    let cells := G.flatMap (fun e => [e.id, e.u, e.v])
    cells[3*i]? = G[i]?.map Edge.id ∧
      cells[3*i+1]? = G[i]?.map Edge.u ∧
      cells[3*i+2]? = G[i]?.map Edge.v := by
  induction G generalizing i with
  | nil => simp
  | cons e es ih =>
    cases i with
    | zero => simp
    | succ i =>
      have h0 : 3*(i+1) = (3*i).succ.succ.succ := by omega
      have h1 : 3*(i+1)+1 = (3*i+1).succ.succ.succ := by omega
      have h2 : 3*(i+1)+2 = (3*i+2).succ.succ.succ := by omega
      simpa [h0,h1,h2] using ih i

theorem exactInputEdgeFields (n m : ℕ) (G : Graph) (i : Fin G.length) :
    inputEdgeField n m G i.val 0 = G[i].id ∧
    inputEdgeField n m G i.val 1 = G[i].u ∧
    inputEdgeField n m G i.val 2 = G[i].v := by
  obtain ⟨h0,h1,h2⟩ := edge_field_cells G i.val
  have ha₀ : exactOutputHead i.val + 2 + 0 = (3*i.val).succ.succ.succ := by simp [exactOutputHead_eq]
  have ha₁ : exactOutputHead i.val + 2 + 1 = (3*i.val+1).succ.succ.succ := by simp [exactOutputHead_eq]
  have ha₂ : exactOutputHead i.val + 2 + 2 = (3*i.val+2).succ.succ.succ := by simp [exactOutputHead_eq]
  simp [inputEdgeField, initialNatInput, ha₀, ha₁, ha₂, h0,h1,h2,
    List.getElem?_eq_getElem i.isLt]

def PackedExactPrefix (q : ArithmeticState) (G : Graph) (i : ℕ) : Prop :=
  q.nm 0 = G.length ∧ ∀ j : Fin G.length, j.val < i →
    q.nm (3 * j.val + 1) = G[j].id ∧ q.nm (3 * j.val + 2) = G[j].u ∧
    q.nm (3 * j.val + 3) = G[j].v ∧ q.rm j.val = G[j].weight ∧
    q.nm (3 * G.length + 1 + G[j].id) = j.val + 1

theorem packedExactPrefix_readOutput {q : ArithmeticState} {G : Graph}
    (h : PackedExactPrefix q G G.length) : readOutput q = G := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < G.length
  · have hj' : j < q.nm 0 := by rwa [h.1]
    obtain ⟨h0, h1, h2, hw, _⟩ := h.2 ⟨j,hj⟩ hj
    have he : (⟨q.nm (3*j+1), q.nm (3*j+2), q.nm (3*j+3), q.rm j⟩ : Edge) = G[j] := by
      change q.nm (3 * j + 1) = G[j].id at h0
      change q.nm (3 * j + 2) = G[j].u at h1
      change q.nm (3 * j + 3) = G[j].v at h2
      change q.rm j = G[j].weight at hw
      rw [h0, h1, h2, hw]
    simpa [readOutput, List.getElem?_range, hj, hj', List.getElem?_eq_getElem hj] using congrArg some he
  · have hj' : ¬ j < q.nm 0 := by rwa [h.1]
    simp [readOutput, List.getElem?_range, hj, hj']

/-- The next copied input edge overwrites its packed fields and dictionary
entry even when dispatch left data in memory. Earlier entries stay valid. -/
private theorem packedExactPrefix_advance {n m i : ℕ} {G : Graph} {q q' : ArithmeticState}
    (hi' : i < G.length) (hG : ValidGraph n G) (hw : ∀ e ∈ G, e.weight = 1)
    (h : PackedExactPrefix q G i)
    (hnm : q'.nm = exactCopyNatural q.nm n m G i)
    (hrm : q'.rm = Function.update q.rm i 1) : PackedExactPrefix q' G (i+1) := by
  obtain ⟨hcount,hprefix⟩ := h
  let edge : Fin G.length := ⟨i,hi'⟩
  obtain ⟨hid, hu, hv⟩ := exactInputEdgeFields n m G edge
  change inputEdgeField n m G i 0 = G[i].id at hid
  change inputEdgeField n m G i 1 = G[i].u at hu
  change inputEdgeField n m G i 2 = G[i].v at hv
  have hwt : G[i].weight = 1 := hw _ (List.getElem_mem hi')
  refine ⟨?_, ?_⟩
  · rw [hnm]
    have ha : 0 ≠ 3 * G.length + 1 + inputEdgeField n m G i 0 := by omega
    have hb : 0 ≠ 3 * i + 1 := by omega
    simp [exactCopyNatural, hcount, exactOutputHead_eq, Function.update_apply, ha, hb]
  · intro j hj
    rw [hnm,hrm]
    by_cases he : j.val = i
    · have hj' : j = edge := Fin.ext he
      subst j
      simp only [edge]
      let id := G[i].id
      have hsep₀ : 3 * i + 1 ≠ 3 * G.length + (1 + id) := by omega
      have hsep₁ : 3 * i + 2 ≠ 3 * G.length + (1 + id) := by omega
      have hsep₂ : 3 * i + 3 ≠ 3 * G.length + (1 + id) := by omega
      simpa [exactCopyNatural, exactOutputHead_eq, hid, hu, hv, Function.update_apply,
        hwt, hsep₀, hsep₁, hsep₂, hsep₀.symm, hsep₁.symm, hsep₂.symm, Nat.add_assoc, id]
    · have hlt : j.val < i := by omega
      have hIdNe : G[j].id ≠ G[i].id := by
        intro heq
        apply he
        have hiMap : i < (G.map Edge.id).length := by simpa using hi'
        have hjMap : j.val < (G.map Edge.id).length := by simpa using j.isLt
        apply (hG.1.getElem_inj_iff (hi := hjMap) (hj := hiMap)).mp
        rw [List.getElem_map, List.getElem_map]
        exact heq
      have keep (r : ℕ) (hr₀ : 1 ≤ r) (hr₁ : r ≤ 3) :
          exactCopyNatural q.nm n m G i (3 * j.val + r) = q.nm (3 * j.val + r) := by
        have hv₀ : 3 * j.val + r ≠ 3 * i + 1 := by omega
        have hv₁ : 3 * j.val + r ≠ 3 * i + 1 + 1 := by omega
        have hv₂ : 3 * j.val + r ≠ 3 * i + 1 + 1 + 1 := by omega
        have hd : 3 * j.val + r ≠ 3 * G.length + 1 + G[i].id := by have := j.isLt; omega
        simp only [exactCopyNatural, exactOutputHead_eq, hid, hu, hv, Function.update_apply,
          if_neg hv₀, if_neg hv₁, if_neg hv₂, if_neg hd]
      have keepDict : exactCopyNatural q.nm n m G i (3 * G.length + 1 + G[j].id) =
          q.nm (3 * G.length + 1 + G[j].id) := by
        have hv₀ : 3 * G.length + 1 + G[j].id ≠ 3 * i + 1 := by omega
        have hv₁ : 3 * G.length + 1 + G[j].id ≠ 3 * i + 1 + 1 := by omega
        have hv₂ : 3 * G.length + 1 + G[j].id ≠ 3 * i + 1 + 1 + 1 := by omega
        have hd : 3 * G.length + 1 + G[j].id ≠ 3 * G.length + 1 + G[i].id := by
          intro hh
          exact hIdNe (Nat.add_left_cancel hh)
        simp only [exactCopyNatural, exactOutputHead_eq, hid, hu, hv, Function.update_apply,
          if_neg hv₀, if_neg hv₁, if_neg hv₂, if_neg hd]
      rw [keep 1 (by decide) (by decide), keep 2 (by decide) (by decide),
        keep 3 (by decide) (by decide), keepDict, Function.update_of_ne he]
      exact hprefix j hlt

private def WarmExactFrame (G : Graph) (i offset : ℕ) (s : InteractionState) : Prop :=
  s.machine.pc = 9 ∧ s.machine.nr 0 = 0 ∧ s.machine.nr 1 = 1 ∧ s.machine.nr 31 = 2 ∧
  s.machine.nr 2 = 3*G.length+1 ∧ s.machine.nr 4 = G.length ∧
  s.machine.nr 20 = i ∧ s.machine.nr 21 = i+1 ∧
  s.machine.halted = false ∧ s.done = false ∧ s.work = offset+9+22*i ∧
  s.G = G ∧ s.outputs = []

end ExactStorageProofs

open ExactStorageProofs

/-- Enter the original exact storage routine with arbitrary register and
memory contents left by dispatch; register zero supplies its address zero. -/
theorem solution (n m T : ℕ) (η : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ) (seed : InteractionState)
    (hpc : seed.machine.pc = 0) (hh : seed.machine.halted = false)
    (hz : seed.machine.nr 0 = 0) (hd : seed.done = false)
    (hlive : seed.G = G) (hout : seed.outputs = [])
    (hg : ValidGraph n G) (hw : ∀ e ∈ G, e.weight = 1) :
    let step := onlineStep exactStorageOnlineProgram n m 0 T η G true S ω
    let v := step^[10+22*G.length] seed
    ExactStorageReady (3*G.length+1) v ∧ v.G = G ∧ v.outputs = [] ∧
      v.work = seed.work+10+22*G.length := by
  let step := onlineStep exactStorageOnlineProgram n m 0 T η G true S ω
  have pref (i : ℕ) (hi : i ≤ G.length) :
      let v := step^[9+22*i] seed
      WarmExactFrame G i seed.work v ∧ PackedExactPrefix v.machine G i := by
    induction i with
    | zero =>
      simp [step,WarmExactFrame,PackedExactPrefix,Function.iterate_succ_apply',
        onlineStep,arithmeticStep,exactStorageOnlineProgram,exactStorageInit,initialNatInput,
        hpc,hh,hz,hd,hlive,hout,Function.update_apply] <;> omega
    | succ i ih =>
      have ih' := ih (show i ≤ G.length by omega)
      let v := step^[9+22*i] seed
      change WarmExactFrame G i seed.work v ∧ PackedExactPrefix v.machine G i at ih'
      obtain ⟨⟨hp,h0,h1,h31,h2,h4,h20,h21,hhalt,hdone,hwork,hG,ho⟩,hpack⟩ := ih'
      have h := exactStorageCopyEdge_correct n m T η G S ω v i (by omega) hp h0 h1 h31 h2 h4 h20 h21 hdone hhalt
      obtain ⟨hp',hm',hr',h0',h1',h31',h2',h4',h20',h21',hh',hd',hwork',hG',ho'⟩ := h
      dsimp only
      rw [show 9+22*(i+1) = 22+(9+22*i) by omega,Function.iterate_add_apply]
      change WarmExactFrame G (i+1) seed.work (step^[22] v) ∧ _
      refine ⟨⟨hp',h0',h1',h31',h2',h4',h20',h21',hh',hd',?_,hG'.trans hG,ho'.trans ho⟩,
        packedExactPrefix_advance (by omega) hg hw hpack hm' hr'⟩
      change (step^[22] v).work = _
      change (step^[22] v).work = v.work+22 at hwork'
      omega
  let u := step^[9+22*G.length] seed
  obtain ⟨⟨hp,h0,h1,h31,h2,h4,h20,h21,hhalt,hdone,hwork,hG,ho⟩,hpack⟩ := pref G.length le_rfl
  change u.machine.pc = 9 at hp
  change u.done = false at hdone
  change u.machine.halted = false at hhalt
  change u.machine.nr 21 = G.length+1 at h21
  change u.machine.nr 4 = G.length at h4
  have hExit : step u = {u with work := u.work+1,machine := {u.machine with pc := exactStorageYieldAddress}} := by
    simp [step,onlineStep,exactStorageOnlineProgram,exactStorageInit,exactStorageCopyEdge,
      exactStorageYieldAddress,exactDeleteKernel,arithmeticStep,hp,hhalt,hdone,h21,h4]
  dsimp only
  rw [show 10+22*G.length = 1+(9+22*G.length) by omega,Function.iterate_add_apply,Function.iterate_one]
  change ExactStorageReady _ (step u) ∧ (step u).G = G ∧ (step u).outputs = [] ∧ (step u).work = _
  change PackedExactPrefix u.machine G G.length at hpack
  rw [hExit]
  refine ⟨⟨rfl,h0,h1,h2,hdone,hhalt,by change 3*u.machine.nm 0 < _; rw [hpack.1]; omega,?_,?_,?_⟩,hG,ho,?_⟩
  · change (readOutput u.machine).Perm u.G
    rw [packedExactPrefix_readOutput hpack,hG]
  · intro j hj
    have hj' : j < G.length := hpack.1 ▸ hj
    exact (hpack.2 ⟨j,hj'⟩ hj').2.2.2.1.trans (hw _ (List.getElem_mem hj'))
  · intro j hj
    have hj' : j < G.length := hpack.1 ▸ hj
    have p := hpack.2 ⟨j,hj'⟩ hj'
    change u.machine.nm (3*G.length+1+u.machine.nm (3*j+1)) = j+1
    rw [p.1]; exact p.2.2.2.2
  · change u.work+1 = _
    change u.work = seed.work+9+22*G.length at hwork
    omega
