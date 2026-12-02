-- Prove2me | solution 1 for QuantumKtSoI.lemma_5_4
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-01T15:10:07.551664+00:00
-- url     : https://prove2.me/submissions/d6985d1b-6a9f-4b43-af3c-b0e2d212945f

import Mathlib
import Definitions.hex_1f.hex_f1.Def_QuantumKtSoI_qKt
import Theorems.hex_d9.hex_81.Thm_QuantumKtSoI_lemma_3_9

open Classical
open QuantumKtSoI

namespace QuantumKtSoI_Lemma54_Aux

/-! ### Part 1: `litMachine` executes deterministically in `|d| + 1` steps -/

private noncomputable def litCfg (d x : List Bool) (k : ℕ) : (litMachine d).Config where
  state := if h : k ≤ d.length then some ⟨k, by omega⟩ else none
  cont := fun t z =>
    match (t : Bool) with
    | true =>
      if z = 0 then Sym.mark
      else if 1 ≤ z ∧ z < k then Sym.ofBit (d.getD (z - 1).toNat false)
      else Sym.blank
    | false => ((litMachine d).initConfig x).cont false z
  head := fun t => match (t : Bool) with | true => (k : ℤ) | false => 0

private lemma litCfg_zero (d x : List Bool) : litCfg d x 0 = (litMachine d).initConfig x := by
  have hst : (litCfg d x 0).state = ((litMachine d).initConfig x).state := by
    simp [litCfg, Machine.initConfig, litMachine]
  have hhd : (litCfg d x 0).head = ((litMachine d).initConfig x).head := by
    funext t; cases t <;> simp [litCfg, Machine.initConfig]
  have hct : (litCfg d x 0).cont = ((litMachine d).initConfig x).cont := by
    funext t z
    cases t
    · simp [litCfg]
    · by_cases hz : z = 0
      · simp [litCfg, Machine.initConfig, litMachine, hz]
      · simp [litCfg, Machine.initConfig, litMachine, Machine.blankOf, hz]
        intro h1 h2; omega
  cases h1 : litCfg d x 0; cases h2 : (litMachine d).initConfig x
  rw [h1, h2] at hst hhd hct; simp only at hst hhd hct
  subst hst; subst hhd; subst hct; rfl

private lemma litMachine_delta_write (d : List Bool) (i : Fin (d.length + 1))
    (σ : (litMachine d).T → Sym) (hi : i.val ≠ 0) (hσ : σ (litMachine d).outT ≠ Sym.mark) :
    ((litMachine d).δ (some i) σ).2.1 (litMachine d).outT = Sym.ofBit (d.getD (i.val - 1) false) := by
  change (if true = true then if i.val = 0 then σ true else if σ true = Sym.mark then Sym.mark
    else Sym.ofBit (d.getD (i.val - 1) false) else σ true) = _
  simp [hi, show σ true ≠ Sym.mark from hσ]

private lemma litCfg_stepBasis (d x : List Bool) {k : ℕ} (hk : k ≤ d.length) :
    (litCfg d x k).stepBasis = Finsupp.single (litCfg d x (k + 1)) 1 := by
  have hfin : (litMachine d).isFinal (litCfg d x k).state = false := by
    simp [litMachine, litCfg, hk]
  have hgt : (litMachine d).isGate (litCfg d x k).state = false := rfl
  simp only [Machine.Config.stepBasis, hfin, hgt, Bool.false_eq_true, ↓reduceIte]
  congr 1
  have hst : (litCfg d x k).classicalNext.state = (litCfg d x (k + 1)).state := by
    simp [Machine.Config.classicalNext, litMachine, litCfg, hk]
  have hhd : (litCfg d x k).classicalNext.head = (litCfg d x (k + 1)).head := by
    funext t; cases t <;> simp [Machine.Config.classicalNext, litMachine, litCfg, hk, Move.toInt]
  have hct : (litCfg d x k).classicalNext.cont = (litCfg d x (k + 1)).cont := by
    funext t z
    have ht_cases : t = (litMachine d).inT ∨ t = (litMachine d).outT := by
      cases t <;> simp [litMachine]
    rcases ht_cases with rfl | rfl
    · have hnot : (litMachine d).inT ∉ (litMachine d).act (litCfg d x k).state := by
        intro h; exact Bool.false_ne_true (Finset.mem_singleton.mp h)
      dsimp only [Machine.Config.classicalNext]
      rw [if_neg hnot]; rfl
    · have hmem : (litMachine d).outT ∈ (litMachine d).act (litCfg d x k).state :=
        Finset.mem_singleton_self _
      dsimp only [Machine.Config.classicalNext]
      rw [if_pos hmem]
      have hhead : (litCfg d x k).head (litMachine d).outT = (k : ℤ) := rfl
      rw [hhead]
      by_cases hz : z = (k : ℤ)
      · subst hz
        rw [Function.update_self]
        by_cases hk0 : k = 0
        · subst hk0; simp [litCfg, litMachine, Machine.mask, Machine.Config.scanned]
        · have hkpos : (1 : ℤ) ≤ (k : ℤ) := by omega
          have hsc : (litCfg d x k).scanned (litMachine d).outT = Sym.blank := by
            simp [Machine.Config.scanned, litCfg, litMachine, hk0]
          have hmask : (litMachine d).mask (litCfg d x k).state (litCfg d x k).scanned
              (litMachine d).outT = Sym.blank := by
            dsimp only [Machine.mask]
            rw [if_pos hmem]
            exact hsc
          have hst_eq : (litCfg d x k).state = some ⟨k, by omega⟩ := by
            simp only [litCfg, hk, ↓reduceDIte]; rfl
          have hwr : ((litMachine d).δ (litCfg d x k).state
              ((litMachine d).mask (litCfg d x k).state (litCfg d x k).scanned)).2.1
              (litMachine d).outT = Sym.ofBit (d.getD (k - 1) false) := by
            rw [hst_eq]
            exact litMachine_delta_write d ⟨k, by omega⟩ _ hk0 (by rw [← hst_eq, hmask]; simp)
          rw [hwr]
          simp [litCfg, litMachine, hk0, hkpos]
      · rw [Function.update_of_ne hz]
        dsimp only [litCfg, litMachine]
        by_cases hz0 : z = 0
        · simp [hz0]
        · simp only [hz0, ↓reduceIte]
          have hiff : (1 ≤ z ∧ z < (k : ℤ)) ↔ (1 ≤ z ∧ z < ((k + 1 : ℕ) : ℤ)) := by omega
          simp [hiff]
  cases h1 : (litCfg d x k).classicalNext; cases h2 : litCfg d x (k + 1)
  rw [h1, h2] at hst hhd hct; simp only at hst hhd hct
  subst hst; subst hhd; subst hct; rfl

private lemma litMachine_branch_det (d x : List Bool) (k : ℕ) (hk : k ≤ d.length + 1) :
    ∃ ρ : List (litMachine d).Record,
      (litMachine d).recSeqs x k = {ρ} ∧
        (litMachine d).branch x ρ = Finsupp.single (litCfg d x k) 1 := by
  induction k with
  | zero =>
      refine ⟨[], by simp [Machine.recSeqs, Machine.extSeqs], ?_⟩
      simp [Machine.branch, litCfg_zero]
  | succ k ih =>
      obtain ⟨ρ, hrec, hbr⟩ := ih (by omega)
      refine ⟨ρ ++ [(litCfg d x k).record], ?_, ?_⟩
      · have hnr : (litMachine d).nextRecords x ρ = {(litCfg d x k).record} := by
          simp [Machine.nextRecords, hbr]
        unfold Machine.recSeqs Machine.extSeqs
        change ((litMachine d).recSeqs x k).biUnion
            (fun ν => ((litMachine d).nextRecords x ([] ++ ν)).image fun r => ν ++ [r]) = _
        rw [hrec]; simp [hnr]
      · simp only [Machine.branch, List.foldl_append, List.foldl_cons, List.foldl_nil]
        change (litMachine d).step ((litMachine d).proj (litCfg d x k).record
          ((litMachine d).branch x ρ)) = _
        rw [hbr]
        have hproj : (litMachine d).proj (litCfg d x k).record
            (Finsupp.single (litCfg d x k) (1 : ℂ)) = Finsupp.single (litCfg d x k) 1 := by
          ext C; simp [Machine.proj, Finsupp.single_apply]
        rw [hproj]
        simp only [Machine.step, Finsupp.linearCombination_single, one_smul]
        exact litCfg_stepBasis d x (by omega)

lemma litMachine_outputProb (d x : List Bool) :
    (litMachine d).outputProb x (d.length + 1) d = 1 := by
  obtain ⟨ρ, hrec, hbr⟩ := litMachine_branch_det d x (d.length + 1) le_rfl
  unfold Machine.outputProb
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hrec, Finset.sum_singleton,
    hbr]
  have hfin : (litMachine d).isFinal (litCfg d x (d.length + 1)).state = true := by
    simp [litMachine, litCfg]
  have houtLen : (litCfg d x (d.length + 1)).outLen = d.length := by
    unfold Machine.Config.outLen
    have hS : {k : ℕ | ∀ i < k,
        (litCfg d x (d.length + 1)).cont (litMachine d).outT ((i : ℤ) + 1) = Sym.b0 ∨
        (litCfg d x (d.length + 1)).cont (litMachine d).outT ((i : ℤ) + 1) = Sym.b1} =
        Set.Iic d.length := by
      ext k; simp only [Set.mem_ofPred_eq, Set.mem_Iic]
      constructor
      · intro hk; by_contra hlt; push Not at hlt
        have hbad := hk d.length hlt
        simp only [litMachine, litCfg] at hbad
        have h1 : ¬ ((d.length : ℤ) + 1 = 0) := by omega
        simp [h1] at hbad
      · intro hk i hi
        simp only [litMachine, litCfg]
        have h1 : ¬ ((i : ℤ) + 1 = 0) := by omega
        have h2 : (1 : ℤ) ≤ (i : ℤ) + 1 ∧ (i : ℤ) + 1 < ((d.length + 1 : ℕ) : ℤ) := by omega
        simp only [h1, ↓reduceIte, h2, and_self]
        cases d.getD ((i : ℤ) + 1 - 1).toNat false <;> simp [Sym.ofBit]
    rw [hS]; exact csSup_Iic
  have hout : (litCfg d x (d.length + 1)).output = d := by
    unfold Machine.Config.output; rw [houtLen]
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [List.getElem_ofFn, litMachine, litCfg]
    have hne0 : ¬ ((i : ℤ) + 1 = 0) := by omega
    have hlt : (1 : ℤ) ≤ (i : ℤ) + 1 ∧ (i : ℤ) + 1 < ((d.length + 1 : ℕ) : ℤ) := by omega
    simp only [hne0, ↓reduceIte, hlt, and_self]
    have htoNat : ((i : ℤ) + 1 - 1).toNat = i := by omega
    rw [htoNat, List.getD_eq_getElem _ _ h2]
    cases d[i] <;> simp [Sym.ofBit]
  rw [Finset.sum_filter]
  simp [hfin, hout]

lemma exists_qKt_witness (G : GlueRoutines) (y x : List Bool) :
    ∃ e : Desc, ∃ t : ℕ, 1 ≤ t ∧ (2 / 3 : ℝ) ≤ e.prob G x t y ∧
      qKt G y x = e.bits.length + Nat.clog 2 t := by
  have hne : {n : ℕ | ∃ e : Desc, ∃ t : ℕ, 1 ≤ t ∧ (2 / 3 : ℝ) ≤ e.prob G x t y ∧
      n = e.bits.length + Nat.clog 2 t}.Nonempty := by
    refine ⟨(Desc.lit y).bits.length + Nat.clog 2 (y.length + 1), Desc.lit y, y.length + 1,
      by omega, ?_, rfl⟩
    have hp : (Desc.lit y).prob G x (y.length + 1) y = 1 := litMachine_outputProb y x
    linarith
  exact Nat.sInf_mem hne

lemma qKt_le_of_feasible (G : GlueRoutines) (y x : List Bool) (e : Desc) (t : ℕ)
    (ht : 1 ≤ t) (hp : (2 / 3 : ℝ) ≤ e.prob G x t y) :
    qKt G y x ≤ e.bits.length + Nat.clog 2 t :=
  Nat.sInf_le ⟨e, t, ht, hp, rfl⟩

/-! ### Part 2: Deterministic (gate-free) machines keep probability `1` after halting -/

private noncomputable def detStep (M : Machine) (C : M.Config) : M.Config :=
  if M.isFinal C.state then C else C.classicalNext

private lemma gateFree_branch_det {M : Machine} (hGF : ∀ p, M.isGate p = false)
    (x : List Bool) (k : ℕ) :
    ∃ ρ : List M.Record,
      M.recSeqs x k = {ρ} ∧
        M.branch x ρ = Finsupp.single ((detStep M)^[k] (M.initConfig x)) 1 := by
  induction k with
  | zero =>
      exact ⟨[], by simp [Machine.recSeqs, Machine.extSeqs], by simp [Machine.branch]⟩
  | succ k ih =>
      obtain ⟨ρ, hrec, hbr⟩ := ih
      set C := (detStep M)^[k] (M.initConfig x)
      refine ⟨ρ ++ [C.record], ?_, ?_⟩
      · have hnr : M.nextRecords x ρ = {C.record} := by simp [Machine.nextRecords, hbr]
        unfold Machine.recSeqs Machine.extSeqs
        change (M.recSeqs x k).biUnion
            (fun ν => (M.nextRecords x ([] ++ ν)).image fun r => ν ++ [r]) = _
        rw [hrec]; simp [hnr]
      · simp only [Machine.branch, List.foldl_append, List.foldl_cons, List.foldl_nil]
        change M.step (M.proj C.record (M.branch x ρ)) = _
        rw [hbr]
        have hproj : M.proj C.record (Finsupp.single C (1 : ℂ)) = Finsupp.single C 1 := by
          ext D; simp [Machine.proj, Finsupp.single_apply]
        rw [hproj]
        simp only [Machine.step, Finsupp.linearCombination_single, one_smul, Function.iterate_succ_apply']
        change C.stepBasis = Finsupp.single (detStep M C) 1
        unfold Machine.Config.stepBasis detStep
        simp only [hGF C.state, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> rfl

private lemma detStep_iterate_of_final {M : Machine} {C : M.Config}
    (hfin : M.isFinal C.state = true) (d : ℕ) :
    (detStep M)^[d] C = C := by
  induction d with
  | zero => rfl
  | succ d ih =>
      rw [Function.iterate_succ_apply', ih]
      simp [detStep, hfin]

private lemma gateFree_outputProb_mono {M : Machine} (hM : M.Valid)
    (hGF : ∀ p, M.isGate p = false) (x y : List Bool) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    (hp : M.outputProb x t₁ y = 1) : M.outputProb x t₂ y = 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  by_cases ht1 : t₁ = 0
  · subst ht1
    simp only [Nat.zero_add]
    unfold Machine.outputProb at hp
    simp only [↓reduceIte] at hp
    have hinit : M.isFinal M.init = true ∧ y = [] := by
      by_contra h
      simp [h] at hp
    by_cases hd : d = 0
    · subst hd; simp [Machine.outputProb, hinit]
    · obtain ⟨ρ, hrec, hbr⟩ := gateFree_branch_det hGF x d
      have hC : (detStep M)^[d] (M.initConfig x) = M.initConfig x :=
        detStep_iterate_of_final (by simpa [Machine.initConfig] using hinit.1) d
      rw [hC] at hbr
      unfold Machine.outputProb
      simp only [hd, ↓reduceIte, hrec, Finset.sum_singleton, hbr]
      have houtLen : (M.initConfig x).outLen = 0 := by
        unfold Machine.Config.outLen
        have hblank : (M.initConfig x).cont M.outT 1 = Sym.blank := by
          simp [Machine.initConfig, Machine.blankOf, hM.io_ne.symm, hM.out_kind]
        have hS : {k : ℕ | ∀ i < k,
            (M.initConfig x).cont M.outT ((i : ℤ) + 1) = Sym.b0 ∨
            (M.initConfig x).cont M.outT ((i : ℤ) + 1) = Sym.b1} = {0} := by
          ext k; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
          constructor
          · intro hk; by_contra hk0
            have := hk 0 (Nat.pos_of_ne_zero hk0)
            simp [hblank] at this
          · rintro rfl i hi; omega
        rw [hS]; simp
      have hout : (M.initConfig x).output = [] := by
        simp [Machine.Config.output, houtLen]
      rw [Finset.sum_filter]
      have hst : (M.initConfig x).state = M.init := rfl
      simp [hst, hinit.1, hinit.2, hout]
  · obtain ⟨ρ₁, hrec₁, hbr₁⟩ := gateFree_branch_det hGF x t₁
    set C₁ := (detStep M)^[t₁] (M.initConfig x)
    unfold Machine.outputProb at hp
    simp only [ht1, ↓reduceIte, hrec₁, Finset.sum_singleton, hbr₁] at hp
    rw [Finset.sum_filter] at hp
    have hC₁ : M.isFinal C₁.state = true ∧ C₁.output = y := by
      by_contra h
      simp [h] at hp
    obtain ⟨ρ₂, hrec₂, hbr₂⟩ := gateFree_branch_det hGF x (t₁ + d)
    have hC₂ : (detStep M)^[t₁ + d] (M.initConfig x) = C₁ := by
      rw [add_comm, Function.iterate_add_apply]
      exact detStep_iterate_of_final hC₁.1 d
    rw [hC₂] at hbr₂
    have ht2 : t₁ + d ≠ 0 := by omega
    unfold Machine.outputProb
    simp only [ht2, ↓reduceIte, hrec₂, Finset.sum_singleton, hbr₂]
    rw [Finset.sum_filter]
    simp [hC₁.1, hC₁.2]

/-! ### Part 3: Output length bounded by steps -/

private def OutWell (M : Machine) : Prop :=
  M.inT ≠ M.outT ∧ M.kind M.inT = TapeKind.classical ∧ M.kind M.outT = TapeKind.classical ∧
    ∀ p, M.IsGateState p → ∀ i, M.kind (M.gtapes p i) = TapeKind.qubit

private lemma desc_outWell (G : GlueRoutines) (e : Desc) : OutWell (e.machine G) := by
  induction e with
  | base A => exact ⟨A.2.2.io_ne, A.2.2.in_kind, A.2.2.out_kind, A.2.2.gate_qubit⟩
  | lit d =>
      exact ⟨Bool.false_ne_true, rfl, rfl, fun _ ⟨_, hg⟩ => by simp [Desc.machine, litMachine] at hg⟩
  | seq g e₁ e₂ ih₁ ih₂ =>
      refine ⟨by simp [Desc.machine, seqMachine, SeqT.inp, SeqT.out],
              by simp [Desc.machine, seqMachine, seqKind, SeqT.inp],
              by simp [Desc.machine, seqMachine, seqKind, SeqT.out], ?_⟩
      intro p ⟨_, hg⟩ i
      rcases p with q | r | q | r | u
      · have hq := ih₁.2.2.2 q.1 ⟨q.2, hg⟩ i
        have hne : (e₁.machine G).gtapes q.1 i ≠ (e₁.machine G).inT := by
          intro heq; rw [heq, ih₁.2.1] at hq; cases hq
        change seqKind (e₁.machine G) (e₂.machine G) (G.α g) (G.β g)
          (seqE₁ (e₁.machine G) (e₂.machine G) (G.α g) (G.β g) ((e₁.machine G).gtapes q.1 i)) =
          TapeKind.qubit
        unfold seqE₁; rw [dif_neg hne]; exact hq
      · simp [Desc.machine, seqMachine] at hg
      · exact ih₂.2.2.2 q.1 ⟨q.2, hg⟩ i
      · simp [Desc.machine, seqMachine] at hg
      · simp [Desc.machine, seqMachine] at hg
  | amp r e ih =>
      unfold Desc.machine ampMachine
      split_ifs with hinit
      · exact ⟨Bool.false_ne_true, rfl, rfl, fun _ ⟨_, hg⟩ => by simp [haltMachine] at hg⟩
      · refine ⟨by simp [ampCore, ampIn, ampOut], by simp [ampCore, ampIn],
                by simp [ampCore, ampOut], ?_⟩
        intro p ⟨_, hg⟩ i
        rcases p with k | ⟨j, cs, H⟩ | c | c | u
        · simp [ampCore] at hg
        · simp only [ampCore, Bool.and_eq_true, Bool.not_eq_true'] at hg
          exact ih.2.2.2 (cs j) ⟨hg.2, hg.1⟩ i
        · simp [ampCore] at hg
        · simp [ampCore] at hg
        · simp [ampCore] at hg

private lemma foldl_writeBits_ne_tape {M : Machine} (C : M.Config) {a : ℕ} (tp : Fin a → M.T)
    (ζ' : Fin a → Bool) (l : List (Fin a)) (acc : M.T → ℤ → Sym) (t : M.T) (z : ℤ)
    (ht : ∀ i ∈ l, tp i ≠ t) :
    (l.foldl
      (fun acc i => Function.update acc (tp i) (Function.update (acc (tp i)) (C.head (tp i))
        (Sym.ofBit (ζ' i)))) acc) t z = acc t z := by
  induction l generalizing acc with
  | nil => rfl
  | cons j l' ih =>
      simp only [List.foldl_cons]
      rw [ih _ (fun i hi => ht i (List.mem_cons_of_mem j hi))]
      simp [Function.update, (ht j (List.mem_cons_self ..)).symm]

private lemma mem_support_step_exists {M : Machine} (v : M.Config →₀ ℂ) {C : M.Config}
    (hC : C ∈ (M.step v).support) :
    ∃ D ∈ v.support, C ∈ D.stepBasis.support := by
  by_contra h; push Not at h
  have hzero : (M.step v) C = 0 := by
    have hstep : M.step v = ∑ D ∈ v.support, v D • D.stepBasis := by
      simp [Machine.step, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [hstep, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun D hD => ?_
    simp [Finsupp.notMem_support_iff.mp (h D hD)]
  exact Finsupp.mem_support_iff.mp hC hzero

private lemma move_toInt_le_one (m : Move) : m.toInt ≤ 1 := by cases m <;> decide

private lemma outBound_branch {M : Machine} (hM : OutWell M) (x : List Bool)
    (ρ : List M.Record) :
    ∀ C ∈ (M.branch x ρ).support,
      C.head M.outT ≤ (ρ.length : ℤ) ∧ ∀ z : ℤ, (ρ.length : ℤ) < z → C.cont M.outT z = Sym.blank := by
  induction ρ using List.reverseRecOn with
  | nil =>
      intro C hC
      have hEq : C = M.initConfig x := by
        have h := Finsupp.mem_support_iff.mp hC
        simp only [Machine.branch, List.foldl_nil, Finsupp.single_apply] at h
        by_contra hne; exact h (by simp [Ne.symm hne])
      subst hEq
      refine ⟨by simp [Machine.initConfig], fun z hz => ?_⟩
      simp only [List.length_nil, CharP.cast_eq_zero] at hz
      have hz0 : z ≠ 0 := by omega
      simp [Machine.initConfig, Machine.blankOf, hz0, hM.1.symm, hM.2.2.1]
  | append_singleton ρ r ih =>
      intro C hC
      have hbr : M.branch x (ρ ++ [r]) = M.step (M.proj r (M.branch x ρ)) := by
        simp [Machine.branch, List.foldl_append]
      rw [hbr] at hC
      obtain ⟨D, hD, hCD⟩ := mem_support_step_exists _ hC
      have hDv : D ∈ (M.branch x ρ).support := by
        have h := Finsupp.mem_support_iff.mp hD
        simp only [Machine.proj, Finsupp.filter_apply] at h
        split_ifs at h with hr
        · exact Finsupp.mem_support_iff.mpr h
        · exact absurd rfl h
      rcases ih D hDv with ⟨hDh, hDc⟩
      simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
      unfold Machine.Config.stepBasis at hCD
      by_cases hfin : M.isFinal D.state = true
      · simp only [hfin, ↓reduceIte, Finsupp.mem_support_iff, Finsupp.single_apply] at hCD
        have hEq : C = D := by by_contra hne; exact hCD (by simp [Ne.symm hne])
        subst hEq; exact ⟨by omega, fun z hz => hDc z (by omega)⟩
      · by_cases hgt : M.isGate D.state = true
        · rw [if_neg hfin, if_pos hgt] at hCD
          dsimp only [Machine.Config.gateImage] at hCD
          have hgp : M.IsGateState D.state := ⟨Bool.eq_false_iff.mpr hfin, hgt⟩
          by_cases hb : ∀ i, D.scanned (M.gtapes D.state i) = Sym.b0 ∨
              D.scanned (M.gtapes D.state i) = Sym.b1
          · rw [if_pos hb] at hCD
            have hne := Finsupp.mem_support_iff.mp hCD
            rw [Finsupp.finsetSum_apply] at hne
            obtain ⟨ζ', _, hζ'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
            have hEq : C = { state := M.gnext D.state
                             cont := D.writeBits (M.gtapes D.state) ζ'
                             head := fun t => D.head t + (M.gmove D.state t).toInt } := by
              by_contra hneC; exact hζ' (by simp [Ne.symm hneC])
            rw [hEq]
            refine ⟨by dsimp only; have := move_toInt_le_one (M.gmove D.state M.outT); omega,
              fun z hz => ?_⟩
            have hnt : ∀ i, M.gtapes D.state i ≠ M.outT := by
              intro i hi; have hq := hM.2.2.2 D.state hgp i; rw [hi, hM.2.2.1] at hq; cases hq
            have hwc : D.writeBits (M.gtapes D.state) ζ' M.outT z = D.cont M.outT z :=
              foldl_writeBits_ne_tape D (M.gtapes D.state) ζ' (List.finRange _) D.cont M.outT z
                (fun i _ => hnt i)
            dsimp only; rw [hwc]; exact hDc z (by omega)
          · rw [if_neg hb] at hCD
            have hne := Finsupp.mem_support_iff.mp hCD
            have hEq : C = { state := M.gnext D.state
                             cont := D.cont
                             head := fun t => D.head t + (M.gmove D.state t).toInt } := by
              by_contra hneC; exact hne (by simp [Ne.symm hneC])
            rw [hEq]
            exact ⟨by dsimp only; have := move_toInt_le_one (M.gmove D.state M.outT); omega,
              fun z hz => hDc z (by omega)⟩
        · rw [if_neg hfin, if_neg hgt] at hCD
          simp only [Finsupp.mem_support_iff] at hCD
          have hEq : C = D.classicalNext := by by_contra hne; exact hCD (by simp [Ne.symm hne])
          subst hEq
          refine ⟨?_, fun z hz => ?_⟩
          · simp only [Machine.Config.classicalNext]
            have := move_toInt_le_one ((M.δ D.state (M.mask D.state D.scanned)).2.2 M.outT)
            omega
          · simp only [Machine.Config.classicalNext]
            split_ifs with hact
            · rw [Function.update_of_ne (by omega)]; exact hDc z (by omega)
            · exact hDc z (by omega)

private lemma extSeqs_length {M : Machine} (x : List Bool) (ρ : List M.Record) (u : ℕ) :
    ∀ ν ∈ M.extSeqs x ρ u, ν.length = u := by
  induction u with
  | zero => intro ν hν; simp [Machine.extSeqs] at hν; simp [hν]
  | succ u ih =>
      intro ν hν; unfold Machine.extSeqs at hν
      rcases Finset.mem_biUnion.mp hν with ⟨μ, hμ, hν'⟩
      rcases Finset.mem_image.mp hν' with ⟨r, _, rfl⟩
      simp [ih μ hμ]

private lemma outputProb_nonneg (M : Machine) (x : List Bool) (t : ℕ) (w : List Bool) :
    0 ≤ M.outputProb x t w := by
  unfold Machine.outputProb
  split_ifs
  · norm_num
  · norm_num
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma length_le_of_outputProb_pos {M : Machine} (hM : OutWell M) (x : List Bool)
    (t : ℕ) (w : List Bool) (hp : 0 < M.outputProb x t w) : w.length ≤ t := by
  unfold Machine.outputProb at hp
  by_cases ht : t = 0
  · subst ht; simp only [↓reduceIte] at hp
    split_ifs at hp with h
    · simp [h.2]
    · linarith
  · simp only [ht, ↓reduceIte] at hp
    have hne : ∃ ρ ∈ M.recSeqs x t,
        (∑ C ∈ (M.branch x ρ).support with M.isFinal C.state = true ∧ C.output = w,
          ‖M.branch x ρ C‖ ^ 2) ≠ 0 := by
      by_contra hall; push Not at hall
      have := Finset.sum_eq_zero hall; linarith
    obtain ⟨ρ, hρ, hsum⟩ := hne
    obtain ⟨C, hC, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    rcases Finset.mem_filter.mp hC with ⟨hCsup, _, hCout⟩
    have hlen : ρ.length = t := extSeqs_length x [] t ρ hρ
    have hblank : C.cont M.outT ((t : ℤ) + 1) = Sym.blank :=
      (outBound_branch hM x ρ C hCsup).2 ((t : ℤ) + 1) (by omega)
    have houtLen : C.outLen ≤ t := by
      unfold Machine.Config.outLen
      by_cases hneS : {k : ℕ | ∀ i < k, C.cont M.outT ((i : ℤ) + 1) = Sym.b0 ∨
          C.cont M.outT ((i : ℤ) + 1) = Sym.b1}.Nonempty
      · exact csSup_le hneS fun k hk => by
          by_contra hgt; push Not at hgt
          have := hk t hgt; rw [hblank] at this; simp at this
      · rw [Set.not_nonempty_iff_eq_empty.mp hneS]; simp
    rw [← hCout, Machine.Config.output, List.length_ofFn]; exact houtLen

private lemma mem_stringsUpTo_of_length_le {w : List Bool} {n : ℕ} (h : w.length ≤ n) :
    w ∈ stringsUpTo n := by
  unfold stringsUpTo
  refine Finset.mem_biUnion.mpr ⟨w.length, Finset.mem_range.mpr (by omega), ?_⟩
  refine Finset.mem_image.mpr ⟨fun i => w.get i, Finset.mem_univ _, by simp⟩

/-! ### Part 4: Length bounds for `bin`, `sd`, and `pair [] w` -/

private lemma bin_length_le (k : ℕ) : ((bin k).length : ℝ) ≤ Real.logb 2 ((k : ℝ) + 2) + 1 := by
  by_cases hk : k = 0
  · subst hk
    have h1 : (bin 0).length = 1 := rfl
    simp [h1]
  · unfold bin
    simp only [hk, ↓reduceIte, List.length_reverse]
    have hbits_len : (Nat.bits k).length = Nat.log 2 k + 1 := by
      induction k using Nat.binaryRec' with
      | zero => exact absurd rfl hk
      | bit b n h ih =>
          rw [Nat.bits_append_bit _ _ h, List.length_cons]
          by_cases hn0 : n = 0
          · subst hn0; simp [h rfl]
          · have hge2 : 2 ≤ Nat.bit b n := by
              cases b
              · simp only [Nat.bit_val]; omega
              · simp only [Nat.bit_val]; omega
            rw [ih hn0, eq_comm, Nat.log_of_one_lt_of_le (by omega) hge2, Nat.bit_div_two]
    rw [hbits_len]
    push_cast
    have hpow : (2 : ℝ) ^ (Nat.log 2 k) ≤ (k : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 hk
    have hle : (Nat.log 2 k : ℝ) ≤ Real.logb 2 ((k : ℝ) + 2) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
      linarith
    linarith

private lemma pair_nil_length_le (w : List Bool) : (pair [] w).length ≤ w.length + 4 := by
  unfold pair
  split_ifs
  · simp
  · simp [sd, bin]
  · simp [sd, bin]

private lemma single_le_double_sum {α β : Type*} (s : Finset α) (t : Finset β)
    (p : α → β → Prop) [∀ a b, Decidable (p a b)] (f : α → β → ℝ) (hf : ∀ a b, 0 ≤ f a b)
    {a : α} {b : β} (ha : a ∈ s) (hb : b ∈ t) (hp : p a b) :
    f a b ≤ ∑ u ∈ s, ∑ v ∈ t with p u v, f u v := by
  have h1 : f a b ≤ ∑ v ∈ t with p a v, f a v :=
    Finset.single_le_sum (f := fun v => f a v) (fun v _ => hf a v)
      (Finset.mem_filter.mpr ⟨hb, hp⟩)
  have h2 : (∑ v ∈ t with p a v, f a v) ≤ ∑ u ∈ s, ∑ v ∈ t with p u v, f u v :=
    Finset.single_le_sum (f := fun u => ∑ v ∈ t with p u v, f u v)
      (fun u _ => Finset.sum_nonneg fun v _ => hf u v) ha
  exact le_trans h1 h2

private lemma time_bound_5_4 {tw w h x' cF MF c₀ K : ℝ}
    (htw : 1 ≤ tw) (hw0 : 0 ≤ w) (hw : w ≤ tw) (hh : 0 ≤ h) (hx' : x' ≤ tw + 4) (hx'0 : 0 ≤ x')
    (hMF1 : 1 ≤ MF) (hMFc : cF ≤ MF) (hc0 : 1 ≤ c₀)
    (hK : (1 + 4 * c₀) * ((1 + 4 * c₀) * (MF + 6) + 2) ≤ K) :
    let t_lit := h + 1
    let t_F := max 1 (cF * (h + w + 1))
    let T₂ := t_lit + t_F + 4 * c₀ * (x' + t_lit + t_F + 1)
    let T := tw + T₂ + 4 * c₀ * (0 + tw + T₂ + 1)
    1 ≤ T ∧ T ≤ K * tw * (h + 2) := by
  intro t_lit t_F T₂ T
  have hP : 2 ≤ tw * (h + 2) := by nlinarith
  have ht_lit_nn : 1 ≤ t_lit := by simp only [t_lit]; linarith
  have ht_F_nn : 1 ≤ t_F := le_max_left _ _
  have hT2_nn : 1 ≤ T₂ := by simp only [T₂]; nlinarith
  constructor
  · simp only [T]; nlinarith
  · have ht_F_le : t_F ≤ MF * (tw * (h + 2)) := by
      apply max_le
      · nlinarith
      · have h1 : h + w + 1 ≤ tw * (h + 2) := by nlinarith
        have hpos : 0 ≤ h + w + 1 := by linarith
        calc cF * (h + w + 1) ≤ MF * (h + w + 1) := mul_le_mul_of_nonneg_right hMFc hpos
          _ ≤ MF * (tw * (h + 2)) := mul_le_mul_of_nonneg_left h1 (by linarith)
    have h6 : x' + t_lit + 1 ≤ 6 * (tw * (h + 2)) := by simp only [t_lit]; nlinarith
    have hx't : x' + t_lit + t_F + 1 ≤ (MF + 6) * (tw * (h + 2)) := by linarith
    have ht12 : t_lit + t_F ≤ (MF + 6) * (tw * (h + 2)) := by linarith
    have hT2_le : T₂ ≤ (1 + 4 * c₀) * (MF + 6) * (tw * (h + 2)) := by
      have hm := mul_le_mul_of_nonneg_left hx't (by linarith : (0 : ℝ) ≤ 4 * c₀)
      simp only [T₂]; linarith
    have htw1 : tw + 1 ≤ 2 * (tw * (h + 2)) := by nlinarith
    have hT_mid : 0 + tw + T₂ + 1 ≤ ((1 + 4 * c₀) * (MF + 6) + 2) * (tw * (h + 2)) := by linarith
    have hT_mid2 : tw + T₂ ≤ ((1 + 4 * c₀) * (MF + 6) + 2) * (tw * (h + 2)) := by linarith
    have hT_le1 : T ≤ (1 + 4 * c₀) * ((1 + 4 * c₀) * (MF + 6) + 2) * (tw * (h + 2)) := by
      have hm := mul_le_mul_of_nonneg_left hT_mid (by linarith : (0 : ℝ) ≤ 4 * c₀)
      simp only [T]; linarith
    have hmK := mul_le_mul_of_nonneg_right hK (by positivity : (0 : ℝ) ≤ tw * (h + 2))
    linarith

/-! ### Part 5: Main proof of Lemma 5.4 -/

lemma lemma_5_4_proof (G : GlueRoutines) (hG : G.Admissible) (F : CodedMachine) (hF : F.Valid)
    (hF₀ : F.GateFree) (φ : List Bool → List Bool → List Bool) (cF : ℝ)
    (hφ : ∀ h w : List Bool,
      F.toMachine.HaltsWithin (pair (pair [] w) h) ⌊cF * (h.length + w.length + 1)⌋₊ ∧
        F.toMachine.outputProbR (pair (pair [] w) h) (cF * (h.length + w.length + 1)) (φ h w) = 1) :
    ∃ c'F : ℝ, ∀ h w : List Bool,
      (qKt G (φ h w) [] : ℝ) ≤ qKt G w [] + h.length + 3 * Real.logb 2 (h.length + 2) + c'F := by
  have hc0 : (1 : ℝ) ≤ (G.c0 : ℝ) := by exact_mod_cast hG.1
  set MF : ℝ := max 1 (|cF| + 1)
  have hMF1 : 1 ≤ MF := le_max_left _ _
  have hMFc : cF ≤ MF := by
    have : cF ≤ |cF| := le_abs_self cF
    have : |cF| + 1 ≤ MF := le_max_right _ _
    linarith
  set K₂ : ℝ := (1 + 4 * (G.c0 : ℝ)) * (MF + 6)
  set K : ℕ := ⌈(1 + 4 * (G.c0 : ℝ)) * (K₂ + 2)⌉₊ + 1
  have hK_ge : (1 + 4 * (G.c0 : ℝ)) * (K₂ + 2) ≤ (K : ℝ) := by
    have := Nat.le_ceil ((1 + 4 * (G.c0 : ℝ)) * (K₂ + 2))
    push_cast [K]; linarith
  refine ⟨(16 + (sd F.encode).length + Nat.clog 2 K : ℕ), ?_⟩
  intro h w
  obtain ⟨e_w, t_w, htw, hpw, hqw⟩ := exists_qKt_witness G w []
  have hw_le : w.length ≤ t_w :=
    length_le_of_outputProb_pos (desc_outWell G e_w) [] t_w w (by change 0 < e_w.prob G [] t_w w; linarith)
  set x' : List Bool := pair [] w
  set t_lit : ℝ := (h.length : ℝ) + 1
  set t_F : ℝ := max 1 (cF * ((h.length : ℝ) + w.length + 1))
  have ht_lit_ge : 1 ≤ t_lit := by simp only [t_lit]; linarith [Nat.cast_nonneg (α := ℝ) h.length]
  have ht_F_ge : 1 ≤ t_F := le_max_left _ _
  have hlit_prob : (Desc.lit h).probR G x' t_lit h = 1 := by
    have hfl : ⌊t_lit⌋₊ = h.length + 1 := by
      simp only [t_lit]; exact_mod_cast Nat.floor_natCast (h.length + 1)
    simp only [Desc.probR, Machine.outputProbR, hfl, Desc.machine]
    exact litMachine_outputProb h x'
  have hF_prob : (Desc.base ⟨F, hF⟩).probR G (pair x' h) t_F (φ h w) = 1 := by
    simp only [Desc.probR, Machine.outputProbR, Desc.machine]
    have hle : ⌊cF * ((h.length : ℝ) + w.length + 1)⌋₊ ≤ ⌊t_F⌋₊ :=
      Nat.floor_mono (le_max_right _ _)
    exact gateFree_outputProb_mono hF.2 hF₀ (pair x' h) (φ h w) hle (hφ h w).2
  set e₂ : Desc := Desc.seq Glue.feed (Desc.lit h) (Desc.base ⟨F, hF⟩)
  set T₂ : ℝ := t_lit + t_F + 4 * (G.c0 : ℝ) * (x'.length + t_lit + t_F + 1)
  have hT₂_ge : 1 ≤ T₂ := by
    have : (0 : ℝ) ≤ (x'.length : ℝ) := Nat.cast_nonneg _
    simp only [T₂]; nlinarith
  have he₂_prob : 1 ≤ e₂.probR G x' T₂ (φ h w) := by
    have hseq := (QuantumKtSoI.lemma_3_9 G hG (Desc.lit h) (Desc.base ⟨F, hF⟩) Glue.feed
      x' t_lit t_F ht_lit_ge ht_F_ge).1 (φ h w)
    have hh_mem : h ∈ stringsUpTo ⌊t_lit⌋₊ := by
      apply mem_stringsUpTo_of_length_le
      have hfl : ⌊t_lit⌋₊ = h.length + 1 := by
        simp only [t_lit]; exact_mod_cast Nat.floor_natCast (h.length + 1)
      omega
    have hφ_len : (φ h w).length ≤ ⌊t_F⌋₊ :=
      length_le_of_outputProb_pos (desc_outWell G (Desc.base ⟨F, hF⟩)) (pair x' h) ⌊t_F⌋₊ (φ h w)
        (by change 0 < (Desc.base ⟨F, hF⟩).probR G (pair x' h) t_F (φ h w); linarith)
    have h1 := single_le_double_sum (stringsUpTo ⌊t_lit⌋₊) (stringsUpTo ⌊t_F⌋₊)
      (fun u v => Glue.feed.beta x' u v = φ h w)
      (fun u v => (Desc.lit h).probR G x' t_lit u *
        (Desc.base ⟨F, hF⟩).probR G (Glue.feed.alpha x' u) t_F v)
      (fun u v => mul_nonneg (outputProb_nonneg _ _ _ _) (outputProb_nonneg _ _ _ _))
      hh_mem (mem_stringsUpTo_of_length_le hφ_len) rfl
    have hprod : (Desc.lit h).probR G x' t_lit h *
        (Desc.base ⟨F, hF⟩).probR G (Glue.feed.alpha x' h) t_F (φ h w) = 1 := by
      simp only [Glue.alpha]; rw [hlit_prob, hF_prob, mul_one]
    have hseq' : (∑ u ∈ stringsUpTo ⌊t_lit⌋₊,
        ∑ v ∈ stringsUpTo ⌊t_F⌋₊ with Glue.feed.beta x' u v = φ h w,
          (Desc.lit h).probR G x' t_lit u *
            (Desc.base ⟨F, hF⟩).probR G (Glue.feed.alpha x' u) t_F v) ≤
        e₂.probR G x' T₂ (φ h w) := by convert hseq using 1
    exact hprod ▸ le_trans h1 hseq'
  set e' : Desc := Desc.seq Glue.feed e_w e₂
  set T : ℝ := (t_w : ℝ) + T₂ + 4 * (G.c0 : ℝ) * ((([] : List Bool).length : ℝ) + t_w + T₂ + 1)
  have hx'R : (x'.length : ℝ) ≤ (t_w : ℝ) + 4 := by
    have : x'.length ≤ w.length + 4 := pair_nil_length_le w
    have : (x'.length : ℝ) ≤ (w.length : ℝ) + 4 := by exact_mod_cast this
    have : (w.length : ℝ) ≤ (t_w : ℝ) := by exact_mod_cast hw_le
    linarith
  have hT_bounds := time_bound_5_4 (tw := (t_w : ℝ)) (w := (w.length : ℝ)) (h := (h.length : ℝ))
    (x' := (x'.length : ℝ)) (cF := cF) (MF := MF) (c₀ := (G.c0 : ℝ)) (K := (K : ℝ))
    (by exact_mod_cast htw) (Nat.cast_nonneg _) (by exact_mod_cast hw_le) (Nat.cast_nonneg _)
    hx'R (Nat.cast_nonneg _) hMF1 hMFc hc0 hK_ge
  have hT_eq : T = (t_w : ℝ) + T₂ + 4 * (G.c0 : ℝ) * (0 + (t_w : ℝ) + T₂ + 1) := by
    simp only [T, List.length_nil, CharP.cast_eq_zero]
  have hT_ge1_real : (1 : ℝ) ≤ T := by rw [hT_eq]; exact hT_bounds.1
  have hT_ge1 : 1 ≤ ⌊T⌋₊ := Nat.le_floor (by push_cast; exact hT_ge1_real)
  have he'_prob : (2 / 3 : ℝ) ≤ e'.prob G [] ⌊T⌋₊ (φ h w) := by
    have hseq := (QuantumKtSoI.lemma_3_9 G hG e_w e₂ Glue.feed [] (t_w : ℝ) T₂
      (by exact_mod_cast htw) hT₂_ge).1 (φ h w)
    have hw_mem : w ∈ stringsUpTo ⌊(t_w : ℝ)⌋₊ := by
      apply mem_stringsUpTo_of_length_le
      simpa [Nat.floor_natCast] using hw_le
    have hφ_len2 : (φ h w).length ≤ ⌊T₂⌋₊ :=
      length_le_of_outputProb_pos (desc_outWell G e₂) x' ⌊T₂⌋₊ (φ h w)
        (by change 0 < e₂.probR G x' T₂ (φ h w); linarith)
    have h1 := single_le_double_sum (stringsUpTo ⌊(t_w : ℝ)⌋₊) (stringsUpTo ⌊T₂⌋₊)
      (fun u v => Glue.feed.beta [] u v = φ h w)
      (fun u v => e_w.probR G [] (t_w : ℝ) u * e₂.probR G (Glue.feed.alpha [] u) T₂ v)
      (fun u v => mul_nonneg (outputProb_nonneg _ _ _ _) (outputProb_nonneg _ _ _ _))
      hw_mem (mem_stringsUpTo_of_length_le hφ_len2) rfl
    have hpwR : e_w.probR G [] (t_w : ℝ) w = e_w.prob G [] t_w w := by
      simp [Desc.probR, Desc.prob, Machine.outputProbR]
    have hmul : (2 / 3 : ℝ) ≤ e_w.probR G [] (t_w : ℝ) w * e₂.probR G x' T₂ (φ h w) := by
      rw [hpwR]; nlinarith
    have hseq' : (∑ u ∈ stringsUpTo ⌊(t_w : ℝ)⌋₊,
        ∑ v ∈ stringsUpTo ⌊T₂⌋₊ with Glue.feed.beta [] u v = φ h w,
          e_w.probR G [] (t_w : ℝ) u * e₂.probR G (Glue.feed.alpha [] u) T₂ v) ≤
        e'.prob G [] ⌊T⌋₊ (φ h w) := by convert hseq using 1; rfl
    exact le_trans hmul (le_trans h1 hseq')
  have hqKt_le : qKt G (φ h w) [] ≤ e'.bits.length + Nat.clog 2 ⌊T⌋₊ :=
    qKt_le_of_feasible G (φ h w) [] e' ⌊T⌋₊ hT_ge1 he'_prob
  have hT_le : T ≤ (K : ℝ) * (t_w : ℝ) * ((h.length : ℝ) + 2) := by
    rw [hT_eq]; exact hT_bounds.2
  have hclog_le : (Nat.clog 2 ⌊T⌋₊ : ℝ) ≤
      (Nat.clog 2 K : ℝ) + Nat.clog 2 t_w + Real.logb 2 ((h.length : ℝ) + 2) + 1 := by
    set lh : ℕ := ⌈Real.logb 2 ((h.length : ℝ) + 2)⌉₊
    have hlog_nn : 0 ≤ Real.logb 2 ((h.length : ℝ) + 2) :=
      Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) h.length])
    have hh_pow : ((h.length : ℝ) + 2) ≤ (2 : ℝ) ^ lh := by
      calc ((h.length : ℝ) + 2) = (2 : ℝ) ^ (Real.logb 2 ((h.length : ℝ) + 2)) :=
            (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
        _ ≤ (2 : ℝ) ^ (lh : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
        _ = (2 : ℝ) ^ lh := Real.rpow_natCast 2 lh
    have hK_pow : (K : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 K) := by
      exact_mod_cast Nat.le_pow_clog (by omega) K
    have htw_pow : (t_w : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 t_w) := by
      exact_mod_cast Nat.le_pow_clog (by omega) t_w
    have hT_pow : (⌊T⌋₊ : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 K + Nat.clog 2 t_w + lh) := by
      calc
        (⌊T⌋₊ : ℝ) ≤ T := Nat.floor_le (by
          have : (0 : ℝ) ≤ (t_w : ℝ) := Nat.cast_nonneg _
          simp only [T, List.length_nil, CharP.cast_eq_zero]; nlinarith)
        _ ≤ (K : ℝ) * (t_w : ℝ) * ((h.length : ℝ) + 2) := hT_le
        _ ≤ (2 : ℝ) ^ (Nat.clog 2 K) * (2 : ℝ) ^ (Nat.clog 2 t_w) * (2 : ℝ) ^ lh := by
            have h12 : (K : ℝ) * (t_w : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 K) * (2 : ℝ) ^ (Nat.clog 2 t_w) :=
              mul_le_mul hK_pow htw_pow (Nat.cast_nonneg _) (by positivity)
            exact mul_le_mul h12 hh_pow (by positivity) (by positivity)
        _ = (2 : ℝ) ^ (Nat.clog 2 K + Nat.clog 2 t_w + lh) := by simp [pow_add]
    have hfloor_pow : ⌊T⌋₊ ≤ 2 ^ (Nat.clog 2 K + Nat.clog 2 t_w + lh) := by exact_mod_cast hT_pow
    have hclog_nat : Nat.clog 2 ⌊T⌋₊ ≤ Nat.clog 2 K + Nat.clog 2 t_w + lh :=
      (Nat.clog_le_iff_le_pow (by omega)).mpr hfloor_pow
    have hlh_le : (lh : ℝ) ≤ Real.logb 2 ((h.length : ℝ) + 2) + 1 :=
      le_of_lt (Nat.ceil_lt_add_one hlog_nn)
    have hcast : (Nat.clog 2 ⌊T⌋₊ : ℝ) ≤ (Nat.clog 2 K : ℝ) + Nat.clog 2 t_w + lh := by
      exact_mod_cast hclog_nat
    linarith
  have he'_len : e'.bits.length =
      e_w.bits.length + (2 * (bin h.length).length + 1 + h.length) + (12 + (sd F.encode).length) := by
    simp only [e', e₂, Desc.bits, sd, List.length_append, List.length_cons, List.length_nil,
      List.length_replicate]
    omega
  have hbin := bin_length_le h.length
  have hqKt_real : (qKt G (φ h w) [] : ℝ) ≤ (e'.bits.length : ℝ) + Nat.clog 2 ⌊T⌋₊ := by
    exact_mod_cast hqKt_le
  have hqw_real : (qKt G w [] : ℝ) = (e_w.bits.length : ℝ) + Nat.clog 2 t_w := by exact_mod_cast hqw
  have he'_real : (e'.bits.length : ℝ) =
      (e_w.bits.length : ℝ) + (2 * ((bin h.length).length : ℝ) + 1 + h.length) +
        (12 + ((sd F.encode).length : ℝ)) := by
    exact_mod_cast he'_len
  push_cast
  linarith

end QuantumKtSoI_Lemma54_Aux

theorem solution (G : GlueRoutines) (hG : G.Admissible) (F : CodedMachine) (hF : F.Valid)
    (hF₀ : F.GateFree) (φ : List Bool → List Bool → List Bool) (cF : ℝ)
    (hφ : ∀ h w : List Bool,
      F.toMachine.HaltsWithin (pair (pair [] w) h) ⌊cF * (h.length + w.length + 1)⌋₊ ∧
        F.toMachine.outputProbR (pair (pair [] w) h) (cF * (h.length + w.length + 1)) (φ h w) = 1) :
    ∃ c'F : ℝ, ∀ h w : List Bool,
      (qKt G (φ h w) [] : ℝ) ≤ qKt G w [] + h.length + 3 * Real.logb 2 (h.length + 2) + c'F :=
  QuantumKtSoI_Lemma54_Aux.lemma_5_4_proof G hG F hF hF₀ φ cF hφ
