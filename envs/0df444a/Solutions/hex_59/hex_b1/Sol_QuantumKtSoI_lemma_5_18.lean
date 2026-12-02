-- Prove2me | solution 1 for QuantumKtSoI.lemma_5_18
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-01T15:14:22.669686+00:00
-- url     : https://prove2.me/submissions/6d82a4e3-3153-43ff-a042-aec8b6e563f3

import Mathlib
import Definitions.hex_1f.hex_f1.Def_QuantumKtSoI_qKt
import Theorems.hex_d9.hex_81.Thm_QuantumKtSoI_lemma_3_9
import Theorems.hex_57.hex_93.Thm_QuantumKtSoI_lemma_3_10

open Classical
open QuantumKtSoI

namespace QuantumKtSoI_Lemma518_Aux

/-! ### Part 1: Feasibility of `LIT(d)` -/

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

/-! ### Part 2: Output length is bounded by the step count, and `0 ≤ outputProb ≤ 1` -/

private def OutWell (M : Machine) : Prop :=
  M.inT ≠ M.outT ∧ M.kind M.inT = TapeKind.classical ∧ M.kind M.outT = TapeKind.classical ∧
    (∀ p, M.IsGateState p → ∀ i, M.kind (M.gtapes p i) = TapeKind.qubit) ∧
    (∀ p, M.IsGateState p → Function.Injective (M.gtapes p))

private lemma desc_outWell (G : GlueRoutines) (e : Desc) : OutWell (e.machine G) := by
  induction e with
  | base A =>
      exact ⟨A.2.2.io_ne, A.2.2.in_kind, A.2.2.out_kind, A.2.2.gate_qubit, A.2.2.gate_inj⟩
  | lit d =>
      exact ⟨Bool.false_ne_true, rfl, rfl,
        fun _ ⟨_, hg⟩ => by simp [Desc.machine, litMachine] at hg,
        fun _ ⟨_, hg⟩ => by simp [Desc.machine, litMachine] at hg⟩
  | seq g e₁ e₂ ih₁ ih₂ =>
      refine ⟨by simp [Desc.machine, seqMachine, SeqT.inp, SeqT.out],
              by simp [Desc.machine, seqMachine, seqKind, SeqT.inp],
              by simp [Desc.machine, seqMachine, seqKind, SeqT.out], ?_, ?_⟩
      · intro p ⟨_, hg⟩ i
        rcases p with q | r | q | r | u
        · have hq : (e₁.machine G).kind ((e₁.machine G).gtapes q.1 i) = TapeKind.qubit :=
            ih₁.2.2.2.1 q.1 ⟨q.2, hg⟩ i
          have hne : (e₁.machine G).gtapes q.1 i ≠ (e₁.machine G).inT := by
            intro heq; rw [heq, ih₁.2.1] at hq; cases hq
          change seqKind (e₁.machine G) (e₂.machine G) (G.α g) (G.β g)
            (seqE₁ (e₁.machine G) (e₂.machine G) (G.α g) (G.β g) ((e₁.machine G).gtapes q.1 i)) =
            TapeKind.qubit
          unfold seqE₁; rw [dif_neg hne]; exact hq
        · simp [Desc.machine, seqMachine] at hg
        · exact ih₂.2.2.2.1 q.1 ⟨q.2, hg⟩ i
        · simp [Desc.machine, seqMachine] at hg
        · simp [Desc.machine, seqMachine] at hg
      · intro p ⟨_, hg⟩
        rcases p with q | r | q | r | u
        · have hinj : Function.Injective (seqE₁ (e₁.machine G) (e₂.machine G) (G.α g) (G.β g)) := by
            intro t₁ t₂ h; unfold seqE₁ at h
            split_ifs at h with h1 h2 h2
            · exact h1.trans h2.symm
            · simp [SeqT.inp] at h
            · simp [SeqT.inp] at h
            · injection h with h; injection h with h; injection h with h
              exact congrArg Subtype.val h
          exact hinj.comp (ih₁.2.2.2.2 q.1 ⟨q.2, hg⟩)
        · simp [Desc.machine, seqMachine] at hg
        · have hinj : Function.Injective (seqE₂ (e₁.machine G) (e₂.machine G) (G.α g) (G.β g)) := by
            intro t₁ t₂ h; unfold seqE₂ at h
            injection h with h; injection h with h; injection h with h; injection h with h
          exact hinj.comp (ih₂.2.2.2.2 q.1 ⟨q.2, hg⟩)
        · simp [Desc.machine, seqMachine] at hg
        · simp [Desc.machine, seqMachine] at hg
  | amp r e ih =>
      unfold Desc.machine ampMachine
      split_ifs with hinit
      · exact ⟨Bool.false_ne_true, rfl, rfl,
          fun _ ⟨_, hg⟩ => by simp [haltMachine] at hg,
          fun _ ⟨_, hg⟩ => by simp [haltMachine] at hg⟩
      · refine ⟨by simp [ampCore, ampIn, ampOut], by simp [ampCore, ampIn],
                by simp [ampCore, ampOut], ?_, ?_⟩
        · intro p ⟨_, hg⟩ i
          rcases p with k | ⟨j, cs, H⟩ | c | c | u
          · simp [ampCore] at hg
          · simp only [ampCore, Bool.and_eq_true, Bool.not_eq_true'] at hg
            exact ih.2.2.2.1 (cs j) ⟨hg.2, hg.1⟩ i
          · simp [ampCore] at hg
          · simp [ampCore] at hg
          · simp [ampCore] at hg
        · intro p ⟨_, hg⟩
          rcases p with k | ⟨j, cs, H⟩ | c | c | u
          · simp [ampCore] at hg
          · simp only [ampCore, Bool.and_eq_true, Bool.not_eq_true'] at hg
            have hinj : Function.Injective (ampCp (e.machine G) r j) := by
              intro t₁ t₂ h; unfold ampCp at h
              injection h with h; injection h with h; exact congrArg Prod.snd h
            exact hinj.comp (ih.2.2.2.2 (cs j) ⟨hg.2, hg.1⟩)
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
      have hne : t ≠ tp j := (ht j (List.mem_cons_self ..)).symm
      simp [Function.update, hne]

private lemma mem_support_step_exists {M : Machine} (v : M.Config →₀ ℂ) {C : M.Config}
    (hC : C ∈ (M.step v).support) :
    ∃ D ∈ v.support, C ∈ D.stepBasis.support := by
  by_contra h
  push Not at h
  have hzero : (M.step v) C = 0 := by
    have hstep : M.step v = ∑ D ∈ v.support, v D • D.stepBasis := by
      simp [Machine.step, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [hstep, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun D hD => ?_
    have hDC : D.stepBasis C = 0 := Finsupp.notMem_support_iff.mp (h D hD)
    simp [hDC]
  exact Finsupp.mem_support_iff.mp hC hzero

private lemma move_toInt_le_one (m : Move) : m.toInt ≤ 1 := by
  cases m <;> decide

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
      have hne : M.outT ≠ M.inT := hM.1.symm
      simp [Machine.initConfig, Machine.blankOf, hz0, hne, hM.2.2.1]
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
        subst hEq
        exact ⟨by omega, fun z hz => hDc z (by omega)⟩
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
              intro i hi
              have hq := hM.2.2.2.1 D.state hgp i
              rw [hi, hM.2.2.1] at hq; cases hq
            have hwc : D.writeBits (M.gtapes D.state) ζ' M.outT z = D.cont M.outT z :=
              foldl_writeBits_ne_tape D (M.gtapes D.state) ζ' (List.finRange _) D.cont M.outT z
                (fun i _ => hnt i)
            dsimp only; rw [hwc]
            exact hDc z (by omega)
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
            · have hne : z ≠ D.head M.outT := by omega
              rw [Function.update_of_ne hne]
              exact hDc z (by omega)
            · exact hDc z (by omega)

private lemma extSeqs_length {M : Machine} (x : List Bool) (ρ : List M.Record) (u : ℕ) :
    ∀ ν ∈ M.extSeqs x ρ u, ν.length = u := by
  induction u with
  | zero => intro ν hν; simp [Machine.extSeqs] at hν; simp [hν]
  | succ u ih =>
      intro ν hν
      unfold Machine.extSeqs at hν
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
      have : ∑ ρ ∈ M.recSeqs x t,
          ∑ C ∈ (M.branch x ρ).support with M.isFinal C.state = true ∧ C.output = w,
            ‖M.branch x ρ C‖ ^ 2 = 0 := Finset.sum_eq_zero hall
      linarith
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
    rw [← hCout, Machine.Config.output, List.length_ofFn]
    exact houtLen

private lemma mem_stringsUpTo_of_length_le {w : List Bool} {n : ℕ} (h : w.length ≤ n) :
    w ∈ stringsUpTo n := by
  unfold stringsUpTo
  refine Finset.mem_biUnion.mpr ⟨w.length, Finset.mem_range.mpr (by omega), ?_⟩
  refine Finset.mem_image.mpr ⟨fun i => w.get i, Finset.mem_univ _, ?_⟩
  simp

/-! ### Part 3: Probability `≤ 1` for every description machine -/

-- Using `lemma_3_9` / `lemma_3_10` does not by itself give `e.prob ≤ 1`;
-- we establish `e.prob G x t y ≤ 1` directly from `OutWell` (specifically `GateInj`).
section ProbLeOne

variable {M : Machine}

private noncomputable def inner (u v : M.Config →₀ ℂ) : ℂ :=
  u.sum fun C a => star a * v C

private lemma inner_single_left (C : M.Config) (a : ℂ) (v : M.Config →₀ ℂ) :
    inner (Finsupp.single C a) v = star a * v C :=
  Finsupp.sum_single_index (by simp)

private lemma inner_single_single (C₁ C₂ : M.Config) (a b : ℂ) :
    inner (Finsupp.single C₁ a) (Finsupp.single C₂ b) = if C₁ = C₂ then star a * b else 0 := by
  by_cases h : C₁ = C₂
  · subst h; simp [inner_single_left]
  · simp [inner_single_left, h]

private lemma inner_add_left (u₁ u₂ v : M.Config →₀ ℂ) :
    inner (u₁ + u₂) v = inner u₁ v + inner u₂ v :=
  Finsupp.sum_add_index' (by simp) (by intros; simp [add_mul])

private lemma inner_add_right (u v₁ v₂ : M.Config →₀ ℂ) :
    inner u (v₁ + v₂) = inner u v₁ + inner u v₂ := by
  unfold inner Finsupp.sum; simp [mul_add, Finset.sum_add_distrib]

private lemma inner_smul_left (a : ℂ) (u v : M.Config →₀ ℂ) :
    inner (a • u) v = star a * inner u v := by
  unfold inner
  rw [Finsupp.sum_of_support_subset (a • u) Finsupp.support_smul _ (by simp)]
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, star_mul', mul_assoc, ← Finset.mul_sum]
  rfl

private lemma inner_smul_right (b : ℂ) (u v : M.Config →₀ ℂ) :
    inner u (b • v) = b * inner u v := by
  unfold inner Finsupp.sum; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun C _ => ?_
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]; ring

private lemma inner_sum_left {ι : Type*} (s : Finset ι) (f : ι → M.Config →₀ ℂ) (v : M.Config →₀ ℂ) :
    inner (∑ i ∈ s, f i) v = ∑ i ∈ s, inner (f i) v := by
  induction s using Finset.induction_on with
  | empty => simp [inner]
  | insert a s ha ih => rw [Finset.sum_insert ha, inner_add_left, ih, Finset.sum_insert ha]

private lemma inner_sum_right {ι : Type*} (u : M.Config →₀ ℂ) (s : Finset ι) (f : ι → M.Config →₀ ℂ) :
    inner u (∑ i ∈ s, f i) = ∑ i ∈ s, inner u (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [inner]
  | insert a s ha ih => rw [Finset.sum_insert ha, inner_add_right, ih, Finset.sum_insert ha]

private lemma inner_self_eq_sqNorm (v : M.Config →₀ ℂ) : inner v v = (M.sqNorm v : ℂ) := by
  unfold inner Machine.sqNorm Finsupp.sum; push_cast
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [show star (v C) * v C = (Complex.normSq (v C) : ℂ) by
    simpa [RCLike.star_def, mul_comm] using (Complex.mul_conj (v C))]
  rw [Complex.normSq_eq_norm_sq]; push_cast; rfl

private lemma sqNorm_step_of_orthonormal (v : M.Config →₀ ℂ)
    (horth : ∀ C₁ ∈ v.support, ∀ C₂ ∈ v.support,
      inner C₁.stepBasis C₂.stepBasis = if C₁ = C₂ then 1 else 0) :
    M.sqNorm (M.step v) = M.sqNorm v := by
  apply Complex.ofReal_injective
  rw [← inner_self_eq_sqNorm, ← inner_self_eq_sqNorm]
  have hstep : M.step v = ∑ C ∈ v.support, v C • C.stepBasis := by
    simp [Machine.step, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [hstep, inner_sum_left]
  calc
    ∑ C₁ ∈ v.support, inner (v C₁ • C₁.stepBasis) (∑ C₂ ∈ v.support, v C₂ • C₂.stepBasis)
        = ∑ C₁ ∈ v.support, ∑ C₂ ∈ v.support,
            star (v C₁) * (v C₂ * inner C₁.stepBasis C₂.stepBasis) := by
          refine Finset.sum_congr rfl fun C₁ _ => ?_
          rw [inner_smul_left, inner_sum_right, Finset.mul_sum]
          refine Finset.sum_congr rfl fun C₂ _ => by rw [inner_smul_right]
    _ = ∑ C₁ ∈ v.support, ∑ C₂ ∈ v.support,
          if C₁ = C₂ then star (v C₁) * v C₂ else 0 := by
          refine Finset.sum_congr rfl fun C₁ h₁ => Finset.sum_congr rfl fun C₂ h₂ => ?_
          rw [horth C₁ h₁ C₂ h₂]; split_ifs <;> simp
    _ = ∑ C₁ ∈ v.support, star (v C₁) * v C₁ := by
          refine Finset.sum_congr rfl fun C₁ h₁ => ?_
          rw [Finset.sum_ite_eq v.support C₁]; simp [h₁]
    _ = inner v v := rfl

private lemma sum_perm_orthonormal {α : Type*} [Fintype α] [DecidableEq α]
    (perm : α → α) (hperm : Function.Injective perm)
    (amp : α → α → ℂ) (hamp : ∀ o i, amp o i = if o = perm i then 1 else 0)
    (b₁ b₂ : α) :
    ∑ o : α, star (amp o b₁) * amp o b₂ = if b₁ = b₂ then 1 else 0 := by
  have h1 : ∀ o : α, star (amp o b₁) * amp o b₂ =
      if o = perm b₁ then (if perm b₁ = perm b₂ then 1 else 0) else 0 := by
    intro o; rw [hamp o b₁, hamp o b₂]; split_ifs <;> simp_all
  simp_rw [h1]; simp [hperm.eq_iff]

private lemma gate_amp_orthonormal (g : Gate) (b₁ b₂ : Fin g.arity → Bool) :
    ∑ ζ' : Fin g.arity → Bool, star (g.amp ζ' b₁) * g.amp ζ' b₂ =
      if b₁ = b₂ then 1 else 0 := by
  cases g with
  | H =>
      have hsq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
        rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have hmul : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (1 / 2 : ℂ) := by rw [← sq, hsq]
      have huniv : (Finset.univ : Finset (Fin Gate.H.arity → Bool)) =
          {fun _ => false, fun _ => true} := by
        ext f; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        cases hf : f ⟨0, by decide⟩
        · left; ext i; fin_cases i; exact hf
        · right; ext i; fin_cases i; exact hf
      have hne_ft : (fun _ : Fin Gate.H.arity => false) ≠ (fun _ => true) := by
        intro h; have := congr_fun h ⟨0, by decide⟩; simp at this
      rw [Finset.sum_congr huniv (fun _ _ => rfl), Finset.sum_pair hne_ft]
      have heq : (b₁ = b₂) ↔ (b₁ ⟨0, by decide⟩ = b₂ ⟨0, by decide⟩) :=
        ⟨fun h => by rw [h], fun h => by ext i; fin_cases i; exact h⟩
      rw [show (if b₁ = b₂ then (1 : ℂ) else 0) =
          (if b₁ ⟨0, by decide⟩ = b₂ ⟨0, by decide⟩ then 1 else 0) by simp [heq]]
      cases hb1 : b₁ ⟨0, by decide⟩ <;> cases hb2 : b₂ ⟨0, by decide⟩ <;>
        simp [Gate.amp, hb1, hb2, hmul] <;> norm_num
  | X =>
      let perm : (Fin Gate.X.arity → Bool) → (Fin Gate.X.arity → Bool) := fun i _ => !(i ⟨0, by decide⟩)
      have hperm : Function.Injective perm := by
        intro i₁ i₂ h; ext k; fin_cases k; simpa [perm] using congr_fun h ⟨0, by decide⟩
      have hamp : ∀ o i, Gate.X.amp o i = if o = perm i then 1 else 0 := by
        intro o i
        have hiff : o ⟨0, by decide⟩ = !(i ⟨0, by decide⟩) ↔ o = perm i :=
          ⟨fun h => by ext k; fin_cases k; exact h, fun h => congr_fun h ⟨0, by decide⟩⟩
        simp [Gate.amp, hiff]
      simpa using sum_perm_orthonormal perm hperm Gate.X.amp hamp b₁ b₂
  | CNOT =>
      let perm : (Fin Gate.CNOT.arity → Bool) → (Fin Gate.CNOT.arity → Bool) :=
        fun i k => if k.val = 0 then i ⟨0, by decide⟩ else xor (i ⟨0, by decide⟩) (i ⟨1, by decide⟩)
      have hperm : Function.Injective perm := by
        intro i₁ i₂ h
        have h0 : i₁ ⟨0, by decide⟩ = i₂ ⟨0, by decide⟩ := congr_fun h ⟨0, by decide⟩
        have h1 : xor (i₁ ⟨0, by decide⟩) (i₁ ⟨1, by decide⟩) =
            xor (i₂ ⟨0, by decide⟩) (i₂ ⟨1, by decide⟩) := congr_fun h ⟨1, by decide⟩
        rw [h0] at h1
        have h1' : i₁ ⟨1, by decide⟩ = i₂ ⟨1, by decide⟩ := by
          cases a : i₂ ⟨0, by decide⟩ <;> cases b : i₁ ⟨1, by decide⟩ <;>
            cases c : i₂ ⟨1, by decide⟩ <;> simp_all
        ext k; fin_cases k <;> assumption
      have hamp : ∀ o i, Gate.CNOT.amp o i = if o = perm i then 1 else 0 := by
        intro o i
        have hiff : (o ⟨0, by decide⟩ = i ⟨0, by decide⟩ ∧
            o ⟨1, by decide⟩ = xor (i ⟨0, by decide⟩) (i ⟨1, by decide⟩)) ↔ o = perm i :=
          ⟨by rintro ⟨h0, h1⟩; ext k; fin_cases k <;> simpa [perm],
           fun h => ⟨congr_fun h ⟨0, by decide⟩, congr_fun h ⟨1, by decide⟩⟩⟩
        simp [Gate.amp, hiff]
      simpa using sum_perm_orthonormal perm hperm Gate.CNOT.amp hamp b₁ b₂
  | SWAP =>
      let perm : (Fin Gate.SWAP.arity → Bool) → (Fin Gate.SWAP.arity → Bool) :=
        fun i k => if k.val = 0 then i ⟨1, by decide⟩ else i ⟨0, by decide⟩
      have hperm : Function.Injective perm := by
        intro i₁ i₂ h
        have h0 : i₁ ⟨1, by decide⟩ = i₂ ⟨1, by decide⟩ := congr_fun h ⟨0, by decide⟩
        have h1 : i₁ ⟨0, by decide⟩ = i₂ ⟨0, by decide⟩ := congr_fun h ⟨1, by decide⟩
        ext k; fin_cases k <;> assumption
      have hamp : ∀ o i, Gate.SWAP.amp o i = if o = perm i then 1 else 0 := by
        intro o i
        have hiff : (o ⟨0, by decide⟩ = i ⟨1, by decide⟩ ∧
            o ⟨1, by decide⟩ = i ⟨0, by decide⟩) ↔ o = perm i :=
          ⟨by rintro ⟨h0, h1⟩; ext k; fin_cases k <;> simpa [perm],
           fun h => ⟨congr_fun h ⟨0, by decide⟩, congr_fun h ⟨1, by decide⟩⟩⟩
        simp [Gate.amp, hiff]
      simpa using sum_perm_orthonormal perm hperm Gate.SWAP.amp hamp b₁ b₂
  | Toff =>
      let perm : (Fin Gate.Toff.arity → Bool) → (Fin Gate.Toff.arity → Bool) :=
        fun i k =>
          if k.val = 0 then i ⟨0, by decide⟩
          else if k.val = 1 then i ⟨1, by decide⟩
          else xor (i ⟨2, by decide⟩) (i ⟨0, by decide⟩ && i ⟨1, by decide⟩)
      have hperm : Function.Injective perm := by
        intro i₁ i₂ h
        have h0 : i₁ ⟨0, by decide⟩ = i₂ ⟨0, by decide⟩ := congr_fun h ⟨0, by decide⟩
        have h1 : i₁ ⟨1, by decide⟩ = i₂ ⟨1, by decide⟩ := congr_fun h ⟨1, by decide⟩
        have h2 : xor (i₁ ⟨2, by decide⟩) (i₁ ⟨0, by decide⟩ && i₁ ⟨1, by decide⟩) =
            xor (i₂ ⟨2, by decide⟩) (i₂ ⟨0, by decide⟩ && i₂ ⟨1, by decide⟩) := congr_fun h ⟨2, by decide⟩
        rw [h0, h1] at h2
        have h2' : i₁ ⟨2, by decide⟩ = i₂ ⟨2, by decide⟩ := by
          cases a : (i₂ ⟨0, by decide⟩ && i₂ ⟨1, by decide⟩) <;>
            cases b : i₁ ⟨2, by decide⟩ <;> cases c : i₂ ⟨2, by decide⟩ <;> simp_all
        ext k; fin_cases k <;> assumption
      have hamp : ∀ o i, Gate.Toff.amp o i = if o = perm i then 1 else 0 := by
        intro o i
        have hiff : (o ⟨0, by decide⟩ = i ⟨0, by decide⟩ ∧
            o ⟨1, by decide⟩ = i ⟨1, by decide⟩ ∧
            o ⟨2, by decide⟩ = xor (i ⟨2, by decide⟩) (i ⟨0, by decide⟩ && i ⟨1, by decide⟩)) ↔
            o = perm i :=
          ⟨by rintro ⟨h0, h1, h2⟩; ext k; fin_cases k <;> simpa [perm],
           fun h => ⟨congr_fun h ⟨0, by decide⟩, congr_fun h ⟨1, by decide⟩,
             congr_fun h ⟨2, by decide⟩⟩⟩
        simp [Gate.amp, hiff]
      simpa using sum_perm_orthonormal perm hperm Gate.Toff.amp hamp b₁ b₂

private lemma foldl_writeBits_at (C : M.Config) {a : ℕ} (tp : Fin a → M.T)
    (htp : Function.Injective tp) (ζ' : Fin a → Bool) (l : List (Fin a)) (hl : l.Nodup)
    (acc : M.T → ℤ → Sym) (i : Fin a) (hi : i ∈ l) :
    (l.foldl
      (fun acc i => Function.update acc (tp i) (Function.update (acc (tp i)) (C.head (tp i))
        (Sym.ofBit (ζ' i)))) acc) (tp i) (C.head (tp i)) = Sym.ofBit (ζ' i) := by
  induction l generalizing acc with
  | nil => cases hi
  | cons j l' ih =>
      rw [List.nodup_cons] at hl; simp only [List.foldl_cons]
      rcases List.mem_cons.mp hi with rfl | hi'
      · rw [foldl_writeBits_ne_tape C tp ζ' l' _ (tp i) (C.head (tp i))
            (fun k hk h => hl.1 (htp h ▸ hk))]
        simp [Function.update]
      · exact ih hl.2 _ hi'

private lemma foldl_writeBits_ne_head (C : M.Config) {a : ℕ} (tp : Fin a → M.T)
    (ζ' : Fin a → Bool) (l : List (Fin a)) (acc : M.T → ℤ → Sym) (t : M.T) (z : ℤ)
    (hz : ∀ i ∈ l, tp i = t → z ≠ C.head (tp i)) :
    (l.foldl
      (fun acc i => Function.update acc (tp i) (Function.update (acc (tp i)) (C.head (tp i))
        (Sym.ofBit (ζ' i)))) acc) t z = acc t z := by
  induction l generalizing acc with
  | nil => rfl
  | cons j l' ih =>
      simp only [List.foldl_cons]
      rw [ih _ (fun i hi => hz i (List.mem_cons_of_mem j hi))]
      by_cases hjt : tp j = t
      · subst hjt; simp [Function.update, hz j (List.mem_cons_self ..) rfl]
      · simp [Function.update, Ne.symm hjt]

private lemma writeBits_at (C : M.Config) {a : ℕ} (tp : Fin a → M.T) (htp : Function.Injective tp)
    (ζ' : Fin a → Bool) (i : Fin a) :
    C.writeBits tp ζ' (tp i) (C.head (tp i)) = Sym.ofBit (ζ' i) :=
  foldl_writeBits_at C tp htp ζ' (List.finRange a) (List.nodup_finRange a) C.cont i
    (List.mem_finRange i)

private lemma writeBits_ne_cell (C : M.Config) {a : ℕ} (tp : Fin a → M.T) (ζ' : Fin a → Bool)
    (t : M.T) (z : ℤ) (h : ∀ i, tp i = t → z ≠ C.head (tp i)) :
    C.writeBits tp ζ' t z = C.cont t z :=
  foldl_writeBits_ne_head C tp ζ' (List.finRange a) C.cont t z (fun i _ => h i)

private lemma writeBits_inj (C : M.Config) {a : ℕ} (tp : Fin a → M.T) (htp : Function.Injective tp) :
    Function.Injective (C.writeBits tp) := by
  intro ζ₁ ζ₂ h; funext i
  have hi := congr_fun (congr_fun h (tp i)) (C.head (tp i))
  rw [writeBits_at C tp htp ζ₁ i, writeBits_at C tp htp ζ₂ i] at hi
  cases h1 : ζ₁ i <;> cases h2 : ζ₂ i <;> simp [Sym.ofBit, h1, h2] at hi ⊢

private lemma sqNorm_recSeqs_eq_one (hM : ∀ p, M.IsGateState p → Function.Injective (M.gtapes p))
    (x : List Bool) (s : ℕ) :
    ∑ ρ ∈ M.recSeqs x s, M.sqNorm (M.branch x ρ) = 1 := by
  have hrecord_fn : ∀ (C : M.Config) (p : M.Q),
      C.record = Machine.Record.fn p ↔ M.isFinal C.state = true ∧ C.state = p := by
    intro C p; unfold Machine.Config.record; split_ifs with h1 <;> simp [h1]
  have hrecord_gt : ∀ (C : M.Config) (p : M.Q),
      C.record = Machine.Record.gt p ↔
        M.isFinal C.state = false ∧ M.isGate C.state = true ∧ C.state = p := by
    intro C p; unfold Machine.Config.record; split_ifs <;> simp_all
  have hrecord_cl : ∀ (C : M.Config) (p : M.Q) (σ : M.T → Sym),
      C.record = Machine.Record.cl p σ ↔
        M.isFinal C.state = false ∧ M.isGate C.state = false ∧
          C.state = p ∧ M.mask p C.scanned = σ := by
    intro C p σ; unfold Machine.Config.record; split_ifs with h1 h2
    · simp [h1]
    · simp [h1, h2]
    · constructor
      · intro h; injection h with hp hσ; subst hp; exact ⟨by simp [h1], by simp [h2], rfl, hσ⟩
      · rintro ⟨_, _, rfl, hσ⟩; exact congrArg (Machine.Record.cl C.state) hσ
  have horth : ∀ (r : M.Record) (C₁ C₂ : M.Config), C₁.record = r → C₂.record = r →
      inner C₁.stepBasis C₂.stepBasis = if C₁ = C₂ then 1 else 0 := by
    intro r C₁ C₂ h₁ h₂
    cases r with
    | fn p =>
        rcases (hrecord_fn C₁ p).mp h₁ with ⟨hf₁, _⟩
        rcases (hrecord_fn C₂ p).mp h₂ with ⟨hf₂, _⟩
        simp [Machine.Config.stepBasis, hf₁, hf₂, inner_single_single]
    | cl p σ =>
        rcases (hrecord_cl C₁ p σ).mp h₁ with ⟨hf₁, hg₁, hs₁, hm₁⟩
        rcases (hrecord_cl C₂ p σ).mp h₂ with ⟨hf₂, hg₂, hs₂, hm₂⟩
        simp only [Machine.Config.stepBasis, hf₁, hg₁, hf₂, hg₂, Bool.false_eq_true, ↓reduceIte,
          inner_single_single]
        have hinj : C₁.classicalNext = C₂.classicalNext → C₁ = C₂ := by
          intro heq
          have hhead : C₁.head = C₂.head := by
            funext t
            have ht := congr_fun (congrArg Machine.Config.head heq) t
            simp only [Machine.Config.classicalNext, hs₁, hs₂, hm₁, hm₂] at ht; omega
          have hcont : C₁.cont = C₂.cont := by
            funext t z
            have htz := congr_fun (congr_fun (congrArg Machine.Config.cont heq) t) z
            simp only [Machine.Config.classicalNext, hs₁, hs₂, hm₁, hm₂] at htz
            by_cases hact : t ∈ M.act p
            · simp only [hact, ↓reduceIte, hhead] at htz
              by_cases hz : z = C₂.head t
              · subst hz
                have hsc₁ : C₁.scanned t = σ t := by simpa [Machine.mask, hact] using congr_fun hm₁ t
                have hsc₂ : C₂.scanned t = σ t := by simpa [Machine.mask, hact] using congr_fun hm₂ t
                calc C₁.cont t (C₂.head t) = C₁.cont t (C₁.head t) := by rw [hhead]
                  _ = C₁.scanned t := rfl
                  _ = σ t := hsc₁
                  _ = C₂.scanned t := hsc₂.symm
              · simpa [Function.update, hz] using htz
            · simpa [hact] using htz
          cases C₁; cases C₂; simp only at hs₁ hs₂ hhead hcont
          subst hs₁; subst hs₂; subst hhead; subst hcont; rfl
        have hiff : C₁.classicalNext = C₂.classicalNext ↔ C₁ = C₂ := ⟨hinj, fun h => by rw [h]⟩
        simp [hiff]
    | gt p =>
        rcases (hrecord_gt C₁ p).mp h₁ with ⟨hf₁, hg₁, hs₁⟩
        rcases (hrecord_gt C₂ p).mp h₂ with ⟨hf₂, hg₂, hs₂⟩
        have htp : Function.Injective (M.gtapes p) := hM p ⟨hs₁ ▸ hf₁, hs₁ ▸ hg₁⟩
        simp only [Machine.Config.stepBasis, hf₁, hg₁, hf₂, hg₂, Bool.false_eq_true, ↓reduceIte]
        dsimp only [Machine.Config.gateImage]; rw [hs₁, hs₂]
        set tp := M.gtapes p; let g := M.gate p
        let mv : M.Config → (M.T → ℤ → Sym) → M.Config := fun C c =>
          { state := M.gnext p, cont := c, head := fun t => C.head t + (M.gmove p t).toInt }
        have hmv_head : ∀ C₁' C₂' c₁ c₂, mv C₁' c₁ = mv C₂' c₂ → C₁'.head = C₂'.head := by
          intro C₁' C₂' c₁ c₂ h; funext t
          have ht := congr_fun (congrArg Machine.Config.head h) t; simp only [mv] at ht; omega
        have hmv_cont : ∀ C₁' C₂' c₁ c₂, mv C₁' c₁ = mv C₂' c₂ → c₁ = c₂ :=
          fun _ _ _ _ h => congrArg Machine.Config.cont h
        by_cases hb₁ : ∀ i : Fin (M.gate p).arity, C₁.scanned (tp i) = Sym.b0 ∨ C₁.scanned (tp i) = Sym.b1
        · by_cases hb₂ : ∀ i : Fin (M.gate p).arity, C₂.scanned (tp i) = Sym.b0 ∨ C₂.scanned (tp i) = Sym.b1
          · rw [if_pos hb₁, if_pos hb₂, inner_sum_left]
            have hterm : ∀ ζ₁ : Fin g.arity → Bool,
                inner (Finsupp.single (mv C₁ (C₁.writeBits tp ζ₁))
                    (g.amp ζ₁ fun i => decide (C₁.scanned (tp i) = Sym.b1)))
                  (∑ ζ₂ : Fin g.arity → Bool,
                    Finsupp.single (mv C₂ (C₂.writeBits tp ζ₂))
                      (g.amp ζ₂ fun i => decide (C₂.scanned (tp i) = Sym.b1))) =
                ∑ ζ₂ : Fin g.arity → Bool,
                  if mv C₁ (C₁.writeBits tp ζ₁) = mv C₂ (C₂.writeBits tp ζ₂) then
                    star (g.amp ζ₁ fun i => decide (C₁.scanned (tp i) = Sym.b1)) *
                      g.amp ζ₂ fun i => decide (C₂.scanned (tp i) = Sym.b1)
                  else 0 := by
              intro ζ₁; rw [inner_sum_right]
              refine Finset.sum_congr rfl fun ζ₂ _ => by rw [inner_single_single]
            change (∑ ζ₁ : Fin g.arity → Bool,
                inner (Finsupp.single (mv C₁ (C₁.writeBits tp ζ₁))
                    (g.amp ζ₁ fun i => decide (C₁.scanned (tp i) = Sym.b1)))
                  (∑ ζ₂ : Fin g.arity → Bool,
                    Finsupp.single (mv C₂ (C₂.writeBits tp ζ₂))
                      (g.amp ζ₂ fun i => decide (C₂.scanned (tp i) = Sym.b1)))) = _
            simp_rw [hterm]
            by_cases hagree : C₁.head = C₂.head ∧
                ∀ t z, (∀ i, tp i = t → z ≠ C₁.head (tp i)) → C₁.cont t z = C₂.cont t z
            · rcases hagree with ⟨hhead, hoff⟩
              have hwb_eq : ∀ ζ : Fin g.arity → Bool, C₁.writeBits tp ζ = C₂.writeBits tp ζ := by
                intro ζ; funext t z
                by_cases hex : ∃ i, tp i = t ∧ z = C₁.head (tp i)
                · rcases hex with ⟨i, rfl, rfl⟩
                  rw [writeBits_at C₁ tp htp ζ i, hhead, writeBits_at C₂ tp htp ζ i]
                · push Not at hex
                  rw [writeBits_ne_cell C₁ tp ζ t z hex,
                      writeBits_ne_cell C₂ tp ζ t z (fun i hi => by rw [← hhead]; exact hex i hi)]
                  exact hoff t z hex
              have hmv_iff : ∀ ζ₁ ζ₂, mv C₁ (C₁.writeBits tp ζ₁) = mv C₂ (C₂.writeBits tp ζ₂) ↔
                  ζ₁ = ζ₂ := by
                intro ζ₁ ζ₂; constructor
                · intro h
                  have hc : C₁.writeBits tp ζ₁ = C₂.writeBits tp ζ₂ := hmv_cont C₁ C₂ _ _ h
                  rw [← hwb_eq ζ₂] at hc; exact writeBits_inj C₁ tp htp hc
                · rintro rfl; simp [mv, hhead, hwb_eq]
              simp only [hmv_iff, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
              rw [gate_amp_orthonormal]
              have hbit_iff : (fun i => decide (C₁.scanned (tp i) = Sym.b1)) =
                  (fun i => decide (C₂.scanned (tp i) = Sym.b1)) ↔ C₁ = C₂ := by
                constructor
                · intro hb
                  have hcont : C₁.cont = C₂.cont := by
                    funext t z
                    by_cases hex : ∃ i, tp i = t ∧ z = C₁.head (tp i)
                    · rcases hex with ⟨i, rfl, rfl⟩
                      have hbi := congr_fun hb i
                      have hsc₁ : C₁.cont (tp i) (C₁.head (tp i)) = C₁.scanned (tp i) := rfl
                      have hsc₂ : C₂.cont (tp i) (C₁.head (tp i)) = C₂.scanned (tp i) := by
                        rw [hhead]; rfl
                      rw [hsc₁, hsc₂]
                      rcases hb₁ i with h0₁ | h1₁ <;> rcases hb₂ i with h0₂ | h1₂
                      · rw [h0₁, h0₂]
                      · simp [h0₁, h1₂] at hbi
                      · simp [h1₁, h0₂] at hbi
                      · rw [h1₁, h1₂]
                    · push Not at hex; exact hoff t z hex
                  cases C₁; cases C₂; simp only at hs₁ hs₂ hhead hcont
                  subst hs₁; subst hs₂; subst hhead; subst hcont; rfl
                · rintro rfl; rfl
              by_cases hC : C₁ = C₂
              · simp [hC]
              · have hne : (fun i => decide (C₁.scanned (tp i) = Sym.b1)) ≠
                    (fun i => decide (C₂.scanned (tp i) = Sym.b1)) := mt hbit_iff.mp hC
                simp only [hC, ↓reduceIte]; exact if_neg hne
            · have hne_cfg : C₁ ≠ C₂ := by rintro rfl; exact hagree ⟨rfl, fun _ _ _ => rfl⟩
              have hdisj : ∀ ζ₁ ζ₂, mv C₁ (C₁.writeBits tp ζ₁) ≠ mv C₂ (C₂.writeBits tp ζ₂) := by
                intro ζ₁ ζ₂ h; apply hagree
                have hhead := hmv_head C₁ C₂ _ _ h
                refine ⟨hhead, fun t z hz => ?_⟩
                have htz := congr_fun (congr_fun (hmv_cont C₁ C₂ _ _ h) t) z
                rw [writeBits_ne_cell C₁ tp ζ₁ t z hz,
                    writeBits_ne_cell C₂ tp ζ₂ t z (fun i hi => by rw [← hhead]; exact hz i hi)] at htz
                exact htz
              simp [hne_cfg, hdisj]
          · rw [if_pos hb₁, if_neg hb₂]
            have hne_cfg : C₁ ≠ C₂ := by rintro rfl; exact hb₂ hb₁
            rw [inner_sum_left]
            have hzero : ∀ ζ₁ : Fin g.arity → Bool,
                inner (Finsupp.single (mv C₁ (C₁.writeBits tp ζ₁))
                    (g.amp ζ₁ fun i => decide (C₁.scanned (tp i) = Sym.b1)))
                  (Finsupp.single (mv C₂ C₂.cont) 1) = 0 := by
              intro ζ₁; rw [inner_single_single]
              have hne : mv C₁ (C₁.writeBits tp ζ₁) ≠ mv C₂ C₂.cont := by
                intro h; have hhead := hmv_head C₁ C₂ _ _ h; apply hb₂; intro i
                have hi := congr_fun (congr_fun (hmv_cont C₁ C₂ _ _ h) (tp i)) (C₁.head (tp i))
                rw [writeBits_at C₁ tp htp ζ₁ i, hhead] at hi
                change C₂.scanned (tp i) = Sym.b0 ∨ C₂.scanned (tp i) = Sym.b1
                rw [Machine.Config.scanned, ← hi]; cases ζ₁ i <;> simp [Sym.ofBit]
              simp [hne]
            change (∑ ζ₁ : Fin g.arity → Bool,
                inner (Finsupp.single (mv C₁ (C₁.writeBits tp ζ₁))
                    (g.amp ζ₁ fun i => decide (C₁.scanned (tp i) = Sym.b1)))
                  (Finsupp.single (mv C₂ C₂.cont) 1)) = _
            simp [hne_cfg, hzero]
        · by_cases hb₂ : ∀ i : Fin (M.gate p).arity, C₂.scanned (tp i) = Sym.b0 ∨ C₂.scanned (tp i) = Sym.b1
          · rw [if_neg hb₁, if_pos hb₂]
            have hne_cfg : C₁ ≠ C₂ := by rintro rfl; exact hb₁ hb₂
            rw [inner_sum_right]
            have hzero : ∀ ζ₂ : Fin g.arity → Bool,
                inner (Finsupp.single (mv C₁ C₁.cont) 1)
                  (Finsupp.single (mv C₂ (C₂.writeBits tp ζ₂))
                    (g.amp ζ₂ fun i => decide (C₂.scanned (tp i) = Sym.b1))) = 0 := by
              intro ζ₂; rw [inner_single_single]
              have hne : mv C₁ C₁.cont ≠ mv C₂ (C₂.writeBits tp ζ₂) := by
                intro h; have hhead := hmv_head C₁ C₂ _ _ h; apply hb₁; intro i
                have hi := congr_fun (congr_fun (hmv_cont C₁ C₂ _ _ h) (tp i)) (C₂.head (tp i))
                rw [writeBits_at C₂ tp htp ζ₂ i, ← hhead] at hi
                change C₁.scanned (tp i) = Sym.b0 ∨ C₁.scanned (tp i) = Sym.b1
                rw [Machine.Config.scanned, hi]; cases ζ₂ i <;> simp [Sym.ofBit]
              simp [hne]
            change (∑ ζ₂ : Fin g.arity → Bool,
                inner (Finsupp.single (mv C₁ C₁.cont) 1)
                  (Finsupp.single (mv C₂ (C₂.writeBits tp ζ₂))
                    (g.amp ζ₂ fun i => decide (C₂.scanned (tp i) = Sym.b1)))) = _
            simp [hne_cfg, hzero]
          · rw [if_neg hb₁, if_neg hb₂]
            change inner (Finsupp.single (mv C₁ C₁.cont) 1) (Finsupp.single (mv C₂ C₂.cont) 1) = _
            rw [inner_single_single]
            have hiff : mv C₁ C₁.cont = mv C₂ C₂.cont ↔ C₁ = C₂ :=
              ⟨fun h => by
                have hhead := hmv_head C₁ C₂ _ _ h
                have hcont : C₁.cont = C₂.cont := hmv_cont C₁ C₂ _ _ h
                cases C₁; cases C₂; simp only at hs₁ hs₂ hhead hcont
                subst hs₁; subst hs₂; subst hhead; subst hcont; rfl,
               fun h => by rw [h]⟩
            simp [hiff]
  have hstep : ∀ φ : M.Config →₀ ℂ,
      ∑ r ∈ φ.support.image Machine.Config.record, M.sqNorm (M.step (M.proj r φ)) = M.sqNorm φ := by
    intro φ
    have h1 : ∀ r : M.Record, M.sqNorm (M.step (M.proj r φ)) = M.sqNorm (M.proj r φ) := by
      intro r
      refine sqNorm_step_of_orthonormal (M.proj r φ) fun C₁ h₁ C₂ h₂ => ?_
      have hr₁ : C₁.record = r := ((by simpa [Machine.proj, Finsupp.mem_support_iff] using h₁) :
        φ C₁ ≠ 0 ∧ C₁.record = r).2
      have hr₂ : C₂.record = r := ((by simpa [Machine.proj, Finsupp.mem_support_iff] using h₂) :
        φ C₂ ≠ 0 ∧ C₂.record = r).2
      exact horth r C₁ C₂ hr₁ hr₂
    calc
      ∑ r ∈ φ.support.image Machine.Config.record, M.sqNorm (M.step (M.proj r φ))
          = ∑ r ∈ φ.support.image Machine.Config.record, M.sqNorm (M.proj r φ) :=
            Finset.sum_congr rfl fun r _ => h1 r
      _ = ∑ r ∈ φ.support.image Machine.Config.record,
            ∑ C ∈ φ.support with C.record = r, ‖φ C‖ ^ 2 := by
            refine Finset.sum_congr rfl fun r _ => ?_
            unfold Machine.sqNorm Machine.proj Finsupp.sum
            have hsup : (φ.filter fun C => C.record = r).support =
                φ.support.filter (fun C => C.record = r) := by ext C; simp [Finsupp.mem_support_iff]
            rw [hsup]; refine Finset.sum_congr rfl fun C hC => by simp [(Finset.mem_filter.mp hC).2]
      _ = ∑ C ∈ φ.support, ‖φ C‖ ^ 2 :=
            Finset.sum_fiberwise_of_maps_to
              (fun C hC => Finset.mem_image_of_mem _ hC) (fun C => ‖φ C‖ ^ 2)
      _ = M.sqNorm φ := rfl
  have hext : ∀ (ρ : List M.Record) (u : ℕ),
      ∑ ν ∈ M.extSeqs x ρ u, M.sqNorm (M.branch x (ρ ++ ν)) = M.sqNorm (M.branch x ρ) := by
    intro ρ u
    induction u with
    | zero => simp [Machine.extSeqs]
    | succ u ih =>
        unfold Machine.extSeqs; rw [Finset.sum_biUnion]
        · calc
            ∑ ν ∈ M.extSeqs x ρ u,
                ∑ μ ∈ (M.nextRecords x (ρ ++ ν)).image (fun r => ν ++ [r]),
                  M.sqNorm (M.branch x (ρ ++ μ))
                = ∑ ν ∈ M.extSeqs x ρ u,
                    ∑ r ∈ M.nextRecords x (ρ ++ ν),
                      M.sqNorm (M.branch x (ρ ++ (ν ++ [r]))) := by
                  refine Finset.sum_congr rfl fun ν _ => ?_
                  rw [Finset.sum_image]; intro r₁ _ r₂ _ h; simpa using h
            _ = ∑ ν ∈ M.extSeqs x ρ u, M.sqNorm (M.branch x (ρ ++ ν)) := by
                  refine Finset.sum_congr rfl fun ν _ => ?_
                  have hbr : ∀ r, M.branch x (ρ ++ (ν ++ [r])) =
                      M.step (M.proj r (M.branch x (ρ ++ ν))) := by
                    intro r; rw [← List.append_assoc]; simp [Machine.branch, List.foldl_append]
                  simp_rw [hbr]; exact hstep (M.branch x (ρ ++ ν))
            _ = M.sqNorm (M.branch x ρ) := ih
        · intro ν₁ _ ν₂ _ hne
          simp only [Function.onFun, Finset.disjoint_left]
          intro μ hμ₁ hμ₂
          rcases Finset.mem_image.mp hμ₁ with ⟨r₁, _, rfl⟩
          rcases Finset.mem_image.mp hμ₂ with ⟨r₂, _, hEq⟩
          exact hne (by simpa using (congrArg List.dropLast hEq).symm)
  simpa [Machine.recSeqs, Machine.branch, Machine.sqNorm] using hext [] s

private lemma outputProb_le_one (hM : ∀ p, M.IsGateState p → Function.Injective (M.gtapes p))
    (x : List Bool) (t : ℕ) (w : List Bool) : M.outputProb x t w ≤ 1 := by
  unfold Machine.outputProb
  split_ifs
  · norm_num
  · norm_num
  · calc
      ∑ ρ ∈ M.recSeqs x t,
          ∑ C ∈ (M.branch x ρ).support with M.isFinal C.state = true ∧ C.output = w,
            ‖M.branch x ρ C‖ ^ 2
          ≤ ∑ ρ ∈ M.recSeqs x t, M.sqNorm (M.branch x ρ) := by
            refine Finset.sum_le_sum fun ρ _ => ?_
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => sq_nonneg _)
      _ = 1 := sqNorm_recSeqs_eq_one hM x t

end ProbLeOne

/-! ### Part 4: Binomial amplification bound at `r = 7` -/

private lemma binom_seven_ge {p : ℝ} (hp : (2 / 3 : ℝ) ≤ p) (hp1 : p ≤ 1) :
    (1808 / 2187 : ℝ) ≤
      ∑ k ∈ (Finset.range 8).filter (fun k => 7 < 2 * k),
        ((7 : ℕ).choose k : ℝ) * p ^ k * (1 - p) ^ (7 - k) := by
  have hfilt : (Finset.range 8).filter (fun k => 7 < 2 * k) = {4, 5, 6, 7} := by decide
  rw [hfilt]
  norm_num [Finset.sum_insert, Finset.sum_singleton, Nat.choose]
  set q : ℝ := 1 - p
  have hq0 : 0 ≤ q := by linarith
  have hq1 : q ≤ 1 / 3 := by linarith
  have hid :
      35 * p ^ 4 * q ^ 3 + (21 * p ^ 5 * q ^ 2 + (7 * p ^ 6 * q + p ^ 7)) - 1808 / 2187 =
      (1 / 3 - q) * (379 / 729 + 379 / 243 * q + 379 / 81 * q ^ 2 + 379 / 27 * q ^ 3 -
        566 / 9 * q ^ 4 + 190 / 3 * q ^ 5 - 20 * q ^ 6) := by
    have hpq : p = 1 - q := by simp only [q]; ring
    rw [hpq]; ring
  have hq2_nn : 0 ≤ q ^ 2 := sq_nonneg q
  have hq3_nn : 0 ≤ q ^ 3 := pow_nonneg hq0 3
  have hq5_nn : 0 ≤ q ^ 5 := pow_nonneg hq0 5
  have hq4_le : q ^ 4 ≤ (1 / 3 : ℝ) * q ^ 3 := by
    have : q ^ 4 = q * q ^ 3 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right hq1 hq3_nn
  have hq6_le : q ^ 6 ≤ (1 / 27 : ℝ) * q ^ 3 := by
    have hq3_le : q ^ 3 ≤ (1 / 3 : ℝ) ^ 3 := pow_le_pow_left₀ hq0 hq1 3
    have : q ^ 6 = q ^ 3 * q ^ 3 := by ring
    rw [this]
    have h := mul_le_mul_of_nonneg_right hq3_le hq3_nn
    norm_num at h; exact h
  have hq3_le_q2 : q ^ 3 ≤ (1 / 3 : ℝ) * q ^ 2 := by
    have : q ^ 3 = q * q ^ 2 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right hq1 hq2_nn
  have hQ_nn : 0 ≤ 379 / 729 + 379 / 243 * q + 379 / 81 * q ^ 2 + 379 / 27 * q ^ 3 -
      566 / 9 * q ^ 4 + 190 / 3 * q ^ 5 - 20 * q ^ 6 := by
    linarith
  have hprod_nn : 0 ≤ (1 / 3 - q) * (379 / 729 + 379 / 243 * q + 379 / 81 * q ^ 2 +
      379 / 27 * q ^ 3 - 566 / 9 * q ^ 4 + 190 / 3 * q ^ 5 - 20 * q ^ 6) :=
    mul_nonneg (by linarith) hQ_nn
  linarith

/-! ### Part 5: Main proof of Lemma 5.18 -/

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

private lemma time_bound_5_18 {t₁ t₂ w x c₁ c₀ K : ℝ}
    (ht1 : 1 ≤ t₁) (ht2 : 1 ≤ t₂) (hw : 0 ≤ w) (hx0 : 0 ≤ x) (hx : x ≤ t₁)
    (hc1 : 1 ≤ c₁) (hc0 : 1 ≤ c₀) (hK : (1 + 4 * c₀) * (147 * c₁ + 1) ≤ K) :
    let T₁ := c₁ * 7 ^ 2 * (t₁ + w + 1)
    let T₂ := c₁ * 7 ^ 2 * (t₂ + (w + x) + 1)
    1 ≤ T₁ + T₂ + 4 * c₀ * (w + T₁ + T₂ + 1) ∧
      T₁ + T₂ + 4 * c₀ * (w + T₁ + T₂ + 1) ≤ K * t₁ * t₂ * (w + 2) := by
  intro T₁ T₂
  have hP : 1 ≤ t₁ * t₂ := by nlinarith
  have hW : 2 ≤ w + 2 := by linarith
  have h1 : t₁ + w + 1 ≤ t₁ * (w + 2) := by nlinarith
  have hsum1 : t₁ + w + 1 ≤ t₁ * t₂ * (w + 2) := by nlinarith
  have h2 : t₂ + w + t₁ + 1 ≤ 2 * t₁ * t₂ * (w + 2) := by
    have ha : t₁ ≤ t₁ * t₂ := by nlinarith
    have hb : t₂ ≤ t₁ * t₂ := by nlinarith
    have hc : t₁ + t₂ ≤ 2 * (t₁ * t₂) := by linarith
    nlinarith
  have hsum2 : t₂ + (w + x) + 1 ≤ 2 * t₁ * t₂ * (w + 2) := by linarith
  have hT1 : T₁ ≤ 49 * c₁ * (t₁ * t₂ * (w + 2)) := by
    have : T₁ = 49 * c₁ * (t₁ + w + 1) := by simp only [T₁]; ring
    rw [this]; exact mul_le_mul_of_nonneg_left hsum1 (by linarith)
  have hT2 : T₂ ≤ 98 * c₁ * (t₁ * t₂ * (w + 2)) := by
    have : T₂ = 49 * c₁ * (t₂ + (w + x) + 1) := by simp only [T₂]; ring
    rw [this]
    have h49 : 0 ≤ 49 * c₁ := by linarith
    have := mul_le_mul_of_nonneg_left hsum2 h49
    linarith
  have hT12 : T₁ + T₂ ≤ 147 * c₁ * (t₁ * t₂ * (w + 2)) := by linarith
  have hw1 : w + 1 ≤ t₁ * t₂ * (w + 2) := by nlinarith
  have hT1_nn : 1 ≤ T₁ := by
    have : T₁ = 49 * c₁ * (t₁ + w + 1) := by simp only [T₁]; ring
    rw [this]; nlinarith
  have hT2_nn : 1 ≤ T₂ := by
    have : T₂ = 49 * c₁ * (t₂ + (w + x) + 1) := by simp only [T₂]; ring
    rw [this]; nlinarith
  constructor
  · nlinarith
  · have hstep : T₁ + T₂ + 4 * c₀ * (w + T₁ + T₂ + 1) ≤
        (1 + 4 * c₀) * (147 * c₁ + 1) * (t₁ * t₂ * (w + 2)) := by
      have hmid : w + T₁ + T₂ + 1 ≤ (147 * c₁ + 1) * (t₁ * t₂ * (w + 2)) := by linarith
      have hmul := mul_le_mul_of_nonneg_left hmid (by linarith : (0 : ℝ) ≤ 4 * c₀)
      have hpos : 0 ≤ t₁ * t₂ * (w + 2) := by positivity
      linarith
    have hmulK := mul_le_mul_of_nonneg_right hK (by positivity : (0 : ℝ) ≤ t₁ * t₂ * (w + 2))
    linarith

lemma lemma_5_18_proof (G : GlueRoutines) (hG : G.Admissible) :
    ∃ cS : ℝ, 1 ≤ cS ∧ ∀ w x y : List Bool,
      (qKt G (x ++ y) w : ℝ) ≤ qKt G x w + qKt G y (w ++ x) + Real.logb 2 (w.length + 2) + cS := by
  obtain ⟨c₁, hc₁, hamp⟩ := QuantumKtSoI.lemma_3_10
  have hc0 : (1 : ℝ) ≤ (G.c0 : ℝ) := by exact_mod_cast hG.1
  let r₀ : ℕ+ := ⟨7, by decide⟩
  set K : ℕ := ⌈(1 + 4 * (G.c0 : ℝ)) * (147 * c₁ + 1)⌉₊ + 1
  have hK_ge : (1 + 4 * (G.c0 : ℝ)) * (147 * c₁ + 1) ≤ (K : ℝ) := by
    have := Nat.le_ceil ((1 + 4 * (G.c0 : ℝ)) * (147 * c₁ + 1))
    push_cast [K]; linarith
  refine ⟨(10 + 2 * (sdNat 7).length + Nat.clog 2 K : ℕ), by norm_cast; omega, ?_⟩
  intro w x y
  obtain ⟨e₁, t₁, ht₁, hp₁, hq₁⟩ := exists_qKt_witness G x w
  obtain ⟨e₂, t₂, ht₂, hp₂, hq₂⟩ := exists_qKt_witness G y (w ++ x)
  have hp₁_le : e₁.prob G w t₁ x ≤ 1 :=
    outputProb_le_one (desc_outWell G e₁).2.2.2.2 w t₁ x
  have hp₂_le : e₂.prob G (w ++ x) t₂ y ≤ 1 :=
    outputProb_le_one (desc_outWell G e₂).2.2.2.2 (w ++ x) t₂ y
  have hx_le : x.length ≤ t₁ :=
    length_le_of_outputProb_pos (desc_outWell G e₁) w t₁ x (by change 0 < e₁.prob G w t₁ x; linarith)
  have hy_le : y.length ≤ t₂ :=
    length_le_of_outputProb_pos (desc_outWell G e₂) (w ++ x) t₂ y
      (by change 0 < e₂.prob G (w ++ x) t₂ y; linarith)
  set T₁ : ℝ := c₁ * (r₀ : ℝ) ^ 2 * ((t₁ : ℝ) + w.length + 1)
  set T₂ : ℝ := c₁ * (r₀ : ℝ) ^ 2 * ((t₂ : ℝ) + (w ++ x).length + 1)
  have hT₁_ge : 1 ≤ T₁ := by
    have ht1R : (1 : ℝ) ≤ (t₁ : ℝ) := by exact_mod_cast ht₁
    have hr0 : (r₀ : ℝ) = 7 := by simp [r₀]
    simp only [T₁, hr0]; nlinarith [Nat.cast_nonneg (α := ℝ) w.length]
  have hT₂_ge : 1 ≤ T₂ := by
    have ht2R : (1 : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast ht₂
    have hr0 : (r₀ : ℝ) = 7 := by simp [r₀]
    simp only [T₂, hr0]; nlinarith [Nat.cast_nonneg (α := ℝ) (w ++ x).length]
  have hamp₁ := (hamp G hG e₁ w (t₁ : ℝ) (by exact_mod_cast ht₁) r₀).1 x
  have hamp₂ := (hamp G hG e₂ (w ++ x) (t₂ : ℝ) (by exact_mod_cast ht₂) r₀).1 y
  have hprobR₁ : e₁.probR G w (t₁ : ℝ) x = e₁.prob G w t₁ x := by
    simp [Desc.probR, Desc.prob, Machine.outputProbR]
  have hprobR₂ : e₂.probR G (w ++ x) (t₂ : ℝ) y = e₂.prob G (w ++ x) t₂ y := by
    simp [Desc.probR, Desc.prob, Machine.outputProbR]
  rw [hprobR₁] at hamp₁
  rw [hprobR₂] at hamp₂
  have hp₁' : (1808 / 2187 : ℝ) ≤ (Desc.amp r₀ e₁).probR G w T₁ x :=
    le_trans (binom_seven_ge hp₁ hp₁_le) hamp₁
  have hp₂' : (1808 / 2187 : ℝ) ≤ (Desc.amp r₀ e₂).probR G (w ++ x) T₂ y :=
    le_trans (binom_seven_ge hp₂ hp₂_le) hamp₂
  set e : Desc := Desc.seq Glue.cat (Desc.amp r₀ e₁) (Desc.amp r₀ e₂)
  set T : ℝ := T₁ + T₂ + 4 * (G.c0 : ℝ) * (w.length + T₁ + T₂ + 1)
  have hseq := (QuantumKtSoI.lemma_3_9 G hG (Desc.amp r₀ e₁) (Desc.amp r₀ e₂) Glue.cat
    w T₁ T₂ hT₁_ge hT₂_ge).1 (x ++ y)
  have ht₁_le_T₁ : t₁ ≤ ⌊T₁⌋₊ := by
    apply Nat.le_floor
    have hr0 : (r₀ : ℝ) = 7 := by simp [r₀]
    have hw0 : (0 : ℝ) ≤ (w.length : ℝ) := Nat.cast_nonneg _
    have ht1R : (1 : ℝ) ≤ (t₁ : ℝ) := by exact_mod_cast ht₁
    simp only [T₁, hr0]; nlinarith
  have ht₂_le_T₂ : t₂ ≤ ⌊T₂⌋₊ := by
    apply Nat.le_floor
    have hr0 : (r₀ : ℝ) = 7 := by simp [r₀]
    have hw0 : (0 : ℝ) ≤ ((w ++ x).length : ℝ) := Nat.cast_nonneg _
    have ht2R : (1 : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast ht₂
    simp only [T₂, hr0]; nlinarith
  have hterm_le : (Desc.amp r₀ e₁).probR G w T₁ x * (Desc.amp r₀ e₂).probR G (w ++ x) T₂ y ≤
      e.probR G w T (x ++ y) := by
    have h1 := single_le_double_sum (stringsUpTo ⌊T₁⌋₊) (stringsUpTo ⌊T₂⌋₊)
      (fun u v => Glue.cat.beta w u v = x ++ y)
      (fun u v => (Desc.amp r₀ e₁).probR G w T₁ u * (Desc.amp r₀ e₂).probR G (Glue.cat.alpha w u) T₂ v)
      (fun u v => mul_nonneg (outputProb_nonneg _ _ _ _) (outputProb_nonneg _ _ _ _))
      (mem_stringsUpTo_of_length_le (le_trans hx_le ht₁_le_T₁))
      (mem_stringsUpTo_of_length_le (le_trans hy_le ht₂_le_T₂))
      rfl
    have hseq' : (∑ u ∈ stringsUpTo ⌊T₁⌋₊,
        ∑ v ∈ stringsUpTo ⌊T₂⌋₊ with Glue.cat.beta w u v = x ++ y,
          (Desc.amp r₀ e₁).probR G w T₁ u * (Desc.amp r₀ e₂).probR G (Glue.cat.alpha w u) T₂ v) ≤
        e.probR G w T (x ++ y) := by convert hseq using 1
    exact le_trans h1 hseq'
  have hp_ge : (2 / 3 : ℝ) ≤ e.prob G w ⌊T⌋₊ (x ++ y) := by
    have hprod : (2 / 3 : ℝ) ≤ (1808 / 2187 : ℝ) * (1808 / 2187 : ℝ) := by norm_num
    have hmul : (1808 / 2187 : ℝ) * (1808 / 2187 : ℝ) ≤
        (Desc.amp r₀ e₁).probR G w T₁ x * (Desc.amp r₀ e₂).probR G (w ++ x) T₂ y :=
      mul_le_mul hp₁' hp₂' (by norm_num) (by linarith)
    exact le_trans (le_trans hprod hmul) hterm_le
  have hT_bounds := time_bound_5_18 (t₁ := (t₁ : ℝ)) (t₂ := (t₂ : ℝ)) (w := (w.length : ℝ))
    (x := (x.length : ℝ)) (c₁ := c₁) (c₀ := (G.c0 : ℝ)) (K := (K : ℝ))
    (by exact_mod_cast ht₁) (by exact_mod_cast ht₂) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by exact_mod_cast hx_le) hc₁ hc0 hK_ge
  have hT_eq : T = c₁ * 7 ^ 2 * ((t₁ : ℝ) + w.length + 1) +
      c₁ * 7 ^ 2 * ((t₂ : ℝ) + (w.length + x.length) + 1) +
      4 * (G.c0 : ℝ) * (w.length + c₁ * 7 ^ 2 * ((t₁ : ℝ) + w.length + 1) +
        c₁ * 7 ^ 2 * ((t₂ : ℝ) + (w.length + x.length) + 1) + 1) := by
    simp only [T, T₁, T₂, r₀, List.length_append, Nat.cast_add]; norm_num
  have hT_ge1_real : (1 : ℝ) ≤ T := by rw [hT_eq]; exact hT_bounds.1
  have hT_ge1 : 1 ≤ ⌊T⌋₊ := Nat.le_floor (by push_cast; exact hT_ge1_real)
  have hqKt_le : qKt G (x ++ y) w ≤ e.bits.length + Nat.clog 2 ⌊T⌋₊ :=
    qKt_le_of_feasible G (x ++ y) w e ⌊T⌋₊ hT_ge1 hp_ge
  have hT_le : T ≤ (K : ℝ) * (t₁ : ℝ) * (t₂ : ℝ) * ((w.length : ℝ) + 2) := by
    rw [hT_eq]; exact hT_bounds.2
  have hclog_le : (Nat.clog 2 ⌊T⌋₊ : ℝ) ≤
      (Nat.clog 2 K : ℝ) + Nat.clog 2 t₁ + Nat.clog 2 t₂ + Real.logb 2 (w.length + 2) + 1 := by
    set lw : ℕ := ⌈Real.logb 2 ((w.length : ℝ) + 2)⌉₊
    have hlog_nn : 0 ≤ Real.logb 2 ((w.length : ℝ) + 2) :=
      Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) w.length])
    have hw_pow : ((w.length : ℝ) + 2) ≤ (2 : ℝ) ^ lw := by
      calc
        ((w.length : ℝ) + 2) = (2 : ℝ) ^ (Real.logb 2 ((w.length : ℝ) + 2)) :=
          (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
        _ ≤ (2 : ℝ) ^ (lw : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
        _ = (2 : ℝ) ^ lw := Real.rpow_natCast 2 lw
    have hK_pow : (K : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 K) := by
      exact_mod_cast Nat.le_pow_clog (by omega) K
    have ht1_pow : (t₁ : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 t₁) := by
      exact_mod_cast Nat.le_pow_clog (by omega) t₁
    have ht2_pow : (t₂ : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 t₂) := by
      exact_mod_cast Nat.le_pow_clog (by omega) t₂
    have hT_pow : (⌊T⌋₊ : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 K + Nat.clog 2 t₁ + Nat.clog 2 t₂ + lw) := by
      calc
        (⌊T⌋₊ : ℝ) ≤ T := Nat.floor_le (by linarith)
        _ ≤ (K : ℝ) * (t₁ : ℝ) * (t₂ : ℝ) * ((w.length : ℝ) + 2) := hT_le
        _ ≤ (2 : ℝ) ^ (Nat.clog 2 K) * (2 : ℝ) ^ (Nat.clog 2 t₁) *
              (2 : ℝ) ^ (Nat.clog 2 t₂) * (2 : ℝ) ^ lw := by
            have h12 : (K : ℝ) * (t₁ : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 K) * (2 : ℝ) ^ (Nat.clog 2 t₁) :=
              mul_le_mul hK_pow ht1_pow (Nat.cast_nonneg _) (by positivity)
            have h123 : (K : ℝ) * (t₁ : ℝ) * (t₂ : ℝ) ≤
                (2 : ℝ) ^ (Nat.clog 2 K) * (2 : ℝ) ^ (Nat.clog 2 t₁) * (2 : ℝ) ^ (Nat.clog 2 t₂) :=
              mul_le_mul h12 ht2_pow (Nat.cast_nonneg _) (by positivity)
            exact mul_le_mul h123 hw_pow (by positivity) (by positivity)
        _ = (2 : ℝ) ^ (Nat.clog 2 K + Nat.clog 2 t₁ + Nat.clog 2 t₂ + lw) := by
            simp [pow_add]
    have hfloor_pow : ⌊T⌋₊ ≤ 2 ^ (Nat.clog 2 K + Nat.clog 2 t₁ + Nat.clog 2 t₂ + lw) := by
      exact_mod_cast hT_pow
    have hclog_nat : Nat.clog 2 ⌊T⌋₊ ≤ Nat.clog 2 K + Nat.clog 2 t₁ + Nat.clog 2 t₂ + lw :=
      (Nat.clog_le_iff_le_pow (by omega)).mpr hfloor_pow
    have hlw_le : (lw : ℝ) ≤ Real.logb 2 ((w.length : ℝ) + 2) + 1 :=
      le_of_lt (Nat.ceil_lt_add_one hlog_nn)
    have hcast : (Nat.clog 2 ⌊T⌋₊ : ℝ) ≤
        (Nat.clog 2 K : ℝ) + Nat.clog 2 t₁ + Nat.clog 2 t₂ + lw := by exact_mod_cast hclog_nat
    linarith
  have he_len : e.bits.length = e₁.bits.length + e₂.bits.length + (9 + 2 * (sdNat 7).length) := by
    simp only [e, Desc.bits, r₀, PNat.mk_coe, List.length_append, List.length_cons, List.length_nil]
    omega
  have hqKt_real : (qKt G (x ++ y) w : ℝ) ≤ (e.bits.length : ℝ) + Nat.clog 2 ⌊T⌋₊ := by
    exact_mod_cast hqKt_le
  have hq₁_real : (qKt G x w : ℝ) = (e₁.bits.length : ℝ) + Nat.clog 2 t₁ := by exact_mod_cast hq₁
  have hq₂_real : (qKt G y (w ++ x) : ℝ) = (e₂.bits.length : ℝ) + Nat.clog 2 t₂ := by exact_mod_cast hq₂
  have he_len_real : (e.bits.length : ℝ) =
      (e₁.bits.length : ℝ) + e₂.bits.length + (9 + 2 * ((sdNat 7).length : ℝ)) := by
    exact_mod_cast he_len
  push_cast
  linarith

end QuantumKtSoI_Lemma518_Aux

theorem solution (G : GlueRoutines) (hG : G.Admissible) :
    ∃ cS : ℝ, 1 ≤ cS ∧ ∀ w x y : List Bool,
      (qKt G (x ++ y) w : ℝ) ≤ qKt G x w + qKt G y (w ++ x) + Real.logb 2 (w.length + 2) + cS :=
  QuantumKtSoI_Lemma518_Aux.lemma_5_18_proof G hG
