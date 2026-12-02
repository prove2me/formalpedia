-- Prove2me | solution 1 for QuantumKtSoI.lemma_3_10
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-01T19:00:03.355735+00:00
-- url     : https://prove2.me/submissions/6d3d4bf5-03e0-4b87-9506-8ae9cfcbe916

import Mathlib
import Definitions.hex_1f.hex_f1.Def_QuantumKtSoI_qKt
import Definitions.hex_1c.hex_fc.Def_QuantumKtSoI_RunSafe
import Definitions.hex_7a.hex_6a.Def_QuantumKtSoI_AmpTensor
import Theorems.hex_3e.hex_40.Thm_QuantumKtSoI_gateSafe_record_law
import Theorems.hex_29.hex_db.Thm_QuantumKtSoI_ampMachine_runSafe
import Theorems.hex_31.hex_c1.Thm_QuantumKtSoI_desc_runSafe
import Theorems.hex_ff.hex_7c.Thm_QuantumKtSoI_ampCore_routines

open Classical
open QuantumKtSoI

namespace QuantumKtSoI_Lemma310_Aux

/-! ## Section 1: Record-Law, `extSeqs`, Ideal/Actual Weights & Binomial Tail -/

section RecordHelpers

variable {M : Machine}

lemma sqNorm_step_proj (hM : GateSafe M) (φ : M.Config →₀ ℂ) (r : M.Record) :
    M.sqNorm (M.step (M.proj r φ)) = M.sqNorm (M.proj r φ) :=
  (gateSafe_record_law hM).1 φ r

lemma sum_sqNorm_extSeqs (hM : GateSafe M) (x : List Bool) (ρ : List M.Record) (u : ℕ) :
    ∑ ν ∈ M.extSeqs x ρ u, M.sqNorm (M.branch x (ρ ++ ν)) = M.sqNorm (M.branch x ρ) :=
  (gateSafe_record_law hM).2.2.1 x ρ u

lemma sum_sqNorm_recSeqs (hM : GateSafe M) (x : List Bool) (s : ℕ) :
    ∑ ρ ∈ M.recSeqs x s, M.sqNorm (M.branch x ρ) = 1 :=
  (gateSafe_record_law hM).2.2.2.1 x s

lemma branch_classicalAgree (hM : GateSafe M) (x : List Bool) (ρ : List M.Record) :
    ClassicalAgree (M.branch x ρ) :=
  (gateSafe_record_law hM).2.2.2.2.2 x ρ

lemma sqNorm_nonneg (v : M.Config →₀ ℂ) : 0 ≤ M.sqNorm v := by
  unfold Machine.sqNorm Finsupp.sum
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma sqNorm_eq_zero_iff (v : M.Config →₀ ℂ) : M.sqNorm v = 0 ↔ v = 0 := by
  constructor
  · intro h
    unfold Machine.sqNorm Finsupp.sum at h
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at h
    ext C
    by_cases hC : C ∈ v.support
    · have := h C hC; simp at this; exact this
    · exact Finsupp.notMem_support_iff.mp hC
  · rintro rfl; simp [Machine.sqNorm]

lemma sqNorm_ne_zero_iff (v : M.Config →₀ ℂ) : M.sqNorm v ≠ 0 ↔ v ≠ 0 :=
  (sqNorm_eq_zero_iff v).ne

lemma branch_append (x : List Bool) (ρ₁ ρ₂ : List M.Record) :
    M.branch x (ρ₁ ++ ρ₂) = ρ₂.foldl (fun v r => M.step (M.proj r v)) (M.branch x ρ₁) := by
  simp [Machine.branch, List.foldl_append]

lemma branch_append_singleton (x : List Bool) (ρ : List M.Record) (r : M.Record) :
    M.branch x (ρ ++ [r]) = M.step (M.proj r (M.branch x ρ)) := by
  simp [Machine.branch, List.foldl_append]

lemma mem_support_step_exists (v : M.Config →₀ ℂ) {C : M.Config}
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

lemma mem_support_proj {v : M.Config →₀ ℂ} {r : M.Record} {D : M.Config}
    (hD : D ∈ (M.proj r v).support) : D ∈ v.support ∧ D.record = r := by
  have h := Finsupp.mem_support_iff.mp hD
  simp only [Machine.proj, Finsupp.filter_apply] at h
  split_ifs at h with hr
  · exact ⟨Finsupp.mem_support_iff.mpr h, hr⟩
  · exact absurd rfl h

lemma config_ext {C₁ C₂ : M.Config}
    (hs : C₁.state = C₂.state) (hc : ∀ t j, C₁.cont t j = C₂.cont t j)
    (hh : ∀ t, C₁.head t = C₂.head t) : C₁ = C₂ := by
  cases C₁; cases C₂; simp only at hs hc hh; subst hs
  congr 1
  · funext t j; exact hc t j
  · funext t; exact hh t

lemma config_output_eq_of_cont_eq {C₁ C₂ : M.Config} (h : C₁.cont M.outT = C₂.cont M.outT) :
    C₁.output = C₂.output := by
  have hlen : C₁.outLen = C₂.outLen := by unfold Machine.Config.outLen; rw [h]
  apply List.ext_getElem
  · simp [Machine.Config.output, hlen]
  · intro i hi₁ hi₂
    simp only [Machine.Config.output, List.getElem_ofFn, h]

lemma outTapeOK_output_props {s : ℕ} (C : M.Config) (hc : OutTapeOK s (C.cont M.outT)) :
    C.output.length ≤ s ∧ OutputShaped C.output (C.cont M.outT) := by
  set S : Set ℕ :=
    {k : ℕ | ∀ i < k, C.cont M.outT ((i : ℤ) + 1) = Sym.b0 ∨ C.cont M.outT ((i : ℤ) + 1) = Sym.b1}
  have hS0 : 0 ∈ S := fun i hi => absurd hi (Nat.not_lt_zero _)
  have hSbdd : ∀ k ∈ S, k ≤ s := by
    intro k hk
    by_contra hgt; push Not at hgt
    have hs := hk s hgt
    have hbl : C.cont M.outT ((s : ℤ) + 1) = Sym.blank := hc.2.2 _ (Or.inr (by omega))
    rw [hbl] at hs; rcases hs with h' | h' <;> cases h'
  have hBdd : BddAbove S := ⟨s, fun k hk => hSbdd k hk⟩
  have hmem : C.outLen ∈ S := by
    change sSup S ∈ S; exact Nat.sSup_mem ⟨0, hS0⟩ hBdd
  have hle : C.outLen ≤ s := hSbdd C.outLen hmem
  have hnot : ¬(C.cont M.outT ((C.outLen : ℤ) + 1) = Sym.b0 ∨
      C.cont M.outT ((C.outLen : ℤ) + 1) = Sym.b1) := by
    intro hbit
    have hsucc : C.outLen + 1 ∈ S := by
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact hmem i hlt
      · exact hbit
    have hle' : C.outLen + 1 ≤ C.outLen := le_csSup hBdd hsucc
    omega
  have hlen : C.output.length = C.outLen := by simp [Machine.Config.output]
  refine ⟨by rw [hlen]; exact hle, hc.1, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [hlen] at hi
    have hget : C.output.getD i false = decide (C.cont M.outT ((i : ℤ) + 1) = Sym.b1) := by
      simp [Machine.Config.output, List.getD_eq_getElem?_getD, hi]
    rw [hget]
    rcases hmem i hi with h0 | h1
    · simp [h0, Sym.ofBit]
    · simp [h1, Sym.ofBit]
  · rw [hlen]
    rcases hc.2.1 ((C.outLen : ℤ) + 1) (by omega) with h0 | h1 | hb
    · exact absurd (Or.inl h0) hnot
    · exact absurd (Or.inr h1) hnot
    · exact hb
  · intro j hj; exact hc.2.1 j (by omega)
  · intro j hj; exact hc.2.2 j (Or.inl hj)

lemma config_output_of_stringTape (C : M.Config) (w : List Bool)
    (hw : C.cont M.outT = stringTape w) : C.output = w := by
  have hlen : C.outLen = w.length := by
    set S : Set ℕ :=
      {k : ℕ | ∀ i < k, C.cont M.outT ((i : ℤ) + 1) = Sym.b0 ∨ C.cont M.outT ((i : ℤ) + 1) = Sym.b1}
    have hmem : w.length ∈ S := by
      intro i hi
      rw [hw]; simp only [stringTape]
      have h1 : ((i : ℤ) + 1) ≠ 0 := by omega
      have h2 : 1 ≤ ((i : ℤ) + 1) ∧ ((i : ℤ) + 1) ≤ w.length := by omega
      rw [if_neg h1, if_pos h2]
      cases w.getD (((i : ℤ) + 1) - 1).toNat false <;> simp [Sym.ofBit]
    have hbdd : ∀ k ∈ S, k ≤ w.length := by
      intro k hk
      by_contra hgt; push Not at hgt
      have hs := hk w.length hgt
      have hbl : C.cont M.outT ((w.length : ℤ) + 1) = Sym.blank := by
        rw [hw]; simp only [stringTape]
        have h1 : ((w.length : ℤ) + 1) ≠ 0 := by omega
        have h2 : ¬(1 ≤ ((w.length : ℤ) + 1) ∧ ((w.length : ℤ) + 1) ≤ w.length) := by omega
        rw [if_neg h1, if_neg h2]
      rw [hbl] at hs; rcases hs with h' | h' <;> cases h'
    exact le_antisymm (csSup_le ⟨w.length, hmem⟩ hbdd) (le_csSup ⟨w.length, hbdd⟩ hmem)
  apply List.ext_getElem
  · simp [Machine.Config.output, hlen]
  · intro i hi₁ hi₂
    simp only [Machine.Config.output, List.getElem_ofFn, hw, stringTape]
    have h1 : ((i : ℤ) + 1) ≠ 0 := by omega
    have h2 : 1 ≤ ((i : ℤ) + 1) ∧ ((i : ℤ) + 1) ≤ w.length := by omega
    rw [if_neg h1, if_pos h2]
    have hidx : (((i : ℤ) + 1) - 1).toNat = i := by omega
    rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂]
    cases w[i] <;> simp [Sym.ofBit]

lemma extSeqs_add (x : List Bool) (ρ : List M.Record) (a b : ℕ) :
    M.extSeqs x ρ (a + b) =
      (M.extSeqs x ρ a).biUnion fun ν₁ =>
        (M.extSeqs x (ρ ++ ν₁) b).image fun ν₂ => ν₁ ++ ν₂ := by
  induction b with
  | zero =>
      simp [Machine.extSeqs]
  | succ b ih =>
      rw [← Nat.add_assoc, Machine.extSeqs, ih]
      ext τ
      simp only [Finset.mem_biUnion, Finset.mem_image, Machine.extSeqs]
      constructor
      · rintro ⟨ν, ⟨ν₁, hν₁, ν₂, hν₂, rfl⟩, r, hr, rfl⟩
        refine ⟨ν₁, hν₁, ν₂ ++ [r], ⟨ν₂, hν₂, r, by simpa [List.append_assoc] using hr, rfl⟩,
          by simp [List.append_assoc]⟩
      · rintro ⟨ν₁, hν₁, _, ⟨ν₂, hν₂, r, hr, rfl⟩, rfl⟩
        refine ⟨ν₁ ++ ν₂, ⟨ν₁, hν₁, ν₂, hν₂, rfl⟩, r, by simpa [List.append_assoc] using hr,
          by simp [List.append_assoc]⟩

lemma extSeqs_one (x : List Bool) (ρ : List M.Record) :
    M.extSeqs x ρ 1 = (M.nextRecords x ρ).image fun r => [r] := by
  simp [Machine.extSeqs]

lemma extSeqs_succ_left (x : List Bool) (ρ : List M.Record) (b : ℕ) :
    M.extSeqs x ρ (b + 1) =
      (M.nextRecords x ρ).biUnion fun r =>
        (M.extSeqs x (ρ ++ [r]) b).image fun ν => r :: ν := by
  rw [Nat.add_comm, extSeqs_add, extSeqs_one]
  ext τ
  simp only [Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨r, hr, rfl⟩, ν, hν, rfl⟩; exact ⟨r, hr, ν, hν, rfl⟩
  · rintro ⟨r, hr, ν, hν, rfl⟩; exact ⟨[r], ⟨r, hr, rfl⟩, ν, hν, rfl⟩

/-- Actual output-`w` probability mass accumulated in `d` steps starting from `M.branch x ρ`. -/
noncomputable def actualMass (M : Machine) (x : List Bool) (ρ : List M.Record)
    (d : ℕ) (w : List Bool) : ℝ :=
  ∑ ν ∈ (M.extSeqs x ρ d).filter (fun ν => M.branch x (ρ ++ ν) ≠ 0 ∧
      ∀ C ∈ (M.branch x (ρ ++ ν)).support, M.isFinal C.state = true ∧ C.output = w),
    M.sqNorm (M.branch x (ρ ++ ν))

lemma actualMass_nonneg (M : Machine) (x : List Bool) (ρ : List M.Record)
    (d : ℕ) (w : List Bool) : 0 ≤ actualMass M x ρ d w :=
  Finset.sum_nonneg fun _ _ => sqNorm_nonneg _

lemma actualMass_le_sqNorm (hM : GateSafe M) (x : List Bool) (ρ : List M.Record)
    (d : ℕ) (w : List Bool) : actualMass M x ρ d w ≤ M.sqNorm (M.branch x ρ) := by
  rw [← sum_sqNorm_extSeqs hM x ρ d]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sqNorm_nonneg _

lemma outputProb_eq_actualMass (hM : GateSafe M) (hout : M.kind M.outT = TapeKind.classical)
    (x : List Bool) {s : ℕ} (hs : 1 ≤ s) (w : List Bool) :
    M.outputProb x s w = actualMass M x [] s w := by
  unfold Machine.outputProb actualMass
  rw [if_neg (by omega : s ≠ 0)]
  change ∑ ρ ∈ M.recSeqs x s, ∑ C ∈ (M.branch x ρ).support with
      (M.isFinal C.state = true ∧ C.output = w), ‖M.branch x ρ C‖ ^ 2 =
    ∑ ρ ∈ (M.recSeqs x s).filter (fun ρ => M.branch x ρ ≠ 0 ∧
      ∀ C ∈ (M.branch x ρ).support, M.isFinal C.state = true ∧ C.output = w),
      M.sqNorm (M.branch x ρ)
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  by_cases hne : M.branch x ρ = 0
  · simp [hne]
  · obtain ⟨C₀, hC₀⟩ := Finsupp.support_nonempty_iff.mpr hne
    have hall_eq : ∀ C ∈ (M.branch x ρ).support, C.state = C₀.state ∧ C.output = C₀.output := by
      intro C hC
      have hag := branch_classicalAgree hM x ρ C hC C₀ hC₀
      exact ⟨hag.1, config_output_eq_of_cont_eq (hag.2.2 M.outT hout)⟩
    by_cases hgood : M.isFinal C₀.state = true ∧ C₀.output = w
    · have hall : ∀ C ∈ (M.branch x ρ).support, M.isFinal C.state = true ∧ C.output = w := by
        intro C hC; rcases hall_eq C hC with ⟨hs', ho'⟩; rw [hs', ho']; exact hgood
      rw [if_pos ⟨hne, hall⟩]
      have hf : (M.branch x ρ).support.filter (fun C => M.isFinal C.state = true ∧ C.output = w) =
          (M.branch x ρ).support := Finset.filter_true_of_mem hall
      rw [hf]; rfl
    · have hnot : ¬(M.branch x ρ ≠ 0 ∧ ∀ C ∈ (M.branch x ρ).support, M.isFinal C.state = true ∧ C.output = w) :=
        fun h => hgood (h.2 C₀ hC₀)
      rw [if_neg hnot]
      refine Finset.sum_eq_zero fun C hC => ?_
      rcases Finset.mem_filter.mp hC with ⟨hCs, hCg⟩
      rcases hall_eq C hCs with ⟨hs', ho'⟩
      rw [hs', ho'] at hCg; exact absurd hCg hgood

lemma actualMass_succ_left (x : List Bool) (ρ : List M.Record) (d : ℕ) (w : List Bool) :
    actualMass M x ρ (d + 1) w =
      ∑ r ∈ M.nextRecords x ρ, actualMass M x (ρ ++ [r]) d w := by
  unfold actualMass
  rw [extSeqs_succ_left, Finset.filter_biUnion, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.filter_image, Finset.sum_image (by intro a _ b _ h; exact (List.cons.inj h).2)]
    refine Finset.sum_congr ?_ (fun ν _ => by simp [List.append_assoc])
    ext ν; simp [List.append_assoc]
  · intro r₁ _ r₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]; intro ν h1 h2
    simp only [Finset.mem_filter, Finset.mem_image] at h1 h2
    rcases h1.1 with ⟨_, _, rfl⟩
    rcases h2.1 with ⟨_, _, h⟩
    exact hne (List.cons.inj h).1.symm

lemma step_proj_final_branch (x : List Bool) (ρ : List M.Record) {q : M.Q}
    (hq : M.isFinal q = true) (hall : ∀ C ∈ (M.branch x ρ).support, C.state = q) :
    M.step (M.proj (Machine.Record.fn q) (M.branch x ρ)) = M.branch x ρ := by
  have hproj : M.proj (Machine.Record.fn q) (M.branch x ρ) = M.branch x ρ := by
    ext C; simp only [Machine.proj, Finsupp.filter_apply]
    by_cases hC : C ∈ (M.branch x ρ).support
    · have hst := hall C hC
      have hrec : C.record = Machine.Record.fn q := by
        unfold Machine.Config.record; rw [hst, if_pos hq]
      simp [hrec]
    · simp [Finsupp.notMem_support_iff.mp hC]
  rw [hproj]
  ext C
  have hstep : M.step (M.branch x ρ) = ∑ D ∈ (M.branch x ρ).support, (M.branch x ρ) D • D.stepBasis := by
    simp [Machine.step, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [hstep, Finsupp.finsetSum_apply]
  have hterm : ∀ D ∈ (M.branch x ρ).support, ((M.branch x ρ) D • D.stepBasis) C = if D = C then M.branch x ρ D else 0 := by
    intro D hD
    have hst : M.isFinal D.state = true := hall D hD ▸ hq
    simp [Machine.Config.stepBasis, hst, Finsupp.single_apply, eq_comm]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hC
  · rfl
  · exact (Finsupp.notMem_support_iff.mp hC).symm

lemma nextRecords_of_all_eq {x : List Bool} {ρ : List M.Record} (hne : M.branch x ρ ≠ 0)
    {rec : M.Record} (hall : ∀ C ∈ (M.branch x ρ).support, C.record = rec) :
    M.nextRecords x ρ = {rec} := by
  ext r; simp only [Machine.nextRecords, Finset.mem_image, Finset.mem_singleton]
  constructor
  · rintro ⟨C, hC, rfl⟩; exact hall C hC
  · rintro rfl; obtain ⟨C, hC⟩ := Finsupp.support_nonempty_iff.mpr hne; exact ⟨C, hC, hall C hC⟩

lemma actualMass_of_final (x : List Bool) (ρ : List M.Record) (d : ℕ) (w : List Bool)
    (hne : M.branch x ρ ≠ 0) {q : M.Q} (hq : M.isFinal q = true)
    (hall : ∀ C ∈ (M.branch x ρ).support, C.state = q) :
    actualMass M x ρ d w =
      if ∀ C ∈ (M.branch x ρ).support, C.output = w then M.sqNorm (M.branch x ρ) else 0 := by
  induction d generalizing ρ with
  | zero =>
      unfold actualMass
      simp only [Machine.extSeqs]
      by_cases ho : ∀ C ∈ (M.branch x ρ).support, C.output = w
      · have hcond : M.branch x ρ ≠ 0 ∧ ∀ C ∈ (M.branch x ρ).support, M.isFinal C.state = true ∧ C.output = w :=
          ⟨hne, fun C hC => ⟨hall C hC ▸ hq, ho C hC⟩⟩
        rw [if_pos ho, Finset.filter_singleton, if_pos (by simpa using hcond)]; simp
      · have hcond : ¬(M.branch x ρ ≠ 0 ∧ ∀ C ∈ (M.branch x ρ).support, M.isFinal C.state = true ∧ C.output = w) :=
          fun h => ho fun C hC => (h.2 C hC).2
        rw [if_neg ho, Finset.filter_singleton, if_neg (by simpa using hcond)]; simp
  | succ d ih =>
      have hrec : ∀ C ∈ (M.branch x ρ).support, C.record = Machine.Record.fn q := fun C hC => by
        unfold Machine.Config.record; rw [hall C hC, if_pos hq]
      rw [actualMass_succ_left, nextRecords_of_all_eq hne hrec, Finset.sum_singleton]
      have hbr : M.branch x (ρ ++ [Machine.Record.fn q]) = M.branch x ρ := by
        rw [branch_append_singleton]; exact step_proj_final_branch x ρ hq hall
      have ih' := ih (ρ ++ [Machine.Record.fn q]) (by rwa [hbr]) (by simpa [hbr] using hall)
      simpa [hbr] using ih'

lemma haltsAfter_of_final (x : List Bool) (ρ : List M.Record) (d : ℕ)
    (hne : M.branch x ρ ≠ 0) {q : M.Q} (hq : M.isFinal q = true)
    (hall : ∀ C ∈ (M.branch x ρ).support, C.state = q) :
    ∀ ν ∈ M.extSeqs x ρ d, ∀ C ∈ (M.branch x (ρ ++ ν)).support, M.isFinal C.state = true := by
  induction d generalizing ρ with
  | zero =>
      intro ν hν C hC
      simp [Machine.extSeqs] at hν; subst hν; simp only [List.append_nil] at hC
      rw [hall C hC]; exact hq
  | succ d ih =>
      have hrec : ∀ C ∈ (M.branch x ρ).support, C.record = Machine.Record.fn q := fun C hC => by
        unfold Machine.Config.record; rw [hall C hC, if_pos hq]
      intro ν hν C hC
      rw [extSeqs_succ_left, nextRecords_of_all_eq hne hrec] at hν
      simp only [Finset.singleton_biUnion, Finset.mem_image] at hν
      rcases hν with ⟨ν', hν', rfl⟩
      have hbr : M.branch x (ρ ++ [Machine.Record.fn q]) = M.branch x ρ := by
        rw [branch_append_singleton]; exact step_proj_final_branch x ρ hq hall
      have hC' : C ∈ (M.branch x ((ρ ++ [Machine.Record.fn q]) ++ ν')).support := by
        simpa [List.append_assoc] using hC
      exact ih (ρ ++ [Machine.Record.fn q]) (by rwa [hbr]) (by simpa [hbr] using hall) ν' hν' C hC'

lemma actualMass_det_step {x : List Bool} {ρ : List M.Record} (hne : M.branch x ρ ≠ 0)
    {rec : M.Record} (hall : ∀ C ∈ (M.branch x ρ).support, C.record = rec) (d : ℕ) (w : List Bool) :
    actualMass M x ρ (d + 1) w = actualMass M x (ρ ++ [rec]) d w := by
  rw [actualMass_succ_left, nextRecords_of_all_eq hne hall, Finset.sum_singleton]

lemma haltsAfter_det_step {x : List Bool} {ρ : List M.Record} (hne : M.branch x ρ ≠ 0)
    {rec : M.Record} (hall : ∀ C ∈ (M.branch x ρ).support, C.record = rec) (d : ℕ)
    (hnext : ∀ ν ∈ M.extSeqs x (ρ ++ [rec]) d, ∀ C ∈ (M.branch x (ρ ++ [rec] ++ ν)).support,
      M.isFinal C.state = true) :
    ∀ ν ∈ M.extSeqs x ρ (d + 1), ∀ C ∈ (M.branch x (ρ ++ ν)).support, M.isFinal C.state = true := by
  intro ν hν C hC
  rw [extSeqs_succ_left, nextRecords_of_all_eq hne hall] at hν
  simp only [Finset.singleton_biUnion, Finset.mem_image] at hν
  rcases hν with ⟨ν', hν', rfl⟩
  exact hnext ν' hν' C (by simpa [List.append_assoc] using hC)

lemma actualMass_det_run {x : List Bool} {ρ ρ' : List M.Record} {d : ℕ}
    (hlen : ρ'.length ≤ d)
    (hdet : ∀ j (hj : j < ρ'.length), M.branch x (ρ ++ ρ'.take j) ≠ 0 ∧
      ∀ C ∈ (M.branch x (ρ ++ ρ'.take j)).support, C.record = ρ'[j])
    (w : List Bool) :
    actualMass M x ρ d w = actualMass M x (ρ ++ ρ') (d - ρ'.length) w := by
  induction ρ' generalizing ρ d with
  | nil => simp
  | cons r l ih =>
      have h0 := hdet 0 (by simp)
      simp only [List.take_zero, List.append_nil, List.getElem_cons_zero] at h0
      have hd : d = (d - 1) + 1 := by simp at hlen; omega
      rw [hd, actualMass_det_step h0.1 h0.2]
      have ih' := ih (ρ := ρ ++ [r]) (d := d - 1) (by simp at hlen; omega) (fun j hj => by
        have h' := hdet (j + 1) (by simp; omega)
        simpa [List.take_succ_cons, List.append_assoc] using h')
      simpa [List.append_assoc, Nat.sub_sub] using ih'

lemma haltsAfter_det_run {x : List Bool} {ρ ρ' : List M.Record} {d : ℕ}
    (hlen : ρ'.length ≤ d)
    (hdet : ∀ j (hj : j < ρ'.length), M.branch x (ρ ++ ρ'.take j) ≠ 0 ∧
      ∀ C ∈ (M.branch x (ρ ++ ρ'.take j)).support, C.record = ρ'[j])
    (hnext : ∀ ν ∈ M.extSeqs x (ρ ++ ρ') (d - ρ'.length),
      ∀ C ∈ (M.branch x ((ρ ++ ρ') ++ ν)).support, M.isFinal C.state = true) :
    ∀ ν ∈ M.extSeqs x ρ d, ∀ C ∈ (M.branch x (ρ ++ ν)).support, M.isFinal C.state = true := by
  induction ρ' generalizing ρ d with
  | nil => simpa using hnext
  | cons r l ih =>
      have h0 := hdet 0 (by simp)
      simp only [List.take_zero, List.append_nil, List.getElem_cons_zero] at h0
      have hd : d = (d - 1) + 1 := by simp at hlen; omega
      rw [hd]
      refine haltsAfter_det_step h0.1 h0.2 (d - 1) ?_
      refine ih (ρ := ρ ++ [r]) (d := d - 1) (by simp at hlen; omega) (fun j hj => by
        have h' := hdet (j + 1) (by simp; omega)
        simpa [List.take_succ_cons, List.append_assoc] using h') ?_
      simpa [List.append_assoc, Nat.sub_sub, Nat.add_comm] using hnext

/-! ### Ideal Binomial-Majority Weight `W_ideal` -/

noncomputable def goodWeight (M : Machine) (x : List Bool) (s : ℕ) (w : List Bool)
    (μ : List M.Record) : ℝ :=
  actualMass M x μ (s - μ.length) w

noncomputable def badWeight (M : Machine) (x : List Bool) (s : ℕ) (w : List Bool)
    (μ : List M.Record) : ℝ :=
  M.sqNorm (M.branch x μ) - goodWeight M x s w μ

noncomputable def idealWeight (M : Machine) (r : ℕ+) (x : List Bool) (s : ℕ) (w : List Bool)
    (μ : Fin r → List M.Record) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Finset (Fin r))).filter (fun S => (r : ℕ) < 2 * S.card),
    (∏ j ∈ S, goodWeight M x s w (μ j)) * (∏ j ∈ Finset.univ \ S, badWeight M x s w (μ j))

lemma goodWeight_le_sqNorm (hM : GateSafe M) (x : List Bool) (s : ℕ) (w : List Bool)
    (μ : List M.Record) : goodWeight M x s w μ ≤ M.sqNorm (M.branch x μ) :=
  actualMass_le_sqNorm hM x μ (s - μ.length) w

lemma badWeight_nonneg (hM : GateSafe M) (x : List Bool) (s : ℕ) (w : List Bool)
    (μ : List M.Record) : 0 ≤ badWeight M x s w μ :=
  sub_nonneg.mpr (goodWeight_le_sqNorm hM x s w μ)

lemma goodWeight_add_badWeight (M : Machine) (x : List Bool) (s : ℕ) (w : List Bool)
    (μ : List M.Record) : goodWeight M x s w μ + badWeight M x s w μ = M.sqNorm (M.branch x μ) := by
  unfold badWeight; ring

lemma goodWeight_step (x : List Bool) (s : ℕ) (w : List Bool) {μ : List M.Record}
    (hlt : μ.length < s) :
    goodWeight M x s w μ = ∑ r ∈ M.nextRecords x μ, goodWeight M x s w (μ ++ [r]) := by
  unfold goodWeight
  have hsub : s - μ.length = (s - (μ.length + 1)) + 1 := by omega
  rw [hsub, actualMass_succ_left]
  refine Finset.sum_congr rfl fun r _ => by simp

lemma sqNorm_step_sum (hM : GateSafe M) (x : List Bool) (μ : List M.Record) :
    M.sqNorm (M.branch x μ) = ∑ r ∈ M.nextRecords x μ, M.sqNorm (M.branch x (μ ++ [r])) := by
  have h := sum_sqNorm_extSeqs hM x μ 1
  rw [extSeqs_one, Finset.sum_image (by intro a _ b _ h; exact (List.cons.inj h).1)] at h
  exact h.symm

lemma badWeight_step (hM : GateSafe M) (x : List Bool) (s : ℕ) (w : List Bool) {μ : List M.Record}
    (hlt : μ.length < s) :
    badWeight M x s w μ = ∑ r ∈ M.nextRecords x μ, badWeight M x s w (μ ++ [r]) := by
  unfold badWeight
  rw [sqNorm_step_sum hM x μ, goodWeight_step x s w hlt, Finset.sum_sub_distrib]

lemma idealWeight_step (hM : GateSafe M) (r : ℕ+) (x : List Bool) (s : ℕ) (w : List Bool)
    (μ : Fin r → List M.Record) (i : Fin r) (hlt : (μ i).length < s) :
    idealWeight M r x s w μ =
      ∑ rec ∈ M.nextRecords x (μ i), idealWeight M r x s w (Function.update μ i (μ i ++ [rec])) := by
  unfold idealWeight
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hi : i ∈ S
  · have hprod_good :
        (∏ j ∈ S, goodWeight M x s w (μ j)) =
          goodWeight M x s w (μ i) * ∏ j ∈ S.erase i, goodWeight M x s w (μ j) :=
      (Finset.mul_prod_erase S _ hi).symm
    rw [hprod_good, goodWeight_step x s w hlt, mul_assoc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun rec _ => ?_
    have h1 : (∏ j ∈ S, goodWeight M x s w (Function.update μ i (μ i ++ [rec]) j)) =
        goodWeight M x s w (μ i ++ [rec]) * ∏ j ∈ S.erase i, goodWeight M x s w (μ j) := by
      rw [← Finset.mul_prod_erase S _ hi, Function.update_self]
      congr 1; refine Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have h2 : (∏ j ∈ Finset.univ \ S, badWeight M x s w (Function.update μ i (μ i ++ [rec]) j)) =
        ∏ j ∈ Finset.univ \ S, badWeight M x s w (μ j) :=
      Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (fun h => (Finset.mem_sdiff.mp hj).2 (by rw [h]; exact hi))]
    rw [h1, h2, mul_assoc]
  · have hi' : i ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
    have hprod_bad :
        (∏ j ∈ Finset.univ \ S, badWeight M x s w (μ j)) =
          badWeight M x s w (μ i) * ∏ j ∈ (Finset.univ \ S).erase i, badWeight M x s w (μ j) :=
      (Finset.mul_prod_erase (Finset.univ \ S) _ hi').symm
    rw [hprod_bad, badWeight_step hM x s w hlt, ← mul_assoc, mul_comm (∏ j ∈ S, _),
        Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun rec _ => ?_
    have h1 : (∏ j ∈ S, goodWeight M x s w (Function.update μ i (μ i ++ [rec]) j)) =
        ∏ j ∈ S, goodWeight M x s w (μ j) :=
      Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (fun h => hi (by rw [← h]; exact hj))]
    have h2 : (∏ j ∈ Finset.univ \ S, badWeight M x s w (Function.update μ i (μ i ++ [rec]) j)) =
        badWeight M x s w (μ i ++ [rec]) *
          ∏ j ∈ (Finset.univ \ S).erase i, badWeight M x s w (μ j) := by
      rw [← Finset.mul_prod_erase (Finset.univ \ S) _ hi', Function.update_self]
      congr 1; refine Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [h1, h2]; ring

lemma idealWeight_init (hM : GateSafe M) (hout : M.kind M.outT = TapeKind.classical)
    (r : ℕ+) (x : List Bool) {s : ℕ} (hs : 1 ≤ s) (w : List Bool) :
    idealWeight M r x s w (fun _ => []) =
      ∑ k ∈ (Finset.range ((r : ℕ) + 1)).filter (fun k => (r : ℕ) < 2 * k),
        ((r : ℕ).choose k : ℝ) * (M.outputProb x s w) ^ k * (1 - M.outputProb x s w) ^ ((r : ℕ) - k) := by
  have hg : goodWeight M x s w [] = M.outputProb x s w := by
    unfold goodWeight; simp [outputProb_eq_actualMass hM hout x hs w]
  have hb : badWeight M x s w [] = 1 - M.outputProb x s w := by
    unfold badWeight; rw [hg]; simp [Machine.branch, Machine.sqNorm]
  unfold idealWeight
  have hterm : ∀ S : Finset (Fin r),
      (∏ _j ∈ S, goodWeight M x s w []) * (∏ _j ∈ Finset.univ \ S, badWeight M x s w []) =
        (M.outputProb x s w) ^ S.card * (1 - M.outputProb x s w) ^ ((r : ℕ) - S.card) := by
    intro S
    rw [Finset.prod_const, Finset.prod_const, hg, hb, Finset.card_sdiff,
        Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_congr rfl fun S _ => hterm S]
  have hfib := (Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Finset (Fin r))).filter (fun S => (r : ℕ) < 2 * S.card))
    (t := (Finset.range ((r : ℕ) + 1)).filter (fun k => (r : ℕ) < 2 * k))
    (g := Finset.card)
    (fun S hS => by
      have hcard : S.card ≤ r := by simpa using Finset.card_le_univ S
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), (Finset.mem_filter.mp hS).2⟩)
    (fun S => (M.outputProb x s w) ^ S.card * (1 - M.outputProb x s w) ^ ((r : ℕ) - S.card))).symm
  rw [hfib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hcongr : ∀ S ∈ ((Finset.univ : Finset (Finset (Fin r))).filter (fun S => (r : ℕ) < 2 * S.card)).filter
        (fun S => S.card = k),
      (M.outputProb x s w) ^ S.card * (1 - M.outputProb x s w) ^ ((r : ℕ) - S.card) =
      (M.outputProb x s w) ^ k * (1 - M.outputProb x s w) ^ ((r : ℕ) - k) := by
    intro S hS; rw [(Finset.mem_filter.mp hS).2]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_assoc]
  congr 1
  have hset : ((Finset.univ : Finset (Finset (Fin r))).filter (fun S => (r : ℕ) < 2 * S.card)).filter
      (fun S => S.card = k) = Finset.powersetCard k (Finset.univ : Finset (Fin r)) := by
    ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard, Finset.subset_univ]
    exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ (Finset.mem_filter.mp hk).2, h⟩⟩
  rw [hset, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

lemma idealWeight_of_majority_good (M : Machine) (r : ℕ+) (x : List Bool) (s : ℕ) (w : List Bool)
    (μ : Fin r → List M.Record) (K : Finset (Fin r)) (hK : (r : ℕ) < 2 * K.card)
    (hbad0 : ∀ j ∈ K, badWeight M x s w (μ j) = 0) :
    idealWeight M r x s w μ = ∏ j : Fin r, M.sqNorm (M.branch x (μ j)) := by
  unfold idealWeight
  have hall :
      (∑ S ∈ (Finset.univ : Finset (Finset (Fin r))).filter (fun S => (r : ℕ) < 2 * S.card),
        (∏ j ∈ S, goodWeight M x s w (μ j)) * (∏ j ∈ Finset.univ \ S, badWeight M x s w (μ j))) =
      ∑ S : Finset (Fin r),
        (∏ j ∈ S, goodWeight M x s w (μ j)) * (∏ j ∈ Finset.univ \ S, badWeight M x s w (μ j)) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro S _ hSnot
    have hle : ¬((r : ℕ) < 2 * S.card) := fun h => hSnot (Finset.mem_filter.mpr ⟨Finset.mem_univ S, h⟩)
    have hnot_sub : ¬(K ⊆ S) := fun hsub => hle (lt_of_lt_of_le hK (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)))
    obtain ⟨j, hjK, hjS⟩ := Finset.not_subset.mp hnot_sub
    have h0 : (∏ i ∈ Finset.univ \ S, badWeight M x s w (μ i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjS⟩) (hbad0 j hjK)
    rw [h0, mul_zero]
  rw [hall]
  have hprod : (∏ j ∈ (Finset.univ : Finset (Fin r)), (goodWeight M x s w (μ j) + badWeight M x s w (μ j))) =
      ∑ S ∈ (Finset.univ : Finset (Fin r)).powerset,
        (∏ j ∈ S, goodWeight M x s w (μ j)) * (∏ j ∈ Finset.univ \ S, badWeight M x s w (μ j)) :=
    Finset.prod_add (fun j => goodWeight M x s w (μ j)) (fun j => badWeight M x s w (μ j)) Finset.univ
  have hpow : (Finset.univ : Finset (Fin r)).powerset = Finset.univ := by ext S; simp
  rw [hpow] at hprod
  rw [← hprod]
  exact Finset.prod_congr rfl fun j _ => goodWeight_add_badWeight M x s w (μ j)

lemma idealWeight_eq_zero_of_good_le (M : Machine) (r : ℕ+) (x : List Bool) (s : ℕ) (w : List Bool)
    (μ : Fin r → List M.Record) (G : Finset (Fin r)) (hG : 2 * G.card ≤ (r : ℕ))
    (hgood0 : ∀ j ∉ G, goodWeight M x s w (μ j) = 0) :
    idealWeight M r x s w μ = 0 := by
  unfold idealWeight
  refine Finset.sum_eq_zero fun S hS => ?_
  have hgt : (r : ℕ) < 2 * S.card := (Finset.mem_filter.mp hS).2
  have hnot_sub : ¬(S ⊆ G) := fun hsub => by
    have := Finset.card_le_card hsub; omega
  obtain ⟨j, hjS, hjG⟩ := Finset.not_subset.mp hnot_sub
  rw [Finset.prod_eq_zero hjS (hgood0 j hjG), zero_mul]

end RecordHelpers

/-! ## Section 2: `r`-Fold Tensor Product Step Lemmas -/

section AmpTensor

variable (M : Machine) (r : ℕ+)

noncomputable def liftAmpRec (i : Fin r) (cs : Fin r → M.Q) (H : Finset (Fin r))
    (rec : M.Record) : (ampCore M r).Record :=
  match rec with
  | .cl _ σ =>
      if M.isFinal (cs i) = false then
        Machine.Record.cl (ampRun i cs H)
          (fun t => match ampPre M r t with
            | some (j, s) => if j = i ∧ s ∈ M.act (cs i) then σ s else Sym.blank
            | none => Sym.blank)
      else Machine.Record.fn ampFin
  | .gt _ =>
      if M.isFinal (cs i) = false then Machine.Record.gt (ampRun i cs H)
      else Machine.Record.fn ampFin
  | .fn _ => Machine.Record.fn ampFin

variable {M r}

lemma ampCp_inj (i : Fin r) : Function.Injective (ampCp M r i) := by
  intro s₁ s₂ h; unfold ampCp at h
  injection h with h1; injection h1 with h2; exact (Prod.mk.inj h2).2

lemma ampSplice_inj {q : (ampCore M r).Q} {x : List Bool} {C C' : Fin r → M.Config}
    (hs : ∀ i, (C i).state = (C' i).state)
    (heq : ampSplice M r q x C = ampSplice M r q x C') : C = C' := by
  funext i
  apply config_ext (hs i)
  · intro s z
    exact congr_fun (congr_fun (congrArg Machine.Config.cont heq) (ampCp M r i s)) z
  · intro s
    exact congr_fun (congrArg Machine.Config.head heq) (ampCp M r i s)

lemma ampTensor_apply_splice {q : (ampCore M r).Q} {x : List Bool}
    {V : Fin r → (M.Config →₀ ℂ)} {cs : Fin r → M.Q}
    (hV_st : ∀ i, ∀ D ∈ (V i).support, D.state = cs i)
    {C : Fin r → M.Config} (hC : ∀ i, C i ∈ (V i).support) :
    ampTensor M r q x V (ampSplice M r q x C) = ∏ i : Fin r, V i (C i) := by
  unfold ampTensor
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single C]
  · simp
  · intro D hD hne
    rw [Finsupp.single_apply, if_neg]
    intro heq
    have hD' : ∀ i, D i ∈ (V i).support := Fintype.mem_piFinset.mp hD
    exact hne (ampSplice_inj (fun i => (hV_st i (D i) (hD' i)).trans (hV_st i (C i) (hC i)).symm) heq)
  · intro hnot; exact absurd (Fintype.mem_piFinset.mpr hC) hnot

lemma mem_support_ampTensor_iff {q : (ampCore M r).Q} {x : List Bool}
    {V : Fin r → (M.Config →₀ ℂ)} {cs : Fin r → M.Q}
    (hV_st : ∀ i, ∀ D ∈ (V i).support, D.state = cs i)
    (C_A : (ampCore M r).Config) :
    C_A ∈ (ampTensor M r q x V).support ↔
      ∃ C : Fin r → M.Config, (∀ i, C i ∈ (V i).support) ∧ ampSplice M r q x C = C_A := by
  constructor
  · intro hmem
    have hne := Finsupp.mem_support_iff.mp hmem
    unfold ampTensor at hne
    rw [Finsupp.finsetSum_apply] at hne
    obtain ⟨C, hC, hCne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    refine ⟨C, Fintype.mem_piFinset.mp hC, ?_⟩
    by_contra hneq; exact hCne (by simp [hneq])
  · rintro ⟨C, hC, rfl⟩
    rw [Finsupp.mem_support_iff, ampTensor_apply_splice hV_st hC]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => Finsupp.mem_support_iff.mp (hC i)

lemma sqNorm_ampTensor {q : (ampCore M r).Q} {x : List Bool}
    {V : Fin r → (M.Config →₀ ℂ)} {cs : Fin r → M.Q}
    (hV_st : ∀ i, ∀ D ∈ (V i).support, D.state = cs i) :
    (ampCore M r).sqNorm (ampTensor M r q x V) = ∏ i : Fin r, M.sqNorm (V i) := by
  have hsup : (ampTensor M r q x V).support =
      (Fintype.piFinset (fun i => (V i).support)).image (ampSplice M r q x) := by
    ext C_A; rw [mem_support_ampTensor_iff hV_st, Finset.mem_image]
    simp only [Fintype.mem_piFinset]
  have hinj : Set.InjOn (ampSplice M r q x) ((Fintype.piFinset (fun i => (V i).support) : Finset _) : Set _) := by
    intro C hC C' hC' heq
    exact ampSplice_inj (fun i =>
      (hV_st i (C i) (Fintype.mem_piFinset.mp hC i)).trans (hV_st i (C' i) (Fintype.mem_piFinset.mp hC' i)).symm) heq
  unfold Machine.sqNorm Finsupp.sum
  rw [hsup, Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
  have hterm : ∀ C ∈ Fintype.piFinset (fun i => (V i).support),
      ‖ampTensor M r q x V (ampSplice M r q x C)‖ ^ 2 = ∏ i : Fin r, ‖V i (C i)‖ ^ 2 := by
    intro C hC
    rw [ampTensor_apply_splice hV_st (Fintype.mem_piFinset.mp hC), norm_prod, Finset.prod_pow]
  rw [Finset.sum_congr rfl hterm]
  symm
  rw [Finset.prod_sum]
  refine Finset.sum_bij (fun p _ => fun i => p i (Finset.mem_univ i)) ?_ ?_ ?_ ?_
  · intro p hp
    exact Fintype.mem_piFinset.mpr fun i => Finset.mem_pi.mp hp i (Finset.mem_univ i)
  · intro p₁ _ p₂ _ h
    funext i hi
    exact congr_fun h i
  · intro g hg
    refine ⟨fun i _ => g i, Finset.mem_pi.mpr fun i _ => Fintype.mem_piFinset.mp hg i, rfl⟩
  · intro a _
    exact Finset.prod_attach Finset.univ (fun i => ‖V i (a i (Finset.mem_univ i))‖ ^ 2)

lemma ampSplice_mask_eq (i : Fin r) (cs : Fin r → M.Q) (H : Finset (Fin r))
    (x : List Bool) (C : Fin r → M.Config) (hCi : (C i).state = cs i)
    (hnf : M.isFinal (cs i) = false) :
    (ampCore M r).mask (ampRun i cs H) (ampSplice M r (ampRun i cs H) x C).scanned =
      fun t => match ampPre M r t with
        | some (j, s) => if j = i ∧ s ∈ M.act (cs i) then M.mask (cs i) (C i).scanned s else Sym.blank
        | none => Sym.blank := by
  let q_run : (ampCore M r).Q := ampRun i cs H
  change (ampCore M r).mask q_run (ampSplice M r q_run x C).scanned = _
  funext t
  unfold Machine.mask
  have hmem_iff : t ∈ (ampCore M r).act q_run ↔
      match ampPre M r t with
      | some (j, s) => j = i ∧ s ∈ M.act (cs i)
      | none => False := by
    let t' : AmpT M r := t
    change t' ∈ (if M.isFinal (cs i) then ∅ else (M.act (cs i)).image (ampCp M r i)) ↔
      match ampPre M r t' with
      | some (j, s) => j = i ∧ s ∈ M.act (cs i)
      | none => False
    rw [if_neg (by simp [hnf]), Finset.mem_image]
    rcases t' with ⟨⟩ | ⟨⟩ | ⟨j, s⟩
    · simp [ampCp, ampPre]
    · simp [ampCp, ampPre]
    · dsimp only [ampPre]
      constructor
      · rintro ⟨s', hs', heq⟩
        unfold ampCp at heq
        injection heq with h1; injection h1 with h2
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; exact ⟨rfl, hs'⟩
      · rintro ⟨rfl, hs⟩; exact ⟨s, hs, rfl⟩
  by_cases hmem : t ∈ (ampCore M r).act q_run
  · rw [if_pos hmem]
    have hpre := hmem_iff.mp hmem
    rcases t with ⟨⟩ | ⟨⟩ | ⟨j, s⟩
    · cases hpre
    · cases hpre
    · rcases hpre with ⟨rfl, hs⟩
      dsimp only [ampPre]; rw [if_pos ⟨rfl, hs⟩, if_pos hs]; rfl
  · rw [if_neg hmem]
    have hpre : ¬(match ampPre M r t with | some (j, s) => j = i ∧ s ∈ M.act (cs i) | none => False) :=
      mt hmem_iff.mpr hmem
    rcases t with ⟨⟩ | ⟨⟩ | ⟨j, s⟩
    · rfl
    · rfl
    · dsimp only [ampPre] at hpre ⊢; rw [if_neg hpre]

lemma ampSplice_record (i : Fin r) (cs : Fin r → M.Q) (H : Finset (Fin r))
    (x : List Bool) (C : Fin r → M.Config) (hCi : (C i).state = cs i)
    (hnf : M.isFinal (cs i) = false) :
    (ampSplice M r (ampRun i cs H) x C).record = liftAmpRec M r i cs H (C i).record := by
  let q_run : (ampCore M r).Q := ampRun i cs H
  have hsf : ¬((ampCore M r).isFinal q_run = true) := by simp [q_run, ampCore, ampRun]
  have hq' : ¬(M.isFinal (C i).state = true) := by simp [hCi, hnf]
  have hsg : (ampCore M r).isGate q_run = M.isGate (C i).state := by
    change (M.isGate (cs i) && !M.isFinal (cs i)) = M.isGate (C i).state
    rw [hCi, hnf]; simp
  change (ampSplice M r q_run x C).record = liftAmpRec M r i cs H (C i).record
  have hst : (ampSplice M r q_run x C).state = q_run := rfl
  unfold Machine.Config.record
  rw [hst, if_neg hsf, if_neg hq', hsg]
  by_cases hg : M.isGate (C i).state = true
  · rw [if_pos hg, if_pos hg]; simp [liftAmpRec, hnf]; rfl
  · rw [if_neg hg, if_neg hg]; simp only [liftAmpRec, if_pos hnf]
    congr 1; exact hCi ▸ ampSplice_mask_eq i cs H x C hCi hnf

lemma liftAmpRec_inj_on {i : Fin r} {cs : Fin r → M.Q} {H : Finset (Fin r)}
    (hnf : M.isFinal (cs i) = false) {D₁ D₂ : M.Config}
    (h1 : D₁.state = cs i) (h2 : D₂.state = cs i)
    (heq : liftAmpRec M r i cs H D₁.record = liftAmpRec M r i cs H D₂.record) :
    D₁.record = D₂.record := by
  have h1' : ¬(M.isFinal D₁.state = true) := by simp [h1, hnf]
  have h2' : ¬(M.isFinal D₂.state = true) := by simp [h2, hnf]
  unfold Machine.Config.record at heq ⊢
  rw [if_neg h1', if_neg h2'] at heq ⊢
  by_cases hg : M.isGate (cs i) = true
  · rw [h1, h2, if_pos hg, if_pos hg]
  · rw [h1, h2, if_neg hg, if_neg hg] at heq ⊢
    simp only [liftAmpRec, if_pos hnf] at heq
    injection heq with _ hσ
    congr 1; funext s
    have hs := congr_fun hσ (ampCp M r i s)
    dsimp only [ampCp, ampPre] at hs
    by_cases hact : s ∈ M.act (cs i)
    · simpa [hact] using hs
    · simp [Machine.mask, hact]

lemma ampSplice_classicalNext (i : Fin r) (cs : Fin r → M.Q) (H : Finset (Fin r))
    (x : List Bool) (C : Fin r → M.Config) (hCi : (C i).state = cs i)
    (hnf : M.isFinal (cs i) = false) :
    (ampSplice M r (ampRun i cs H) x C).classicalNext =
      ampSplice M r (ampAfter i cs H (C i).classicalNext.state) x
        (Function.update C i (C i).classicalNext) := by
  let q_run : (ampCore M r).Q := ampRun i cs H
  let C_A : (ampCore M r).Config := ampSplice M r q_run x C
  have hC_st : C_A.state = q_run := rfl
  let cp_i : M.T → (ampCore M r).T := ampCp M r i
  let σ_A : (ampCore M r).T → Sym := (ampCore M r).mask q_run C_A.scanned
  have hcomp_mask : M.mask (cs i) (σ_A ∘ cp_i) = M.mask (cs i) (C i).scanned := by
    funext s
    have hms : σ_A (cp_i s) =
        if i = i ∧ s ∈ M.act (cs i) then M.mask (cs i) (C i).scanned s else Sym.blank := by
      simpa [σ_A, cp_i, C_A, q_run, ampCp, ampPre] using
        congr_fun (ampSplice_mask_eq i cs H x C hCi hnf) (ampCp M r i s)
    change (if s ∈ M.act (cs i) then σ_A (cp_i s) else Sym.blank) =
      (if s ∈ M.act (cs i) then (C i).scanned s else Sym.blank)
    rw [hms]; by_cases hs : s ∈ M.act (cs i) <;> simp [Machine.mask, hs]
  let out := M.δ (cs i) (M.mask (cs i) (C i).scanned)
  have hδ_gen : ∀ σ : AmpT M r → Sym, M.mask (cs i) (σ ∘ ampCp M r i) = M.mask (cs i) (C i).scanned →
      (ampCore M r).δ q_run σ =
      ((ampAfter i cs H out.1 : (ampCore M r).Q),
        fun t => match ampPre M r t with
          | some (j, s) => if j = i then out.2.1 s else σ t
          | none => σ t,
        fun t => match ampPre M r t with
          | some (j, s) => if j = i then out.2.2 s else Move.N
          | none => Move.N) := by
    intro σ hσ
    change (if M.isFinal (cs i) = true then _ else compδ M (ampCp M r i)
      (fun t => match ampPre M r t with | some (j, s) => if j = i then some s else none | none => none)
      (ampAfter i cs H) (cs i) σ) = _
    rw [if_neg (by simp [hnf])]
    unfold compδ; rw [hσ]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · dsimp only; funext t; cases h : ampPre M r t with
      | none => rfl
      | some p => rcases p with ⟨j, s⟩; dsimp only; by_cases hji : j = i <;> simp [hji, out]
    · dsimp only; funext t; cases h : ampPre M r t with
      | none => rfl
      | some p => rcases p with ⟨j, s⟩; dsimp only; by_cases hji : j = i <;> simp [hji, out]
  have hδ_eq : (ampCore M r).δ q_run σ_A =
      ((ampAfter i cs H out.1 : (ampCore M r).Q),
        fun t => match ampPre M r t with
          | some (j, s) => if j = i then out.2.1 s else σ_A t
          | none => σ_A t,
        fun t => match ampPre M r t with
          | some (j, s) => if j = i then out.2.2 s else Move.N
          | none => Move.N) := hδ_gen σ_A hcomp_mask
  change C_A.classicalNext = _
  apply config_ext
  · unfold Machine.Config.classicalNext; rw [hC_st]
    change ((ampCore M r).δ q_run σ_A).1 = _
    rw [hδ_eq]; simp [out, hCi, ampSplice]; rfl
  · intro t z
    unfold Machine.Config.classicalNext; rw [hC_st]
    change (if t ∈ (ampCore M r).act q_run then Function.update (C_A.cont t) (C_A.head t) (((ampCore M r).δ q_run σ_A).2.1 t) else C_A.cont t) z = _
    have hmem_iff : t ∈ (ampCore M r).act q_run ↔
        match ampPre M r t with
        | some (j, s) => j = i ∧ s ∈ M.act (cs i)
        | none => False := by
      let t' : AmpT M r := t
      change t' ∈ (if M.isFinal (cs i) then ∅ else (M.act (cs i)).image (ampCp M r i)) ↔
        match ampPre M r t' with
        | some (j, s) => j = i ∧ s ∈ M.act (cs i)
        | none => False
      rw [if_neg (by simp [hnf]), Finset.mem_image]
      rcases t' with ⟨⟩ | ⟨⟩ | ⟨j, s⟩
      · simp [ampCp, ampPre]
      · simp [ampCp, ampPre]
      · dsimp only [ampPre]
        constructor
        · rintro ⟨s', hs', heq⟩
          unfold ampCp at heq; injection heq with h1; injection h1 with h2
          rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; exact ⟨rfl, hs'⟩
        · rintro ⟨rfl, hs⟩; exact ⟨s, hs, rfl⟩
    by_cases hmem : t ∈ (ampCore M r).act q_run
    · rw [if_pos hmem, hδ_eq]
      have hpre := hmem_iff.mp hmem
      rcases t with ⟨⟩ | ⟨⟩ | ⟨j, s⟩
      · cases hpre
      · cases hpre
      · rcases hpre with ⟨rfl, hs⟩
        change Function.update ((C j).cont s) ((C j).head s) (if j = j then out.2.1 s else σ_A _) z =
          (Function.update C j (C j).classicalNext j).cont s z
        rw [if_pos rfl, Function.update_self]; dsimp only [Machine.Config.classicalNext]
        rw [hCi, if_pos hs]
    · rw [if_neg hmem]
      have hpre : ¬(match ampPre M r t with | some (j, s) => j = i ∧ s ∈ M.act (cs i) | none => False) :=
        mt hmem_iff.mpr hmem
      rcases t with ⟨⟩ | ⟨⟩ | ⟨j, s⟩
      · rfl
      · rfl
      · dsimp only [ampPre] at hpre
        change (C j).cont s z = (Function.update C i (C i).classicalNext j).cont s z
        by_cases hji : j = i
        · subst hji; rw [Function.update_self]; dsimp only [Machine.Config.classicalNext]
          have hns : s ∉ M.act (cs j) := fun hs => hpre ⟨rfl, hs⟩
          rw [hCi, if_neg hns]
        · rw [Function.update_of_ne hji]
  · intro t
    unfold Machine.Config.classicalNext; rw [hC_st]
    change C_A.head t + (((ampCore M r).δ q_run σ_A).2.2 t).toInt = _
    rw [hδ_eq]
    rcases t with ⟨⟩ | ⟨⟩ | ⟨j, s⟩
    · simp [C_A, ampSplice, ampPre, Move.toInt]
    · simp [C_A, ampSplice, ampPre, Move.toInt]
    · dsimp only [C_A, ampSplice, ampPre]
      by_cases hji : j = i
      · subst hji; rw [if_pos rfl, Function.update_self]; simp [out, hCi]
      · rw [if_neg hji, Function.update_of_ne hji]; simp [Move.toInt]

lemma ampSplice_writeBits (i : Fin r) (q : (ampCore M r).Q) (x : List Bool)
    (C : Fin r → M.Config) {a : ℕ} (tp : Fin a → M.T) (ζ' : Fin a → Bool) :
    (ampSplice M r q x C).writeBits (ampCp M r i ∘ tp) ζ' =
      (ampSplice M r q x (Function.update C i { C i with cont := (C i).writeBits tp ζ' })).cont := by
  have hfold : ∀ (l : List (Fin a)) (acc : M.T → ℤ → Sym),
      l.foldl (fun f k => Function.update f (ampCp M r i (tp k))
          (Function.update (f (ampCp M r i (tp k)))
            ((ampSplice M r q x C).head (ampCp M r i (tp k))) (Sym.ofBit (ζ' k))))
        (ampSplice M r q x (Function.update C i { C i with cont := acc })).cont =
      (ampSplice M r q x (Function.update C i { C i with
        cont := l.foldl (fun f k => Function.update f (tp k)
          (Function.update (f (tp k)) ((C i).head (tp k)) (Sym.ofBit (ζ' k)))) acc })).cont := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons k l ih =>
        intro acc
        let acc' := Function.update acc (tp k)
          (Function.update (acc (tp k)) ((C i).head (tp k)) (Sym.ofBit (ζ' k)))
        have hstep :
            Function.update (ampSplice M r q x (Function.update C i { C i with cont := acc })).cont
              (ampCp M r i (tp k))
              (Function.update
                ((ampSplice M r q x (Function.update C i { C i with cont := acc })).cont (ampCp M r i (tp k)))
                ((ampSplice M r q x C).head (ampCp M r i (tp k))) (Sym.ofBit (ζ' k))) =
            (ampSplice M r q x (Function.update C i { C i with cont := acc' })).cont := by
          funext t z
          by_cases ht : t = ampCp M r i (tp k)
          · subst ht
            refine (congr_fun (Function.update_self (ampCp M r i (tp k) : (ampCore M r).T) _ _) z).trans ?_
            simp [ampSplice, ampCp, acc']
          · rw [Function.update_of_ne ht]
            rcases t with ⟨⟩ | ⟨⟩ | ⟨j, s⟩
            · rfl
            · rfl
            · dsimp only [ampSplice]
              by_cases hji : j = i
              · subst hji; simp only [Function.update_self]
                have hs : s ≠ tp k := fun h => ht (by rw [h]; rfl)
                simp [acc', Function.update_of_ne hs]
              · simp [Function.update_of_ne hji]
        exact (congrArg (fun g => l.foldl (fun f k => Function.update f (ampCp M r i (tp k))
          (Function.update (f (ampCp M r i (tp k)))
            ((ampSplice M r q x C).head (ampCp M r i (tp k))) (Sym.ofBit (ζ' k)))) g) hstep).trans (ih acc')
  have hinit : Function.update C i { C i with cont := (C i).cont } = C := by
    funext j; by_cases hji : j = i
    · subst hji; rw [Function.update_self]
    · rw [Function.update_of_ne hji]
  have h := hfold (List.finRange a) (C i).cont
  rw [hinit] at h; exact h

lemma ampSplice_stepBasis (i : Fin r) (cs : Fin r → M.Q) (H : Finset (Fin r))
    (x : List Bool) (C : Fin r → M.Config) (hCi : (C i).state = cs i)
    (hnf : M.isFinal (cs i) = false) :
    (ampSplice M r (ampRun i cs H) x C).stepBasis =
      (C i).stepBasis.mapDomain (fun D => ampSplice M r (ampAfter i cs H D.state) x (Function.update C i D)) := by
  let q_run : (ampCore M r).Q := ampRun i cs H
  have hsf : ¬((ampCore M r).isFinal q_run = true) := by simp [q_run, ampCore, ampRun]
  have hq' : ¬(M.isFinal (C i).state = true) := by simp [hCi, hnf]
  have hsg : (ampCore M r).isGate q_run = M.isGate (C i).state := by
    change (M.isGate (cs i) && !M.isFinal (cs i)) = M.isGate (C i).state
    rw [hCi, hnf]; simp
  change (ampSplice M r q_run x C).stepBasis = _
  have hst : (ampSplice M r q_run x C).state = q_run := rfl
  unfold Machine.Config.stepBasis
  rw [hst, if_neg hsf, if_neg hq', hsg]
  by_cases hg : M.isGate (C i).state = true
  · rw [if_pos hg, if_pos hg]
    dsimp only [Machine.Config.gateImage]
    rw [hst]
    have hsc : ∀ k : Fin (M.gate (cs i)).arity,
        (ampSplice M r (ampRun i cs H) x C).scanned (ampCp M r i (M.gtapes (cs i) k)) =
        (C i).scanned (M.gtapes (cs i) k) := fun _ => rfl
    have hmv_eq : ∀ (c : M.T → ℤ → Sym),
        ({ state := (ampCore M r).gnext (ampRun i cs H),
           cont := (ampSplice M r (ampRun i cs H) x (Function.update C i { C i with cont := c })).cont,
           head := fun t => (ampSplice M r (ampRun i cs H) x C).head t +
             ((ampCore M r).gmove (ampRun i cs H) t).toInt } : (ampCore M r).Config) =
        ampSplice M r (ampAfter i cs H (M.gnext (cs i))) x
          (Function.update C i (⟨M.gnext (cs i), c,
            fun s => (C i).head s + (M.gmove (cs i) s).toInt⟩ : M.Config)) := by
      intro c; apply config_ext
      · rfl
      · intro t z; rcases t with ⟨⟩ | ⟨⟩ | ⟨j, s⟩
        · rfl
        · rfl
        · dsimp only [ampSplice]; by_cases hji : j = i <;> simp [hji]
      · intro t; rcases t with ⟨⟩ | ⟨⟩ | ⟨j, s⟩
        · simp [ampSplice, ampCore, ampPre, ampRun, Move.toInt]
        · simp [ampSplice, ampCore, ampPre, ampRun, Move.toInt]
        · dsimp only [ampSplice, ampCore, ampPre, ampRun]
          by_cases hji : j = i
          · subst hji; rw [if_pos rfl, Function.update_self]
          · rw [if_neg hji, Function.update_of_ne hji]; simp [Move.toInt]
    have hrhs : ∀ (D₀ : M.Config) (hD₀ : D₀ = C i) (hDs : D₀.state = cs i),
        (if ∀ k : Fin (M.gate (cs i)).arity, (ampSplice M r (ampRun i cs H) x C).scanned (ampCp M r i (M.gtapes (cs i) k)) = Sym.b0 ∨
            (ampSplice M r (ampRun i cs H) x C).scanned (ampCp M r i (M.gtapes (cs i) k)) = Sym.b1 then
          ∑ ζ' : Fin (M.gate (cs i)).arity → Bool,
            Finsupp.single (⟨(ampCore M r).gnext (ampRun i cs H),
              (ampSplice M r (ampRun i cs H) x C).writeBits (ampCp M r i ∘ M.gtapes (cs i)) ζ',
              fun t => (ampSplice M r (ampRun i cs H) x C).head t + ((ampCore M r).gmove (ampRun i cs H) t).toInt⟩ : (ampCore M r).Config)
              ((M.gate (cs i)).amp ζ' fun k => decide ((ampSplice M r (ampRun i cs H) x C).scanned (ampCp M r i (M.gtapes (cs i) k)) = Sym.b1))
        else Finsupp.single (⟨(ampCore M r).gnext (ampRun i cs H),
              (ampSplice M r (ampRun i cs H) x C).cont,
              fun t => (ampSplice M r (ampRun i cs H) x C).head t + ((ampCore M r).gmove (ampRun i cs H) t).toInt⟩ : (ampCore M r).Config) 1) =
        D₀.gateImage.mapDomain (fun D => ampSplice M r (ampAfter i cs H D.state) x (Function.update C i D)) := by
      intro D₀ hD₀ hDs
      rcases D₀ with ⟨q₀, c₀, h₀⟩
      dsimp only at hDs; subst hDs
      have hC_eq : C i = ⟨cs i, c₀, h₀⟩ := hD₀.symm
      unfold Machine.Config.gateImage; dsimp only
      by_cases hb : ∀ k, (⟨cs i, c₀, h₀⟩ : M.Config).scanned (M.gtapes (cs i) k) = Sym.b0 ∨
          (⟨cs i, c₀, h₀⟩ : M.Config).scanned (M.gtapes (cs i) k) = Sym.b1
      · have hb' : ∀ k, (ampSplice M r (ampRun i cs H) x C).scanned (ampCp M r i (M.gtapes (cs i) k)) = Sym.b0 ∨
            (ampSplice M r (ampRun i cs H) x C).scanned (ampCp M r i (M.gtapes (cs i) k)) = Sym.b1 := by
          intro k; rw [hsc, hC_eq]; exact hb k
        rw [if_pos hb', if_pos hb, Finsupp.mapDomain_finsetSum]
        refine Finset.sum_congr rfl fun ζ' _ => ?_
        rw [Finsupp.mapDomain_single]; congr 1
        · apply config_ext
          · rfl
          · intro t z
            have hw := congr_fun (congr_fun (ampSplice_writeBits i (ampRun i cs H) x C (M.gtapes (cs i)) ζ') t) z
            change (ampSplice M r (ampRun i cs H) x C).writeBits (ampCp M r i ∘ M.gtapes (cs i)) ζ' t z = _
            rw [hw]
            rcases t with ⟨⟩ | ⟨⟩ | ⟨j, s⟩
            · rfl
            · rfl
            · dsimp only [ampSplice]; by_cases hji : j = i <;> simp [hji, hC_eq]
          · intro t
            rcases t with ⟨⟩ | ⟨⟩ | ⟨j, s⟩
            · simp [ampSplice, ampCore, ampPre, ampRun, Move.toInt]
            · simp [ampSplice, ampCore, ampPre, ampRun, Move.toInt]
            · dsimp only [ampSplice, ampCore, ampPre, ampRun]
              by_cases hji : j = i
              · subst hji; rw [if_pos rfl, Function.update_self]; simp [hC_eq]
              · rw [if_neg hji, Function.update_of_ne hji]; simp [Move.toInt]
        · congr 1; funext k; rw [hsc, hC_eq]
      · have hb' : ¬(∀ k, (ampSplice M r (ampRun i cs H) x C).scanned (ampCp M r i (M.gtapes (cs i) k)) = Sym.b0 ∨
            (ampSplice M r (ampRun i cs H) x C).scanned (ampCp M r i (M.gtapes (cs i) k)) = Sym.b1) := by
          intro h; apply hb; intro k; rw [← hC_eq, ← hsc]; exact h k
        rw [if_neg hb', if_neg hb, Finsupp.mapDomain_single]; congr 1
        have h1 := hmv_eq (C i).cont
        have hinit : Function.update C i { C i with cont := (C i).cont } = C := by
          funext j; by_cases hji : j = i
          · subst hji; rw [Function.update_self]
          · rw [Function.update_of_ne hji]
        rw [hinit] at h1
        simpa [hC_eq] using h1
    exact hrhs (C i) rfl hCi
  · rw [if_neg hg, if_neg hg, Finsupp.mapDomain_single, ampSplice_classicalNext i cs H x C hCi hnf]

def nextStateOfRecord (M : Machine) (rec : M.Record) : M.Q :=
  match rec with
  | .cl p σ => (M.δ p σ).1
  | .gt p => M.gnext p
  | .fn p => p

lemma stepBasis_state_eq {D D' : M.Config} (hnf : M.isFinal D.state = false)
    (hD' : D' ∈ D.stepBasis.support) :
    D'.state = nextStateOfRecord M D.record := by
  have hnf' : ¬(M.isFinal D.state = true) := by simp [hnf]
  unfold Machine.Config.stepBasis at hD'
  unfold Machine.Config.record
  rw [if_neg hnf'] at hD' ⊢
  by_cases hg : M.isGate D.state = true
  · rw [if_pos hg] at hD' ⊢
    dsimp only [Machine.Config.gateImage] at hD'
    split_ifs at hD'
    · have hne := Finsupp.mem_support_iff.mp hD'
      rw [Finsupp.finsetSum_apply] at hne
      obtain ⟨ζ', _, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have hEq : D' = ⟨M.gnext D.state, D.writeBits (M.gtapes D.state) ζ',
          fun t => D.head t + (M.gmove D.state t).toInt⟩ := by
        by_contra h; exact hne' (Finsupp.single_eq_of_ne h)
      rw [hEq]; rfl
    · have hne := Finsupp.mem_support_iff.mp hD'
      have hEq : D' = ⟨M.gnext D.state, D.cont,
          fun t => D.head t + (M.gmove D.state t).toInt⟩ := by
        by_contra h; exact hne (Finsupp.single_eq_of_ne h)
      rw [hEq]; rfl
  · rw [if_neg hg] at hD' ⊢
    have hne := Finsupp.mem_support_iff.mp hD'
    have hEq : D' = D.classicalNext := by by_contra h; exact hne (by simp [Ne.symm h])
    rw [hEq]; rfl

lemma amp_step_proj_tensor (i : Fin r) (cs : Fin r → M.Q) (H : Finset (Fin r))
    (hnf : M.isFinal (cs i) = false) (x : List Bool)
    (V : Fin r → (M.Config →₀ ℂ))
    (hV_st : ∀ j, ∀ D ∈ (V j).support, D.state = cs j)
    (r_i : M.Record)
    (hr_i : ∃ D ∈ (V i).support, D.record = r_i) :
    (ampCore M r).step
      ((ampCore M r).proj (liftAmpRec M r i cs H r_i) (ampTensor M r (ampRun i cs H) x V)) =
    ampTensor M r (ampAfter i cs H (nextStateOfRecord M r_i)) x
      (Function.update V i (M.step (M.proj r_i (V i)))) := by
  rcases hr_i with ⟨D₀, hD₀, rfl⟩
  let q_run : (ampCore M r).Q := ampRun i cs H
  let q_aft : M.Q → (ampCore M r).Q := fun q => ampAfter i cs H q
  have hproj : (ampCore M r).proj (liftAmpRec M r i cs H D₀.record) (ampTensor M r q_run x V) =
      ampTensor M r q_run x (Function.update V i (M.proj D₀.record (V i))) := by
    have hV'_st : ∀ j, ∀ D ∈ (Function.update V i (M.proj D₀.record (V i)) j).support, D.state = cs j := by
      intro j D hD
      by_cases hji : j = i
      · subst hji; rw [Function.update_self] at hD; exact hV_st j D (mem_support_proj hD).1
      · rw [Function.update_of_ne hji] at hD; exact hV_st j D hD
    ext C_A
    change (if C_A.record = liftAmpRec M r i cs H D₀.record then ampTensor M r q_run x V C_A else 0) = _
    by_cases hC : C_A ∈ (ampTensor M r q_run x V).support
    · obtain ⟨C, hC_mem, rfl⟩ := (mem_support_ampTensor_iff hV_st C_A).mp hC
      rw [ampTensor_apply_splice hV_st hC_mem]
      have hrec_s : (ampSplice M r q_run x C).record = liftAmpRec M r i cs H (C i).record :=
        ampSplice_record i cs H x C (hV_st i (C i) (hC_mem i)) hnf
      rw [hrec_s]
      by_cases hrec : (C i).record = D₀.record
      · rw [if_pos (congrArg (liftAmpRec M r i cs H) hrec)]
        have hC_mem' : ∀ j, C j ∈ (Function.update V i (M.proj D₀.record (V i)) j).support := by
          intro j; by_cases hji : j = i
          · subst hji; rw [Function.update_self]
            simp [Machine.proj, Finsupp.mem_support_iff, hrec, Finsupp.mem_support_iff.mp (hC_mem j)]
          · rw [Function.update_of_ne hji]; exact hC_mem j
        rw [ampTensor_apply_splice hV'_st hC_mem']
        refine Finset.prod_congr rfl fun j _ => ?_
        by_cases hji : j = i
        · subst hji; rw [Function.update_self]; simp [Machine.proj, hrec]
        · rw [Function.update_of_ne hji]
      · rw [if_neg (fun heq => hrec (liftAmpRec_inj_on hnf (hV_st i (C i) (hC_mem i)) (hV_st i D₀ hD₀) heq))]
        symm; by_contra hne
        obtain ⟨C', hC'_mem, heq⟩ := (mem_support_ampTensor_iff hV'_st _).mp (Finsupp.mem_support_iff.mpr hne)
        have hC_eq : C' = C := ampSplice_inj (fun j => (hV'_st j (C' j) (hC'_mem j)).trans (hV_st j (C j) (hC_mem j)).symm) heq
        have hCi' := hC'_mem i
        rw [Function.update_self, hC_eq] at hCi'
        exact hrec (mem_support_proj hCi').2
    · have h0 : ampTensor M r q_run x V C_A = 0 := Finsupp.notMem_support_iff.mp hC
      have h0' : ampTensor M r q_run x (Function.update V i (M.proj D₀.record (V i))) C_A = 0 := by
        by_contra hne
        obtain ⟨C', hC'_mem, rfl⟩ := (mem_support_ampTensor_iff hV'_st _).mp (Finsupp.mem_support_iff.mpr hne)
        apply hC; rw [mem_support_ampTensor_iff hV_st]
        refine ⟨C', fun j => ?_, rfl⟩
        by_cases hji : j = i
        · subst hji; have h' := hC'_mem j; rw [Function.update_self] at h'; exact (mem_support_proj h').1
        · have h' := hC'_mem j; rw [Function.update_of_ne hji] at h'; exact h'
      rw [h0, h0', ite_self]
  change (ampCore M r).step ((ampCore M r).proj (liftAmpRec M r i cs H D₀.record) (ampTensor M r q_run x V)) =
    ampTensor M r (q_aft (nextStateOfRecord M D₀.record)) x _
  rw [hproj]
  set Vi_p := M.proj D₀.record (V i)
  set Vi_n := M.step Vi_p
  set q' := nextStateOfRecord M D₀.record
  have hfactor : ∀ (W : M.Config →₀ ℂ) (q : (ampCore M r).Q),
      ampTensor M r q x (Function.update V i W) =
        ∑ C_rest ∈ Fintype.piFinset (fun j : {j : Fin r // j ≠ i} => (V j.1).support),
          (∏ j : {j : Fin r // j ≠ i}, V j.1 (C_rest j)) •
            W.mapDomain (fun D => ampSplice M r q x
              (fun j => if h : j = i then D else C_rest ⟨j, h⟩)) := by
    intro W q
    unfold ampTensor Finsupp.mapDomain Finsupp.sum
    have hbij :
        (∑ C ∈ Fintype.piFinset (fun j => (Function.update V i W j).support),
          Finsupp.single (ampSplice M r q x C) (∏ j : Fin r, Function.update V i W j (C j))) =
        ∑ C_rest ∈ Fintype.piFinset (fun j : {j : Fin r // j ≠ i} => (V j.1).support),
          ∑ D ∈ W.support,
            Finsupp.single (ampSplice M r q x (fun j => if h : j = i then D else C_rest ⟨j, h⟩))
              ((∏ j : {j : Fin r // j ≠ i}, V j.1 (C_rest j)) * W D) := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun C _ => (fun j : {j : Fin r // j ≠ i} => C j.1, C i)) ?_ ?_ ?_ ?_
      · intro C hC
        have hC' := Fintype.mem_piFinset.mp hC
        refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j => ?_, ?_⟩
        · have hj := hC' j.1; rw [Function.update_of_ne j.2] at hj; exact hj
        · have hi := hC' i; rw [Function.update_self] at hi; exact hi
      · intro C₁ _ C₂ _ h
        rcases Prod.mk.inj h with ⟨hrest, hi⟩
        funext j; by_cases hji : j = i
        · subst hji; exact hi
        · exact congr_fun hrest ⟨j, hji⟩
      · rintro ⟨C_rest, D⟩ hmem
        rcases Finset.mem_product.mp hmem with ⟨hrest, hD⟩
        refine ⟨fun j => if h : j = i then D else C_rest ⟨j, h⟩, ?_, ?_⟩
        · refine Fintype.mem_piFinset.mpr fun j => ?_
          by_cases hji : j = i
          · subst hji; simp [hD]
          · simp [hji, Fintype.mem_piFinset.mp hrest ⟨j, hji⟩]
        · ext1
          · funext j; simp [j.2]
          · simp
      · intro C _
        congr 1
        · congr 1; funext j; by_cases hji : j = i <;> simp [hji]
        · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self, mul_comm]
          congr 1
          refine Finset.prod_bij (fun j hj => ⟨j, Finset.ne_of_mem_erase hj⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun ⟨j, hj⟩ _ => ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, rfl⟩) ?_
          intro j hj; rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hbij]
    refine Finset.sum_congr rfl fun C_rest _ => ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun D _ => by rw [Finsupp.smul_single, smul_eq_mul]
  rw [hfactor Vi_p q_run, hfactor Vi_n (q_aft q'), map_sum]
  refine Finset.sum_congr rfl fun C_rest _ => ?_
  rw [map_smul]; congr 1
  let emb : (ampCore M r).Q → M.Config → (ampCore M r).Config := fun q_st D =>
    ampSplice M r q_st x (fun j => if h : j = i then D else C_rest ⟨j, h⟩)
  have hlhs : (ampCore M r).step (Vi_p.mapDomain (emb q_run)) =
      ∑ D ∈ Vi_p.support, Vi_p D • (emb q_run D).stepBasis := by
    unfold Finsupp.mapDomain Finsupp.sum; rw [map_sum]
    exact Finset.sum_congr rfl fun D _ => by simp [Machine.step, Finsupp.linearCombination_single]
  have hrhs : Vi_n.mapDomain (emb (q_aft q')) =
      ∑ D ∈ Vi_p.support, Vi_p D • D.stepBasis.mapDomain (emb (q_aft q')) := by
    have hstep : Vi_n = ∑ D ∈ Vi_p.support, Vi_p D • D.stepBasis := by
      simp [Vi_n, Machine.step, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [hstep, Finsupp.mapDomain_finsetSum]
    exact Finset.sum_congr rfl fun D _ => Finsupp.mapDomain_smul ..
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun D hD => ?_
  have hD_proj := mem_support_proj hD
  have hDs : D.state = cs i := hV_st i D hD_proj.1
  have hsb : (emb q_run D).stepBasis =
      D.stepBasis.mapDomain (fun D₁ =>
        ampSplice M r (q_aft D₁.state) x
          (Function.update (fun j => if h : j = i then D else C_rest ⟨j, h⟩) i D₁)) := by
    simpa [emb, q_run, q_aft] using
      ampSplice_stepBasis i cs H x (fun j => if h : j = i then D else C_rest ⟨j, h⟩) (by simp [hDs]) hnf
  rw [hsb]; congr 1
  unfold Finsupp.mapDomain Finsupp.sum
  refine Finset.sum_congr rfl fun D' hD' => ?_
  have hD'_st : D'.state = q' := by
    have h1 := stepBasis_state_eq (hDs.symm ▸ hnf) hD'
    rw [hD_proj.2] at h1; exact h1
  dsimp only [emb]
  rw [hD'_st]
  congr 2; funext j; by_cases hji : j = i <;> simp [hji]

lemma nextRecords_ampTensor {i : Fin r} {cs : Fin r → M.Q} {H : Finset (Fin r)}
    (hnf : M.isFinal (cs i) = false) {x : List Bool} {ρ_A : List (ampCore M r).Record}
    {V : Fin r → (M.Config →₀ ℂ)}
    (hV_ne : ∀ j, V j ≠ 0)
    (hV_st : ∀ j, ∀ D ∈ (V j).support, D.state = cs j)
    (hbr : (ampCore M r).branch x ρ_A = ampTensor M r (ampRun i cs H) x V) :
    (ampCore M r).nextRecords x ρ_A = ((V i).support.image Machine.Config.record).image (liftAmpRec M r i cs H) := by
  let q_run : (ampCore M r).Q := ampRun i cs H
  have hbr' : (ampCore M r).branch x ρ_A = ampTensor M r q_run x V := hbr
  ext rec
  simp only [Machine.nextRecords, Finset.mem_image, hbr']
  constructor
  · rintro ⟨C_A, hCA, rfl⟩
    rcases (mem_support_ampTensor_iff hV_st C_A).mp hCA with ⟨C, hC, rfl⟩
    exact ⟨(C i).record, ⟨C i, hC i, rfl⟩, (ampSplice_record i cs H x C (hV_st i (C i) (hC i)) hnf).symm⟩
  · rintro ⟨_, ⟨D, hD, rfl⟩, rfl⟩
    have hex : ∀ j : Fin r, ∃ E, E ∈ (V j).support := fun j => Finsupp.support_nonempty_iff.mpr (hV_ne j)
    choose C₀ hC₀ using hex
    let C := Function.update C₀ i D
    have hC : ∀ j, C j ∈ (V j).support := by
      intro j; by_cases hji : j = i
      · subst hji; simp [C, hD]
      · simp [C, hji, hC₀ j]
    refine ⟨ampSplice M r q_run x C, (mem_support_ampTensor_iff hV_st _).mpr ⟨C, hC, rfl⟩, ?_⟩
    exact (ampSplice_record i cs H x C (hV_st i (C i) (hC i)) hnf).trans (by simp [C])

end AmpTensor

/-! ## Section 3: Round-Robin Backward Induction & Lemma 3.10 -/

section MainAmp

variable {M : Machine} {r : ℕ+}

lemma nextPtr_not_mem (i : Fin r) {H : Finset (Fin r)} (hH : H ≠ Finset.univ) :
    nextPtr i H ∉ H := by
  have hex : ∃ j : Fin r, j ∉ H := by
    by_contra hall; push Not at hall
    exact hH (Finset.eq_univ_iff_forall.mpr hall)
  rcases hex with ⟨j, hj⟩
  set L := (List.range r).map fun o => (⟨((i : ℕ) + 1 + o) % r, Nat.mod_lt _ r.pos⟩ : Fin r)
  have hj_mem : j ∈ L := by
    rw [List.mem_map]
    let o := ((j : ℕ) + (r : ℕ) - ((i : ℕ) + 1) % r) % r
    refine ⟨o, List.mem_range.mpr (Nat.mod_lt _ r.pos), ?_⟩
    apply Fin.ext; dsimp only [o]
    have hi1 : ((i : ℕ) + 1) % r < r := Nat.mod_lt _ r.pos
    have hjlt : (j : ℕ) < r := j.isLt
    have hmod : (((i : ℕ) + 1) + ((j : ℕ) + r - ((i : ℕ) + 1) % r) % r) % r = j := by
      have h1 : ((i : ℕ) + 1) % r + ((j : ℕ) + r - ((i : ℕ) + 1) % r) = (j : ℕ) + r := by omega
      rw [Nat.add_mod_mod, ← Nat.mod_add_mod, h1, Nat.add_mod_right, Nat.mod_eq_of_lt hjlt]
    simpa [Nat.add_assoc] using hmod
  cases hfind : L.find? (fun k => decide (k ∉ H)) with
  | none =>
      exfalso
      have h0 := List.find?_eq_none.mp hfind j hj_mem
      simp [hj] at h0
  | some k =>
      have hk_spec := List.find?_some hfind
      have hnp : nextPtr i H = k := by unfold nextPtr; change (L.find? _).getD i = k; rw [hfind]; rfl
      rw [hnp]; simpa using hk_spec

lemma nextPtr_round_robin (i : Fin r) {H : Finset (Fin r)} (hH : H ≠ Finset.univ)
    {d : ℕ} {μ : Fin r → List M.Record}
    (hrr : ∀ k ∉ H, (μ k).length = if i ≤ k then d else d + 1)
    {r_i : M.Record} :
    let μ' := Function.update μ i (μ i ++ [r_i])
    (∀ (_hiH : i ∉ H), ∃ d' : ℕ, d ≤ d' ∧ d' ≤ d + 1 ∧
      ∀ k ∉ H, (μ' k).length = if nextPtr i H ≤ k then d' else d' + 1) ∧
    (∀ (_hH1 : insert i H ≠ Finset.univ), ∃ d' : ℕ, d ≤ d' ∧ d' ≤ d + 1 ∧
      ∀ k ∉ insert i H, (μ' k).length = if nextPtr i (insert i H) ≤ k then d' else d' + 1) := by
  have hcore : ∀ (H₁ : Finset (Fin r)) (hH₁ : H₁ ≠ Finset.univ) (hsub : H ⊆ H₁),
      ∃ d' : ℕ, d ≤ d' ∧ d' ≤ d + 1 ∧
        ∀ k ∉ H₁, (Function.update μ i (μ i ++ [r_i]) k).length = if nextPtr i H₁ ≤ k then d' else d' + 1 := by
    intro H₁ hH₁ hsub
    set L := (List.range r).map fun o => (⟨((i : ℕ) + 1 + o) % r, Nat.mod_lt _ r.pos⟩ : Fin r)
    set p := nextPtr i H₁
    have hp_not : p ∉ H₁ := nextPtr_not_mem i hH₁
    have hex : ∃ o < (r : ℕ), (⟨((i : ℕ) + 1 + o) % r, Nat.mod_lt _ r.pos⟩ : Fin r) = p ∧
        ∀ o' < o, (⟨((i : ℕ) + 1 + o') % r, Nat.mod_lt _ r.pos⟩ : Fin r) ∈ H₁ := by
      have hp_mem : p ∈ L := by
        rw [List.mem_map]
        let o := ((p : ℕ) + (r : ℕ) - ((i : ℕ) + 1) % r) % r
        refine ⟨o, List.mem_range.mpr (Nat.mod_lt _ r.pos), ?_⟩
        apply Fin.ext; dsimp only [o]
        have hi1 : ((i : ℕ) + 1) % r < r := Nat.mod_lt _ r.pos
        have hplt : (p : ℕ) < r := p.isLt
        have h1 : ((i : ℕ) + 1) % r + ((p : ℕ) + r - ((i : ℕ) + 1) % r) = (p : ℕ) + r := by omega
        rw [Nat.add_mod_mod, ← Nat.mod_add_mod, h1, Nat.add_mod_right, Nat.mod_eq_of_lt hplt]
      cases hfind : L.find? (fun k => decide (k ∉ H₁)) with
      | none =>
          exfalso
          have h0 := List.find?_eq_none.mp hfind p hp_mem
          simp [hp_not] at h0
      | some p' =>
          have hp'_eq : p' = p := by unfold p nextPtr; change p' = (L.find? _).getD i; rw [hfind]; rfl
          subst hp'_eq
          rcases List.find?_eq_some_iff_getElem.mp hfind with ⟨_, idx, hidx, hget, hprev⟩
          have hidx_r : idx < (r : ℕ) := by simpa [L] using hidx
          refine ⟨idx, hidx_r, ?_, ?_⟩
          · simpa [L] using hget
          · intro o' ho'
            have h' := hprev o' ho'
            simp only [L, List.getElem_map, List.getElem_range, Bool.not_eq_true', decide_eq_false_iff_not, not_not] at h'
            exact h'
    rcases hex with ⟨o, ho_lt, hp_eq, hskip⟩
    by_cases hgt : i < p
    · refine ⟨d, le_rfl, by omega, fun k hk => ?_⟩
      have hkH : k ∉ H := fun h => hk (hsub h)
      by_cases hki : k = i
      · subst hki
        have hnotle : ¬(p ≤ k) := not_le.mpr hgt
        rw [Function.update_self, if_neg hnotle, List.length_append, List.length_singleton, hrr k hkH, if_pos le_rfl]
      · rw [Function.update_of_ne hki, hrr k hkH]
        by_cases hpk : p ≤ k
        · have hik : i ≤ k := le_trans (le_of_lt hgt) hpk
          rw [if_pos hpk, if_pos hik]
        · rw [if_neg hpk]
          have hki_lt : k < i := by
            by_contra hge; push Not at hge
            have hik_lt : i < k := lt_of_le_of_ne hge (Ne.symm hki)
            have hkp_lt : k < p := lt_of_not_ge hpk
            have ho_val : (p : ℕ) = (i : ℕ) + 1 + o := by
              have hval := congrArg Fin.val hp_eq; dsimp only at hval
              have h1 : (i : ℕ) + 1 + o < r := by
                by_contra hge'; push Not at hge'
                have : ((i : ℕ) + 1 + o) % r < (i : ℕ) + 1 := by
                  have hlt2 : (i : ℕ) + 1 + o - r < (i : ℕ) + 1 := by omega
                  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
                have : (p : ℕ) < (i : ℕ) + 1 := by omega
                have : (i : ℕ) < (p : ℕ) := hgt; omega
              rw [Nat.mod_eq_of_lt h1] at hval; exact hval.symm
            let o' := (k : ℕ) - ((i : ℕ) + 1)
            have ho'_lt : o' < o := by
              have : (i : ℕ) < (k : ℕ) := hik_lt
              have : (k : ℕ) < (p : ℕ) := hkp_lt
              omega
            have hk_in := hskip o' ho'_lt
            have hk_eq : (⟨((i : ℕ) + 1 + o') % r, Nat.mod_lt _ r.pos⟩ : Fin r) = k := by
              apply Fin.ext; dsimp only [o']
              have : (i : ℕ) < (k : ℕ) := hik_lt
              have hklt : (k : ℕ) < r := k.isLt
              rw [show (i : ℕ) + 1 + ((k : ℕ) - ((i : ℕ) + 1)) = k by omega, Nat.mod_eq_of_lt hklt]
            rw [hk_eq] at hk_in; exact hk hk_in
          rw [if_neg (not_le.mpr hki_lt)]
    · have hpi : p ≤ i := le_of_not_gt hgt
      refine ⟨d + 1, by omega, le_rfl, fun k hk => ?_⟩
      have hkH : k ∉ H := fun h => hk (hsub h)
      have hpk : p ≤ k := by
        by_contra hlt; push Not at hlt
        have hkp : k < p := hlt
        have h1 : (r : ℕ) ≤ (i : ℕ) + 1 + o := by
          by_contra hlt'; push Not at hlt'
          have hval := congrArg Fin.val hp_eq; dsimp only at hval
          rw [Nat.mod_eq_of_lt (by omega)] at hval
          have : (p : ℕ) ≤ (i : ℕ) := hpi; omega
        have ho_val : (p : ℕ) = (i : ℕ) + 1 + o - r := by
          have hval := congrArg Fin.val hp_eq; dsimp only at hval
          rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)] at hval; exact hval.symm
        let o' := (r : ℕ) - ((i : ℕ) + 1) + (k : ℕ)
        have ho'_lt : o' < o := by
          have : (k : ℕ) < (p : ℕ) := hkp; omega
        have hk_in := hskip o' ho'_lt
        have hk_eq : (⟨((i : ℕ) + 1 + o') % r, Nat.mod_lt _ r.pos⟩ : Fin r) = k := by
          apply Fin.ext; dsimp only [o']
          have hilt : (i : ℕ) < r := i.isLt
          have hklt : (k : ℕ) < r := k.isLt
          have hsum : (i : ℕ) + 1 + ((r : ℕ) - ((i : ℕ) + 1) + (k : ℕ)) = (k : ℕ) + r := by omega
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hklt]
        rw [hk_eq] at hk_in; exact hk hk_in
      rw [if_pos hpk]
      by_cases hki : k = i
      · subst hki
        rw [Function.update_self, List.length_append, List.length_singleton, hrr k hkH, if_pos le_rfl]
      · rw [Function.update_of_ne hki, hrr k hkH]
        have hki_lt : k < i := by
          by_contra hge; push Not at hge
          have hik_lt : i < k := lt_of_le_of_ne hge (Ne.symm hki)
          have h1 : (r : ℕ) ≤ (i : ℕ) + 1 + o := by
            by_contra hlt'; push Not at hlt'
            have hval := congrArg Fin.val hp_eq; dsimp only at hval
            rw [Nat.mod_eq_of_lt (by omega)] at hval
            have : (p : ℕ) ≤ (i : ℕ) := hpi; omega
          let o' := (k : ℕ) - ((i : ℕ) + 1)
          have ho'_lt : o' < o := by
            have : (i : ℕ) < (k : ℕ) := hik_lt
            have hklt : (k : ℕ) < r := k.isLt
            omega
          have hk_in := hskip o' ho'_lt
          have hk_eq : (⟨((i : ℕ) + 1 + o') % r, Nat.mod_lt _ r.pos⟩ : Fin r) = k := by
            apply Fin.ext; dsimp only [o']
            have : (i : ℕ) < (k : ℕ) := hik_lt
            have hklt : (k : ℕ) < r := k.isLt
            rw [show (i : ℕ) + 1 + ((k : ℕ) - ((i : ℕ) + 1)) = k by omega, Nat.mod_eq_of_lt hklt]
          rw [hk_eq] at hk_in; exact hk hk_in
        rw [if_neg (not_le.mpr hki_lt)]
  exact ⟨fun _ => hcore H hH (Finset.Subset.refl H), fun hH1 => hcore (insert i H) hH1 (Finset.subset_insert i H)⟩

/-- Core backward strong induction for `ampCore M r`. -/
private lemma amp_round_robin_ind (hM : RunSafe M) (hA : GateSafe (ampCore M r))
    (x : List Bool) (s : ℕ) (hs : 1 ≤ s) :
    ∀ (rem : ℕ) (i : Fin r) (cs : Fin r → M.Q) (H : Finset (Fin r))
      (μ : Fin r → List M.Record) (u : Fin r → List Bool) (c_out : Fin r → ℤ → Sym)
      (ρ_A : List (ampCore M r).Record) (V : Fin r → (M.Config →₀ ℂ)) (budget : ℕ),
      rem = ∑ k ∈ Finset.univ \ H, (s - (μ k).length) →
      H ≠ Finset.univ →
      i ∉ H →
      (∀ k, (μ k).length ≤ s) →
      (∃ d : ℕ, ∀ k ∉ H, (μ k).length = if i ≤ k then d else d + 1) →
      (∀ k, V k ≠ 0) →
      (∀ k, M.sqNorm (V k) = M.sqNorm (M.branch x (μ k))) →
      (∀ k, ∀ D ∈ (V k).support, D.state = cs k) →
      (∀ k ∉ H, V k = M.branch x (μ k) ∧ M.isFinal (cs k) = false) →
      (∀ k ∈ H, M.isFinal (cs k) = true ∧ (u k).length ≤ s ∧ OutputShaped (u k) (c_out k) ∧
        (∀ D ∈ (M.branch x (μ k)).support, M.isFinal D.state = true ∧ D.output = u k) ∧
        (∃ h_k : ℕ, h_k ≤ s ∧ ∀ D ∈ (V k).support, D.cont M.outT = c_out k ∧ D.head M.outT = h_k)) →
      (∀ w' : List Bool, 2 * (H.filter fun k => u k = w').card ≤ (r : ℕ)) →
      (ampCore M r).branch x ρ_A = ampTensor M r (ampRun i cs H) x V →
      rem + (Finset.univ \ H).card * (r : ℕ) * (3 * s + 3) + (2 * s + 2) ≤ budget →
      (∀ w : List Bool, idealWeight M r x s w μ ≤ actualMass (ampCore M r) x ρ_A budget w) ∧
      (M.HaltsWithin x s →
        ∀ τ ∈ (ampCore M r).extSeqs x ρ_A budget,
          ∀ C ∈ ((ampCore M r).branch x (ρ_A ++ τ)).support, (ampCore M r).isFinal C.state = true) := by
  intro rem
  induction rem using Nat.strong_induction_on with
  | h rem ih =>
      intro i cs H μ u c_out ρ_A V budget hrem hH_ne hiH hlen_le hrr hV_ne hV_norm hV_st hnotH hH_ok hnomaj hbr hbud
      rcases Nat.eq_zero_or_pos rem with rfl | hrem_pos
      · have hlen_s : ∀ k ∉ H, (μ k).length = s := by
          intro k hk
          have h0 : ∑ j ∈ Finset.univ \ H, (s - (μ j).length) = 0 := hrem.symm
          have hsub0 := (Finset.sum_eq_zero_iff.mp h0) k (Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩)
          have hle := hlen_le k; omega
        constructor
        · intro w
          have hzero : idealWeight M r x s w μ = 0 := by
            refine idealWeight_eq_zero_of_good_le M r x s w μ (H.filter fun k => u k = w) (hnomaj w) ?_
            intro k hk
            by_cases hkH : k ∈ H
            · have hne_w : u k ≠ w := fun h => hk (Finset.mem_filter.mpr ⟨hkH, h⟩)
              rcases hH_ok k hkH with ⟨_, _, _, hbr_ok, _⟩
              have hne_k : M.branch x (μ k) ≠ 0 := by
                rw [← sqNorm_ne_zero_iff, ← hV_norm k, sqNorm_ne_zero_iff]; exact hV_ne k
              obtain ⟨D₀, hD₀⟩ := Finsupp.support_nonempty_iff.mpr hne_k
              have hst_all : ∀ D ∈ (M.branch x (μ k)).support, D.state = D₀.state := fun D hD =>
                (branch_classicalAgree hM.toGateSafe x (μ k) D hD D₀ hD₀).1
              unfold goodWeight
              rw [actualMass_of_final x (μ k) (s - (μ k).length) w hne_k (hbr_ok D₀ hD₀).1 hst_all, if_neg]
              intro hall; exact hne_w ((hbr_ok D₀ hD₀).2.symm.trans (hall D₀ hD₀))
            · unfold goodWeight
              rw [hlen_s k hkH, Nat.sub_self]
              unfold actualMass
              simp only [Machine.extSeqs]
              have hnf_k := (hnotH k hkH).2
              have hne_k : M.branch x (μ k) ≠ 0 := (hnotH k hkH).1 ▸ hV_ne k
              obtain ⟨D₀, hD₀⟩ := Finsupp.support_nonempty_iff.mpr hne_k
              have hD₀_st : D₀.state = cs k := hV_st k D₀ ((hnotH k hkH).1.symm ▸ hD₀)
              have hnot_fin : ¬(M.branch x (μ k) ≠ 0 ∧ ∀ C ∈ (M.branch x (μ k)).support, M.isFinal C.state = true ∧ C.output = w) := by
                intro h; have h1 := (h.2 D₀ hD₀).1; rw [hD₀_st, hnf_k] at h1; cases h1
              rw [Finset.filter_singleton, if_neg (by simpa using hnot_fin)]; simp
          rw [hzero]; exact actualMass_nonneg ..
        · intro hhalt
          exfalso
          have hlen_i : (μ i).length = s := hlen_s i hiH
          have hne_i : M.branch x (μ i) ≠ 0 := (hnotH i hiH).1 ▸ hV_ne i
          have hmem_rec : μ i ∈ M.recSeqs x s := by
            rw [← hlen_i]
            have hrec_mem : ∀ (ρ : List M.Record), M.branch x ρ ≠ 0 → ρ ∈ M.recSeqs x ρ.length := by
              intro ρ; induction ρ using List.reverseRecOn with
              | nil => intro _; simp [Machine.recSeqs, Machine.extSeqs]
              | append_singleton ρ r ih_r =>
                  intro hne
                  have hprev : M.branch x ρ ≠ 0 := by
                    intro h0; rw [branch_append_singleton, h0] at hne; simp [Machine.proj, Finsupp.filter_zero] at hne
                  have hr_mem : r ∈ M.nextRecords x ρ := by
                    have hp : M.proj r (M.branch x ρ) ≠ 0 := by
                      intro h0; rw [branch_append_singleton, h0, map_zero] at hne; exact hne rfl
                    obtain ⟨C, hC⟩ := Finsupp.support_nonempty_iff.mpr hp
                    exact Finset.mem_image.mpr ⟨C, (mem_support_proj hC).1, (mem_support_proj hC).2⟩
                  simp only [List.length_append, List.length_singleton, Machine.recSeqs, Machine.extSeqs]
                  exact Finset.mem_biUnion.mpr ⟨ρ, ih_r hprev, Finset.mem_image.mpr ⟨r, hr_mem, rfl⟩⟩
            exact hrec_mem (μ i) hne_i
          obtain ⟨D₀, hD₀⟩ := Finsupp.support_nonempty_iff.mpr hne_i
          have hfin_i := hhalt (μ i) hmem_rec D₀ hD₀
          have hst_i : D₀.state = cs i := hV_st i D₀ ((hnotH i hiH).1.symm ▸ hD₀)
          rw [hst_i, (hnotH i hiH).2] at hfin_i; cases hfin_i
      · rcases hrr with ⟨d, hd⟩
        have hi_lt : (μ i).length < s := by
          by_contra hge
          have hi_eq : (μ i).length = s := le_antisymm (hlen_le i) (not_lt.mp hge)
          have hd_eq : d = s := by have := hd i hiH; rw [if_pos le_rfl] at this; omega
          have hrem0 : ∑ k ∈ Finset.univ \ H, (s - (μ k).length) = 0 := by
            refine Finset.sum_eq_zero fun k hk => ?_
            have hkH := (Finset.mem_sdiff.mp hk).2
            have hkl := hd k hkH
            have hkle := hlen_le k
            split_ifs at hkl <;> omega
          omega
        have hVi_eq : V i = M.branch x (μ i) := (hnotH i hiH).1
        have hnf_i : M.isFinal (cs i) = false := (hnotH i hiH).2
        have hnext_A : (ampCore M r).nextRecords x ρ_A =
            (M.nextRecords x (μ i)).image (liftAmpRec M r i cs H) := by
          rw [nextRecords_ampTensor hnf_i hV_ne hV_st hbr, hVi_eq]; rfl
        have hinj_rec : Set.InjOn (liftAmpRec M r i cs H) ((M.nextRecords x (μ i) : Finset _) : Set _) := by
          intro r₁ hr₁ r₂ hr₂ heq
          rcases Finset.mem_image.mp hr₁ with ⟨D₁, hD₁, rfl⟩
          rcases Finset.mem_image.mp hr₂ with ⟨D₂, hD₂, rfl⟩
          exact liftAmpRec_inj_on hnf_i (hV_st i D₁ (hVi_eq.symm ▸ hD₁)) (hV_st i D₂ (hVi_eq.symm ▸ hD₂)) heq
        have hbud_eq : budget = (budget - 1) + 1 := by omega
        have hbranch : ∀ r_i ∈ M.nextRecords x (μ i),
            (∀ w : List Bool,
              idealWeight M r x s w (Function.update μ i (μ i ++ [r_i])) ≤
                actualMass (ampCore M r) x (ρ_A ++ [liftAmpRec M r i cs H r_i]) (budget - 1) w) ∧
            (M.HaltsWithin x s →
              ∀ τ ∈ (ampCore M r).extSeqs x (ρ_A ++ [liftAmpRec M r i cs H r_i]) (budget - 1),
                ∀ C ∈ ((ampCore M r).branch x ((ρ_A ++ [liftAmpRec M r i cs H r_i]) ++ τ)).support,
                  (ampCore M r).isFinal C.state = true) := by
          intro r_i hr_i
          rcases Finset.mem_image.mp hr_i with ⟨D₀, hD₀, rfl⟩
          set rec_A := liftAmpRec M r i cs H D₀.record
          set q' := nextStateOfRecord M D₀.record
          set μ' := Function.update μ i (μ i ++ [D₀.record])
          set cs' := Function.update cs i q'
          set V' := Function.update V i (M.branch x (μ i ++ [D₀.record]))
          have hbr1 : (ampCore M r).branch x (ρ_A ++ [rec_A]) =
              ampTensor M r (ampAfter i cs H q') x V' := by
            rw [branch_append_singleton, hbr]
            have hstep := amp_step_proj_tensor i cs H hnf_i x V hV_st D₀.record ⟨D₀, hVi_eq.symm ▸ hD₀, rfl⟩
            simpa [rec_A, q', V', hVi_eq, branch_append_singleton] using hstep
          by_cases hVi'_0 : M.branch x (μ i ++ [D₀.record]) = 0
          · have hbr1_0 : (ampCore M r).branch x (ρ_A ++ [rec_A]) = 0 := by
              rw [hbr1]; unfold ampTensor
              have hpi : Fintype.piFinset (fun k => (V' k).support) = ∅ := by
                ext C; simp only [Fintype.mem_piFinset, Finset.notMem_empty, iff_false]
                intro hC; have hiC := hC i; simp [V', hVi'_0] at hiC
              rw [hpi, Finset.sum_empty]
            constructor
            · intro w
              have hid0 : idealWeight M r x s w μ' = 0 := by
                have h0i : M.sqNorm (M.branch x (μ' i)) = 0 := by simp [μ', hVi'_0, Machine.sqNorm]
                have hg0 : goodWeight M x s w (μ' i) = 0 :=
                  le_antisymm (le_trans (goodWeight_le_sqNorm hM.toGateSafe x s w (μ' i)) (le_of_eq h0i))
                    (actualMass_nonneg ..)
                have hb0 : badWeight M x s w (μ' i) = 0 := by unfold badWeight; rw [h0i, hg0, sub_self]
                unfold idealWeight
                refine Finset.sum_eq_zero fun S _ => ?_
                by_cases hiS : i ∈ S
                · rw [Finset.prod_eq_zero hiS hg0, zero_mul]
                · rw [Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiS⟩) hb0, mul_zero]
              rw [hid0]; exact actualMass_nonneg ..
            · intro _ τ _ C hC
              rw [branch_append, hbr1_0] at hC
              have hzero : ∀ l : List (ampCore M r).Record,
                  l.foldl (fun v rec' => (ampCore M r).step ((ampCore M r).proj rec' v)) 0 = 0 := by
                intro l; induction l with
                | nil => rfl
                | cons _ l ihl => simp only [List.foldl_cons, Machine.proj, Finsupp.filter_zero, map_zero]; exact ihl
              rw [hzero] at hC; simp at hC
          · have hV'_ne : ∀ k, V' k ≠ 0 := by
              intro k; by_cases hki : k = i
              · subst hki; simp [V', hVi'_0]
              · simp [V', hki, hV_ne k]
            have hV'_norm : ∀ k, M.sqNorm (V' k) = M.sqNorm (M.branch x (μ' k)) := by
              intro k; by_cases hki : k = i
              · subst hki; simp [V', μ']
              · simp [V', μ', hki, hV_norm k]
            have hV'_st : ∀ k, ∀ D ∈ (V' k).support, D.state = cs' k := by
              intro k D hD
              by_cases hki : k = i
              · subst hki; simp only [V', cs', Function.update_self] at hD ⊢
                rw [branch_append_singleton] at hD
                obtain ⟨E, hE, hDE⟩ := mem_support_step_exists _ hD
                rcases mem_support_proj hE with ⟨hEv, hEr⟩
                have hEs : E.state = cs k := hV_st k E (hVi_eq.symm ▸ hEv)
                have hst := stepBasis_state_eq (hEs.symm ▸ hnf_i) hDE
                rw [hEr] at hst; exact hst
              · simp only [V', cs', Function.update_of_ne hki] at hD ⊢
                exact hV_st k D hD
            have hlen'_le : ∀ k, (μ' k).length ≤ s := by
              intro k; by_cases hki : k = i
              · subst hki; simp [μ']; omega
              · simp [μ', hki, hlen_le k]
            by_cases hq'_nf : M.isFinal q' = false
            · have hafter : ampAfter i cs H q' = ampRun (nextPtr i H) cs' H := by
                unfold ampAfter; rw [if_pos hq'_nf]
              rw [hafter] at hbr1
              have hrem' : rem - 1 = ∑ k ∈ Finset.univ \ H, (s - (μ' k).length) := by
                have hi_sdiff : i ∈ Finset.univ \ H := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiH⟩
                have hsum1 := Finset.add_sum_erase (Finset.univ \ H) (fun k => s - (μ k).length) hi_sdiff
                have hsum2 := Finset.add_sum_erase (Finset.univ \ H) (fun k => s - (μ' k).length) hi_sdiff
                have hrest : ∑ k ∈ (Finset.univ \ H).erase i, (s - (μ' k).length) =
                    ∑ k ∈ (Finset.univ \ H).erase i, (s - (μ k).length) :=
                  Finset.sum_congr rfl fun k hk => by simp [μ', Finset.ne_of_mem_erase hk]
                have hi_len' : (μ' i).length = (μ i).length + 1 := by simp [μ']
                omega
              obtain ⟨d', _, _, hd'⟩ := (nextPtr_round_robin i hH_ne hd (r_i := D₀.record)).1 hiH
              refine ih (rem - 1) (by omega) (nextPtr i H) cs' H μ' u c_out (ρ_A ++ [rec_A]) V' (budget - 1)
                hrem' hH_ne (nextPtr_not_mem i hH_ne) hlen'_le ⟨d', hd'⟩ hV'_ne hV'_norm hV'_st
                (fun k hkH => by
                  by_cases hki : k = i
                  · subst hki; exact ⟨by simp [V', μ'], by simp [cs', hq'_nf]⟩
                  · simp [V', μ', cs', hki, hnotH k hkH])
                (fun k hkH => by
                  have hki : k ≠ i := fun h => hiH (h ▸ hkH)
                  simpa [V', μ', cs', hki] using hH_ok k hkH)
                hnomaj hbr1 (by omega)
            · have hq'_fin : M.isFinal q' = true := by
                cases h : M.isFinal q'
                · exact absurd h hq'_nf
                · rfl
              have hafter : ampAfter i cs H q' = ampNextCmp i cs' (insert i H) none 1 := by
                unfold ampAfter; rw [if_neg hq'_nf]
              rw [hafter] at hbr1
              obtain ⟨D_fin, hD_fin⟩ := Finsupp.support_nonempty_iff.mpr hVi'_0
              have hD_reach := hM.reach_ok x (μ i ++ [D₀.record]) D_fin hD_fin
              have hD_len : (μ i ++ [D₀.record]).length ≤ s := by simp; omega
              have hD_ok_s : OutTapeOK s (D_fin.cont M.outT) :=
                ⟨hD_reach.2.2.2.1.1, hD_reach.2.2.2.1.2.1, fun j hj => hD_reach.2.2.2.1.2.2 j (by omega)⟩
              have hD_out_props := outTapeOK_output_props D_fin hD_ok_s
              set u_i := D_fin.output
              set c_i := D_fin.cont M.outT
              set h_i : ℕ := (D_fin.head M.outT).toNat
              have hhi_eq : (h_i : ℤ) = D_fin.head M.outT := Int.toNat_of_nonneg hD_reach.2.2.2.2.1
              have hhi_le : h_i ≤ s := by
                have h1 : D_fin.head M.outT ≤ (μ i ++ [D₀.record]).length := hD_reach.2.2.2.2.2
                omega
              let u' := Function.update u i u_i
              let c_out' := Function.update c_out i c_i
              let H' := insert i H
              have hH'_u_len : ∀ k ∈ H', (u' k).length ≤ s := by
                intro k hk; rcases Finset.mem_insert.mp hk with rfl | hkH
                · simpa [u'] using hD_out_props.1
                · have hki : k ≠ i := fun h => hiH (h ▸ hkH)
                  simpa [u', hki] using (hH_ok k hkH).2.1
              have hH'_u_sh : ∀ k ∈ H', OutputShaped (u' k) (c_out' k) := by
                intro k hk; rcases Finset.mem_insert.mp hk with rfl | hkH
                · simpa [u', c_out'] using hD_out_props.2
                · have hki : k ≠ i := fun h => hiH (h ▸ hkH)
                  simpa [u', c_out', hki] using (hH_ok k hkH).2.2.1
              have hV'_out : ∀ k ∈ H', ∃ h_k : ℕ, h_k ≤ s ∧ ∀ D ∈ (V' k).support, D.cont M.outT = c_out' k ∧ D.head M.outT = h_k := by
                intro k hk; rcases Finset.mem_insert.mp hk with rfl | hkH
                · refine ⟨h_i, hhi_le, fun D hD => ?_⟩
                  simp only [V', Function.update_self] at hD
                  have hag := branch_classicalAgree hM.toGateSafe x (μ k ++ [D₀.record]) D hD D_fin hD_fin
                  exact ⟨by simp [c_out', c_i, hag.2.2 M.outT hM.out_kind], by rw [hhi_eq]; exact congr_fun hag.2.1 M.outT⟩
                · have hki : k ≠ i := fun h => hiH (h ▸ hkH)
                  simpa [V', c_out', hki] using (hH_ok k hkH).2.2.2.2
              have hH'_erase_gen : ∀ lo : Option (Fin r), lo = none →
                  ((H'.erase i).filter fun j => match lo with | none => True | some j₀ => j₀ < j) = H := by
                rintro _ rfl; ext k; simp [H', hiH]
              have hH'_erase := hH'_erase_gen none rfl
              have hH_card_lt : H.card < (r : ℕ) := by
                have hle : H.card ≤ r := by simpa using Finset.card_le_univ H
                have hne_c : H.card ≠ r := fun h => hH_ne (Finset.eq_univ_of_card H (by simpa using h))
                omega
              obtain ⟨ρ_cmp, V2, hlen_cmp, hdet_cmp, hbr_cmp, hV2_ne, hV2_norm, hV2_st, hV2_notH', hV2_out⟩ :=
                ampCore_routines.2.1 hM i cs' H' x s u' c_out' hH'_u_len hH'_u_sh none 1
                  (by rw [hH'_erase]; omega) (ρ_A ++ [rec_A]) V' hV'_ne hV'_st hbr1 (Finset.mem_insert_self i H) hV'_out
              rw [hH'_erase] at hlen_cmp hbr_cmp
              set cnt_end := 1 + (H.filter fun j => u' i = u' j).card
              have hcnt_end_eq : cnt_end = (H'.filter fun k => u' k = u_i).card := by
                dsimp only [cnt_end]
                have hfilt : (H'.filter fun k => u' k = u_i) = insert i (H.filter fun k => u' i = u' k) := by
                  ext k; simp only [H', Finset.mem_filter, Finset.mem_insert]
                  constructor
                  · rintro ⟨rfl | hkH, heq⟩
                    · exact Or.inl rfl
                    · exact Or.inr ⟨hkH, by simp [u', heq]⟩
                  · rintro (rfl | ⟨hkH, heq⟩)
                    · exact ⟨Or.inl rfl, by simp [u']⟩
                    · exact ⟨Or.inr hkH, by simpa [u'] using heq.symm⟩
                have hi_not : i ∉ H.filter (fun k => u' i = u' k) := fun h => hiH (Finset.mem_filter.mp h).1
                rw [hfilt, Finset.card_insert_of_notMem hi_not]; omega
              have hlen_cmp_bdd : ρ_cmp.length ≤ (r : ℕ) * (3 * s + 3) :=
                le_trans hlen_cmp (Nat.mul_le_mul_right _ (by omega))
              have hsdiff_card : (Finset.univ \ H).card = (Finset.univ \ H').card + 1 := by
                have h1 : Finset.univ \ H = insert i (Finset.univ \ H') := by
                  ext k; simp only [H', Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert]
                  by_cases hki : k = i
                  · subst hki; simp [hiH]
                  · simp [hki]
                rw [h1, Finset.card_insert_of_notMem (by simp [H'])]
              have hrem'_lt : ∑ k ∈ Finset.univ \ H', (s - (μ' k).length) < rem := by
                have hi_sdiff : i ∈ Finset.univ \ H := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiH⟩
                have heq_sd : Finset.univ \ H' = (Finset.univ \ H).erase i := by
                  ext k; simp [H', Finset.mem_sdiff, Finset.mem_erase]
                rw [heq_sd]
                have hsum1 := Finset.add_sum_erase (Finset.univ \ H) (fun k => s - (μ k).length) hi_sdiff
                have hrest : ∑ k ∈ (Finset.univ \ H).erase i, (s - (μ' k).length) =
                    ∑ k ∈ (Finset.univ \ H).erase i, (s - (μ k).length) :=
                  Finset.sum_congr rfl fun k hk => by simp [μ', Finset.ne_of_mem_erase hk]
                rw [hrest]; omega
              have hbud_rem : (∑ k ∈ Finset.univ \ H', (s - (μ' k).length)) +
                  (Finset.univ \ H').card * (r : ℕ) * (3 * s + 3) + (2 * s + 2) ≤ (budget - 1) - ρ_cmp.length := by
                have hmul : (Finset.univ \ H).card * (r : ℕ) * (3 * s + 3) =
                    (Finset.univ \ H').card * (r : ℕ) * (3 * s + 3) + (r : ℕ) * (3 * s + 3) := by
                  rw [hsdiff_card]; ring
                omega
              have hcmp_le_bud : ρ_cmp.length ≤ budget - 1 := by
                have hmul : (Finset.univ \ H).card * (r : ℕ) * (3 * s + 3) =
                    (Finset.univ \ H').card * (r : ℕ) * (3 * s + 3) + (r : ℕ) * (3 * s + 3) := by
                  rw [hsdiff_card]; ring
                omega
              have hH'_ok : ∀ k ∈ H', M.isFinal (cs' k) = true ∧ (u' k).length ≤ s ∧ OutputShaped (u' k) (c_out' k) ∧
                  (∀ D ∈ (M.branch x (μ' k)).support, M.isFinal D.state = true ∧ D.output = u' k) ∧
                  (∃ h_k : ℕ, h_k ≤ s ∧ ∀ D ∈ (V2 k).support, D.cont M.outT = c_out' k ∧ D.head M.outT = h_k) := by
                intro k hk
                refine ⟨?_, hH'_u_len k hk, hH'_u_sh k hk, ?_, hV2_out k hk⟩
                · rcases Finset.mem_insert.mp hk with rfl | hkH
                  · simpa [cs'] using hq'_fin
                  · have hki : k ≠ i := fun h => hiH (h ▸ hkH)
                    simpa [cs', hki] using (hH_ok k hkH).1
                · intro D hD
                  rcases Finset.mem_insert.mp hk with rfl | hkH
                  · simp only [μ', u', Function.update_self] at hD ⊢
                    have hag := branch_classicalAgree hM.toGateSafe x (μ k ++ [D₀.record]) D hD D_fin hD_fin
                    have hDf_st : D_fin.state = q' := by
                      have h := hV'_st k D_fin (by simp [V', hD_fin]); simpa [cs'] using h
                    exact ⟨by rw [hag.1, hDf_st, hq'_fin], config_output_eq_of_cont_eq (hag.2.2 M.outT hM.out_kind)⟩
                  · have hki : k ≠ i := fun h => hiH (h ▸ hkH)
                    simpa [μ', u', hki] using (hH_ok k hkH).2.2.2.1 D (by simpa [μ', hki] using hD)
              have hbr_cmp' : (ampCore M r).branch x ((ρ_A ++ [rec_A]) ++ ρ_cmp) =
                  ampTensor M r (ampDecide i cs' H' cnt_end : (ampCore M r).Q) x V2 := hbr_cmp
              by_cases hmaj : (r : ℕ) < 2 * cnt_end
              · let q_copy : (ampCore M r).Q := ampCopy i false
                have hdec : (ampDecide i cs' H' cnt_end : (ampCore M r).Q) = q_copy := by
                  change ampDecide i cs' H' cnt_end = ampCopy i false
                  unfold ampDecide; rw [if_pos hmaj]
                rw [hdec] at hbr_cmp'
                have hbr_cmp_ne : (ampCore M r).branch x ((ρ_A ++ [rec_A]) ++ ρ_cmp) ≠ 0 := by
                  rw [← sqNorm_ne_zero_iff, hbr_cmp', sqNorm_ampTensor hV2_st]
                  exact Finset.prod_ne_zero_iff.mpr fun k _ => by
                    rw [sqNorm_ne_zero_iff]; exact hV2_ne k
                rcases hV2_out i (Finset.mem_insert_self i H) with ⟨h_i2, hhi2_le, hVi2⟩
                obtain ⟨ρ_cp, hlen_cp, hdet_cp, hnorm_cp, hne_cp, hfin_cp⟩ :=
                  ampCore_routines.2.2 hM hA i x s ((ρ_A ++ [rec_A]) ++ ρ_cmp) u_i c_i h_i2
                    hD_out_props.1 hD_out_props.2 hhi2_le hbr_cmp_ne (fun C hC => by
                      rw [hbr_cmp', mem_support_ampTensor_iff hV2_st] at hC
                      rcases hC with ⟨D, hD, rfl⟩
                      rcases hVi2 (D i) (hD i) with ⟨hc, hh⟩
                      have hc' : (D i).cont M.outT = c_i := by simpa [c_out'] using hc
                      exact ⟨rfl, hc', hh, rfl, rfl⟩)
                constructor
                · intro w
                  rw [actualMass_det_run hcmp_le_bud hdet_cmp w,
                      actualMass_det_run (by omega) hdet_cp w,
                      actualMass_of_final x _ _ w hne_cp rfl (fun C hC => (hfin_cp C hC).1)]
                  by_cases hw : u_i = w
                  · subst hw
                    rw [if_pos (fun C hC => (hfin_cp C hC).2), hnorm_cp, hbr_cmp', sqNorm_ampTensor hV2_st]
                    have hprod_eq : (∏ k : Fin r, M.sqNorm (V2 k)) = ∏ k : Fin r, M.sqNorm (M.branch x (μ' k)) :=
                      Finset.prod_congr rfl fun k _ => (hV2_norm k).trans (hV'_norm k)
                    rw [hprod_eq]
                    refine le_of_eq (idealWeight_of_majority_good M r x s u_i μ' (H'.filter fun k => u' k = u_i)
                      (hcnt_end_eq ▸ hmaj) ?_)
                    intro k hk
                    rcases Finset.mem_filter.mp hk with ⟨hkH', huk⟩
                    have hne_k : M.branch x (μ' k) ≠ 0 := by
                      rw [← sqNorm_ne_zero_iff, ← hV'_norm k, sqNorm_ne_zero_iff]; exact hV'_ne k
                    obtain ⟨D₁, hD₁⟩ := Finsupp.support_nonempty_iff.mpr hne_k
                    have hbr_k := (hH'_ok k hkH').2.2.2.1
                    have hst_all : ∀ D ∈ (M.branch x (μ' k)).support, D.state = D₁.state := fun D hD =>
                      (branch_classicalAgree hM.toGateSafe x (μ' k) D hD D₁ hD₁).1
                    unfold badWeight goodWeight
                    rw [actualMass_of_final x (μ' k) (s - (μ' k).length) u_i hne_k (hbr_k D₁ hD₁).1 hst_all,
                        if_pos (fun D hD => (hbr_k D hD).2.trans huk), sub_self]
                  · rw [if_neg (fun hall => by
                      obtain ⟨C, hC⟩ := Finsupp.support_nonempty_iff.mpr hne_cp
                      exact hw ((hfin_cp C hC).2.symm.trans (hall C hC)))]
                    have hid0 : idealWeight M r x s w μ' = 0 := by
                      set K := H'.filter fun k => u' k = u_i
                      have hK_gt : (r : ℕ) < 2 * K.card := hcnt_end_eq ▸ hmaj
                      refine idealWeight_eq_zero_of_good_le M r x s w μ' (Finset.univ \ K) ?_ ?_
                      · rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; omega
                      · intro k hk
                        have hkK : k ∈ K := by
                          by_contra hnot; exact hk (Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hnot⟩)
                        rcases Finset.mem_filter.mp hkK with ⟨hkH', huk⟩
                        have hne_k : M.branch x (μ' k) ≠ 0 := by
                          rw [← sqNorm_ne_zero_iff, ← hV'_norm k, sqNorm_ne_zero_iff]; exact hV'_ne k
                        obtain ⟨D₁, hD₁⟩ := Finsupp.support_nonempty_iff.mpr hne_k
                        have hbr_k := (hH'_ok k hkH').2.2.2.1
                        have hst_all : ∀ D ∈ (M.branch x (μ' k)).support, D.state = D₁.state := fun D hD =>
                          (branch_classicalAgree hM.toGateSafe x (μ' k) D hD D₁ hD₁).1
                        unfold goodWeight
                        rw [actualMass_of_final x (μ' k) (s - (μ' k).length) w hne_k (hbr_k D₁ hD₁).1 hst_all, if_neg]
                        intro hall; exact hw (huk.symm.trans ((hbr_k D₁ hD₁).2.symm.trans (hall D₁ hD₁)))
                    rw [hid0]
                · intro _
                  refine haltsAfter_det_run hcmp_le_bud hdet_cmp ?_
                  refine haltsAfter_det_run (by omega) hdet_cp ?_
                  exact haltsAfter_of_final x _ _ hne_cp rfl (fun C hC => (hfin_cp C hC).1)
              · have hnomaj' : ∀ w' : List Bool, 2 * (H'.filter fun k => u' k = w').card ≤ (r : ℕ) := by
                  intro w'
                  by_cases hw' : w' = u_i
                  · subst hw'; rw [← hcnt_end_eq]; omega
                  · have hfeq : (H'.filter fun k => u' k = w') = H.filter fun k => u k = w' := by
                      ext k; simp only [H', Finset.mem_filter, Finset.mem_insert]
                      constructor
                      · rintro ⟨rfl | hkH, heq⟩
                        · simp [u'] at heq; exact absurd heq.symm hw'
                        · have hki : k ≠ i := fun h => hiH (h ▸ hkH)
                          exact ⟨hkH, by simpa [u', hki] using heq⟩
                      · rintro ⟨hkH, heq⟩
                        have hki : k ≠ i := fun h => hiH (h ▸ hkH)
                        exact ⟨Or.inr hkH, by simpa [u', hki] using heq⟩
                    rw [hfeq]; exact hnomaj w'
                by_cases hH'_univ : H' = Finset.univ
                · let q_fin : (ampCore M r).Q := ampFin
                  have hdec : (ampDecide i cs' H' cnt_end : (ampCore M r).Q) = q_fin := by
                    change ampDecide i cs' H' cnt_end = ampFin
                    unfold ampDecide; rw [if_neg hmaj, if_pos hH'_univ]
                  rw [hdec] at hbr_cmp'
                  have hbr_cmp_ne : (ampCore M r).branch x ((ρ_A ++ [rec_A]) ++ ρ_cmp) ≠ 0 := by
                    rw [← sqNorm_ne_zero_iff, hbr_cmp', sqNorm_ampTensor hV2_st]
                    exact Finset.prod_ne_zero_iff.mpr fun k _ => by
                      rw [sqNorm_ne_zero_iff]; exact hV2_ne k
                  constructor
                  · intro w
                    have hid0 : idealWeight M r x s w μ' = 0 := by
                      refine idealWeight_eq_zero_of_good_le M r x s w μ' (H'.filter fun k => u' k = w) (hnomaj' w) ?_
                      intro k hk
                      have hkH' : k ∈ H' := by rw [hH'_univ]; exact Finset.mem_univ k
                      have hne_w : u' k ≠ w := fun h => hk (Finset.mem_filter.mpr ⟨hkH', h⟩)
                      have hne_k : M.branch x (μ' k) ≠ 0 := by
                        rw [← sqNorm_ne_zero_iff, ← hV'_norm k, sqNorm_ne_zero_iff]; exact hV'_ne k
                      obtain ⟨D₁, hD₁⟩ := Finsupp.support_nonempty_iff.mpr hne_k
                      have hbr_k := (hH'_ok k hkH').2.2.2.1
                      have hst_all : ∀ D ∈ (M.branch x (μ' k)).support, D.state = D₁.state := fun D hD =>
                        (branch_classicalAgree hM.toGateSafe x (μ' k) D hD D₁ hD₁).1
                      unfold goodWeight
                      rw [actualMass_of_final x (μ' k) (s - (μ' k).length) w hne_k (hbr_k D₁ hD₁).1 hst_all, if_neg]
                      intro hall; exact hne_w ((hbr_k D₁ hD₁).2.symm.trans (hall D₁ hD₁))
                    rw [hid0]; exact actualMass_nonneg ..
                  · intro _
                    refine haltsAfter_det_run hcmp_le_bud hdet_cmp ?_
                    refine haltsAfter_of_final x _ _ hbr_cmp_ne (q := q_fin) rfl (fun C hC => ?_)
                    rw [hbr_cmp', mem_support_ampTensor_iff hV2_st] at hC
                    rcases hC with ⟨_, _, rfl⟩; rfl
                · let q_next : (ampCore M r).Q := ampRun (nextPtr i H') cs' H'
                  have hdec : (ampDecide i cs' H' cnt_end : (ampCore M r).Q) = q_next := by
                    change ampDecide i cs' H' cnt_end = ampRun (nextPtr i H') cs' H'
                    unfold ampDecide; rw [if_neg hmaj, if_neg hH'_univ]
                  rw [hdec] at hbr_cmp'
                  obtain ⟨d', _, _, hd'⟩ := (nextPtr_round_robin i hH_ne hd (r_i := D₀.record)).2 hH'_univ
                  have hih := ih (∑ k ∈ Finset.univ \ H', (s - (μ' k).length)) hrem'_lt
                    (nextPtr i H') cs' H' μ' u' c_out' ((ρ_A ++ [rec_A]) ++ ρ_cmp) V2 ((budget - 1) - ρ_cmp.length)
                    rfl hH'_univ (nextPtr_not_mem i hH'_univ) hlen'_le ⟨d', hd'⟩
                    hV2_ne (fun k => (hV2_norm k).trans (hV'_norm k)) hV2_st
                    (fun k hkH' => by
                      have hki : k ≠ i := fun h => hkH' (h ▸ Finset.mem_insert_self i H)
                      have hkH : k ∉ H := fun h => hkH' (Finset.mem_insert_of_mem h)
                      rw [hV2_notH' k hkH']
                      exact ⟨by simpa [V', μ', hki] using (hnotH k hkH).1, by simpa [cs', hki] using (hnotH k hkH).2⟩)
                    hH'_ok hnomaj' hbr_cmp' hbud_rem
                  exact ⟨fun w => by rw [actualMass_det_run hcmp_le_bud hdet_cmp w]; exact hih.1 w,
                    fun hhalt => haltsAfter_det_run hcmp_le_bud hdet_cmp (hih.2 hhalt)⟩
        constructor
        · intro w
          rw [idealWeight_step hM.toGateSafe r x s w μ i hi_lt, hbud_eq, actualMass_succ_left,
              hnext_A, Finset.sum_image (fun a ha b hb h => hinj_rec ha hb h)]
          exact Finset.sum_le_sum fun r_i hr_i => (hbranch r_i hr_i).1 w
        · intro hhalt τ hτ C hC
          rw [hbud_eq, extSeqs_succ_left, hnext_A] at hτ
          simp only [Finset.mem_biUnion, Finset.mem_image] at hτ
          rcases hτ with ⟨rec_A, ⟨r_i, hr_i, rfl⟩, τ', hτ', rfl⟩
          exact (hbranch r_i hr_i).2 hhalt τ' hτ' C (by simpa [List.append_assoc] using hC)

lemma initConfig_output_nil (hM : RunSafe M) (x : List Bool) :
    (M.initConfig x).output = [] := by
  apply config_output_of_stringTape
  funext z
  dsimp only [Machine.initConfig]
  have hne : M.outT ≠ M.inT := hM.io_ne.symm
  have hbl : M.blankOf M.outT = Sym.blank := by simp [Machine.blankOf, hM.out_kind]
  simp only [hne, false_and, ↓reduceIte, hbl, stringTape, List.length_nil]
  split_ifs with h0 h1
  · rfl
  · omega
  · rfl

lemma ampMachine_lemma_3_10_core (hM : RunSafe M) (x : List Bool) (t : ℝ) (ht : 1 ≤ t) (r : ℕ+) :
    let T : ℝ := (10 : ℝ) * (r : ℝ) ^ 2 * (t + x.length + 1)
    (∀ w : List Bool,
        ∑ k ∈ (Finset.range ((r : ℕ) + 1)).filter (fun k => (r : ℕ) < 2 * k),
            ((r : ℕ).choose k : ℝ) * (M.outputProbR x t w) ^ k * (1 - M.outputProbR x t w) ^ ((r : ℕ) - k) ≤
          (ampMachine M r).outputProbR x T w) ∧
      (M.HaltsWithin x ⌊t⌋₊ → (ampMachine M r).HaltsWithin x ⌊T⌋₊) := by
  dsimp only
  set T : ℝ := (10 : ℝ) * (r : ℝ) ^ 2 * (t + x.length + 1)
  set s : ℕ := ⌊t⌋₊
  set S : ℕ := ⌊T⌋₊
  have hs : 1 ≤ s := Nat.le_floor (by simpa using ht)
  have hr1 : 1 ≤ (r : ℕ) := r.pos
  have hT_ge : ((10 * (r : ℕ) ^ 2 * (s + x.length + 1) : ℕ) : ℝ) ≤ T := by
    have hs_le : (s : ℝ) ≤ t := Nat.floor_le (by linarith)
    have hr_pos : (0 : ℝ) ≤ (r : ℝ) ^ 2 := sq_nonneg _
    push_cast
    nlinarith
  have hS_ge : 10 * (r : ℕ) ^ 2 * (s + x.length + 1) ≤ S := Nat.le_floor hT_ge
  have hS_pos : 1 ≤ S := by
    have : 1 ≤ (r : ℕ) ^ 2 := by nlinarith
    nlinarith
  have hprobM : ∀ w, M.outputProbR x t w = M.outputProb x s w := fun _ => rfl
  have hprobA : ∀ w, (ampMachine M r).outputProbR x T w = (ampMachine M r).outputProb x S w := fun _ => rfl
  by_cases hfin_init : M.isFinal M.init = true
  · -- Case A: M starts in a final state; ampMachine M r = haltMachine
    have hamp_eq : ampMachine M r = haltMachine := by unfold ampMachine; rw [if_pos hfin_init]
    have hhalt_rs : RunSafe haltMachine := ampMachine_runSafe.2.2.1
    have hM_prob : ∀ w, M.outputProb x s w = if w = [] then 1 else 0 := by
      intro w
      rw [outputProb_eq_actualMass hM.toGateSafe hM.out_kind x hs w]
      have hne0 : M.branch x [] ≠ 0 := by simp [Machine.branch]
      have hst0 : ∀ C ∈ (M.branch x []).support, C.state = M.init := fun C hC => by
        simp [Machine.branch] at hC; rw [hC]; rfl
      rw [actualMass_of_final x [] s w hne0 hfin_init hst0]
      have hsq1 : M.sqNorm (M.branch x []) = 1 := by simp [Machine.branch, Machine.sqNorm]
      have hout_iff : (∀ C ∈ (M.branch x []).support, C.output = w) ↔ w = [] := by
        constructor
        · intro h
          have hmem : M.initConfig x ∈ (M.branch x []).support := by simp [Machine.branch]
          exact ((initConfig_output_nil hM x).symm.trans (h _ hmem)).symm
        · rintro rfl C hC
          simp [Machine.branch] at hC; rw [hC]; exact initConfig_output_nil hM x
      rw [hsq1]; by_cases hw : w = []
      · rw [if_pos (hout_iff.mpr hw), if_pos hw]
      · rw [if_neg (mt hout_iff.mp hw), if_neg hw]
    have hH_prob : ∀ w, haltMachine.outputProb x S w = if w = [] then 1 else 0 := by
      intro w
      rw [outputProb_eq_actualMass hhalt_rs.toGateSafe hhalt_rs.out_kind x hS_pos w]
      have hne0 : haltMachine.branch x [] ≠ 0 := by simp [Machine.branch]
      have hst0 : ∀ C ∈ (haltMachine.branch x []).support, C.state = haltMachine.init := fun C hC => by
        simp [Machine.branch] at hC; rw [hC]; rfl
      rw [actualMass_of_final x [] S w hne0 rfl hst0]
      have hsq1 : haltMachine.sqNorm (haltMachine.branch x []) = 1 := by simp [Machine.branch, Machine.sqNorm]
      have hout_iff : (∀ C ∈ (haltMachine.branch x []).support, C.output = w) ↔ w = [] := by
        constructor
        · intro h
          have hmem : haltMachine.initConfig x ∈ (haltMachine.branch x []).support := by simp [Machine.branch]
          exact ((initConfig_output_nil hhalt_rs x).symm.trans (h _ hmem)).symm
        · rintro rfl C hC
          simp [Machine.branch] at hC; rw [hC]; exact initConfig_output_nil hhalt_rs x
      rw [hsq1]; by_cases hw : w = []
      · rw [if_pos (hout_iff.mpr hw), if_pos hw]
      · rw [if_neg (mt hout_iff.mp hw), if_neg hw]
    constructor
    · intro w
      rw [hprobM, hprobA, hamp_eq, hH_prob w, ← idealWeight_init hM.toGateSafe hM.out_kind r x hs w]
      by_cases hw : w = []
      · rw [if_pos hw]
        unfold idealWeight
        calc ∑ S ∈ (Finset.univ : Finset (Finset (Fin r))).filter (fun S => (r : ℕ) < 2 * S.card),
              (∏ j ∈ S, goodWeight M x s w []) * (∏ j ∈ Finset.univ \ S, badWeight M x s w [])
            ≤ ∑ S ∈ (Finset.univ : Finset (Fin r)).powerset,
                (∏ j ∈ S, goodWeight M x s w []) * (∏ j ∈ Finset.univ \ S, badWeight M x s w []) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun _ _ => Finset.mem_powerset.mpr (Finset.subset_univ _)) ?_
              intro S _ _
              exact mul_nonneg (Finset.prod_nonneg fun _ _ => actualMass_nonneg ..)
                (Finset.prod_nonneg fun _ _ => badWeight_nonneg hM.toGateSafe ..)
          _ = ∏ j ∈ (Finset.univ : Finset (Fin r)), (goodWeight M x s w [] + badWeight M x s w []) :=
              (Finset.prod_add (fun _ => goodWeight M x s w []) (fun _ => badWeight M x s w []) Finset.univ).symm
          _ = 1 := by
              have h1 : ∀ j : Fin r, goodWeight M x s w [] + badWeight M x s w [] = 1 := fun _ => by
                rw [goodWeight_add_badWeight]; simp [Machine.branch, Machine.sqNorm]
              rw [Finset.prod_congr rfl fun j _ => h1 j, Finset.prod_const_one]
      · rw [if_neg hw, idealWeight_init hM.toGateSafe hM.out_kind r x hs w, hM_prob w, if_neg hw]
        refine le_of_eq (Finset.sum_eq_zero fun k hk => ?_)
        have hkpos : k ≠ 0 := by have := (Finset.mem_filter.mp hk).2; omega
        simp [zero_pow hkpos]
    · intro _
      rw [hamp_eq]
      intro ρ hρ C hC
      have hne0 : haltMachine.branch x [] ≠ 0 := by simp [Machine.branch]
      have hst0 : ∀ D ∈ (haltMachine.branch x []).support, D.state = haltMachine.init := fun D hD => by
        simp [Machine.branch] at hD; rw [hD]; rfl
      exact haltsAfter_of_final x [] S hne0 rfl hst0 ρ hρ C hC
  · -- Case B: M starts in a non-final state; ampMachine M r = ampCore M r
    have hnf_init : M.isFinal M.init = false := by
      cases h : M.isFinal M.init
      · rfl
      · exact absurd h hfin_init
    have hamp_eq : ampMachine M r = ampCore M r := by unfold ampMachine; rw [if_neg hfin_init]
    have hA_rs : RunSafe (ampCore M r) := by
      have h := ampMachine_runSafe.2.2.2 r hM; rw [hamp_eq] at h; exact h
    obtain ⟨ρ_load, hlen_load, hdet_load, hbr_load⟩ := ampCore_routines.1 (r := r) hM x
    have hbud_total :
        2 * x.length + 3 + ((r : ℕ) * s + (r : ℕ) * (r : ℕ) * (3 * s + 3) + (2 * s + 2)) ≤ S := by
      have h1 : 2 * x.length + 3 + ((r : ℕ) * s + (r : ℕ) * (r : ℕ) * (3 * s + 3) + (2 * s + 2)) ≤
          10 * (r : ℕ) ^ 2 * (s + x.length + 1) := by
        zify
        have hr1' : (1 : ℤ) ≤ (r : ℕ) := by exact_mod_cast hr1
        have hs0 : (0 : ℤ) ≤ s := Nat.cast_nonneg s
        have hx0 : (0 : ℤ) ≤ x.length := Nat.cast_nonneg x.length
        nlinarith [sq_nonneg ((r : ℕ) : ℤ), mul_nonneg (sub_nonneg.mpr hr1') hs0,
          mul_nonneg (sub_nonneg.mpr hr1') hx0, mul_nonneg (show (0 : ℤ) ≤ ((r : ℕ) : ℤ) ^ 2 - 1 by nlinarith) hs0,
          mul_nonneg (show (0 : ℤ) ≤ ((r : ℕ) : ℤ) ^ 2 - 1 by nlinarith) hx0]
      exact le_trans h1 hS_ge
    have hrr_init := amp_round_robin_ind hM hA_rs.toGateSafe x s hs
      ((r : ℕ) * s) ⟨0, r.pos⟩ (fun _ => M.init) ∅ (fun _ => []) (fun _ => []) (fun _ => ampBlankTape)
      ρ_load (fun _ => M.branch x []) (S - ρ_load.length)
      (by simp [Fintype.card_fin])
      (by intro h; have : (⟨0, r.pos⟩ : Fin r) ∈ (∅ : Finset (Fin r)) := h ▸ Finset.mem_univ _; simp at this)
      (Finset.notMem_empty _)
      (fun _ => Nat.zero_le s)
      ⟨0, fun k _ => by simp [Fin.zero_le k]⟩
      (fun _ => by simp [Machine.branch])
      (fun _ => rfl)
      (fun _ D hD => by simp [Machine.branch] at hD; rw [hD]; rfl)
      (fun _ _ => ⟨rfl, hnf_init⟩)
      (fun _ hk => absurd hk (Finset.notMem_empty _))
      (fun _ => by simp)
      hbr_load
      (by simp only [Finset.sdiff_empty, Finset.card_univ, Fintype.card_fin]; omega)
    constructor
    · intro w
      rw [hprobM, hprobA, hamp_eq,
          outputProb_eq_actualMass hA_rs.toGateSafe hA_rs.out_kind x hS_pos w,
          ← idealWeight_init hM.toGateSafe hM.out_kind r x hs w]
      have hdet' : ∀ j (hj : j < ρ_load.length), (ampCore M r).branch x ([] ++ ρ_load.take j) ≠ 0 ∧
          ∀ C ∈ ((ampCore M r).branch x ([] ++ ρ_load.take j)).support, C.record = ρ_load[j] := by
        simpa using hdet_load
      rw [actualMass_det_run (by omega) hdet' w]
      simpa using hrr_init.1 w
    · intro hhalt
      rw [hamp_eq]
      have hdet' : ∀ j (hj : j < ρ_load.length), (ampCore M r).branch x ([] ++ ρ_load.take j) ≠ 0 ∧
          ∀ C ∈ ((ampCore M r).branch x ([] ++ ρ_load.take j)).support, C.record = ρ_load[j] := by
        simpa using hdet_load
      intro ρ hρ C hC
      exact haltsAfter_det_run (by omega) hdet' (by simpa using hrr_init.2 hhalt) ρ hρ C hC

end MainAmp

end QuantumKtSoI_Lemma310_Aux

theorem solution :
    ∃ c₁ : ℝ, 1 ≤ c₁ ∧ ∀ G : GlueRoutines, G.Admissible →
      ∀ (e : Desc) (x : List Bool) (t : ℝ), 1 ≤ t →
      ∀ r : ℕ+,
        let T : ℝ := c₁ * (r : ℝ) ^ 2 * (t + x.length + 1)
        (∀ w : List Bool,
            ∑ k ∈ (Finset.range ((r : ℕ) + 1)).filter (fun k => (r : ℕ) < 2 * k),
                ((r : ℕ).choose k : ℝ) * (e.probR G x t w) ^ k * (1 - e.probR G x t w) ^ ((r : ℕ) - k) ≤
              (Desc.amp r e).probR G x T w) ∧
          ((e.machine G).HaltsWithin x ⌊t⌋₊ → ((Desc.amp r e).machine G).HaltsWithin x ⌊T⌋₊) :=
  ⟨10, by norm_num, fun G hG e x t ht r =>
    QuantumKtSoI_Lemma310_Aux.ampMachine_lemma_3_10_core (desc_runSafe G hG e) x t ht r⟩
