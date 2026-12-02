-- Prove2me | solution 1 for IntMul.Kappa.R8.Bit.Oppbank.net0O_net_mom
-- status  : ACCEPTED   (disprove)
-- author  : @furkandotpy
-- created : 2026-12-01T20:19:28.285627+00:00
-- url     : https://prove2.me/submissions/979e5135-3506-4272-8f84-5a0933f4abe4

import Definitions.hex_ef.hex_f2.Def_IntMul_KappaFramework
import Definitions.hex_25.hex_41.Def_IntMul_Kappa_R6_Defs4
import Definitions.hex_b6.hex_52.Def_IntMul_Kappa_R8_Data_BitOppbankOneRun
import Definitions.hex_3b.hex_1a.Def_IntMul_Kappa_R8_Data_BitOppbankOneRunMom
import Definitions.hex_cb.hex_4b.Def_IntMul_Kappa_R8_Data_BitOppbankHist
import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-!
# Disproof of `IntMul.Kappa.R8.Bit.Oppbank.net0O_net_mom`

The statement `∀ τ : ℝ, (net0O.edges.map (EM τ)).sum = histMoment oppbankHist 529 τ` is FALSE.

By `OneRunMom.hist_mom_net0O`, its left side equals `histMoment net0O.hist 529 τ`, so it would give
`∀ τ, histMoment net0O.hist 529 τ = histMoment oppbankHist 529 τ`, which is refuted below.

`net0O = NB.net (toNB ch0O)`. Every edge of its program is either `dfltE` (no runs) or
`pickE (PE q (oneRun r))` with `r ∈ {rkC o c, 22, 484, 1}`, and `oneRun r` runs have widths
`r` and `1`. Since `rkC o c = |dimCF o - dimCF c|` and `dimCF` is `0`, `22`, `23` or a 5-bit
field, `rkC o c ≤ 31`. So EVERY child width of `net0O` is at most `484`. This holds for every
chunk list, so the kernel-opaque `chunkDec` never needs to be evaluated.

But `oppbankHist` has `6233920` children of width `528`. If the moments agreed for all real `τ`,
the integer power sums `powSum h q = ∑ n_w w^q` would agree for every `q : ℕ`
(`histMoment h 529 q = powSum h q / 529^q`). With all widths `≤ 484` we get
`powSum net0O.hist 60 ≤ 484^60 · powSum net0O.hist 0`, while `oppbankHist` violates this
inequality (`decide`).
-/

open IntMul.Kappa
open IntMul.Kappa.R6.Bit
open IntMul.Kappa.R8.Bit.Oppbank.OneRunNet

namespace MmO

open IntMul.Kappa.R8.Bit.Oppbank (v W Tmp wEnt wAuxEnd)
open IntMul.Kappa.R8.Bit.Oppbank.NB (Wr prog chunkProg chunkInstrs blk1 blk2 entI corrI
  entE xorG)

/-- Every run of the edge has width at most `484`. -/
def OKEdge (e : Edge 529) : Prop := ∀ ρ ∈ e.runs, ρ.2.2 ≤ 484

theorem OKEdge_dfltE : OKEdge (dfltE : Edge 529) := by
  intro ρ h
  simp [dfltE] at h

theorem oneRun_widths {r : ℕ} (hr : r ≤ 484) {rs : List (ℕ × ℕ × ℕ)} (h : oneRun r rs) :
    ∀ ρ ∈ rs, ρ.2.2 ≤ 484 := by
  obtain ⟨rs', hrs, h1, _⟩ := h
  intro ρ hρ
  rw [hrs] at hρ
  rcases List.mem_cons.1 hρ with rfl | hρ
  · exact hr
  · rw [h1 ρ hρ]
    omega

theorem OKEdge_pickE {R : List (ℕ × ℕ × ℕ) → Prop}
    (q : Matrix (Fin 529) (Fin 529) ℚ)
    (hR : ∀ e : Edge 529, R e.runs → ∀ ρ ∈ e.runs, ρ.2.2 ≤ 484) :
    OKEdge (pickE (PE q R)) := by
  unfold pickE
  by_cases h : ∃ e, PE q R e
  · rw [dif_pos h]
    exact hR _ (Classical.choose_spec h).2
  · rw [dif_neg h]
    exact OKEdge_dfltE

/-! ## `rkC` is a difference of two 5-bit (or constant) dimensions -/

theorem fieldOf5_le (X i : ℕ) : IntMul.Kappa.R8.Bit.Oppbank.Pnd.fieldOf X 5 i ≤ 31 := by
  have h : IntMul.Kappa.R8.Bit.Oppbank.Pnd.fieldOf X 5 i ≤
      Nat.sub (Nat.shiftLeft 1 5) 1 := Nat.and_le_right
  exact le_trans h (by decide)

theorem dimCF_le (c : ℕ) : IntMul.Kappa.R8.Bit.Oppbank.Pnd.dimCF c ≤ 31 := by
  unfold IntMul.Kappa.R8.Bit.Oppbank.Pnd.dimCF
  split_ifs
  · omega
  · omega
  · omega
  · exact fieldOf5_le _ _

theorem rkC_le (a b : ℕ) : IntMul.Kappa.R8.Bit.Oppbank.Pnd.rkC a b ≤ 484 := by
  have ha := dimCF_le a
  have hb := dimCF_le b
  unfold IntMul.Kappa.R8.Bit.Oppbank.Pnd.rkC
  dsimp only
  split_ifs <;> omega

/-! ## Every edge family of `ch0O` -/

theorem OKEdge_e1 (b o c : ℕ) : OKEdge (ch0O.e1 b o c) := by
  dsimp only [ch0O]
  split_ifs
  · exact OKEdge_pickE _ fun e he => oneRun_widths (rkC_le o c) he
  · exact OKEdge_dfltE

theorem OKEdge_e2 (a o c : ℕ) : OKEdge (ch0O.e2 a o c) := by
  dsimp only [ch0O]
  split_ifs
  · exact OKEdge_pickE _ fun e he => oneRun_widths (rkC_le o c) he
  · exact OKEdge_dfltE

theorem OKEdge_ex (b : ℕ) : OKEdge (ch0O.ex b) := by
  dsimp only [ch0O]
  split_ifs
  · exact OKEdge_pickE _ fun e he => oneRun_widths (by norm_num) he
  · exact OKEdge_dfltE

theorem OKEdge_en (a t : ℕ) : OKEdge (ch0O.en a t) := by
  dsimp only [ch0O]
  split_ifs
  · exact OKEdge_pickE _ fun e he => oneRun_widths (le_refl 484) he
  · exact OKEdge_dfltE

theorem OKEdge_ei (a : ℕ) : OKEdge (ch0O.ei a) := by
  dsimp only [ch0O]
  split_ifs
  · exact OKEdge_pickE _ fun e he => oneRun_widths (by norm_num) he
  · exact OKEdge_dfltE

theorem OKEdge_ec (a s : ℕ) : OKEdge (ch0O.ec a s) := by
  dsimp only [ch0O]
  split_ifs
  · exact OKEdge_pickE _ fun e he => oneRun_widths (by norm_num) he
  · exact OKEdge_dfltE

theorem OKEdge_toNB_e1 (b o c : ℕ) : OKEdge ((toNB ch0O).e1 b o c) := OKEdge_e1 b o c
theorem OKEdge_toNB_e2 (a o c : ℕ) : OKEdge ((toNB ch0O).e2 a o c) := OKEdge_e2 a o c
theorem OKEdge_toNB_ex (b : ℕ) : OKEdge ((toNB ch0O).ex b) := OKEdge_ex b
theorem OKEdge_toNB_en (a t : ℕ) : OKEdge ((toNB ch0O).en a t) := OKEdge_en a t
theorem OKEdge_toNB_ei (a : ℕ) : OKEdge ((toNB ch0O).ei a) := OKEdge_ei a
theorem OKEdge_toNB_ec (a s : ℕ) : OKEdge ((toNB ch0O).ec a s) := OKEdge_ec a s

theorem OKEdge_entE (a w : ℕ) : OKEdge (entE (toNB ch0O) a w) := by
  unfold entE
  split_ifs with h1 h2
  · exact OKEdge_toNB_en a w
  · exact OKEdge_toNB_en a (w - v)
  · exact OKEdge_toNB_ei a

/-! ## Lifting through the program -/

theorem ok_chunkInstrs {ι : ℕ → Wr} {E : ℕ → ℕ → Edge 529} {ch : LChunk}
    (hE : ∀ o c, OKEdge (E o c)) :
    ∀ i ∈ chunkInstrs ι E ch, ∀ e, Instr.edgeOf i = some e → OKEdge e := by
  intro i hi e hie
  unfold chunkInstrs at hi
  rcases List.mem_append.1 hi with hi | hi
  · rcases List.mem_map.1 hi with ⟨mv, _, rfl⟩
    simp only [Instr.edgeOf] at hie
    injection hie with h
    subst h
    exact hE _ _
  · rcases List.mem_map.1 hi with ⟨p, _, rfl⟩
    simp [xorG, Instr.edgeOf] at hie

theorem ok_chunkProg {ι : ℕ → Wr} {E : ℕ → ℕ → Edge 529} {cs : List LChunk}
    (hE : ∀ o c, OKEdge (E o c)) :
    ∀ i ∈ chunkProg ι E cs, ∀ e, Instr.edgeOf i = some e → OKEdge e := by
  intro i hi
  unfold chunkProg at hi
  rcases List.mem_flatMap.1 hi with ⟨c, _, hi⟩
  exact ok_chunkInstrs hE i hi

theorem ok_blk1 (b : ℕ) :
    ∀ i ∈ blk1 (toNB ch0O) b, ∀ e, Instr.edgeOf i = some e → OKEdge e := by
  intro i hi e hie
  unfold blk1 at hi
  rcases List.mem_append.1 hi with hi | hi
  · exact ok_chunkProg (fun o c => OKEdge_toNB_e1 b o c) i hi e hie
  · rcases List.mem_map.1 hi with ⟨w, _, rfl⟩
    simp only [Instr.edgeOf] at hie
    injection hie with h
    subst h
    exact OKEdge_toNB_ex b

theorem ok_entI (a : ℕ) :
    ∀ i ∈ entI (toNB ch0O) a, ∀ e, Instr.edgeOf i = some e → OKEdge e := by
  intro i hi e hie
  unfold entI at hi
  rcases List.mem_map.1 hi with ⟨w, _, rfl⟩
  simp only [Instr.edgeOf] at hie
  injection hie with h
  subst h
  exact OKEdge_entE a w

theorem ok_corrI (a s : ℕ) :
    ∀ i ∈ corrI (toNB ch0O) a s, ∀ e, Instr.edgeOf i = some e → OKEdge e := by
  intro i hi e hie
  unfold corrI at hi
  simp only [List.mem_cons, List.mem_nil_iff] at hi
  rcases hi with rfl | rfl | rfl | hfalse
  · simp [xorG, Instr.edgeOf] at hie
  · simp only [Instr.edgeOf] at hie
    injection hie with h
    subst h
    exact OKEdge_toNB_ec a s
  · simp [xorG, Instr.edgeOf] at hie
  · simp at hfalse

theorem ok_blk2 (a : ℕ) :
    ∀ i ∈ blk2 (toNB ch0O) a, ∀ e, Instr.edgeOf i = some e → OKEdge e := by
  intro i hi e hie
  unfold blk2 at hi
  rcases List.mem_append.1 hi with hi | hi
  · exact ok_entI a i hi e hie
  · rcases List.mem_append.1 hi with hi | hi
    · exact ok_chunkProg (fun o c => OKEdge_toNB_e2 a o c) i hi e hie
    · rcases List.mem_flatMap.1 hi with ⟨s, _, hi⟩
      exact ok_corrI a s i hi e hie

theorem ok_prog :
    ∀ i ∈ prog (toNB ch0O), ∀ e, Instr.edgeOf i = some e → OKEdge e := by
  intro i hi e hie
  unfold prog at hi
  rcases List.mem_append.1 hi with hi | hi
  · rcases List.mem_flatMap.1 hi with ⟨b, _, hi⟩
    exact ok_blk1 b i hi e hie
  · rcases List.mem_flatMap.1 hi with ⟨a, _, hi⟩
    exact ok_blk2 a i hi e hie

theorem ok_edges : ∀ e ∈ net0O.edges, OKEdge e := by
  have heq : net0O.edges = ((prog (toNB ch0O)).filterMap Instr.edgeOf) := rfl
  intro e he
  rw [heq] at he
  rcases List.mem_filterMap.1 he with ⟨i, hi, hie⟩
  exact ok_prog i hi e hie

theorem hist_width_le : ∀ p ∈ (net0O.hist : List (ℕ × ℕ)), p.1 ≤ 484 := by
  have hdef : (net0O.hist : List (ℕ × ℕ)) = (net0O.widths.map fun w => (w, 1)) := rfl
  intro p hp
  rw [hdef] at hp
  rcases List.mem_map.1 hp with ⟨w, hw, rfl⟩
  show w ≤ 484
  have hwdef : net0O.widths =
      (net0O.edges.flatMap fun e => e.runs.map fun ρ => ρ.2.2) := rfl
  rw [hwdef] at hw
  rcases List.mem_flatMap.1 hw with ⟨e, he, hw⟩
  rcases List.mem_map.1 hw with ⟨ρ, hρ, rfl⟩
  exact ok_edges e he ρ hρ

/-- Power-sum moment `∑ n_w · w^q`. -/
def powSum (h : List (ℕ × ℕ)) (q : ℕ) : ℕ := (h.map fun p => p.2 * p.1 ^ q).sum

/-- Division as an additive homomorphism (for `List.sum_hom`). -/
noncomputable def divHom (c : ℝ) : ℝ →+ ℝ where
  toFun x := x / c
  map_zero' := by simp
  map_add' := by
    intro x y
    simp [add_div]

theorem sumDiv (l : List (ℕ × ℕ)) (g : (ℕ × ℕ) → ℝ) (c : ℝ) :
    (l.map fun p => g p / c).sum = (l.map g).sum / c := by
  have hkey : (l.map fun p => g p / c)
      = List.map (⇑(divHom c)) (l.map g) := by
    rw [List.map_map]
    rfl
  rw [hkey]
  show (List.map (⇑(divHom c)) (l.map g)).sum = ⇑(divHom c) ((l.map g).sum)
  exact List.sum_hom (l.map g) (divHom c)

theorem hsum (h : List (ℕ × ℕ)) (q : ℕ) :
    (h.map fun p => ((p.2 * p.1 ^ q : ℕ) : ℝ)).sum
      = (((h.map fun p => (p.2 * p.1 ^ q : ℕ))).sum : ℝ) := by
  have key : (h.map fun p => ((p.2 * p.1 ^ q : ℕ) : ℝ))
      = List.map (Nat.cast : ℕ → ℝ) (h.map fun p => (p.2 * p.1 ^ q : ℕ)) := by
    rw [List.map_map]
    rfl
  rw [key]
  exact (Nat.cast_list_sum _).symm

theorem histMoment_powSum (h : List (ℕ × ℕ)) (q : ℕ) :
    histMoment h 529 (q : ℝ) = (powSum h q : ℝ) / (529 : ℝ) ^ q := by
  have hterm : ∀ p : ℕ × ℕ,
      (p.2 : ℝ) * ((p.1 : ℝ) / (529 : ℕ)) ^ (q : ℝ) =
        ((p.2 * p.1 ^ q : ℕ) : ℝ) / (529 : ℝ) ^ q := by
    intro p
    push_cast
    rw [Real.rpow_natCast, div_pow, mul_div]
  unfold histMoment powSum
  simp only [hterm]
  rw [sumDiv h (fun p => ((p.2 * p.1 ^ q : ℕ) : ℝ)) ((529 : ℝ) ^ q), hsum]


/-- Power sums of a histogram whose widths are all at most `B`. -/
theorem powSum_le (B J : ℕ) : ∀ (h : List (ℕ × ℕ)), (∀ p ∈ h, p.1 ≤ B) →
    powSum h J ≤ B ^ J * powSum h 0
  | [], _ => by simp [powSum]
  | p :: rest, hB => by
    have hp : p.1 ≤ B := hB p (List.mem_cons_self ..)
    have hrest := powSum_le B J rest (fun x hx => hB x (List.mem_cons_of_mem _ hx))
    have e1 : powSum (p :: rest) J = p.2 * p.1 ^ J + powSum rest J := by
      simp [powSum]
    have e0 : powSum (p :: rest) 0 = p.2 + powSum rest 0 := by
      simp [powSum]
    rw [e1, e0, mul_add]
    have hpow : p.2 * p.1 ^ J ≤ B ^ J * p.2 := by
      rw [mul_comm]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp J)
    exact Nat.add_le_add hpow hrest

theorem oppbankHist_gap : 484 ^ 60 * powSum IntMul.Kappa.R8.Bit.Oppbank.oppbankHist 0 < powSum IntMul.Kappa.R8.Bit.Oppbank.oppbankHist 60 := by
  decide

end MmO

open MmO

theorem hist_ne : ¬ (∀ τ : ℝ, histMoment net0O.hist 529 τ = histMoment IntMul.Kappa.R8.Bit.Oppbank.oppbankHist 529 τ) := by
  intro H
  have key : ∀ q : ℕ, powSum net0O.hist q = powSum IntMul.Kappa.R8.Bit.Oppbank.oppbankHist q := by
    intro q
    have h1 := histMoment_powSum net0O.hist q
    have h2 := histMoment_powSum IntMul.Kappa.R8.Bit.Oppbank.oppbankHist q
    have hq := H (q : ℝ)
    rw [h1, h2] at hq
    have hc : ((529 : ℝ) ^ q) ≠ 0 := by positivity
    have hcast : (powSum net0O.hist q : ℝ) = (powSum IntMul.Kappa.R8.Bit.Oppbank.oppbankHist q : ℝ) := by
      have hmul := congrArg (· * ((529 : ℝ) ^ q)) hq
      have ha : (powSum net0O.hist q : ℝ) / (529 : ℝ) ^ q * (529 : ℝ) ^ q
          = (powSum net0O.hist q : ℝ) := div_mul_cancel₀ _ hc
      have hb : (powSum IntMul.Kappa.R8.Bit.Oppbank.oppbankHist q : ℝ) / (529 : ℝ) ^ q * (529 : ℝ) ^ q
          = (powSum IntMul.Kappa.R8.Bit.Oppbank.oppbankHist q : ℝ) := div_mul_cancel₀ _ hc
      rw [ha, hb] at hmul
      exact hmul
    exact_mod_cast hcast
  have hle := powSum_le 484 60 net0O.hist hist_width_le
  rw [key 60, key 0] at hle
  exact lt_irrefl _ (lt_of_le_of_lt hle oppbankHist_gap)

theorem solution :
    ¬ (∀ τ : ℝ, (net0O.edges.map (IntMul.Kappa.R8.Bit.Oppbank.OneRunMom.EM τ)).sum
      = histMoment IntMul.Kappa.R8.Bit.Oppbank.oppbankHist 529 τ) := by
  intro H
  apply hist_ne
  intro τ
  rw [IntMul.Kappa.R8.Bit.Oppbank.OneRunMom.hist_mom_net0O τ]
  exact H τ
