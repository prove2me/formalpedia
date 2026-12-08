-- Prove2me | solution 2 for PPSLattice.claim_4_11
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T21:29:47.831815+00:00
-- url     : https://prove2.me/submissions/3641f5a2-77e8-4c57-afd1-dec7a1998cf4

import Definitions.hex_f0.hex_64.Def_PPSLattice_FigJoinPacked
import Theorems.hex_8e.hex_e6.Thm_PPSLattice_fig_compiler_size_polynomial
import Theorems.hex_07.hex_5a.Thm_BeyondDS_polyTimeComputable_tup_input_two
import Theorems.hex_4a.hex_3b.Thm_PPSLattice_PolyTimeOn_encNat_add_tuple4
import Theorems.hex_c2.hex_e0.Thm_PPSLattice_appendCircuitTotal_eval_and_size
import Theorems.hex_1e.hex_6d.Thm_PPSLattice_fig_join_packed_code_polytime
import Theorems.hex_fb.hex_66.Thm_PPSLattice_fig_static_part_compiler
import Theorems.hex_ce.hex_8c.Thm_PPSLattice_fig_dynamic_part_compiler
import Theorems.hex_5b.hex_3f.Thm_Turing_TM2ComputableInPolyTime_comp_of_polytime

open QAlgorithms.Complexity Turing
set_option autoImplicit false

namespace PPSLattice

private theorem untupAux_selfDelim_append (cur w rest : Str) :
    BeyondDS.untupAux cur (BeyondDS.selfDelim w ++ rest) =
      (cur.reverse ++ w) :: BeyondDS.untupAux [] rest := by
  induction w generalizing cur with
  | nil => simp [BeyondDS.selfDelim, BeyondDS.untupAux]
  | cons bit w ih =>
    change BeyondDS.untupAux cur (bit :: bit :: (BeyondDS.selfDelim w ++ rest)) = _
    simp only [BeyondDS.untupAux, ite_true, ih, List.reverse_cons, List.append_assoc,
      List.singleton_append]

private theorem untup_tup (fields : List Str) : BeyondDS.untup (BeyondDS.tup fields) = fields := by
  induction fields with
  | nil => rfl
  | cons w ws ih =>
    change BeyondDS.untupAux [] (BeyondDS.selfDelim w ++ BeyondDS.tup ws) = w :: ws
    rw [untupAux_selfDelim_append]
    change w :: BeyondDS.untup (BeyondDS.tup ws) = w :: ws
    rw [ih]

private theorem decNat_encNat (n : ℕ) : BeyondDS.decNat (encNat n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold BeyondDS.decNat encNat at *
    simp [List.replicate_succ]

private theorem decBin_encBin (n : ℕ) : decBin (encBin n) = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hb ih =>
    show ((Nat.bit b n).bits).foldr (fun b x => Nat.bit b x) 0 = Nat.bit b n
    rw [Nat.bits_append_bit n b hb, List.foldr_cons]
    exact congrArg (Nat.bit b) ih

/-- Parsing the public hardwired code recovers the input length in `FigPartCompilerValid`. -/
theorem figInputLen_figCode (lam N n q m : ℕ)
    (A : Matrix (Fin n) (Fin (Nat.clog 2 N * m)) (ZMod q))
    (s : Fin n → ZMod q) (e : Fin (Nat.clog 2 N * m) → ZMod q)
    (P : Matrix (Fin n) (Fin lam) (ZMod q)) (et tg : Fin lam → ZMod q)
    (i : ℕ) (mu : Str) (r : List ℕ) :
    figInputLen (figCode lam N n q A s e P et tg i mu r) = n * (n * Nat.clog 2 q) * Nat.clog 2 q := by
  unfold figInputLen figCode
  rw [untup_tup]
  simp only [List.getD_cons_succ, List.getD_cons_zero, decNat_encNat, decBin_encBin]

private theorem figReadCircuit_code (C : RestrictedDec.Circuit) : figReadCircuit C.code = C := by
  cases C with
  | mk gates outs =>
    simp [figReadCircuit, RestrictedDec.Circuit.code, untup_tup, List.map_map,
      Function.comp_def, decNat_encNat]

private theorem figJoinPackedCode_tup (w : Str) (C D : RestrictedDec.Circuit) :
    figJoinPackedCode (BeyondDS.tup [w, C.code, D.code]) =
      (appendCircuitTotal (figInputLen w) C D).code := by
  simp [figJoinPackedCode, untup_tup, figReadCircuit_code]

/-- The packed stream transform is the sole remaining runtime premise of the repaired join.
The machine witnesses of the two part compilers are used to generate its input and the summed
unary size. -/
theorem fig_part_compiler_join_total_of_packed (F G : FigFun)
    (K₁ K₂ : Str → RestrictedDec.Circuit) (s₁ s₂ : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hEvalSize : ∀ (ell : ℕ) (C D : RestrictedDec.Circuit) (input : Str), input.length = ell →
      (appendCircuitTotal ell C D).eval input = C.eval input ++ D.eval input ∧
      circSize (appendCircuitTotal ell C D) = circSize C + circSize D)
    (hPacked : PolyTimeComputable figJoinPackedCode)
    (h₁ : FigPartCompilerValid F K₁ s₁) (h₂ : FigPartCompilerValid G K₂ s₂) :
    FigPartCompilerValid (figPartAdd F G) (joinFigCompilerTotal K₁ K₂) (joinFigSize s₁ s₂) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨m₁, hm₁, eq₁⟩ := h₁.1
    obtain ⟨m₂, hm₂, eq₂⟩ := h₂.1
    obtain ⟨fanout⟩ := BeyondDS.polyTimeComputable_tup_input_two m₁ m₂ hm₁ hm₂
    obtain ⟨finish⟩ := hPacked
    obtain ⟨M⟩ := fanout.comp_of_polytime finish
    refine ⟨_, ⟨M⟩, ?_⟩
    intro w
    change figJoinPackedCode (BeyondDS.tup [w, m₁ w, m₂ w]) = _
    rw [eq₁ w, eq₂ w, figJoinPackedCode_tup]
    rfl
  · exact PolyTimeOn.encNat_add_tuple4 _ _ _ _ _ _ h₁.2.1 h₂.2.1
  · intro lam N n q hq A s e P et tg i mu r hi hmu hr hrange
    have v₁ := h₁.2.2 lam N n q hq A s e P et tg i mu r hi hmu hr hrange
    have v₂ := h₂.2.2 lam N n q hq A s e P et tg i mu r hi hmu hr hrange
    let w := figCode lam N n q A s e P et tg i mu r
    have he (b : Str) (hb : b.length = n * (n * Nat.clog 2 q) * Nat.clog 2 q) :=
      hEvalSize (figInputLen w) (K₁ w) (K₂ w) b (hb.trans (figInputLen_figCode ..).symm)
    refine ⟨?_, ?_⟩
    · have hex : (List.replicate (n * (n * Nat.clog 2 q) * Nat.clog 2 q) false).length =
          n * (n * Nat.clog 2 q) * Nat.clog 2 q := List.length_replicate
      exact (he _ hex).2.trans_le (Nat.add_le_add v₁.1 v₂.1)
    · intro b hb
      unfold joinFigCompilerTotal
      rw [(he b hb).1, v₁.2 b hb, v₂.2 b hb]
      rfl

/-- Exact Claim 4.11 from its static and dynamic compilers, the repaired evaluation law, and
one polynomial-time packed-code transform. -/
theorem claim_4_11_of_part_compilers (hEvalSize :
    ∀ (ell : ℕ) (C D : RestrictedDec.Circuit) (input : Str), input.length = ell →
      (appendCircuitTotal ell C D).eval input = C.eval input ++ D.eval input ∧
      circSize (appendCircuitTotal ell C D) = circSize C + circSize D)
    (hPacked : PolyTimeComputable figJoinPackedCode)
    (hPre : ∃ (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ),
      FigPartCompilerValid figPreOut K sC)
    (hDynamic : ∃ (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ),
      FigPartCompilerValid figDynamicOut K sC) :
    ∃ (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (c : ℕ),
      FigCompilerValid K sC ∧ ∀ lam N n q : ℕ,
        sC lam N n q ≤ (lam + n + n * Nat.clog 2 q + Nat.clog 2 N + Nat.clog 2 q + 2) ^ c := by
  obtain ⟨K₁, s₁, h₁⟩ := hPre
  obtain ⟨K₂, s₂, h₂⟩ := hDynamic
  have hParts := fig_part_compiler_join_total_of_packed _ _ _ _ _ _ hEvalSize hPacked h₁ h₂
  have valid : FigCompilerValid (joinFigCompilerTotal K₁ K₂) (joinFigSize s₁ s₂) := by
    apply (figPartCompilerValid_figOut _ _).mp
    rwa [figOut_eq_figPartAdd]
  obtain ⟨c, hSize⟩ := fig_compiler_size_polynomial _ _ valid
  exact ⟨_, _, c, valid, hSize⟩

end PPSLattice

open PPSLattice

theorem solution :
    ∃ (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (c : ℕ),
      FigCompilerValid K sC ∧ ∀ lam N n q : ℕ,
        sC lam N n q ≤ (lam + n + n * Nat.clog 2 q + Nat.clog 2 N + Nat.clog 2 q + 2) ^ c :=
  claim_4_11_of_part_compilers appendCircuitTotal_eval_and_size fig_join_packed_code_polytime
    fig_static_part_compiler fig_dynamic_part_compiler
