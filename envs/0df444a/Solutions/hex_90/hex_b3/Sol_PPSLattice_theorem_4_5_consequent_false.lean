-- Prove2me | solution 1 for PPSLattice.theorem_4_5_consequent_false
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T21:53:54.110656+00:00
-- url     : https://prove2.me/submissions/5496775c-3bdd-4956-b373-17d979f71f47

import Definitions.hex_1c.hex_60.Def_PPSLattice_Garb_Efficient
import Definitions.hex_40.hex_ff.Def_PPSLattice_Garb_IsBlindGarb
import Theorems.hex_2f.hex_b8.Thm_ShiTM_exists_stepAux_stack_growth_bound
import Theorems.hex_ed.hex_2e.Thm_ShiTM_outputLength_le_of_outputsInTime

set_option autoImplicit false
open QAlgorithms.Complexity Polynomial

namespace Turing.TM2ComputableInPolyTime

/-- A polynomial-time machine's encoded output length has a uniform polynomial bound in
the length of its encoded input. This allows arbitrary encodings and input/output types. -/
theorem encodedOutputLength_le_polynomial
    {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (M : TM2ComputableInPolyTime ea eb f) :
    ∃ p : Polynomial ℕ, ∀ a, (eb (f a)).length ≤ p.eval (ea a).length := by
  let _ : Fintype M.tm.K := M.tm.kFin
  let _ : Fintype M.tm.Λ := M.tm.ΛFin
  obtain ⟨c, hc⟩ := ShiTM.exists_stepAux_stack_growth_bound M.tm.m
  refine ⟨Polynomial.X + Polynomial.C c * M.time, ?_⟩
  intro a
  simpa only [List.length_map, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C_mul] using
    ShiTM.outputLength_le_of_outputsInTime c hc _ _ _ (M.outputsFun a)

end Turing.TM2ComputableInPolyTime

namespace EncodedSize

/-- Compose a natural-coefficient polynomial bound with a power bound for the input size.
The lower bound on the base absorbs all fixed coefficients into one exponent. -/
theorem uniformPowBound_of_polynomial {ι : Type*}
    (p : Polynomial ℕ) (inputSize outputSize base : ι → ℕ) (d : ℕ)
    (hbase : ∀ a, 2 ≤ base a)
    (hinput : ∀ a, inputSize a ≤ base a ^ d)
    (houtput : ∀ a, outputSize a ≤ p.eval (inputSize a)) :
    ∃ c : ℕ, ∀ a, outputSize a ≤ base a ^ c := by
  classical
  refine ⟨p.eval 1 + d*p.natDegree, ?_⟩
  intro a
  have hcap (i : ℕ) (hi : i ∈ Finset.range (p.natDegree+1)) :
      inputSize a ^ i ≤ base a ^ (d*p.natDegree) := by
    calc
      _ ≤ (base a ^ d)^i := Nat.pow_le_pow_left (hinput a) i
      _ ≤ (base a ^ d)^p.natDegree :=
        Nat.pow_le_pow_right (Nat.pow_pos ((by decide : 0 < 2).trans_le (hbase a)))
          (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      _ = _ := (pow_mul (base a) d p.natDegree).symm
  have hsum : (∑ i ∈ Finset.range (p.natDegree+1), p.coeff i) = p.eval 1 := by
    rw [Polynomial.eval_eq_sum_range]
    simp
  have hcoeff : p.eval 1 ≤ base a ^ p.eval 1 :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (hbase a) _)
  calc
    outputSize a ≤ p.eval (inputSize a) := houtput a
    _ = ∑ i ∈ Finset.range (p.natDegree+1), p.coeff i * inputSize a ^ i :=
      Polynomial.eval_eq_sum_range _
    _ ≤ ∑ i ∈ Finset.range (p.natDegree+1), p.coeff i * base a ^ (d*p.natDegree) :=
      Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ (hcap i hi)
    _ = p.eval 1 * base a ^ (d*p.natDegree) := by rw [←Finset.sum_mul,hsum]
    _ ≤ base a ^ p.eval 1 * base a ^ (d*p.natDegree) := Nat.mul_le_mul_right _ hcoeff
    _ = _ := (pow_add _ _ _).symm

end EncodedSize

namespace BeyondDS

private theorem selfDelim_length (w : Str) : (selfDelim w).length = 2*w.length+2 := by
  have doubled (xs : Str) :
      (xs.flatMap fun b => [b,b]).length = 2*xs.length := by
    induction xs with
    | nil => simp
    | cons b xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil, ih]
      omega
  simp [selfDelim,doubled]

/-- Each tuple field contributes twice its length and a two-bit separator. -/
theorem tup_length_eq (fields : List Str) :
    (tup fields).length = 2 * ((fields.map List.length).sum + fields.length) := by
  induction fields with
  | nil => rfl
  | cons w ws ih =>
    change (selfDelim w ++ tup ws).length =
      2 * ((w.length :: ws.map List.length).sum + (w :: ws).length)
    simp only [List.length_append,selfDelim_length,ih,List.sum_cons,List.length_cons]
    omega

end BeyondDS

namespace PPSLattice
namespace NandUniverse

inductive Formula (n : ℕ)
  | var : Fin n → Formula n
  | nand : Formula n → Formula n → Formula n

namespace Formula

variable {n : ℕ}

def eval (x : Fin n → Bool) : Formula n → Bool
  | .var i => x i
  | .nand a b => !(a.eval x && b.eval x)

private abbrev Gates := List (ℕ × ℕ)

private def gate (ws : Str) (g : ℕ × ℕ) : Str :=
  ws ++ [!(ws.getD g.1 false && ws.getD g.2 false)]

private def runGates (gs : Gates) (ws : Str) : Str := gs.foldl gate ws

private theorem runGates_append (a b : Gates) (ws : Str) :
    runGates (a ++ b) ws = runGates b (runGates a ws) := List.foldl_append

@[simp] private theorem runGates_length (gs : Gates) (ws : Str) :
    (runGates gs ws).length = ws.length + gs.length := by
  induction gs generalizing ws with
  | nil => rfl
  | cons g gs ih =>
    change (runGates gs (gate ws g)).length = _
    rw [ih]
    simp [gate]
    omega

private theorem runGates_getD (gs : Gates) (ws : Str) (i : ℕ) (hi : i < ws.length) :
    (runGates gs ws).getD i false = ws.getD i false := by
  induction gs generalizing ws with
  | nil => rfl
  | cons g gs ih =>
    change (runGates gs (gate ws g)).getD i false = _
    rw [ih (gate ws g) (by simp [gate]; omega)]
    exact List.getD_append _ _ _ _ hi

private theorem gate_at_end (ws : Str) (g : ℕ × ℕ) :
    (gate ws g).getD ws.length false = !(ws.getD g.1 false && ws.getD g.2 false) := by
  unfold gate
  rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
  rfl

private def compile : Formula n → ℕ → Gates × ℕ
  | .var i, _ => ([], i.val)
  | .nand a b, off =>
    let p := a.compile off
    let q := b.compile (off+p.1.length)
    (p.1 ++ q.1 ++ [(p.2,q.2)], off+p.1.length+q.1.length)

private theorem compile_index (f : Formula n) (off : ℕ) (hoff : n ≤ off) :
    (f.compile off).2 < off + (f.compile off).1.length := by
  cases f with
  | var i => exact i.isLt.trans_le hoff
  | nand a b =>
    simp only [compile, List.length_append, List.length_cons, List.length_nil]
    omega

private theorem compile_eval (f : Formula n) (x : Fin n → Bool) (ws : Str) (hn : n ≤ ws.length)
    (hx : ∀ i : Fin n, ws.getD i.val false = x i) :
    (runGates (f.compile ws.length).1 ws).getD (f.compile ws.length).2 false = f.eval x := by
  induction f generalizing ws with
  | var i => exact hx i
  | nand a b iha ihb =>
    let p := a.compile ws.length
    let wa := runGates p.1 ws
    let q := b.compile wa.length
    let wb := runGates q.1 wa
    have hlenA : wa.length = ws.length + p.1.length := runGates_length _ _
    have hlenB : wb.length = wa.length + q.1.length := runGates_length _ _
    have hpa : p.2 < wa.length := hlenA ▸ compile_index a ws.length hn
    have hna : n ≤ wa.length := by omega
    have hxa (i : Fin n) : wa.getD i.val false = x i :=
      (runGates_getD p.1 ws i.val (i.isLt.trans_le hn)).trans (hx i)
    have ha : wa.getD p.2 false = a.eval x := iha ws hn hx
    have hb : wb.getD q.2 false = b.eval x := ihb wa hna hxa
    have hap : wb.getD p.2 false = a.eval x := (runGates_getD q.1 wa _ hpa).trans ha
    simp only [compile]
    change (runGates (p.1 ++ (b.compile (ws.length+p.1.length)).1 ++
        [(p.2,(b.compile (ws.length+p.1.length)).2)]) ws).getD
        (ws.length+p.1.length+(b.compile (ws.length+p.1.length)).1.length) false = _
    rw [← hlenA]
    change (runGates (p.1 ++ q.1 ++ [(p.2,q.2)]) ws).getD (wa.length+q.1.length) false = _
    rw [runGates_append, runGates_append, ← hlenB]
    change (gate wb (p.2,q.2)).getD wb.length false = _
    rw [gate_at_end, hap, hb]
    rfl

def circuit (f : Formula n) : RestrictedDec.Circuit :=
  let c := f.compile n
  ⟨c.1, [c.2]⟩

@[simp] theorem circuit_outs_length (f : Formula n) : f.circuit.outs.length = 1 := rfl

theorem circuit_eval (f : Formula n) (x : Fin n → Bool) :
    f.circuit.eval (List.ofFn x) = [f.eval x] := by
  have hlen : (List.ofFn x).length = n := List.length_ofFn
  have hx (i : Fin n) : (List.ofFn x).getD i.val false = x i := by
    rw [List.getD_eq_getElem _ _ (by simp)]
    simp
  have he := compile_eval f x (List.ofFn x) hlen.ge hx
  rw [hlen] at he
  exact congrArg (fun b => [b]) he

private def neg (f : Formula n) : Formula n := .nand f f
private def and (f g : Formula n) : Formula n := (Formula.nand f g).neg
private def or (f g : Formula n) : Formula n := .nand f.neg g.neg

@[simp] private theorem eval_neg (f : Formula n) (x : Fin n → Bool) :
    f.neg.eval x = !f.eval x := by simp [neg, eval]
@[simp] private theorem eval_and (f g : Formula n) (x : Fin n → Bool) :
    (f.and g).eval x = (f.eval x && g.eval x) := by simp [and, eval]
@[simp] private theorem eval_or (f g : Formula n) (x : Fin n → Bool) :
    (f.or g).eval x = (f.eval x || g.eval x) := by simp [or, eval, Bool.not_and]

private def one (i : Fin n) : Formula n := (Formula.var i).or (Formula.var i).neg
private def zero (i : Fin n) : Formula n := (one i).neg
@[simp] private theorem eval_one (i : Fin n) (x : Fin n → Bool) : (one i).eval x = true := by
  simp [one, eval]
@[simp] private theorem eval_zero (i : Fin n) (x : Fin n → Bool) : (zero i).eval x = false := by
  simp [zero]

private def lit (i : Fin n) (b : Bool) : Formula n :=
  if b then .var i else (Formula.var i).neg

@[simp] private theorem eval_lit (x : Fin n → Bool) (i : Fin n) (b : Bool) :
    (lit i b).eval x = decide (x i = b) := by
  cases b <;> cases hx : x i <;> simp [lit, eval, hx]

private def clause (i : Fin n) (target : Fin n → Bool) : Formula n :=
  (List.finRange n).foldr (fun j f => (lit j (target j)).and f) (one i)

private theorem eval_clause (i : Fin n) (target x : Fin n → Bool) :
    (clause i target).eval x = decide (x = target) := by
  have h (js : List (Fin n)) : ((js.foldr (fun j f => (lit j (target j)).and f) (one i)).eval x =
      js.all (fun j => decide (x j = target j))) := by
    induction js with
    | nil => simp
    | cons j js ih => simp [ih]
  unfold clause
  rw [h]
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true]
  simp only [decide_eq_true_eq, List.mem_finRange, forall_const]
  exact funext_iff.symm

/-- A single-output Boolean formula for each truth table on a nonempty fixed domain. -/
noncomputable def truthTable (i : Fin n) (f : (Fin n → Bool) → Bool) : Formula n :=
  Finset.univ.toList.foldr (fun target acc => if f target then (clause i target).or acc else acc) (zero i)

@[simp] theorem eval_truthTable (i : Fin n) (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    (truthTable i f).eval x = f x := by
  classical
  have h (ts : List (Fin n → Bool)) :
      ((ts.foldr (fun target acc => if f target then (clause i target).or acc else acc) (zero i)).eval x = true) ↔
        x ∈ ts ∧ f x = true := by
    induction ts with
    | nil => simp
    | cons t ts ih =>
      by_cases hf : f t = true
      · simp only [List.foldr_cons, hf, ↓reduceIte, eval_or, eval_clause, Bool.or_eq_true,
          decide_eq_true_eq, ih, List.mem_cons]
        aesop
      · simp only [List.foldr_cons, hf, List.mem_cons]
        aesop
  apply Bool.eq_iff_iff.mpr
  simpa only [truthTable, Finset.mem_toList, Finset.mem_univ, true_and] using h Finset.univ.toList

end Formula

/-- Every Boolean truth table on `n` input bits is realized by a single-output mission circuit. -/
noncomputable def truthCircuit (n : ℕ) (hn : 0 < n) (f : (Fin n → Bool) → Bool) : RestrictedDec.Circuit :=
  (Formula.truthTable ⟨0,hn⟩ f).circuit

@[simp] theorem truthCircuit_outs (n : ℕ) (hn : 0 < n) (f : (Fin n → Bool) → Bool) :
    (truthCircuit n hn f).outs.length = 1 := rfl

@[simp] theorem truthCircuit_eval (n : ℕ) (hn : 0 < n) (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    (truthCircuit n hn f).eval (List.ofFn x) = [f x] := by
  rw [truthCircuit, Formula.circuit_eval, Formula.eval_truthTable]

end NandUniverse
end PPSLattice

namespace PPSLattice

/-- All output strings in an exact finite-coin sampler's support have polynomially bounded length. -/
theorem PPTSampler.outputLength_le_polynomial {ι : Type} {code : ι → Str} {law : ι → PMF Str}
    (h : PPTSampler code law) :
    ∃ p : ℕ[X], ∀ a, ∀ w ∈ (law a).support, w.length ≤ p.eval (code a).length := by
  obtain ⟨_, p, ⟨M⟩, he⟩ := h
  obtain ⟨q, hq⟩ := M.encodedOutputLength_le_polynomial
  refine ⟨q.comp (2 * (X + p + 2)), ?_⟩
  intro a w hw
  rw [he] at hw
  obtain ⟨c, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
  simpa only [id_eq, BeyondDS.tup_length_eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.length_cons, List.length_nil, List.length_ofFn, add_zero, zero_add, Nat.reduceAdd, Polynomial.eval_comp,
    Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat] using
    hq (BeyondDS.tup [code a, List.ofFn c])

/-- Fixed-length representations through one decoder need at least one bit per input
point if they can represent every Boolean truth table. -/
theorem fixed_length_truth_tables_lower_bound (n L : ℕ)
    (encode : ((Fin n → Bool) → Bool) → Str) (decode : Str → (Fin n → Bool) → Bool)
    (hlen : ∀ f, (encode f).length = L) (hcorrect : ∀ f x, decode (encode f) x = f x) :
    2^n ≤ L := by
  let packed (f : (Fin n → Bool) → Bool) (i : Fin L) : Bool := (encode f).getD i.val false
  have hinj : Function.Injective packed := by
    intro f g h
    have hw : encode f = encode g := by
      apply List.ext_getElem ((hlen f).trans (hlen g).symm)
      intro i hf hg
      have hi : i < L := (hlen f) ▸ hf
      have hh := congrFun h (⟨i,hi⟩ : Fin L)
      change (encode f).getD i false = (encode g).getD i false at hh
      rwa [List.getD_eq_getElem _ _ hf, List.getD_eq_getElem _ _ hg] at hh
    funext x
    rw [← hcorrect f x, ← hcorrect g x, hw]
  have hcard := Fintype.card_le_of_injective _ hinj
  have hpow : 2^(2^n) ≤ 2^L := by simpa [Fintype.card_fun] using hcard
  by_contra! h
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) h).not_ge hpow

private def projectionCircuit : RestrictedDec.Circuit := ⟨[], [0]⟩

private theorem circGarb_projection_bound (G : Garb) (h : G.Efficient) :
    ∃ d : ℕ, ∀ ell (gk : Str), gk.length = 3*ell → ∀ w ∈ (G.circGarb gk projectionCircuit).support,
      w.length ≤ (ell+2)^d := by
  obtain ⟨p, hp⟩ := h.2.2.1.outputLength_le_polynomial
  let shift : ℕ := 2 * (projectionCircuit.code.length + 2)
  let P : ℕ[X] := p.comp (6*X+Polynomial.C shift)
  obtain ⟨d,hd⟩ := EncodedSize.uniformPowBound_of_polynomial P id P.eval (fun ell => ell+2) 1
    (by intro ell; omega) (by intro ell; simp) (by intro ell; rfl)
  refine ⟨d, ?_⟩
  intro ell gk hg w hw
  have h0 := hp (gk,projectionCircuit) w hw
  apply h0.trans
  change p.eval (BeyondDS.tup [gk, projectionCircuit.code]).length ≤ _
  have he : (BeyondDS.tup [gk, projectionCircuit.code]).length = 6*ell+shift := by
    rw [BeyondDS.tup_length_eq]
    dsimp [shift]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      hg]
    omega
  rw [he]
  simpa only [P, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat] using hd ell

private theorem eventually_larger_input (d : ℕ) : ∃ ell : ℕ, 1 ≤ ell ∧ (ell+2)^d < 2^ell := by
  let t := 2*(d+3)
  let ell := 2^t
  have he : 2 ≤ ell := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by dsimp [t]; omega : 1 ≤ t)
  have hd : d+1 ≤ 2^d := Nat.lt_two_pow_self
  have ht : t+1 ≤ 2^(d+3) := by
    rw [pow_add]
    norm_num
    dsimp [t]
    omega
  have hd' : d < 2^(d+3) := by omega
  have hexp : (t+1)*d < ell := by
    calc
      _ ≤ 2^(d+3)*d := Nat.mul_le_mul_right _ ht
      _ < 2^(d+3)*2^(d+3) := Nat.mul_lt_mul_of_pos_left hd' (by positivity)
      _ = ell := by rw [← pow_add]; dsimp [ell, t]; congr 1; omega
  refine ⟨ell, by omega, ?_⟩
  calc
    _ ≤ (ell*2)^d := Nat.pow_le_pow_left (by omega) _
    _ = 2^((t+1)*d) := by rw [pow_mul, pow_succ]
    _ < _ := Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) hexp

/-- For each input length, some admissible size bound forces the common garbling length
of one-output circuits to be at least the number of inputs. -/
theorem Garb.fixedLength_lower_bound (G : Garb) (h : G.IsBlindGarb) (ell : ℕ) (hell : 0 < ell) :
    ∃ s : ℕ, 1 ≤ s ∧ ∀ lam : ℕ, 1 ≤ lam → 2^ell ≤ G.glen lam s ell 1 := by
  classical
  let T := (Fin ell → Bool) → Bool
  let C (f : T) := NandUniverse.truthCircuit ell hell f
  let s := (Finset.univ.sup fun f : T => circSize (C f)) + 1
  have hs f : circSize (C f) ≤ s :=
    (Finset.le_sup (f := fun f : T => circSize (C f)) (Finset.mem_univ f)).trans (Nat.le_succ _)
  refine ⟨s, Nat.succ_pos _, ?_⟩
  intro lam hlam
  obtain ⟨gk, hgk⟩ := (G.setup lam s ell).support_nonempty
  choose ct hct using fun f : T => (G.circGarb gk (C f)).support_nonempty
  refine fixed_length_truth_tables_lower_bound ell _ ct
    (fun w x => (G.eval w (G.inpGarb gk (List.ofFn x))).headD false) ?_ ?_
  · intro f
    simpa only [C, NandUniverse.truthCircuit_outs] using
      h.1 lam s ell hlam (Nat.succ_pos _) hell gk hgk (C f) (hs f) (ct f) (hct f)
  · intro f x
    have he := h.2.1 lam s ell hlam (Nat.succ_pos _) hell gk hgk (C f) (hs f)
      (List.ofFn x) List.length_ofFn (ct f) (hct f)
    rw [he]
    simp [C]

/-- The uniform short-key requirement and the common length for all circuits of size
at most `s` are incompatible with the current garbling interface and polynomial-time sampler. -/
theorem no_efficient_garb_with_linear_setup_keys (G : Garb) (he : G.Efficient) (hb : G.IsBlindGarb)
    (hk : ∀ s ell : ℕ, 1 ≤ s → 1 ≤ ell → ∀ gk ∈ (G.setup 1 s ell).support, gk.length = 3*ell) : False := by
  obtain ⟨d,hd⟩ := circGarb_projection_bound G he
  obtain ⟨ell,hell,hbig⟩ := eventually_larger_input d
  obtain ⟨s,hs,hl⟩ := G.fixedLength_lower_bound hb ell hell
  obtain ⟨gk,hgk⟩ := (G.setup 1 s ell).support_nonempty
  obtain ⟨ct,hct⟩ := (G.circGarb gk projectionCircuit).support_nonempty
  have hlen := hb.1 1 s ell le_rfl hs hell gk hgk projectionCircuit (Nat.zero_le s) ct hct
  change ct.length = G.glen 1 s ell 1 at hlen
  have hsmall := hd ell gk (hk s ell hs hell gk hgk) ct hct
  rw [hlen] at hsmall
  exact hbig.not_ge ((hl 1 le_rfl).trans hsmall)

/-- The consequent of the current mission formalization of Theorem 4.5 is impossible. -/
theorem theorem_4_5_consequent_false :
    ¬ (∃ G : Garb, G.Efficient ∧ G.IsBlindGarb ∧ ∀ lam s ell : ℕ, 1 ≤ lam → 1 ≤ s → 1 ≤ ell →
      ∀ gk ∈ (G.setup lam s ell).support, gk.length = ell * (2 * lam + 1) ∧
        ∀ x : Str, x.length = ell → (G.inpGarb gk x).length = ell * (lam + 1)) := by
  rintro ⟨G, he, hb, hlen⟩
  apply no_efficient_garb_with_linear_setup_keys G he hb
  intro s ell hs hell gk hgk
  simpa only [Nat.mul_comm] using (hlen 1 s ell le_rfl hs hell gk hgk).1

end PPSLattice

theorem solution :
    ¬ (∃ G : PPSLattice.Garb, G.Efficient ∧ G.IsBlindGarb ∧ ∀ lam s ell : ℕ,
      1 ≤ lam → 1 ≤ s → 1 ≤ ell → ∀ gk ∈ (G.setup lam s ell).support,
      gk.length = ell * (2 * lam + 1) ∧ ∀ x : Str, x.length = ell →
        (G.inpGarb gk x).length = ell * (lam + 1)) := PPSLattice.theorem_4_5_consequent_false
