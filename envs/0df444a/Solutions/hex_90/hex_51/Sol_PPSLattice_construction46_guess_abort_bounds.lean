-- Prove2me | solution 1 for PPSLattice.construction46_guess_abort_bounds
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T22:37:50.532438+00:00
-- url     : https://prove2.me/submissions/062dad59-dee4-49eb-80a5-5e24e4459454

import Definitions.hex_09.hex_18.Def_PPSLattice_FigParts
import Mathlib
import Definitions.hex_59.hex_05.Def_PPSLattice_ppsRun
import Definitions.hex_0c.hex_9c.Def_PPSLattice_construction46
import Definitions.hex_42.hex_dc.Def_PPSLattice_GuessAndNonceGames

open QAlgorithms.Complexity
open scoped ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace BeyondDS

private theorem untupAux_consField (w cur rest : Str) :
    untupAux cur (selfDelim w ++ rest) = (cur.reverse ++ w) :: untupAux [] rest := by
  induction w generalizing cur with
  | nil => simp [selfDelim, untupAux]
  | cons b w ih =>
    change untupAux cur (b :: b :: (selfDelim w ++ rest)) = _
    simpa [untupAux, List.append_assoc] using ih (b :: cur)

@[simp] theorem untup_tup_checked (fields : List Str) : untup (tup fields) = fields := by
  unfold untup
  induction fields with
  | nil => rfl
  | cons w fields ih =>
    change untupAux [] (selfDelim w ++ tup fields) = w :: fields
    rw [untupAux_consField, ih]
    rfl

@[simp] theorem decNat_encNat_checked (n : ℕ) : decNat (encNat n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [decNat, encNat]

end BeyondDS

namespace PPSLattice

@[simp] theorem decBin_encBin_checked (n : ℕ) : decBin (encBin n) = n := by
  induction n using Nat.binaryRec with
  | zero => rfl
  | bit b n ih =>
    by_cases h : n = 0 ∧ b = false
    · obtain ⟨rfl,rfl⟩ := h
      rfl
    · have hb (hn : n = 0) : b = true := by
        cases b <;> simp_all
      change decBin (Nat.bit b n).bits = _
      rw [Nat.bits_append_bit n b hb]
      change Nat.bit b (decBin (encBin n)) = _
      rw [ih]

private theorem fixedBits_succ (w n : ℕ) :
    AvoidPlast.fixedBits (w + 1) n = n.testBit 0 :: AvoidPlast.fixedBits w (n/2) := by
  simp [AvoidPlast.fixedBits, List.range_succ_eq_map, List.map_map, Function.comp_def, Nat.testBit_succ]

theorem decBin_fixedBits_of_lt (w n : ℕ) (hn : n < 2^w) :
    decBin (AvoidPlast.fixedBits w n) = n := by
  induction w generalizing n with
  | zero =>
    have he : n = 0 := by simpa using hn
    subst n
    rfl
  | succ w ih =>
    rw [fixedBits_succ]
    change Nat.bit (n.testBit 0) (decBin (AvoidPlast.fixedBits w (n/2))) = n
    have hdiv : n/2 < 2^w := by rw [pow_succ] at hn; omega
    rw [ih _ hdiv]
    exact Nat.bit_testBit_zero_shiftRight_one n

theorem take_drop_ofFn_blocks {α : Type} {n : ℕ} (w : ℕ) (v : Fin n → List α)
    (hw : ∀ i, (v i).length = w) (i : Fin n) :
    (((List.ofFn v).flatten.drop (i.val*w)).take w) = v i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    refine Fin.cases ?_ (fun j => ?_) i
    · change ((v 0 ++ _).drop (0*w)).take w = v 0
      simp only [Nat.zero_mul, List.drop_zero]
      exact List.take_left' (hw 0)
    · change ((v 0 ++ _).drop ((j.val+1)*w)).take w = v j.succ
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm, ← List.drop_drop, List.drop_left' (hw 0)]
      exact ih (fun k => v k.succ) (fun k => hw k.succ) j

@[simp] theorem decVec_encVec_checked (q k : ℕ) [NeZero q] (v : Fin k → ZMod q) :
    decVec q (Nat.clog 2 q) k (encVec q v) = v := by
  funext j
  unfold decVec encVec
  rw [take_drop_ofFn_blocks _ _ (by intro i; simp [AvoidPlast.fixedBits])]
  rw [decBin_fixedBits_of_lt _ _ ((ZMod.val_lt (v j)).trans_le (Nat.le_pow_clog (by decide) _))]
  exact ZMod.natCast_zmod_val _

private theorem encMat_as_encVec (q a b : ℕ) (A : Matrix (Fin a) (Fin b) (ZMod q)) :
    encMat q A =
      encVec q (fun t : Fin (a*b) => A (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2) := by
  unfold encMat encVec
  conv_rhs =>
    arg 1
    rw [List.ofFn_mul]
  rw [List.flatten_flatten]
  congr 1
  rw [List.map_ofFn]
  congr 1
  funext i
  simp only [Function.comp_apply]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext j
  have hj : (⟨i.val * b + j.val, by
      calc
        i.val * b + j.val < (i.val + 1) * b := by rw [Nat.add_mul, Nat.one_mul]; omega
        _ ≤ a*b := Nat.mul_le_mul_right _ i.isLt⟩ : Fin (a*b)) = finProdFinEquiv (i,j) := by
    apply Fin.ext
    change i.val * b + j.val = j.val + b * i.val
    ac_rfl
  simp [hj]

@[simp] theorem decMat_encMat_checked (q a b : ℕ) [NeZero q]
    (A : Matrix (Fin a) (Fin b) (ZMod q)) : decMat q a b (encMat q A) = A := by
  rw [encMat_as_encVec]
  unfold decMat
  rw [decVec_encVec_checked]
  ext i j
  change A (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1
    (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2 = A i j
  simp

end PPSLattice

#print axioms BeyondDS.untup_tup_checked
#print axioms PPSLattice.decMat_encMat_checked

namespace PPSLattice

/-- Pointwise changes to a conditional acceptance probability are averaged by the outer law. -/
theorem bind_true_le_add_average {α : Type} (p : PMF α)
    (f g : α → PMF Bool) (error : α → ℝ≥0∞)
    (h : ∀ a, f a true ≤ g a true + error a) :
    (p.bind f) true ≤ (p.bind g) true + ∑' a, p a * error a := by
  rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro a
  rw [← mul_add]
  gcongr
  exact h a

/-- Uniform pointwise probability errors remain bounded by the same error after sampling. -/
theorem bind_true_le_add_uniform {α : Type} (p : PMF α) (f g : α → PMF Bool)
    (ε : ℝ≥0∞) (h : ∀ a, f a true ≤ g a true + ε) :
    (p.bind f) true ≤ (p.bind g) true + ε := by
  simpa only [ENNReal.tsum_mul_right, p.tsum_coe, one_mul] using
    bind_true_le_add_average p f g (fun _ => ε) h

theorem bind_true_mono {α : Type} (p : PMF α) (f g : α → PMF Bool)
    (h : ∀ a, f a true ≤ g a true) : (p.bind f) true ≤ (p.bind g) true := by
  rw [PMF.bind_apply, PMF.bind_apply]
  apply ENNReal.tsum_le_tsum
  intro a
  gcongr
  exact h a

/-- Aborting on an event can reduce acceptance by at most its probability plus the
uniform difference in the trials that continue. -/
theorem bind_abort_true_le {α : Type} (p : PMF α) (bad : α → Bool)
    (f g : α → PMF Bool) (ε : ℝ≥0∞)
    (h : ∀ a, f a true ≤ g a true + ε) :
    (p.bind f) true ≤
      (p.bind fun a => if bad a then PMF.pure false else g a) true + ε + (p.map bad) true := by
  let error (a : α) : ℝ≥0∞ := ε + if bad a then 1 else 0
  have h1 : ∀ a, f a true ≤ (if bad a then PMF.pure false else g a) true + error a := by
    intro a
    cases hb : bad a
    · simpa [hb,error] using h a
    · simpa [hb,error] using ((f a).coe_le_one true).trans
        (show (1 : ℝ≥0∞) ≤ ε + 1 from le_add_self)
  have hs : (∑' a, p a * (if bad a then (1 : ℝ≥0∞) else 0)) = (p.map bad) true := by
    rw [PMF.map_apply]
    apply tsum_congr
    intro a
    cases bad a <;> simp
  have hsum : (∑' a, p a * error a) = ε + (p.map bad) true := by
    simp only [error,mul_add,ENNReal.tsum_add, ENNReal.tsum_mul_right,p.tsum_coe,one_mul,hs]
  rw [add_assoc, ← hsum]
  exact bind_true_le_add_average p f _ error h1

end PPSLattice

namespace PPSLattice

/-- A uniform per-query event bound telescopes over the adaptive run. The bound
holds for arbitrary previous state and challenger input. -/
theorem ppsRunAbortQuery_bounds (E : PPS) (A : RestrictedDec.Adversary)
    (lam N : ℕ) (crs msk : Str) (istar : ℕ) (payload : Bool) (reject : Str → Bool)
    (ε : ℝ≥0∞)
    (hReject : ∀ i mu, i ∈ Finset.Icc 1 N → i ≠ istar → mu.length = lam →
      ((E.skEnc lam N crs msk i mu).map reject) true ≤ ε) :
    ∀ (fuel : ℕ) (s input : Str),
      (ppsRunAbortQuery E A lam N crs msk istar payload reject fuel s input) true ≤
        (ppsRun E A lam N crs msk istar payload fuel s input) true ∧
      (ppsRun E A lam N crs msk istar payload fuel s input) true ≤
        (ppsRunAbortQuery E A lam N crs msk istar payload reject fuel s input) true +
          (fuel : ℝ≥0∞) * ε := by
  intro fuel
  induction fuel with
  | zero =>
    intro s input
    simp [ppsRun,ppsRunAbortQuery]
  | succ fuel ih =>
    intro s input
    let old (st feedback : Str) := ppsRun E A lam N crs msk istar payload fuel st feedback
    let new (st feedback : Str) :=
      ppsRunAbortQuery E A lam N crs msk istar payload reject fuel st feedback
    let bound : ℝ≥0∞ := (fuel : ℝ≥0∞) * ε + ε
    let setAnswer (st : Str) (S : Finset ℕ) : PMF Bool :=
      if S ⊆ Finset.Icc 1 N ∧ ((payload = true ∧ istar ∉ S) ∨ (payload = false ∧ istar ∈ S))
      then (E.kgen lam N crs msk S).bind fun sk =>
        match fuel with
        | 0 => PMF.uniformOfFintype Bool
        | _ + 1 =>
          (A.activate lam st sk).bind fun r' =>
            match decPMove r'.2 with
            | .guess b' => PMF.pure b'
            | _ => PMF.uniformOfFintype Bool
      else PMF.uniformOfFintype Bool
    let oldStep (r : Str × Str) : PMF Bool :=
      match decPMove r.2 with
      | .query i mu =>
        if i ∈ Finset.Icc 1 N ∧ i ≠ istar ∧ mu.length = lam then
          (E.skEnc lam N crs msk i mu).bind (old r.1)
        else old r.1 []
      | .setS S => setAnswer r.1 S
      | .guess _ => PMF.uniformOfFintype Bool
    let newStep (r : Str × Str) : PMF Bool :=
      match decPMove r.2 with
      | .query i mu =>
        if i ∈ Finset.Icc 1 N ∧ i ≠ istar ∧ mu.length = lam then
          (E.skEnc lam N crs msk i mu).bind fun ct =>
            if reject ct then PMF.pure false else new r.1 ct
        else new r.1 []
      | .setS S => setAnswer r.1 S
      | .guess _ => PMF.uniformOfFintype Bool
    have hStep (r : Str × Str) :
        newStep r true ≤ oldStep r true ∧ oldStep r true ≤ newStep r true + bound := by
      cases hmove : decPMove r.2 with
      | guess b =>
        simp only [oldStep,newStep,hmove]
        exact ⟨le_rfl, le_self_add⟩
      | setS S =>
        simp only [oldStep,newStep,hmove]
        exact ⟨le_rfl, le_self_add⟩
      | query i mu =>
        by_cases hvalid : i ∈ Finset.Icc 1 N ∧ i ≠ istar ∧ mu.length = lam
        · simp only [oldStep,newStep,hmove,if_pos hvalid]
          constructor
          · apply bind_true_mono
            intro ct
            split
            · simp [PMF.pure_apply]
            · exact (ih r.1 ct).1
          · have h := bind_abort_true_le (E.skEnc lam N crs msk i mu) reject
              (old r.1) (new r.1) ((fuel : ℝ≥0∞) * ε) (fun ct => (ih r.1 ct).2)
            exact h.trans (by
              dsimp [bound]
              rw [← add_assoc]
              gcongr
              exact hReject i mu hvalid.1 hvalid.2.1 hvalid.2.2)
        · simp only [oldStep,newStep,hmove,if_neg hvalid]
          exact ⟨(ih r.1 []).1, (ih r.1 []).2.trans
            (by dsimp [bound]; rw [← add_assoc]; exact le_self_add)⟩
    have hbound : ((fuel + 1 : ℕ) : ℝ≥0∞) * ε = bound := by
      simp only [bound, Nat.cast_succ, add_mul, one_mul]
    have hNew :
        ppsRunAbortQuery E A lam N crs msk istar payload reject (fuel + 1) s input =
          (A.activate lam s input).bind newStep := by
      rw [ppsRunAbortQuery]
      apply congrArg (fun f : Str × Str → PMF Bool => (A.activate lam s input).bind f)
      funext r
      cases hmove : decPMove r.2 <;> simp only [newStep,hmove,new,setAnswer]
      cases fuel <;> rfl
    have hOld :
        ppsRun E A lam N crs msk istar payload (fuel + 1) s input =
          (A.activate lam s input).bind oldStep := by
      rw [ppsRun]
      apply congrArg (fun f : Str × Str → PMF Bool => (A.activate lam s input).bind f)
      funext r
      cases hmove : decPMove r.2 <;> simp only [oldStep,hmove,old,setAnswer]
      cases fuel <;> rfl
    have hLower := bind_true_mono (A.activate lam s input) newStep oldStep (fun r => (hStep r).1)
    have hUpper := bind_true_le_add_uniform (A.activate lam s input) oldStep newStep bound
      (fun r => (hStep r).2)
    rw [hbound,hNew,hOld]
    exact ⟨hLower,hUpper⟩

end PPSLattice

namespace PPSLattice

/-- The nonce component of every secret-key encryption is freshly uniform,
even conditioned on the already chosen key, query and message. -/
theorem construction46_skEnc_nonce (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (lam N : ℕ) (crs msk : Str) (i : ℕ) (mu : Str) :
    (((construction46 P K sC H F G).skEnc lam N crs msk i mu).map ciphertextNonce) =
      AvgPHETH.uniformDist lam := by
  unfold construction46
  have hid (p : PMF Str) : p.map (fun t : Str => t) = p := PMF.map_id p
  simp only [PMF.map_bind, PMF.map_comp, ciphertextNonce, Function.comp_def,
    BeyondDS.untup_tup_checked, List.getD_cons_zero, hid, PMF.bind_const]

private theorem uniformDist_point_le (lam : ℕ) (nonce : Str) :
    AvgPHETH.uniformDist lam nonce ≤ ((2 : ℝ≥0∞) ^ lam)⁻¹ := by
  classical
  rw [AvgPHETH.uniformDist, PMF.map_apply]
  have uniform : ∀ x : Fin lam → Bool,
      PMF.uniformOfFintype (Fin lam → Bool) x = ((2 : ℝ≥0∞) ^ lam)⁻¹ := by
    intro x
    simp
  by_cases h : ∃ x : Fin lam → Bool, List.ofFn x = nonce
  · obtain ⟨x,hx⟩ := h
    rw [tsum_eq_single x]
    · rw [hx, if_pos rfl, uniform]
    · intro y hy
      have hy' : nonce ≠ List.ofFn y := by
        intro heq
        exact hy (List.ofFn_injective (heq.symm.trans hx.symm))
      simp [hy']
  · calc
      _ = ∑' _ : Fin lam → Bool, (0 : ℝ≥0∞) := by
        apply tsum_congr
        intro x
        split
        · rename_i hx
          exact (h ⟨x,hx.symm⟩).elim
        · rfl
      _ ≤ _ := by simp

/-- Every fixed nonce is hit by a construction query with probability at most two
to the negative security parameter. -/
theorem construction46_nonce_collision_prob (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (lam N : ℕ) (crs msk : Str) (i : ℕ) (mu nonce : Str) :
    (((construction46 P K sC H F G).skEnc lam N crs msk i mu).map
      (fun ct => decide (ciphertextNonce ct = nonce))) true ≤ ((2 : ℝ≥0∞) ^ lam)⁻¹ := by
  have hm :
      ((construction46 P K sC H F G).skEnc lam N crs msk i mu).map
          (fun ct => decide (ciphertextNonce ct = nonce)) =
        ((((construction46 P K sC H F G).skEnc lam N crs msk i mu).map
            ciphertextNonce).map (fun t => decide (t = nonce))) := by
    rw [PMF.map_comp]
    rfl
  rw [hm, construction46_skEnc_nonce, PMF.map_apply, tsum_eq_single nonce]
  · simpa using uniformDist_point_le lam nonce
  · intro t ht
    simp [ht]

/-- The exact query-abort rule used in the mode and payload hybrids has the stated
union bound on any fixed-challenge continuation. -/
theorem construction46_nonce_abort_bounds (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (A : RestrictedDec.Adversary) (lam N : ℕ) (crs msk : Str)
    (istar : ℕ) (payload : Bool) (nonce : Str) (fuel : ℕ) (s input : Str) :
    let E := construction46 P K sC H F G
    let run := ppsRun E A lam N crs msk istar payload fuel s input
    let cut := ppsRunAbortQuery E A lam N crs msk istar payload
      (fun ct => decide (ciphertextNonce ct = nonce)) fuel s input
    cut true ≤ run true ∧ run true ≤ cut true + (fuel : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ lam)⁻¹ := by
  exact ppsRunAbortQuery_bounds _ _ _ _ _ _ _ _ _ _
    (fun i mu _ _ _ => construction46_nonce_collision_prob P K sC H F G lam N crs msk i mu nonce)
    fuel s input

end PPSLattice

namespace PPSLattice

private theorem bind_two_bounds {α : Type} (p : PMF α) (f g : α → PMF Bool)
    (ε : ℝ≥0∞) (h : ∀ a, f a true ≤ g a true ∧ g a true ≤ f a true + ε) :
    (p.bind f) true ≤ (p.bind g) true ∧ (p.bind g) true ≤ (p.bind f) true + ε :=
  ⟨bind_true_mono p f g (fun a => (h a).1),
    bind_true_le_add_uniform p g f ε (fun a => (h a).2)⟩

/-- The probability lost by adding the nonce-collision abort to either published
challenge world is bounded by the adversary's query budget times (2^{-λ}). -/
theorem _root_.solution (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (payload : Bool) (A : RestrictedDec.Adversary) (lam : ℕ) (b : Bool) :
    let E := construction46 P K sC H F G
    let g := ppsGuess payload E A lam b
    let f := ppsGuessAbortNonce payload E A lam b
    f true ≤ g true ∧ g true ≤ f true + ((A.p.eval lam : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞)^lam)⁻¹ := by
  dsimp only
  unfold ppsGuess ppsGuessAbortNonce
  apply bind_two_bounds
  intro r
  -- The same first message and challenge ciphertext are sampled in both games.
  dsimp only [ppsGuessFromInitial]
  by_cases hadm : decBin ((BeyondDS.untup r.2).getD 1 []) ∈
      Finset.Icc 1 (decBin ((BeyondDS.untup r.2).getD 0 [])) ∧
      (payload = true → ((BeyondDS.untup r.2).getD 2 []).length = lam)
  · simp only [if_pos hadm]
    apply bind_two_bounds
    intro crs
    apply bind_two_bounds
    intro msk
    apply bind_two_bounds
    intro ct
    exact construction46_nonce_abort_bounds P K sC H F G A lam _ crs msk _ payload
      (ciphertextNonce ct) (A.p.eval lam) r.1 (BeyondDS.tup [crs,ct])
  · simp only [if_neg hadm]
    exact ⟨le_rfl,le_self_add⟩

end PPSLattice

#print axioms solution
