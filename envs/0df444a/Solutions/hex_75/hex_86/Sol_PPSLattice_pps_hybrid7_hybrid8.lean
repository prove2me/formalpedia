-- Prove2me | solution 1 for PPSLattice.pps_hybrid7_hybrid8
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T23:03:44.245227+00:00
-- url     : https://prove2.me/submissions/f0cbb6df-7b4c-48fb-9d44-08b549ac25ef

import Definitions.hex_34.hex_84.Def_PPSLattice_FourBlockHybridOutput
import Definitions.hex_df.hex_91.Def_PPSLattice_Params_Valid
import Definitions.hex_5d.hex_3f.Def_NoisyOWMPC_Negligible
import Theorems.hex_44.hex_7b.Thm_PPSLattice_round2_uniform_bias
import Theorems.hex_30.hex_65.Thm_PPSLattice_EventApprox_ofReal_error
import Theorems.hex_8b.hex_30.Thm_PPSLattice_EventApprox_bind_point
import Theorems.hex_58.hex_62.Thm_PPSLattice_EventApprox_iidVec_bound
import Definitions.hex_91.hex_1f.Def_BeyondDS_tup

open QAlgorithms.Complexity
open scoped ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000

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

private def xorBitEquiv (n : ℕ) (mask : Str) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun f i := xor (mask.getD i.val false) (f i)
  invFun f i := xor (mask.getD i.val false) (f i)
  left_inv f := by
    funext i
    change xor (mask.getD i.val false) (xor (mask.getD i.val false) (f i)) = f i
    cases mask.getD i.val false <;> cases f i <;> rfl
  right_inv f := by
    funext i
    change xor (mask.getD i.val false) (xor (mask.getD i.val false) (f i)) = f i
    cases mask.getD i.val false <;> cases f i <;> rfl

private theorem uniform_map_equiv {α : Type} [Fintype α] [Nonempty α] (e : α ≃ α) :
    (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype α := by
  classical
  apply PMF.ext
  intro x
  rw [PMF.map_apply, tsum_eq_single (e.symm x)]
  · simp
  · intro i hi
    have hne : x ≠ e i := fun h => hi (by rw [h, e.symm_apply_apply])
    simp [hne]

private theorem xorStr_ofFn (mask : Str) (n : ℕ) (h : mask.length = n) (f : Fin n → Bool) :
    xorStr mask (List.ofFn f) = List.ofFn (xorBitEquiv n mask f) := by
  apply List.ext_getElem
  · simp [xorStr,h]
  · intro i hi hj
    have hiMask : i < mask.length := by simpa [h] using hj
    simp only [xorStr, List.getElem_zipWith, List.getElem_ofFn, xorBitEquiv, Equiv.coe_fn_mk]
    rw [List.getD_eq_getElem _ _ hiMask]

/-- XOR with any fixed mask preserves the uniform distribution on words of the same width. -/
theorem uniformDist_map_xorStr (mask : Str) (n : ℕ) (h : mask.length = n) :
    (AvgPHETH.uniformDist n).map (xorStr mask) = AvgPHETH.uniformDist n := by
  unfold AvgPHETH.uniformDist
  calc
    _ = ((PMF.uniformOfFintype (Fin n → Bool)).map (xorBitEquiv n mask)).map List.ofFn := by
      rw [PMF.map_comp, PMF.map_comp]
      congr 1
      funext f
      exact xorStr_ofFn mask n h f
    _ = _ := by rw [uniform_map_equiv]

theorem uniformDist_support_length {n : ℕ} {w : Str} (hw : w ∈ (AvgPHETH.uniformDist n).support) :
    w.length = n := by
  unfold AvgPHETH.uniformDist at hw
  rw [PMF.support_map] at hw
  obtain ⟨f,_,h⟩ := hw
  rw [← h, List.length_ofFn]

/-- A fresh uniform payload remains uniform under masks that depend on a separately
sampled uniform nonce. This is the final uniform-ciphertext step in both PPS hybrids. -/
theorem uniform_nonce_mask_ciphertext (lam L : ℕ) (mask : Str → Str)
    (hMask : ∀ t : Str, t.length = lam → (mask t).length = L) :
    ((AvgPHETH.uniformDist lam).bind fun t =>
      (AvgPHETH.uniformDist L).map fun data => BeyondDS.tup [t, xorStr (mask t) data]) =
    ((AvgPHETH.uniformDist lam).bind fun t =>
      (AvgPHETH.uniformDist L).map fun data => BeyondDS.tup [t, data]) := by
  apply PMF.ext
  intro ciphertext
  rw [PMF.bind_apply, PMF.bind_apply]
  apply tsum_congr
  intro t
  by_cases ht : t ∈ (AvgPHETH.uniformDist lam).support
  · have hwidth := hMask t (uniformDist_support_length ht)
    have hdist :
        (AvgPHETH.uniformDist L).map (fun data => BeyondDS.tup [t, xorStr (mask t) data]) =
          (AvgPHETH.uniformDist L).map (fun data => BeyondDS.tup [t, data]) := by
      calc
        _ = ((AvgPHETH.uniformDist L).map (xorStr (mask t))).map
              (fun data => BeyondDS.tup [t, data]) := by simp only [PMF.map_comp, Function.comp_def]
        _ = _ := by rw [uniformDist_map_xorStr _ _ hwidth]
    rw [hdist]
  · have hz : AvgPHETH.uniformDist lam t = 0 := not_not.mp (by
      simpa only [PMF.mem_support_iff] using ht)
    simp only [hz, zero_mul]

open scoped ENNReal

private theorem map_apply_at_of_injective {α β : Type} (f : α → β) (p : PMF α)
    (h : Function.Injective f) (a : α) :
    (p.map f) (f a) = p a := by
  classical
  rw [PMF.map_apply, tsum_eq_single a]
  · simp
  · intro b hb
    exact if_neg (fun he => hb (h he).symm)

theorem map_uniformOfFintype_equiv {α β : Type}
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (e : α ≃ β) :
    (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  ext b
  obtain ⟨a, rfl⟩ := e.surjective b
  rw [map_apply_at_of_injective _ _ e.injective,
    PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply, Fintype.card_congr e]

theorem iidVec_uniformOfFintype {α : Type} [Fintype α] [Nonempty α] (n : ℕ) :
    iidVec (PMF.uniformOfFintype α) n = PMF.uniformOfFintype (Fin n → α) := by
  classical
  induction n with
  | zero =>
    ext w
    simp [iidVec, PMF.pure_apply, PMF.uniformOfFintype_apply, Subsingleton.elim w Fin.elim0]
  | succ n ih =>
    ext w
    rw [iidVec, PMF.bind_apply, tsum_eq_single (w 0)]
    · have hc : Function.Injective (Fin.cons (α := fun _ : Fin (n+1) => α) (w 0) : (Fin n → α) → Fin (n+1) → α) := by
        intro a b h
        simpa only [Fin.tail_cons] using congrArg Fin.tail h
      have hm :
          ((iidVec (PMF.uniformOfFintype α) n).map (Fin.cons (w 0))) w =
            iidVec (PMF.uniformOfFintype α) n (Fin.tail w) := by
        conv_lhs => rw [← Fin.cons_self_tail w]
        exact map_apply_at_of_injective _ _ hc _
      rw [hm, ih, PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply,
        PMF.uniformOfFintype_apply]
      simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, pow_succ]
      simp only [Nat.cast_mul, Nat.cast_pow]
      rw [ENNReal.mul_inv] <;> simp [mul_comm]
    · intro a ha
      have hz : ((iidVec (PMF.uniformOfFintype α) n).map (Fin.cons a)) w = 0 := by
        apply (PMF.apply_eq_zero_iff _ _).mpr
        intro hw
        obtain ⟨v, _, hv⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
        apply ha
        simpa only [Fin.cons_zero] using congrFun hv 0
      rw [hz, mul_zero]

theorem uniformZq_is_uniform (q : ℕ) [NeZero q] :
    uniformZq q = PMF.uniformOfFintype (ZMod q) := by
  classical
  have hn : (Finset.range q).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero (NeZero.ne q))⟩
  ext a
  rw [uniformZq, MinSumClust.unifOr, dif_pos hn, PMF.map_apply,
    tsum_eq_single a.val]
  · simp [PMF.uniformOfFinset_apply, ZMod.val_lt a,
      PMF.uniformOfFintype_apply, ZMod.card]
  · intro b hb
    by_cases h : b < q
    · apply if_neg
      intro he
      apply hb
      rw [he, ZMod.val_natCast_of_lt h]
    · simp [PMF.uniformOfFinset_apply, h]

private theorem uniformVector_map_equiv {q n : ℕ} [NeZero q]
    (e : (Fin n → ZMod q) ≃ (Fin n → ZMod q)) :
    (iidVec (uniformZq q) n).map e = iidVec (uniformZq q) n := by
  rw [uniformZq_is_uniform, iidVec_uniformOfFintype]
  exact map_uniformOfFintype_equiv e

private def vectorAddEquiv {q n : ℕ} (fixed : Fin n → ZMod q) :
    (Fin n → ZMod q) ≃ (Fin n → ZMod q) where
  toFun tag := fixed + tag
  invFun result := result - fixed
  left_inv tag := add_sub_cancel_left fixed tag
  right_inv result := by
    change fixed + (result - fixed) = result
    abel

private def vectorSubEquiv {q n : ℕ} (fixed : Fin n → ZMod q) :
    (Fin n → ZMod q) ≃ (Fin n → ZMod q) where
  toFun x := fixed - x
  invFun x := fixed - x
  left_inv x := sub_sub_cancel fixed x
  right_inv x := sub_sub_cancel fixed x

/-- The mode hybrid can replace the masked rounded tag and uniformly translated
field-vector coordinates by two independent uniform draws, exactly. -/
theorem modeTag_uniform_pair {q n : ℕ} [NeZero q] (fixed : Fin n → ZMod q) :
    ((iidVec (uniformZq q) n).bind fun tag =>
      (AvgPHETH.uniformDist n).map fun mu =>
        (fixed + tag, xorStr (List.ofFn fun j => round2 (tag j)) mu)) =
    ((iidVec (uniformZq q) n).bind fun d =>
      (AvgPHETH.uniformDist n).map fun h => (d, h)) := by
  trans (iidVec (uniformZq q) n).bind fun tag =>
    (AvgPHETH.uniformDist n).map fun h => (fixed + tag, h)
  · congr 1
    funext tag
    let round := List.ofFn fun j => round2 (tag j)
    change ((AvgPHETH.uniformDist n).map (Prod.mk (fixed + tag) ∘ xorStr round)) = _
    rw [← PMF.map_comp, uniformDist_map_xorStr round n (by simp [round])]
  · let rest (d : Fin n → ZMod q) := (AvgPHETH.uniformDist n).map (Prod.mk d)
    change ((iidVec (uniformZq q) n).bind (rest ∘ vectorAddEquiv fixed)) = _
    rw [← PMF.bind_map, uniformVector_map_equiv]

/-- In the payload hybrid, the independent uniform subtractive mask makes the
field-vector coordinates uniform even after conditioning on the entire tag. -/
theorem payloadTag_uniform_coordinates {q n : ℕ} [NeZero q]
    (tagLaw : PMF (Fin n → ZMod q)) (fixed : Fin n → ZMod q) (mu : Str) :
    (tagLaw.bind fun tag =>
      (iidVec (uniformZq q) n).map fun u =>
        (fixed + tag - u, xorStr (List.ofFn fun j => round2 (tag j)) mu)) =
    (tagLaw.bind fun tag =>
      (iidVec (uniformZq q) n).map fun d =>
        (d, xorStr (List.ofFn fun j => round2 (tag j)) mu)) := by
  congr 1
  funext tag
  let h := xorStr (List.ofFn fun j => round2 (tag j)) mu
  change (iidVec (uniformZq q) n).map ((fun d => (d,h)) ∘ vectorSubEquiv (fixed + tag)) = _
  rw [← PMF.map_comp, uniformVector_map_equiv]


namespace EventApprox

private theorem eventSymm {α : Type} {p q : PMF α} {e : ℝ≥0∞} (h : EventApprox p q e) :
    EventApprox q p e := fun S => ⟨(h S).2,(h S).1⟩

private theorem eventMap {α β : Type} {p q : PMF α} {e : ℝ≥0∞} (h : EventApprox p q e)
    (f : α → β) : EventApprox (p.map f) (q.map f) e := by
  intro S
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  exact h (f ⁻¹' S)

end EventApprox


private theorem bool_mass_sum (p : PMF Bool) : (p false).toReal + (p true).toReal = 1 := by
  rw [← ENNReal.toReal_add (p.apply_ne_top false) (p.apply_ne_top true)]
  have h : p false + p true = 1 := by
    simpa only [tsum_fintype, Fintype.sum_bool, add_comm] using p.tsum_coe
  rw [h, ENNReal.toReal_one]

private theorem bool_event_cases (S : Set Bool) :
    S = ∅ ∨ S = {false} ∨ S = {true} ∨ S = Set.univ := by
  classical
  by_cases hf : false ∈ S <;> by_cases ht : true ∈ S
  · right; right; right
    ext b
    cases b <;> simp [hf, ht]
  · right; left
    ext b
    cases b <;> simp [hf, ht]
  · right; right; left
    ext b
    cases b <;> simp [hf, ht]
  · left
    ext b
    cases b <;> simp [hf, ht]

private theorem bool_eventApprox_of_true_bias (p r : PMF Bool) (ε : ℝ) (he : 0 ≤ ε)
    (h : |(p true).toReal - (r true).toReal| ≤ ε) :
    EventApprox p r (ENNReal.ofReal ε) := by
  apply EventApprox.ofReal_error he
  intro S
  rcases bool_event_cases S with hs | hs | hs | hs
  · rw [hs]
    simpa using he
  · rw [hs, PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton]
    have hs' : (p false).toReal - (r false).toReal = -((p true).toReal - (r true).toReal) := by
      linarith [bool_mass_sum p, bool_mass_sum r]
    simpa only [hs', abs_neg] using h
  · rw [hs, PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton]
    exact h
  · rw [hs]
    have hmass (law : PMF Bool) : law.toOuterMeasure Set.univ = 1 := by
      rw [PMF.toOuterMeasure_apply]
      simpa only [Set.indicator_univ] using law.tsum_coe
    rw [hmass, hmass, sub_self, abs_zero]
    exact he

private theorem uniformZq_map_round2_gap (q : ℕ) [NeZero q] :
    EventApprox ((uniformZq q).map round2) (PMF.uniformOfFintype Bool)
      (ENNReal.ofReal (1 / (2*(q : ℝ)))) := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have : Nonempty (Fin q) := ⟨⟨0,hq⟩⟩
  let e : Fin q ≃ ZMod q :=
    { toFun := fun f => (f.val : ZMod q)
      invFun := fun z => ⟨z.val,ZMod.val_lt _⟩
      left_inv := fun f => Fin.ext (ZMod.val_natCast_of_lt f.isLt)
      right_inv := ZMod.natCast_zmod_val }
  have hh := round2_uniform_bias q hq
  apply bool_eventApprox_of_true_bias _ _ _ (by positivity)
  rw [uniformZq_is_uniform, PMF.uniformOfFintype_apply]
  have hTwo : ((Fintype.card Bool : ℝ≥0∞)⁻¹).toReal = 1/2 := by norm_num
  rw [hTwo]
  rw [show (fun x : Fin q => round2 (x.val : ZMod q)) =
      round2 ∘ e by rfl,
    ← PMF.map_comp, map_uniformOfFintype_equiv] at hh
  exact hh

private theorem iidVec_map_coordinates {α β : Type} (p : PMF α) (f : α → β) (n : ℕ) :
    (iidVec p n).map (fun v i => f (v i)) = iidVec (p.map f) n := by
  induction n with
  | zero =>
    simp only [iidVec, PMF.pure_map]
    congr 1
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    simp only [iidVec, PMF.map_bind, PMF.bind_map, PMF.map_comp]
    congr 1
    funext a
    rw [← ih]
    simp only [Function.comp_apply, PMF.map_comp]
    congr 1
    funext v i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- The rounded-word law used in the payload challenge has an event error at
most `n/(2q)` after any fixed Boolean mask of the correct length. -/
theorem payloadRoundedTag_word_gap (q n : ℕ) [NeZero q] (message : Str)
    (hm : message.length = n) :
    EventApprox
      ((iidVec (uniformZq q) n).map (fun tag => xorStr (List.ofFn fun j => round2 (tag j)) message))
      (AvgPHETH.uniformDist n)
      ((n : ℝ≥0∞) * ENNReal.ofReal (1 / (2*(q : ℝ)))) := by
  have hVec := (uniformZq_map_round2_gap q).iidVec_bound n
  rw [← iidVec_map_coordinates] at hVec
  have hWord := hVec.eventMap (fun bits : Fin n → Bool => xorStr (List.ofFn bits) message)
  rw [PMF.map_comp, iidVec_uniformOfFintype] at hWord
  have hFlip (bits : Fin n → Bool) : xorStr (List.ofFn bits) message = xorStr message (List.ofFn bits) := by
    apply List.ext_getElem
    · simp [xorStr, min_comm]
    · intro i hi hj
      simp only [xorStr, List.getElem_zipWith, List.getElem_ofFn]
      exact Bool.xor_comm _ _
  simp only [Function.comp_def] at hWord
  simp only [hFlip] at hWord
  have hUniform :
      (PMF.uniformOfFintype (Fin n → Bool)).map (fun bits => xorStr message (List.ofFn bits)) =
        AvgPHETH.uniformDist n := by
    change (PMF.uniformOfFintype (Fin n → Bool)).map (xorStr message ∘ List.ofFn) = _
    rw [← PMF.map_comp, ← AvgPHETH.uniformDist, uniformDist_map_xorStr message n hm]
  rw [hUniform] at hWord
  simpa only [hFlip] using hWord

private theorem bind_eq_on_support {α β : Type} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  rw [PMF.bind_apply, PMF.bind_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [(PMF.apply_eq_zero_iff p a).2 ha,zero_mul,zero_mul]

private theorem bind_tag_pair {q lam : ℕ} [NeZero q] (fixed : Fin lam → ZMod q)
    (finish : (Fin lam → ZMod q) × Str → PMF Str) :
    ((AvgPHETH.uniformDist lam).bind fun mu =>
      (iidVec (uniformZq q) lam).bind fun tag =>
        finish (fixed + tag, List.ofFn fun j => xor (round2 (tag j)) (mu.getD j false))) =
    ((iidVec (uniformZq q) lam).bind fun d =>
      (AvgPHETH.uniformDist lam).bind fun h => finish (d,h)) := by
  trans (AvgPHETH.uniformDist lam).bind fun mu =>
    (iidVec (uniformZq q) lam).bind fun tag =>
      finish (fixed + tag, xorStr (List.ofFn fun j => round2 (tag j)) mu)
  · apply bind_eq_on_support
    intro mu hm
    congr 1
    funext tag
    rw [xorStr_roundTag_eq tag mu (uniformDist_support_length hm)]
  · rw [PMF.bind_comm]
    have hp := congrArg (fun law : PMF ((Fin lam → ZMod q) × Str) => law.bind finish)
      (modeTag_uniform_pair fixed)
    simpa only [PMF.bind_bind, PMF.bind_map, Function.comp_def] using hp

/-- Mode indistinguishability, Hybrid 7 to Hybrid 8, at every conditional setup
and chosen recipient set. -/
theorem ppsUniformVectorOutput_mode_eq_fourBlocks (P : Params) (H : HomEval)
    (lam N istar : ℕ) (crs muA : Str) (S : Finset ℕ) (hq : P.q lam N ≠ 0) :
    ppsUniformVectorOutput P H false lam N istar crs muA
      (iidVec (uniformZq (P.q lam N)) lam) S = ppsUniformFourBlocks P lam N := by
  have : NeZero (P.q lam N) := ⟨hq⟩
  unfold ppsUniformVectorOutput ppsUniformFourBlocks
  dsimp only
  simp only [Bool.false_eq_true, if_false, PMF.pure_bind, sub_zero]
  congr 1
  funext c
  congr 1
  funext Pm
  let q := P.q lam N
  let m := P.m lam N
  let n := P.n lam N
  let a := Nat.clog 2 N * m
  let A := decMat q n a crs
  let HS := H.evalFX q n m (Nat.clog 2 N) A (memCircuit N S) (encvec N istar)
  let base (et : Fin lam → ZMod q) (j : Fin lam) :=
    (∑ k : Fin a, c k * (HS * gadgetInv q n m Pm) k j) + et j
  let finish (pair : (Fin lam → ZMod q) × Str) := packPPSBlocks c Pm pair.1 pair.2
  change _ = ((iidVec (uniformZq q) lam).bind fun d =>
    (AvgPHETH.uniformDist lam).bind fun h => finish (d,h))
  let errors := iidVec ((unifInt ⌊Real.sqrt m * P.chit lam N⌋₊).map
    fun z : ℤ => (z : ZMod q)) lam
  change (errors.bind fun et =>
      (AvgPHETH.uniformDist lam).bind fun mu =>
        (iidVec (uniformZq q) lam).bind fun tag =>
          finish (base et + tag, List.ofFn fun j => xor (round2 (tag j)) (mu.getD j false))) = _
  simp only [bind_tag_pair, PMF.bind_const]

/-- A middle-hybrid run can request its challenge key at most once. A uniform
pointwise bound on that single law therefore survives all adaptive query steps
with no factor for the number of allowed queries. -/
theorem runMiddleHybrid_key_gap (E : PPS) (A : RestrictedDec.Adversary)
    (lam N : ℕ) (crs msk : Str) (istar : ℕ) (payload : Bool) (nonce : Str)
    (keyLaw keyLaw' : Finset ℕ → PMF Str) (ε : ℝ≥0∞)
    (hLaw : ∀ (S : Finset ℕ), S ⊆ Finset.Icc 1 N →
      ((payload = true ∧ istar ∉ S) ∨ (payload = false ∧ istar ∈ S)) →
      ∀ (test : Str → PMF Bool),
        ((keyLaw S).bind test) true ≤ ((keyLaw' S).bind test) true + ε) :
    ∀ (fuel : ℕ) (state input : Str),
      (runMiddleHybrid E A lam N crs msk istar payload nonce keyLaw fuel state input) true ≤
      (runMiddleHybrid E A lam N crs msk istar payload nonce keyLaw' fuel state input) true + ε := by
  intro fuel
  induction fuel with
  | zero =>
    intro state input
    exact le_self_add
  | succ fuel ih =>
    intro state input
    unfold runMiddleHybrid
    rw [ppsRunAbortQuery,ppsRunAbortQuery]
    apply bind_true_le_add_uniform
    intro reply
    cases decPMove reply.2 with
    | guess guess =>
      exact le_self_add
    | query i mu =>
      by_cases hQuery : i ∈ Finset.Icc 1 N ∧ i ≠ istar ∧ mu.length = lam
      · simp only [if_pos hQuery]
        apply bind_true_le_add_uniform
        intro ct
        by_cases hit : decide (ciphertextNonce ct = nonce) = true
        · simp only [if_pos hit]
          exact le_self_add
        · simp only [if_neg hit]
          exact ih reply.1 ct
      · simp only [if_neg hQuery]
        exact ih reply.1 []
    | setS S =>
      by_cases valid :
          S ⊆ Finset.Icc 1 N ∧ ((payload = true ∧ istar ∉ S) ∨ (payload = false ∧ istar ∈ S))
      · simp only [if_pos valid]
        exact hLaw S valid.1 valid.2 _
      · simp only [if_neg valid]
        exact le_self_add

/-- A statistical estimate for the raw simulated output survives the actual
garbling and equivocation calls, key formatting, and adversary's last activation. -/
theorem middleKeyLaw_raw_gap (G : Garb) (F : SEPRF) (equivKey gk maskedChallenge : Str)
    (input garbInput : Finset ℕ → Str) (rawLaw rawLaw' : Finset ℕ → PMF Str)
    (S : Finset ℕ) (ε : ℝ≥0∞)
    (hRaw : ∀ (test : Str → PMF Bool),
      ((rawLaw S).bind test) true ≤ ((rawLaw' S).bind test) true + ε)
    (test : Str → PMF Bool) :
    ((middleKeyLaw G F equivKey gk maskedChallenge input garbInput rawLaw S).bind test) true ≤
    ((middleKeyLaw G F equivKey gk maskedChallenge input garbInput rawLaw' S).bind test) true + ε := by
  unfold middleKeyLaw
  rw [PMF.bind_bind, PMF.bind_bind]
  exact hRaw _

/-- Fixed-parameter raw-output equality can be lifted through the adaptive
middle game using the constraints on its initial message. -/
theorem ppsMiddleHybrid_congr (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (payload : Bool) (A : RestrictedDec.Adversary) (lam : ℕ)
    (left right : ℕ → ℕ → Str → Str → Finset ℕ → PMF Str)
    (h : ∀ N istar, istar ∈ Finset.Icc 1 N →
      ∀ crs muA, (payload = true → muA.length = lam) →
      left N istar crs muA = right N istar crs muA) :
    ppsMiddleHybrid P K sC H F G payload A lam left =
      ppsMiddleHybrid P K sC H F G payload A lam right := by
  unfold ppsMiddleHybrid
  congr 1
  funext initial
  dsimp only
  by_cases hInit : decBin ((BeyondDS.untup initial.2).getD 1 []) ∈
      Finset.Icc 1 (decBin ((BeyondDS.untup initial.2).getD 0 [])) ∧
      (payload = true → ((BeyondDS.untup initial.2).getD 2 []).length = lam)
  · simp only [if_pos hInit]
    congr 1
    funext nonce
    congr 1
    funext crs
    rw [h _ _ hInit.1 crs _ hInit.2]
  · simp only [if_neg hInit]

/-- In the mode experiment, the exact full Hybrid 7 and Hybrid 8 give the same
adversary output distribution for valid parameters. -/
theorem pps_mode_hybrid7_eq_hybrid8 (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ)
    (H : HomEval) (F : SEPRF) (G : Garb) (A : RestrictedDec.Adversary) (lam : ℕ) :
    ppsHybridUniformVector P K sC H F G false A lam
        (fun N => iidVec (uniformZq (P.q lam N)) lam) =
      ppsMiddleHybrid P K sC H F G false A lam (fun N _ _ _ _ => ppsUniformFourBlocks P lam N) := by
  unfold ppsHybridUniformVector
  apply ppsMiddleHybrid_congr
  intro N istar hI crs muA _
  funext S
  have hN := (Finset.mem_Icc.mp hI).1.trans (Finset.mem_Icc.mp hI).2
  exact ppsUniformVectorOutput_mode_eq_fourBlocks P H lam N istar crs muA S
    (hP.1 lam N hN).1.ne_zero

private theorem payload_pair_gap {q lam : ℕ} [NeZero q] (fixed : Fin lam → ZMod q)
    (mu : Str) (hm : mu.length = lam) (finish : (Fin lam → ZMod q) × Str → PMF Bool) :
    let rounded := ((iidVec (uniformZq q) lam).bind fun u =>
      (iidVec (uniformZq q) lam).bind fun tag =>
        finish (fixed + tag - u, xorStr (List.ofFn fun j => round2 (tag j)) mu)) true
    let fair := ((iidVec (uniformZq q) lam).bind fun d =>
      (AvgPHETH.uniformDist lam).bind fun h => finish (d,h)) true
    let error := (lam : ℝ≥0∞) * ENNReal.ofReal (1 / (2*(q : ℝ)))
    rounded ≤ fair + error ∧ fair ≤ rounded + error := by
  dsimp only
  let tags := iidVec (uniformZq q) lam
  have hp := congrArg (fun law : PMF ((Fin lam → ZMod q) × Str) => law.bind finish)
    (payloadTag_uniform_coordinates tags fixed mu)
  simp only [PMF.bind_bind,PMF.bind_map,Function.comp_def] at hp
  rw [PMF.bind_comm (f := fun u tag => finish
    (fixed + tag - u, xorStr (List.ofFn fun j => round2 (tag j)) mu)), hp]
  let observe (h : Str) := (iidVec (uniformZq q) lam).bind fun d => finish (d,h)
  rw [PMF.bind_comm (f := fun d h => finish (d,h))]
  have h := payloadRoundedTag_word_gap q lam mu hm
  constructor
  · have bound := h.bind_point observe true
    rw [PMF.bind_map] at bound
    exact bound
  · have bound := h.eventSymm.bind_point observe true
    rw [PMF.bind_map] at bound
    exact bound

private theorem bind_pair_gap {α : Type} (p : PMF α) (f g : α → PMF Bool)
    (ε : ℝ≥0∞) (h : ∀ a, (f a) true ≤ (g a) true + ε ∧ (g a) true ≤ (f a) true + ε) :
    (p.bind f) true ≤ (p.bind g) true + ε ∧ (p.bind g) true ≤ (p.bind f) true + ε :=
  ⟨bind_true_le_add_uniform p f g ε (fun a => (h a).1),
   bind_true_le_add_uniform p g f ε (fun a => (h a).2)⟩

/-- Payload Hybrid 7 and Hybrid 8 differ only in the rounded-word bias, even
after any randomized continuation applied to the encoded four blocks. -/
theorem ppsUniformVectorOutput_payload_gap_fourBlocks (P : Params) (H : HomEval)
    (lam N istar : ℕ) (crs muA : Str) (S : Finset ℕ) (hq : P.q lam N ≠ 0)
    (hLen : muA.length = lam) (test : Str → PMF Bool) :
    let rounded := ((ppsUniformVectorOutput P H true lam N istar crs muA
      (iidVec (uniformZq (P.q lam N)) lam) S).bind test) true
    let fair := ((ppsUniformFourBlocks P lam N).bind test) true
    let error := (lam : ℝ≥0∞) * ENNReal.ofReal (1 / (2*(P.q lam N : ℝ)))
    rounded ≤ fair + error ∧ fair ≤ rounded + error := by
  have : NeZero (P.q lam N) := ⟨hq⟩
  unfold ppsUniformVectorOutput ppsUniformFourBlocks
  dsimp only
  simp only [ite_true, PMF.pure_bind, PMF.bind_bind, xorStr_roundTag_eq _ muA hLen]
  apply bind_pair_gap
  intro c
  apply bind_pair_gap
  intro Pm
  let q := P.q lam N
  let m := P.m lam N
  let n := P.n lam N
  let a := Nat.clog 2 N * m
  let A := decMat q n a crs
  let HS := H.evalFX q n m (Nat.clog 2 N) A (memCircuit N S) (encvec N istar)
  let errors := iidVec ((unifInt ⌊Real.sqrt m * P.chit lam N⌋₊).map
    fun z : ℤ => (z : ZMod q)) lam
  let finish (pair : (Fin lam → ZMod q) × Str) := (packPPSBlocks c Pm pair.1 pair.2).bind test
  let fairLaw := (iidVec (uniformZq q) lam).bind fun d =>
    (AvgPHETH.uniformDist lam).bind fun h => finish (d,h)
  let roundedLaw (et : Fin lam → ZMod q) := (iidVec (uniformZq q) lam).bind fun u =>
    (iidVec (uniformZq q) lam).bind fun tag =>
      finish ((fun j => (∑ k : Fin a, c k * (HS * gadgetInv q n m Pm) k j) -
        u j + et j + tag j), xorStr (List.ofFn fun j => round2 (tag j)) muA)
  change (errors.bind roundedLaw) true ≤ fairLaw true + _ ∧
    fairLaw true ≤ (errors.bind roundedLaw) true + _
  rw [← PMF.bind_const errors fairLaw]
  apply bind_pair_gap
  intro et
  let fixed (j : Fin lam) := (∑ k : Fin a, c k * (HS * gadgetInv q n m Pm) k j) + et j
  have hVec (u tag : Fin lam → ZMod q) :
      (fun j => (∑ k : Fin a, c k * (HS * gadgetInv q n m Pm) k j) -
        u j + et j + tag j) = fixed + tag - u := by
    funext j
    change _ = fixed j + tag j - u j
    dsimp only [fixed]
    abel
  unfold roundedLaw
  simp only [hVec]
  exact payload_pair_gap fixed muA hLen finish

theorem real_abs_le_of_probability_bounds (p q : PMF Bool) {ε : ℝ} (hε : 0 ≤ ε)
    (h₁ : p true ≤ q true + ENNReal.ofReal ε)
    (h₂ : q true ≤ p true + ENNReal.ofReal ε) :
    |(p true).toReal - (q true).toReal| ≤ ε := by
  have hp := p.apply_ne_top true
  have hq := q.apply_ne_top true
  have h₁' := (ENNReal.toReal_le_toReal hp
    (ENNReal.add_ne_top.mpr ⟨hq, ENNReal.ofReal_ne_top⟩)).2 h₁
  have h₂' := (ENNReal.toReal_le_toReal hq
    (ENNReal.add_ne_top.mpr ⟨hp, ENNReal.ofReal_ne_top⟩)).2 h₂
  rw [ENNReal.toReal_add hq ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε] at h₁'
  rw [ENNReal.toReal_add hp ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε] at h₂'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A raw challenge-output law can be changed through the common adaptive game
with a uniform bound for each admissible parameter and challenge input. -/
theorem ppsMiddleHybrid_raw_gap (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (payload : Bool) (A : RestrictedDec.Adversary) (lam : ℕ) (ε : ℝ≥0∞)
    (left right : ℕ → ℕ → Str → Str → Finset ℕ → PMF Str)
    (h : ∀ N istar, istar ∈ Finset.Icc 1 N →
      ∀ crs muA, (payload = true → muA.length = lam) →
      ∀ S, S ⊆ Finset.Icc 1 N →
      ((payload = true ∧ istar ∉ S) ∨ (payload = false ∧ istar ∈ S)) →
      ∀ (test : Str → PMF Bool),
      ((left N istar crs muA S).bind test) true ≤ ((right N istar crs muA S).bind test) true + ε) :
    (ppsMiddleHybrid P K sC H F G payload A lam left) true ≤
      (ppsMiddleHybrid P K sC H F G payload A lam right) true + ε := by
  unfold ppsMiddleHybrid
  apply bind_true_le_add_uniform
  intro r
  dsimp only
  by_cases hInit : decBin ((BeyondDS.untup r.2).getD 1 []) ∈
      Finset.Icc 1 (decBin ((BeyondDS.untup r.2).getD 0 [])) ∧
      (payload = true → ((BeyondDS.untup r.2).getD 2 []).length = lam)
  · simp only [if_pos hInit]
    apply bind_true_le_add_uniform
    intro nonce
    apply bind_true_le_add_uniform
    intro crs
    apply bind_true_le_add_uniform
    intro gk
    apply bind_true_le_add_uniform
    intro eqKey
    apply bind_true_le_add_uniform
    intro maskedChallenge
    apply runMiddleHybrid_key_gap
    intro S hS hMembership test
    apply middleKeyLaw_raw_gap
    exact h _ _ hInit.1 crs _ hInit.2 S hS hMembership
  · simp only [if_neg hInit]
    exact le_self_add

private theorem validParams_rounding_uniform_rate (P : Params) (c : ℕ) (hP : P.Valid c)
    (exponent : ℝ) :
    ∃ threshold : ℕ, ∀ lam ≥ threshold, ∀ N ≥ 1,
      (lam : ℝ≥0∞) * ENNReal.ofReal (1 / (2*(P.q lam N : ℝ))) ≤
        ENNReal.ofReal ((lam : ℝ) ^ (-exponent)) := by
  let k := ⌈exponent⌉₊
  obtain ⟨start,hstart⟩ := hP.2.2.2.2 k
  refine ⟨max 1 start, ?_⟩
  intro lam hlam N hN
  have hlam1 : 1 ≤ lam := (le_max_left _ _).trans hlam
  have hlamR : (1 : ℝ) ≤ lam := by exact_mod_cast hlam1
  have hlPos : (0 : ℝ) < lam := by linarith
  have hq : (0 : ℝ) < P.q lam N := by exact_mod_cast (hP.1 lam N hN).1.pos
  have hn := hstart lam ((le_max_right _ _).trans hlam) N hN
  have he : (lam : ℝ) ^ exponent ≤ (lam : ℝ) ^ k := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hlamR (Nat.le_ceil _)
  have hPower := Real.rpow_pos_of_pos hlPos exponent
  rw [← ENNReal.ofReal_natCast lam, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.rpow_neg hlPos.le, ← one_div]
  apply (le_div_iff₀ hPower).mpr
  rw [← mul_div_assoc, div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 2 * P.q lam N)).mpr
  rw [one_mul, mul_one]
  calc
    _ ≤ (lam : ℝ) * (lam : ℝ)^k := mul_le_mul_of_nonneg_left he hlPos.le
    _ ≤ (lam : ℝ)^k * lam * (4 * P.B lam N + 2) := by
      rw [mul_comm (lam : ℝ)]
      apply le_mul_of_one_le_right (by positivity)
      have hB : 0 ≤ (P.B lam N : ℝ) := by positivity
      linarith
    _ ≤ P.q lam N := hn
    _ ≤ _ := by linarith

/-- Lemma 4.29 for the exact adaptive payload game. The rounded-tag output has
negligible distance to a fresh uniform trailer under the mission parameters. -/
theorem pps_payload_hybrid7_hybrid8_negligible (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ)
    (H : HomEval) (F : SEPRF) (G : Garb) (A : RestrictedDec.Adversary) :
    NoisyOWMPC.Negligible fun lam =>
      |((ppsHybridUniformVector P K sC H F G true A lam
        (fun N => iidVec (uniformZq (P.q lam N)) lam)) true).toReal -
        ((ppsMiddleHybrid P K sC H F G true A lam
          (fun N _ _ _ _ => ppsUniformFourBlocks P lam N)) true).toReal| := by
  refine ⟨fun _ => abs_nonneg _, ?_⟩
  intro exponent _
  obtain ⟨threshold,hRate⟩ := validParams_rounding_uniform_rate P c hP exponent
  refine ⟨threshold, ?_⟩
  intro lam hlam
  unfold ppsHybridUniformVector
  dsimp only
  apply real_abs_le_of_probability_bounds _ _ (by positivity)
  · apply ppsMiddleHybrid_raw_gap
    intro N i hI crs muA hmu S _ _ test
    have hN := (Finset.mem_Icc.mp hI).1.trans (Finset.mem_Icc.mp hI).2
    have bound := ppsUniformVectorOutput_payload_gap_fourBlocks P H lam N i crs muA S
      (hP.1 lam N hN).1.ne_zero (hmu rfl) test
    exact bound.1.trans (by
      gcongr
      exact hRate lam hlam N hN)
  · apply ppsMiddleHybrid_raw_gap
    intro N i hI crs muA hmu S _ _ test
    have hN := (Finset.mem_Icc.mp hI).1.trans (Finset.mem_Icc.mp hI).2
    have bound := ppsUniformVectorOutput_payload_gap_fourBlocks P H lam N i crs muA S
      (hP.1 lam N hN).1.ne_zero (hmu rfl) test
    exact bound.2.trans (by
      gcongr
      exact hRate lam hlam N hN)

/-- Both versions of the exact transition from Hybrid 7 to Hybrid 8, with
equality in the mode game and negligible distance in the payload game. -/
theorem _root_.solution (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ)
    (H : HomEval) (F : SEPRF) (G : Garb) (A : RestrictedDec.Adversary) :
    (∀ lam,
      ppsHybridUniformVector P K sC H F G false A lam
        (fun N => iidVec (uniformZq (P.q lam N)) lam) =
      ppsMiddleHybrid P K sC H F G false A lam (fun N _ _ _ _ => ppsUniformFourBlocks P lam N)) ∧
    (NoisyOWMPC.Negligible fun lam =>
      |((ppsHybridUniformVector P K sC H F G true A lam
          (fun N => iidVec (uniformZq (P.q lam N)) lam)) true).toReal -
        ((ppsMiddleHybrid P K sC H F G true A lam
          (fun N _ _ _ _ => ppsUniformFourBlocks P lam N)) true).toReal|) := by
  exact ⟨pps_mode_hybrid7_eq_hybrid8 P c hP K sC H F G A,
    pps_payload_hybrid7_hybrid8_negligible P c hP K sC H F G A⟩

end PPSLattice

#print axioms solution
