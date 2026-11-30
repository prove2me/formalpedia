-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.FGHS25.kkt2d_to_linear2d
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:41:12.355214+00:00
-- url     : https://prove2.me/submissions/aa8a1033-03c5-49a8-aeab-c01cf91530e7

import Theorems.hex_17.hex_6d.Thm_NetworkEquilibriumCLS_LinearNash_FGHS25_claim_4
import Theorems.hex_20.hex_7f.Thm_NetworkEquilibriumCLS_LinearNash_FGHS25_lemma_4_5_construction
import Theorems.hex_cf.hex_ae.Thm_CookPvsNP_polyTimeComputable_pairSnd

open NetworkEquilibriumCLS.LinearNash

namespace MSK

theorem foldr_bit_bits (n : ℕ) : n.bits.foldr Nat.bit 0 = n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n h ih => rw [Nat.bits_append_bit n b h, List.foldr_cons, ih]

def lead (w : List Bool) : ℕ := w.idxOf false
def natVal (w : List Bool) : ℕ := ((w.drop (lead w + 1)).take (lead w)).foldr Nat.bit 0
def natRest (w : List Bool) : List Bool := w.drop (2 * lead w + 1)

theorem lead_spec (n : ℕ) (r : List Bool) : lead (encNat n ++ r) = n.bits.length := by
  unfold lead encNat
  rw [List.append_assoc, List.idxOf_append_of_notMem]
  · simp
  · simp [List.mem_replicate]

theorem natVal_spec (n : ℕ) (r : List Bool) : natVal (encNat n ++ r) = n := by
  unfold natVal
  rw [lead_spec]
  simp [encNat, List.drop_append, foldr_bit_bits]

theorem natRest_spec (n : ℕ) (r : List Bool) : natRest (encNat n ++ r) = r := by
  unfold natRest
  rw [lead_spec]
  have : encNat n ++ r = (List.replicate n.bits.length true ++ false :: n.bits) ++ r := rfl
  rw [this, List.drop_left']
  simp; omega

def intRest (w : List Bool) : List Bool := natRest w.tail
def ratRest (w : List Bool) : List Bool := natRest (intRest w)
def ratVal (w : List Bool) : ℚ :=
  if w.headD false then -((natVal w.tail : ℚ) / (natVal (intRest w) : ℚ))
  else (natVal w.tail : ℚ) / (natVal (intRest w) : ℚ)

theorem ratVal_spec (q : ℚ) (r : List Bool) : ratVal (encRat q ++ r) = q := by
  unfold ratVal intRest
  simp only [encRat, encInt, List.append_assoc, List.cons_append, List.headD_cons, List.tail_cons,
    natVal_spec, natRest_spec]
  by_cases h : q.num < 0
  · simp only [h, decide_true, if_true]
    have : ((q.num.natAbs : ℕ) : ℚ) = -(q.num : ℚ) := by
      have h2 : ((q.num.natAbs : ℕ) : ℤ) = -q.num := by omega
      rw [show ((q.num.natAbs : ℕ) : ℚ) = (((q.num.natAbs : ℕ) : ℤ) : ℚ) by rw [Int.cast_natCast], h2]
      push_cast; ring
    rw [this, neg_div, neg_neg, Rat.num_div_den]
  · simp only [h, decide_false]
    have : ((q.num.natAbs : ℕ) : ℚ) = (q.num : ℚ) := by
      have h2 : ((q.num.natAbs : ℕ) : ℤ) = q.num := by omega
      rw [show ((q.num.natAbs : ℕ) : ℚ) = (((q.num.natAbs : ℕ) : ℤ) : ℚ) by rw [Int.cast_natCast], h2]
    simp only [Bool.false_eq_true, if_false]
    rw [this, Rat.num_div_den]

theorem ratRest_spec (q : ℚ) (r : List Bool) : ratRest (encRat q ++ r) = r := by
  unfold ratRest intRest
  simp only [encRat, encInt, List.append_assoc, List.cons_append, List.tail_cons, natRest_spec]

def parseN {β : Type} (val : List Bool → β) (rest : List Bool → List Bool) :
    ℕ → List Bool → List β × List Bool
  | 0, w => ([], w)
  | k + 1, w => let p := parseN val rest k (rest w); (val w :: p.1, p.2)

theorem parseN_spec {β : Type} (val : List Bool → β) (rest : List Bool → List Bool)
    (enc : β → List Bool) (hval : ∀ b r, val (enc b ++ r) = b) (hrest : ∀ b r, rest (enc b ++ r) = r)
    (xs : List β) (r : List Bool) : parseN val rest xs.length (xs.flatMap enc ++ r) = (xs, r) := by
  induction xs with
  | nil => simp [parseN]
  | cons b xs ih => simp [parseN, List.append_assoc, hval, hrest, ih]

def listOf {β : Type} (val : List Bool → β) (rest : List Bool → List Bool) (u : List Bool) :
    List β × List Bool := parseN val rest (natVal u) (natRest u)

theorem listOf_spec {β : Type} (val : List Bool → β) (rest : List Bool → List Bool)
    (enc : β → List Bool)
    (hval : ∀ b r, val (enc b ++ r) = b) (hrest : ∀ b r, rest (enc b ++ r) = r)
    (xs : List β) (r : List Bool) : listOf val rest (encList enc xs ++ r) = (xs, r) := by
  unfold listOf
  simp only [encList, List.append_assoc, natRest_spec, natVal_spec]
  exact parseN_spec val rest enc hval hrest xs r

open NetworkEquilibriumCLS.LinearNash.FGHS25

def tlVal (w : List Bool) : TLGate :=
  ⟨natVal w, natVal (natRest w), ratVal (natRest (natRest w)), ratVal (ratRest (natRest (natRest w))),
    ratVal (ratRest (ratRest (natRest (natRest w))))⟩
def tlRest (w : List Bool) : List Bool := ratRest (ratRest (ratRest (natRest (natRest w))))

theorem tl_val (b : TLGate) (r : List Bool) : tlVal (tlGateCode b ++ r) = b := by
  obtain ⟨l, r', a, b, c⟩ := b
  simp [tlVal, tlGateCode, List.append_assoc, natVal_spec, natRest_spec, ratVal_spec, ratRest_spec]

theorem tl_rest (b : TLGate) (r : List Bool) : tlRest (tlGateCode b ++ r) = r := by
  obtain ⟨l, r', a, b, c⟩ := b
  simp [tlRest, tlGateCode, List.append_assoc, natRest_spec, ratRest_spec]

theorem encTL_inj (g₁ g₂ : List TLGate) (a₁ b₁ a₂ b₂ : ℚ) (h : encTL g₁ a₁ b₁ = encTL g₂ a₂ b₂) :
    g₁ = g₂ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
  unfold encTL at h
  rw [List.append_assoc, List.append_assoc] at h
  have h1 := congrArg (listOf tlVal tlRest) h
  rw [listOf_spec tlVal tlRest tlGateCode tl_val tl_rest, listOf_spec tlVal tlRest tlGateCode tl_val tl_rest] at h1
  simp only [Prod.mk.injEq] at h1
  obtain ⟨hg, h2⟩ := h1
  have h3 := congrArg ratVal h2
  have h4 := congrArg (fun w => ratVal (ratRest w)) h2
  simp only [ratVal_spec, ratRest_spec] at h3 h4
  have e : ∀ q : ℚ, ratVal (encRat q) = q := fun q => by simpa using ratVal_spec q []
  rw [e, e] at h4
  exact ⟨hg, h3, h4⟩

theorem norm2_smul (c : ℝ) (hc : 0 < c) (v w : Fin 2 → ℝ) :
    FGHS22.norm2 ((fun i => c * v i) - (fun i => c * w i)) = c * FGHS22.norm2 (v - w) := by
  unfold FGHS22.norm2
  simp only [Pi.sub_apply]
  rw [show (c * v 0 - c * w 0) ^ 2 + (c * v 1 - c * w 1) ^ 2 = c ^ 2 * ((v 0 - w 0) ^ 2 + (v 1 - w 1) ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]

end MSK

open NetworkEquilibriumCLS.LinearNash.FGHS25 MSK in
theorem solution : SearchReduces FGHS22.kkt2dSearch linear2dSearch := by
  obtain ⟨f, hf, hK⟩ := lemma_4_5_construction
  obtain ⟨g, hg, hgs⟩ := CookPvsNP.polyTimeComputable_pairSnd Bool Bool
  refine ⟨f, g, hf, hg, ?_⟩
  rintro s ⟨C, hC, rfl⟩
  obtain ⟨gates, ε', δ, N, Γ, c, d, a, gg, hfe, hTL, hε', hδ, hc, hεeq, hcL, -, -, hN, -, hℓ, hΓ,
    ha, hgr, haa, hga, hrob⟩ := hK C hC
  refine ⟨⟨gates, ε', δ, hTL, hε', hδ, hfe.symm⟩, ?_⟩
  rintro t ⟨gates₂, ε₂, δ₂, -, -, -, he₂, z, rfl, u, hu, hb⟩
  rw [hfe] at he₂
  obtain ⟨rfl, rfl, rfl⟩ := encTL_inj _ _ _ _ _ _ he₂
  rw [hgs]
  refine ⟨C, hC, rfl, z, rfl, ?_⟩
  obtain ⟨hεC, hLC, -, -, hreg⟩ := hC
  have hεC' : (0 : ℝ) < C.epsilon := by exact_mod_cast hεC
  have hLC' : (0 : ℝ) < C.lipschitz := by exact_mod_cast hLC
  have hset : circuitGrad gates₂ δ₂ (fun i => (z i : ℝ)) = convexHull ℝ {v | ∃ k : {π : ℕ → ℝ // ∀ k, |π k| ≤ (δ₂ : ℝ)},
      DifferentiableAt ℝ (tlOutput gates₂ k.1) (fun i => (z i : ℝ)) ∧
      v = fun j => fderiv ℝ (tlOutput gates₂ k.1) (fun i => (z i : ℝ)) (Pi.single j 1)} := by
    unfold circuitGrad
    congr 1
    ext v
    exact ⟨fun ⟨π, hπ, h1, h2⟩ => ⟨⟨π, hπ⟩, h1, h2⟩, fun ⟨k, h1, h2⟩ => ⟨k.1, k.2, h1, h2⟩⟩
  rw [hset] at hu
  rw [hεeq] at hb
  have key := claim_4 N hN Γ hΓ (c * C.epsilon) (c * C.lipschitz) (mul_pos hc hεC') hℓ
    (mul_nonneg hc.le hLC'.le) hcL (fun x => c * FGHS22.kktF C x + d) (fun x i => c * FGHS22.kktGrad C x i)
    (fun x y hx hy => by
      rw [show (fun i => c * FGHS22.kktGrad C x i) - (fun i => c * FGHS22.kktGrad C y i) =
        (fun i => c * FGHS22.kktGrad C x i) - (fun i => c * FGHS22.kktGrad C y i) from rfl, norm2_smul c hc]
      have := mul_le_mul_of_nonneg_left (hreg x y hx hy).2.1 hc.le
      linarith)
    (fun x y hx hy => by
      have e : c * FGHS22.kktF C y + d - (c * FGHS22.kktF C x + d) - ∑ i, c * FGHS22.kktGrad C x i * (y i - x i) =
          c * (FGHS22.kktF C y - FGHS22.kktF C x - ∑ i, FGHS22.kktGrad C x i * (y i - x i)) := by
        rw [Fin.sum_univ_two, Fin.sum_univ_two]; ring
      rw [e, abs_mul, abs_of_pos hc]
      have := mul_le_mul_of_nonneg_left (hreg x y hx hy).2.2 hc.le
      linarith)
    a gg ha hgr haa hga {π : ℕ → ℝ // ∀ k, |π k| ≤ (δ₂ : ℝ)} (fun k => tlOutput gates₂ k.1)
    (fun k => hrob k.1 k.2) (fun i => (z i : ℝ)) u hu (by
      have e : c * (C.epsilon : ℝ) / 3 = c * C.epsilon / 3 := rfl
      exact hb)
  obtain ⟨hcube, hs⟩ := key
  refine ⟨hcube, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · have := (hs i).1 hi
    exact le_of_mul_le_mul_left this hc
  · have := (hs i).2 hi
    have h2 : c * (-(C.epsilon : ℝ)) ≤ c * FGHS22.kktGrad C (fun i => (z i : ℝ)) i := by linarith
    exact le_of_mul_le_mul_left h2 hc
