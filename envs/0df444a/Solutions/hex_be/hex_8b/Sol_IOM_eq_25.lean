-- Prove2me | solution 1 for IOM.eq_25
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-27T21:03:52.18635+00:00
-- url     : https://prove2.me/submissions/2b076d03-a771-46c8-be46-b65d428afd5a

import Definitions.hex_98.hex_24.Def_IOM_GCM
import Theorems.hex_a6.hex_03.Thm_IOM_caseA_prob_le

set_option maxRecDepth 100000

namespace IOM.G0
open IOM

abbrev Q := Bits × Bits × Bits

noncomputable def D : ℕ → PMF (List Block)
  | 0 => PMF.pure []
  | n + 1 => randBlock.bind fun S => (D n).map (S :: ·)

noncomputable def cnt (L : Block) (x : Q) : List Block :=
  (List.range (blockLen 128 x.2.2 + 1)).map fun j => inc^[j] (initCounter L x.1)

noncomputable def rf (τ : ℕ) (L : Block) (x : Q) (Ss : List Block) : Bits × Bits :=
  let C := xorBits x.2.2 (msb x.2.2.length (((Ss.drop 1).map Block.toBits).flatten))
  (C, msb τ ((Ss.headD 0 ^^^ ghash L x.2.1 C).toBits))

theorem pure_eq {α : Type} (a : α) : (pure a : PMF α) = PMF.pure a := rfl
theorem bind_eq {α β : Type} (x : PMF α) (f : α → PMF β) : (x >>= f : PMF β) = x.bind f := rfl

theorem K0 (Js : List Block) :
    ∀ st : List (Block × Block) × Bool × List Block,
    (Js.foldlM g0Step st).map (fun st => st.2.2) = (D Js.length).map (st.2.2 ++ ·) := by
  induction Js with
  | nil => intro st; simp [D, pure_eq, List.foldlM_nil, PMF.pure_map]
  | cons J Js ih =>
    intro st
    rw [List.foldlM_cons, bind_eq]
    unfold g0Step
    simp only [bind_eq, pure_eq, PMF.bind_bind, PMF.pure_bind, List.length_cons, D]
    rw [PMF.map_bind]; conv_rhs => rw [PMF.map_bind]
    refine congrArg (PMF.bind randBlock) (funext fun S => ?_)
    refine (ih _).trans ?_
    rw [PMF.map_comp]
    simp [Function.comp_def]

noncomputable def rep (τ : ℕ) (L : Block) (x : Q) : PMF (Bits × Bits) :=
  (D (blockLen 128 x.2.2 + 1)).map (rf τ L x)

theorem K1 {γ : Type} (τ : ℕ) (s : G0State) (x : Q) (f : Bits × Bits → List (List Block) → Block → PMF γ) :
    (g0Oracle τ s x).bind (fun rs => f rs.1 rs.2.counters rs.2.L) =
      (rep τ s.L x).bind (fun r => f r (s.counters ++ [cnt s.L x]) s.L) := by
  have hlen : ((List.range (blockLen 128 x.2.2 + 1)).map fun j => inc^[j] (initCounter s.L x.1)).length
      = blockLen 128 x.2.2 + 1 := by simp
  have h0 := K0 ((List.range (blockLen 128 x.2.2 + 1)).map fun j => inc^[j] (initCounter s.L x.1))
    (s.F, s.bad, [])
  rw [hlen] at h0
  unfold g0Oracle rep
  simp only [bind_eq, pure_eq, PMF.bind_bind, PMF.pure_bind]
  rw [PMF.bind_map]
  refine Eq.trans (PMF.bind_map _ (fun st : List (Block × Block) × Bool × List Block => st.2.2)
    (fun Ss => f (rf τ s.L x Ss) (s.counters ++ [cnt s.L x]) s.L)).symm ?_
  rw [h0, PMF.bind_map]
  rfl

theorem randBlock_xor (c : Block) : randBlock.map (· ^^^ c) = randBlock := by
  ext b
  rw [PMF.map_apply, tsum_eq_single (b ^^^ c)]
  · have h1 : (b ^^^ c) ^^^ c = b := by rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    rw [if_pos h1.symm]
    simp only [randBlock, PMF.uniformOfFintype_apply]
  · intro a ha
    have : b ≠ a ^^^ c := by
      intro h; apply ha
      rw [h]; simp [BitVec.xor_assoc]
    simp [this]

theorem shift_inv {β γ : Type} (Dm : PMF β) (δ : β → Block) (F : Block → β → γ) :
    randBlock.bind (fun S => Dm.map (fun b => F (S ^^^ δ b) b)) =
      randBlock.bind (fun S => Dm.map (fun b => F S b)) := by
  have e : ∀ G : Block → β → γ, randBlock.bind (fun S => Dm.map (fun b => G S b)) =
      Dm.bind (fun b => randBlock.map (fun S => G S b)) := by
    intro G
    exact PMF.bind_comm randBlock Dm _
  rw [e, e]
  refine congrArg (PMF.bind Dm) (funext fun b => ?_)
  have h := randBlock_xor (δ b)
  calc randBlock.map (fun S => F (S ^^^ δ b) b) = (randBlock.map (· ^^^ δ b)).map (fun S => F S b) := by
        rw [PMF.map_comp]; rfl
    _ = randBlock.map (fun S => F S b) := by rw [h]

theorem rep_eq (τ : ℕ) (L : Block) (x : Q) :
    rep τ L x = randBlock.bind fun S => (D (blockLen 128 x.2.2)).map (fun Ss => rf τ L x (S :: Ss)) := by
  unfold rep
  rw [D, PMF.map_bind]
  refine congrArg (PMF.bind randBlock) (funext fun S => ?_)
  rw [PMF.map_comp]
  rfl

def Cf (x : Q) (Ss : List Block) : Bits :=
  xorBits x.2.2 (msb x.2.2.length ((Ss.map Block.toBits).flatten))

noncomputable def δ (L L' : Block) (x : Q) (Ss : List Block) : Block :=
  ghash L x.2.1 (Cf x Ss) ^^^ ghash L' x.2.1 (Cf x Ss)

theorem rf_cons (τ : ℕ) (L : Block) (x : Q) (S : Block) (Ss : List Block) :
    rf τ L x (S :: Ss) = (Cf x Ss, msb τ ((S ^^^ ghash L x.2.1 (Cf x Ss)).toBits)) := by
  simp [rf, Cf]

theorem K2 (τ : ℕ) (L L' : Block) (x : Q) : rep τ L' x = rep τ L x := by
  rw [rep_eq, rep_eq]
  have key : ∀ S Ss, rf τ L' x (S :: Ss) = rf τ L x ((S ^^^ δ L L' x Ss) :: Ss) := by
    intro S Ss
    rw [rf_cons, rf_cons, δ]
    congr 3
    rw [BitVec.xor_assoc, BitVec.xor_assoc]
    generalize ghash L x.2.1 (Cf x Ss) = a
    generalize ghash L' x.2.1 (Cf x Ss) = b
    congr 1
    rw [BitVec.xor_comm b a, ← BitVec.xor_assoc a a b, BitVec.xor_self, BitVec.zero_xor]
  simp only [key]
  exact shift_inv (D (blockLen 128 x.2.2)) (δ L L' x) (fun S Ss => rf τ L x (S :: Ss))

noncomputable def rep0 (τ : ℕ) (x : Q) : PMF (Bits × Bits) := rep τ 0 x

noncomputable def runT (τ : ℕ) : PrivAdv → PMF (List (Q × (Bits × Bits)))
  | .ret _ => PMF.pure []
  | .query x k => (rep0 τ x).bind fun r => (runT τ (k r)).map ((x, r) :: ·)
  | .sample p k => p.bind fun i => runT τ (k i)

theorem K3 (τ : ℕ) (A : PrivAdv) : ∀ s : G0State,
    (A.runState (g0Oracle τ) s).map (fun z => z.2.counters) =
      (runT τ A).map (fun t => s.counters ++ t.map (fun p => cnt s.L p.1)) := by
  induction A with
  | ret b => intro s; simp [OracleAdv.runState, runT, PMF.pure_map]
  | query x k ih =>
    intro s
    rw [OracleAdv.runState, runT, PMF.map_bind, PMF.map_bind]
    have h1 := K1 τ s x (fun r c L => (runT τ (k r)).map (fun t => c ++ t.map (fun p => cnt L p.1)))
    simp only [ih] at h1 ⊢
    rw [h1, K2 τ 0 s.L x]
    refine congrArg (PMF.bind (rep0 τ x)) (funext fun r => ?_)
    rw [PMF.map_comp]
    refine congrArg (fun f => PMF.map f (runT τ (k r))) (funext fun t => ?_)
    simp [List.append_assoc]
  | sample p k ih =>
    intro s
    rw [OracleAdv.runState, runT, PMF.map_bind, PMF.map_bind]
    refine congrArg (PMF.bind p) (funext fun i => ?_)
    exact ih i s

theorem D_support (n : ℕ) : ∀ l ∈ (D n).support, l.length = n := by
  induction n with
  | zero => intro l hl; simp [D] at hl; simp [hl]
  | succ n ih =>
    intro l hl
    rw [D, PMF.mem_support_bind_iff] at hl
    obtain ⟨S, _, hS⟩ := hl
    rw [PMF.mem_support_map_iff] at hS
    obtain ⟨l', hl', rfl⟩ := hS
    simp [ih l' hl']

theorem length_xorBits (X Y : Bits) : (xorBits X Y).length = min X.length Y.length := by
  simp [xorBits]

theorem length_toBits (x : Block) : x.toBits.length = 128 := by
  unfold Block.toBits; exact List.length_ofFn

theorem len_le_blockLen (N : Bits) : N.length ≤ 128 * blockLen 128 N := by
  unfold blockLen
  have := Nat.le_ceil ((N.length : ℚ) / 128)
  have h2 : (N.length : ℚ) ≤ 128 * (⌈(N.length : ℚ) / 128⌉₊ : ℚ) := by
    rw [div_le_iff₀ (by norm_num)] at this; linarith
  exact_mod_cast h2

theorem length_flatten_toBits (Ss : List Block) : ((Ss.map Block.toBits).flatten).length = 128 * Ss.length := by
  induction Ss with
  | nil => simp
  | cons S Ss ih => simp [length_toBits, ih]; omega

theorem rep0_ok (τ : ℕ) (hτ : τ ≤ 128) (x : Q) : ∀ r ∈ (rep0 τ x).support, PrivReplyOk τ x r := by
  intro r hr
  unfold rep0 rep at hr
  rw [PMF.mem_support_map_iff] at hr
  obtain ⟨l, hl, rfl⟩ := hr
  have hlen := D_support _ l hl
  obtain ⟨S, Ss, rfl⟩ : ∃ S Ss, l = S :: Ss := by
    cases l with
    | nil => simp at hlen
    | cons S Ss => exact ⟨S, Ss, rfl⟩
  simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
  rw [rf_cons]
  unfold PrivReplyOk
  constructor
  · simp only [Cf, length_xorBits, msb, List.length_take, length_flatten_toBits, hlen]
    have := len_le_blockLen x.2.2
    omega
  · simp only [msb, List.length_take, Block.toBits, List.length_ofFn]
    omega

theorem runT_support (τ : ℕ) (hτ : τ ≤ 128) (P : List (Q × (Bits × Bits)) → Prop) (A : PrivAdv) :
    ∀ h, A.AllPaths (PrivReplyOk τ) P h → ∀ t ∈ (runT τ A).support, P (h ++ t) := by
  induction A with
  | ret b =>
    intro h hA t ht
    simp [runT] at ht
    subst ht; simpa [OracleAdv.AllPaths] using hA
  | query x k ih =>
    intro h hA t ht
    rw [runT, PMF.mem_support_bind_iff] at ht
    obtain ⟨r, hr, ht⟩ := ht
    rw [PMF.mem_support_map_iff] at ht
    obtain ⟨t', ht', rfl⟩ := ht
    have := ih r (h ++ [(x, r)]) (hA r (rep0_ok τ hτ x r hr)) t' ht'
    simpa using this
  | sample p k ih =>
    intro h hA t ht
    rw [runT, PMF.mem_support_bind_iff] at ht
    obtain ⟨i, hi, ht⟩ := ht
    exact ih i h (hA i hi) t ht

theorem bind_map_comm {α β γ : Type} (p : PMF α) (q : PMF β) (g : α → β → γ) :
    p.bind (fun a => q.map (fun b => g a b)) = q.bind (fun b => p.map (fun a => g a b)) :=
  PMF.bind_comm p q _

theorem card_block : Fintype.card Block = 2 ^ 128 := by
  have := FinEnum.card_bitVec 128
  rw [FinEnum.card_eq_fintypeCard] at this
  exact this

theorem unif_outer {α : Type} [Fintype α] [Nonempty α] (s : Set α) :
    (PMF.uniformOfFintype α).toOuterMeasure s = (s.ncard : ENNReal) / (Fintype.card α : ENNReal) := by
  classical
  have : Fintype s := Fintype.ofFinite s
  rw [PMF.toOuterMeasure_uniformOfFintype_apply, Set.ncard_eq_toFinset_card' s, Set.toFinset_card]

noncomputable def cntsOf (t : List (Q × (Bits × Bits))) (L : Block) : List (List Block) :=
  t.map (fun p => cnt L p.1)

theorem g0_event_le (τ : ℕ) (hτ : τ ≤ 128) (A : PrivAdv) (R : List (Q × (Bits × Bits)) → Prop)
    (hA : A.AllPaths (PrivReplyOk τ) R [])
    (E : G0State → Prop) (P : List (List Block) → Prop) (hE : ∀ s, E s → P s.counters)
    (b : ℝ) (hb0 : 0 ≤ b)
    (hb : ∀ t, R t → (({L : Block | P (t.map (fun p => cnt L p.1))}.ncard : ℝ) / 2 ^ 128) ≤ b) :
    prG0 τ A E ≤ b := by
  classical
  have h1 : (g0Run τ A).toOuterMeasure {z | E z.2} ≤ (g0Run τ A).toOuterMeasure {z | P z.2.counters} :=
    (g0Run τ A).toOuterMeasure.mono (fun z hz => hE _ hz)
  have h2 : (g0Run τ A).toOuterMeasure {z | P z.2.counters} ≤ ENNReal.ofReal b := by
    have e1 : (g0Run τ A).toOuterMeasure {z | P z.2.counters} =
        ((g0Run τ A).map (fun z => z.2.counters)).toOuterMeasure {c | P c} := by
      rw [PMF.toOuterMeasure_map_apply]; rfl
    have e2 : (g0Run τ A).map (fun z => z.2.counters) =
        (runT τ A).bind (fun t => randBlock.map (fun L => cntsOf t L)) := by
      unfold g0Run
      rw [PMF.map_bind]
      have : ∀ L : Block, (A.runState (g0Oracle τ) ⟨L, [(0, L)], false, []⟩).map (fun z => z.2.counters) =
          (runT τ A).map (fun t => cntsOf t L) := by
        intro L; rw [K3]; simp [cntsOf]
      simp only [this]
      exact bind_map_comm (g := fun L t => cntsOf t L) randBlock (runT τ A)
    rw [e1, e2, PMF.toOuterMeasure_bind_apply]
    calc ∑' t, (runT τ A) t * (randBlock.map (fun L => cntsOf t L)).toOuterMeasure {c | P c}
        ≤ ∑' t, (runT τ A) t * ENNReal.ofReal b := by
          refine ENNReal.tsum_le_tsum fun t => ?_
          by_cases ht : (runT τ A) t = 0
          · simp [ht]
          · gcongr
            have hsupp : t ∈ (runT τ A).support := by simpa [PMF.mem_support_iff] using ht
            have hR := runT_support τ hτ R A [] hA t hsupp
            rw [PMF.toOuterMeasure_map_apply]
            have e3 : (randBlock).toOuterMeasure ((fun L => cntsOf t L) ⁻¹' {c | P c}) =
                ({L : Block | P (cntsOf t L)}.ncard : ENNReal) / 2 ^ 128 := by
              unfold randBlock
              rw [unif_outer, card_block]
              simp only [Nat.cast_pow, Nat.cast_ofNat]
              rfl
            rw [e3]
            have hbt := hb t hR
            simp only [cntsOf] at hbt ⊢
            rw [ENNReal.le_ofReal_iff_toReal_le (by
              simp [ENNReal.div_eq_inv_mul]; exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (by positivity)) (by simp)) hb0]
            simpa [ENNReal.toReal_div] using hbt
      _ = ENNReal.ofReal b := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  unfold prG0
  exact ENNReal.toReal_le_of_le_ofReal hb0 (h1.trans h2)

end IOM.G0

namespace IOM.G0
open IOM

theorem ncard_exists_le {ι : Type} (l : List ι) (f : ι → Block → Prop) (g : ι → ℕ)
    (h : ∀ i ∈ l, {L : Block | f i L}.ncard ≤ g i) :
    {L : Block | ∃ i ∈ l, f i L}.ncard ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have e : {L : Block | ∃ j ∈ i :: l, f j L} = {L | f i L} ∪ {L | ∃ j ∈ l, f j L} := by
      ext L; simp
    rw [e]
    refine (Set.ncard_union_le _ _).trans ?_
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

theorem ncard_of_probL (P : Block → Prop) (n : ℕ) (h : probL P ≤ (n : ℝ) / 2 ^ 128) :
    {L : Block | P L}.ncard ≤ n := by
  unfold probL at h
  have h2 := (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 2 ^ 128)).1 h
  exact_mod_cast h2

theorem blockLen_le (M : Bits) (h : M.length ≤ 128 * (2 ^ 32 - 2)) : blockLen 128 M ≤ 2 ^ 32 - 2 := by
  unfold blockLen
  apply Nat.ceil_le.2
  rw [div_le_iff₀ (by norm_num)]
  have : (M.length : ℚ) ≤ 128 * (2 ^ 32 - 2 : ℕ) := by exact_mod_cast (by omega : M.length ≤ 128 * (2 ^ 32 - 2))
  push_cast [Nat.cast_sub (by norm_num : 2 ≤ 2 ^ 32)] at this ⊢
  linarith

/-- The resources of a transcript, as in `PrivResources`. -/
def Res (q σ ℓN : ℕ) (h : List (Q × (Bits × Bits))) : Prop :=
  let qs := h.map Prod.fst
  qs.length ≤ q ∧ (qs.map fun x => blockLen 128 x.2.2).sum ≤ σ ∧
      (∀ x ∈ qs, blockLen 128 x.1 ≤ ℓN) ∧ (qs.map Prod.fst).Nodup ∧
      ∀ x ∈ qs, ValidEncInput x.1 x.2.1 x.2.2

theorem countA (q σ ℓN : ℕ) (t : List (Q × (Bits × Bits))) (ht : Res q σ ℓN t) :
    {L : Block | ∃ Is ∈ cntsOf t L, (0 : Block) ∈ Is}.ncard ≤ (σ + q) * (ℓN + 1) := by
  obtain ⟨hq, hσ, hℓ, hnd, hv⟩ := ht
  set qs := t.map Prod.fst with hqs
  have e : {L : Block | ∃ Is ∈ cntsOf t L, (0 : Block) ∈ Is} =
      {L : Block | ∃ x ∈ qs, ∃ j ∈ List.range (blockLen 128 x.2.2 + 1), inc^[j] (initCounter L x.1) = 0} := by
    ext L
    simp only [cntsOf, cnt, Set.mem_setOf_eq, List.mem_map, qs]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, hz⟩
      rw [List.mem_map] at hz
      obtain ⟨j, hj, hj0⟩ := hz
      exact ⟨p.1, ⟨p, hp, rfl⟩, j, hj, hj0⟩
    · rintro ⟨x, ⟨p, hp, rfl⟩, j, hj, hj0⟩
      exact ⟨_, ⟨p, hp, rfl⟩, List.mem_map.2 ⟨j, hj, hj0⟩⟩
  rw [e]
  have hx : ∀ x ∈ qs, {L : Block | ∃ j ∈ List.range (blockLen 128 x.2.2 + 1), inc^[j] (initCounter L x.1) = 0}.ncard
      ≤ (blockLen 128 x.2.2 + 1) * (ℓN + 1) := by
    intro x hxq
    refine (ncard_exists_le (List.range (blockLen 128 x.2.2 + 1)) (fun j L => inc^[j] (initCounter L x.1) = 0)
      (fun _ => ℓN + 1) ?_).trans ?_
    · intro j hj
      have hj' := List.mem_range.1 hj
      have hv' := hv x hxq
      have hb := blockLen_le x.2.2 hv'.2.2
      have hc := IOM.caseA_prob_le x.1 hv'.1 ℓN j (hℓ x hxq) (by omega)
      by_cases h96 : x.1.length = 96
      · have := hc.2 h96
        apply ncard_of_probL; rw [this]; positivity
      · exact ncard_of_probL _ _ (by push_cast; exact hc.1 h96)
    · simp
  refine (ncard_exists_le qs _ (fun x => (blockLen 128 x.2.2 + 1) * (ℓN + 1)) hx).trans ?_
  have : (qs.map fun x => (blockLen 128 x.2.2 + 1) * (ℓN + 1)).sum =
      ((qs.map fun x => blockLen 128 x.2.2).sum + qs.length) * (ℓN + 1) := by
    clear hx hσ hq hnd hv hℓ
    induction qs with
    | nil => simp
    | cons x l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring
  rw [this]
  exact Nat.mul_le_mul_right _ (by omega)

end IOM.G0

theorem solution (τ : ℕ) (hτ : 64 ≤ τ ∧ τ ≤ 128) (q σ ℓN : ℕ) (A : IOM.PrivAdv)
    (hA : IOM.PrivResources τ q σ ℓN A) :
    IOM.prG0 τ A (fun s => s.bad = true ∧ s.CaseA) ≤ (σ + q) * (ℓN + 1) / 2 ^ 128 := by
  refine IOM.G0.g0_event_le τ hτ.2 A (IOM.G0.Res q σ ℓN) hA _ (fun cs => ∃ Is ∈ cs, (0 : IOM.Block) ∈ Is)
    (fun s hs => hs.2) _ (by positivity) ?_
  intro t ht
  have := IOM.G0.countA q σ ℓN t ht
  have h2 : (({L : IOM.Block | ∃ Is ∈ IOM.G0.cntsOf t L, (0 : IOM.Block) ∈ Is}.ncard : ℕ) : ℝ) ≤ ((σ + q) * (ℓN + 1) : ℕ) := by
    exact_mod_cast this
  push_cast at h2
  simp only [IOM.G0.cntsOf] at h2
  exact div_le_div_of_nonneg_right h2 (by positivity)
