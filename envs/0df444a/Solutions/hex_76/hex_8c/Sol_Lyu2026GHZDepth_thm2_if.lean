-- Prove2me | solution 1 for Lyu2026GHZDepth.thm2_if
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-16T17:00:16.065821+00:00
-- url     : https://prove2.me/submissions/18256166-6bda-4ebb-aee1-b7270891fd54

import Definitions.hex_76.hex_ac.Def_Lyu2026GHZDepth_Defs
import Theorems.hex_d7.hex_0d.Thm_Lyu2026GHZDepth_lemma2_twirl
import Mathlib

open Finset Lyu2026GHZDepth

namespace LGHZ26If

open Classical

variable {N : ℕ}

lemma univ_ne_bot (hN : 0 < N) : (univ : Finset (Fin N)) ≠ ⊥ := by
  intro h
  have : (⟨0, hN⟩ : Fin N) ∈ (univ : Finset (Fin N)) := mem_univ _
  rw [h] at this
  simp at this

lemma isProductOver_smul (hN : 0 < N) {π : QPartition N} {ψ : Vec N}
    (hψ : IsProductOver π ψ) (c : ℂ) : IsProductOver π (fun z => c * ψ z) := by
  obtain ⟨φ, hφ⟩ := hψ
  obtain ⟨B0, hB0⟩ := π.parts_nonempty (univ_ne_bot hN)
  refine ⟨fun B x => if B = B0 then c * φ B x else φ B x, fun z => ?_⟩
  show c * ψ z = ∏ B ∈ π.parts, (if B = B0 then c * φ B (fun i => z i) else φ B (fun i => z i))
  rw [hφ, ← mul_prod_erase π.parts (fun B => φ B (fun i => z i)) hB0,
    ← mul_prod_erase π.parts
      (fun B => if B = B0 then c * φ B (fun i => z i) else φ B (fun i => z i)) hB0]
  rw [if_pos rfl, ← mul_assoc]
  congr 1
  exact prod_congr rfl fun B hB => (if_neg (ne_of_mem_erase hB)).symm

/-- The basis vector `|z⟩`. -/
def basisVec (z : Str N) : Vec N := fun w => if w = z then 1 else 0

lemma basis_product (z : Str N) : IsProductOver (⊥ : QPartition N) (basisVec z) := by
  refine ⟨fun B x => if ∀ i : B, x i = z i then 1 else 0, fun w => ?_⟩
  rw [Finpartition.parts_bot, prod_map]
  simp only [Function.Embedding.coeFn_mk]
  have : ∀ i : Fin N, (if ∀ j : ({i} : Finset (Fin N)), w j = z j then (1 : ℂ) else 0) =
      if w i = z i then 1 else 0 := by
    intro i
    congr 1
    apply propext
    constructor
    · intro h; exact h ⟨i, mem_singleton_self i⟩
    · intro h j
      have := mem_singleton.1 j.2
      rw [this]; exact h
  simp only [this]
  rw [prod_boole]
  simp only [basisVec, mem_univ, true_implies, funext_iff]

lemma bot_card_le {k : ℕ} (hk1 : 1 ≤ k) : ∀ B ∈ (⊥ : QPartition N).parts, B.card ≤ k := by
  intro B hB
  rw [Finpartition.parts_bot, mem_map] at hB
  obtain ⟨i, _, rfl⟩ := hB
  simpa using hk1

lemma basis_norm (z : Str N) : ∑ w, ‖basisVec z w‖ ^ 2 = 1 := by
  simp [basisVec, apply_ite]

lemma pureOp_trace (ψ : Vec N) : (pureOp ψ).trace = ((∑ z, ‖ψ z‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, pureOp]
  push_cast
  refine sum_congr rfl fun z _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; ring

lemma pureOp_smul (r : ℝ) (ψ : Vec N) :
    pureOp (fun z => ((r : ℝ) : ℂ) * ψ z) = (((r ^ 2 : ℝ)) : ℂ) • pureOp ψ := by
  ext u v
  simp only [pureOp, Matrix.smul_apply, smul_eq_mul, star_mul', Complex.star_def,
    Complex.conj_ofReal]
  push_cast; ring

/-- Normalisation of a vector (a fixed basis vector when it vanishes). -/
noncomputable def nrm (ψ : Vec N) : ℝ := ∑ z, ‖ψ z‖ ^ 2

noncomputable def normVec (ψ : Vec N) : Vec N :=
  if nrm ψ = 0 then basisVec (zeroStr N) else fun z => ((1 / Real.sqrt (nrm ψ) : ℝ) : ℂ) * ψ z

noncomputable def normPart (π : QPartition N) (ψ : Vec N) : QPartition N :=
  if nrm ψ = 0 then ⊥ else π

lemma nrm_nonneg (ψ : Vec N) : 0 ≤ nrm ψ := sum_nonneg fun z _ => by positivity

lemma eq_zero_of_nrm (ψ : Vec N) (h : nrm ψ = 0) : ψ = 0 := by
  funext z
  have := (sum_eq_zero_iff_of_nonneg (fun z _ => by positivity)).1 h z (mem_univ z)
  simpa using this

lemma normVec_norm (ψ : Vec N) : ∑ z, ‖normVec ψ z‖ ^ 2 = 1 := by
  unfold normVec
  split_ifs with h
  · exact basis_norm _
  · have hpos : 0 < nrm ψ := lt_of_le_of_ne (nrm_nonneg ψ) (Ne.symm h)
    simp only [norm_mul, Complex.norm_real, mul_pow, ← mul_sum]
    rw [Real.norm_of_nonneg (by positivity), div_pow, Real.sq_sqrt hpos.le, one_pow]
    change 1 / nrm ψ * nrm ψ = 1
    field_simp

lemma normVec_product (hN : 0 < N) {π : QPartition N} {ψ : Vec N} (h : IsProductOver π ψ) :
    IsProductOver (normPart π ψ) (normVec ψ) := by
  unfold normPart normVec
  split_ifs with h0
  · exact basis_product _
  · exact isProductOver_smul hN h _

lemma normPart_card {k : ℕ} (hk1 : 1 ≤ k) {π : QPartition N} (ψ : Vec N)
    (h : ∀ B ∈ π.parts, B.card ≤ k) : ∀ B ∈ (normPart π ψ).parts, B.card ≤ k := by
  unfold normPart
  split_ifs
  · exact bot_card_le hk1
  · exact h

lemma term_eq (a : ℝ) (ψ : Vec N) :
    ((a : ℝ) : ℂ) • pureOp ψ = ((a * nrm ψ : ℝ) : ℂ) • pureOp (normVec ψ) := by
  by_cases h : nrm ψ = 0
  · rw [h, mul_zero, eq_zero_of_nrm ψ h]
    ext u v
    simp [pureOp]
  · have hpos : 0 < nrm ψ := lt_of_le_of_ne (nrm_nonneg ψ) (Ne.symm h)
    unfold normVec
    rw [if_neg h, pureOp_smul, smul_smul, ← Complex.ofReal_mul]
    congr 2
    rw [div_pow, Real.sq_sqrt hpos.le]
    field_simp

lemma producible_of_sum {k : ℕ} (hN : 0 < N) (hk1 : 1 ≤ k) {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (ψ : ι → Vec N) (π : ι → QPartition N)
    (hk : ∀ i, ∀ B ∈ (π i).parts, B.card ≤ k) (hprod : ∀ i, IsProductOver (π i) (ψ i))
    {σ : Op N} (hσ : σ = ∑ i, ((a i : ℝ) : ℂ) • pureOp (ψ i)) (htr : σ.trace = 1) :
    IsKProducible k σ := by
  have hsum : ∑ i, a i * nrm (ψ i) = 1 := by
    have h := htr
    rw [hσ, Matrix.trace_sum] at h
    simp only [Matrix.trace_smul, pureOp_trace, smul_eq_mul] at h
    push_cast at h
    have h2 : ((∑ i, a i * nrm (ψ i) : ℝ) : ℂ) = 1 := by
      unfold nrm; push_cast; exact h
    exact_mod_cast h2
  let eqv := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun j => a (eqv.symm j) * nrm (ψ (eqv.symm j)),
    fun j => normVec (ψ (eqv.symm j)), fun j => normPart (π (eqv.symm j)) (ψ (eqv.symm j)),
    fun j => mul_nonneg (ha _) (nrm_nonneg _), ?_, fun j => normVec_norm _,
    fun j => normPart_card hk1 _ (hk _), fun j => normVec_product hN (hprod _), ?_⟩
  · rw [Equiv.sum_comp eqv.symm (fun i => a i * nrm (ψ i))]; exact hsum
  · rw [hσ, Equiv.sum_comp eqv.symm (fun i => ((a i * nrm (ψ i) : ℝ) : ℂ) • pureOp (normVec (ψ i)))]
    exact sum_congr rfl fun i _ => term_eq _ _


/-! ### Part B: the twirl is an average of product projectors -/

/-- `U_θ ψ`: multiply the amplitude at `u` by `i^{∑_j θ_j u_j}`. -/
noncomputable def phaseVec (θ : Fin N → ZMod 4) (ψ : Vec N) : Vec N :=
  fun u => Complex.I ^ (∑ j, (θ j).val * (if u j then 1 else 0)) * ψ u

lemma phaseVec_product {π : QPartition N} {ψ : Vec N} (h : IsProductOver π ψ)
    (θ : Fin N → ZMod 4) : IsProductOver π (phaseVec θ ψ) := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨fun B x => Complex.I ^ (∑ j : B, (θ j).val * (if x j then 1 else 0)) * φ B x,
    fun u => ?_⟩
  show Complex.I ^ (∑ j, (θ j).val * (if u j then 1 else 0)) * ψ u =
    ∏ B ∈ π.parts, (Complex.I ^ (∑ j : B, (θ j).val * (if u j then 1 else 0)) *
      φ B (fun i => u i))
  rw [prod_mul_distrib, hφ, prod_pow_eq_pow_sum]
  congr 2
  have hsplit : ∑ j, (θ j).val * (if u j then 1 else 0) =
      ∑ B ∈ π.parts, ∑ j ∈ B, (θ j).val * (if u j then 1 else 0) := by
    calc ∑ j, (θ j).val * (if u j then 1 else 0)
        = ∑ j ∈ π.parts.biUnion id, (θ j).val * (if u j then 1 else 0) := by
          rw [π.biUnion_parts]
      _ = ∑ B ∈ π.parts, ∑ j ∈ id B, (θ j).val * (if u j then 1 else 0) :=
          sum_biUnion π.disjoint
      _ = _ := rfl
  rw [hsplit]
  refine sum_congr rfl fun B _ => ?_
  exact (sum_coe_sort B (fun j => (θ j).val * (if u j then 1 else 0))).symm

/-- The phase group of Lemma 2. -/
def Θset (N : ℕ) : Finset (Fin N → ZMod 4) :=
  univ.filter (fun θ : Fin N → ZMod 4 => ∑ j, θ j = 0)

lemma Θset_card_pos : 0 < (Θset N).card :=
  card_pos.2 ⟨0, by simp [Θset]⟩

lemma star_I_pow (a : ℕ) : star (Complex.I ^ a) = Complex.I ^ (3 * a) := by
  rw [star_pow, Complex.star_def, Complex.conj_I, pow_mul]
  congr 1
  rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, Complex.I_sq]
  ring

lemma twirl_pureOp (ψ : Vec N) :
    twirl (pureOp ψ) = ∑ θ ∈ Θset N, (1 / ((Θset N).card : ℂ)) • pureOp (phaseVec θ ψ) := by
  ext u v
  simp only [twirl, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pureOp, phaseVec,
    star_mul', star_I_pow, mul_sum]
  rw [← Θset]
  refine sum_congr rfl fun θ _ => ?_
  rw [pow_add]
  have e : ∑ j, (θ j).val * 3 * (if v j then 1 else 0) =
      ∑ i, 3 * ((θ i).val * (if v i then 1 else 0)) := sum_congr rfl fun j _ => by ring
  rw [e]
  ring


/-! ### Part C: the tilted product vector of a partition -/

lemma restrict_const {π : QPartition N} {z : Str N} (hz : BlockConst π z)
    {B : Finset (Fin N)} (hB : B ∈ π.parts) (hne : B.Nonempty) :
    (fun i : B => z i) = fun _ => z hne.choose := by
  funext i
  exact hz B hB i i.2 hne.choose hne.choose_spec

/-- A distinguished block, which carries the phase. -/
noncomputable def block0 (π : QPartition N) : Finset (Fin N) :=
  if h : π.parts.Nonempty then h.choose else ∅

lemma block0_mem (hN : 0 < N) (π : QPartition N) : block0 π ∈ π.parts := by
  unfold block0
  rw [dif_pos (π.parts_nonempty (univ_ne_bot hN))]
  exact (π.parts_nonempty (univ_ne_bot hN)).choose_spec

noncomputable def tiltBlock (π : QPartition N) (s : Finset (Fin N) → ℝ) (ω : ℂ)
    (B : Finset (Fin N)) (x : B → Bool) : ℂ :=
  if x = (fun _ => false) then ((Real.exp (s B / 2) : ℝ) : ℂ)
  else if x = (fun _ => true) then
    ((Real.exp (-(s B) / 2) : ℝ) : ℂ) * (if B = block0 π then star ω else 1)
  else 0

/-- `ϕ_π = ⊗_B (e^{s_B/2} |0_B⟩ + e^{-s_B/2} ω_B |1_B⟩)`. -/
noncomputable def tiltVec (π : QPartition N) (s : Finset (Fin N) → ℝ) (ω : ℂ) : Vec N :=
  fun z => ∏ B ∈ π.parts, tiltBlock π s ω B (fun i => z i)

lemma tiltVec_product (π : QPartition N) (s : Finset (Fin N) → ℝ) (ω : ℂ) :
    IsProductOver π (tiltVec π s ω) := ⟨tiltBlock π s ω, fun _ => rfl⟩

lemma tiltVec_not_bc {π : QPartition N} (s : Finset (Fin N) → ℝ) (ω : ℂ) {z : Str N}
    (hz : ¬ BlockConst π z) : tiltVec π s ω z = 0 := by
  unfold BlockConst at hz
  push Not at hz
  obtain ⟨B, hB, i, hi, j, hj, hij⟩ := hz
  unfold tiltVec
  apply prod_eq_zero hB
  unfold tiltBlock
  have hne : ∀ b : Bool, (fun l : B => z l) ≠ fun _ => b := by
    intro b h
    have h1 := congrFun h ⟨i, hi⟩
    have h2 := congrFun h ⟨j, hj⟩
    exact hij (h1.trans h2.symm)
  rw [if_neg (hne false), if_neg (hne true)]

lemma tiltVec_bc_normsq {π : QPartition N} (s : Finset (Fin N) → ℝ) {ω : ℂ} (hω : ‖ω‖ = 1)
    {z : Str N} (hz : BlockConst π z) :
    ‖tiltVec π s ω z‖ ^ 2 = Real.exp (∑ B ∈ π.parts, s B * blockSign z B) := by
  unfold tiltVec
  rw [norm_prod, ← prod_pow, Real.exp_sum]
  refine prod_congr rfl fun B hB => ?_
  have hne : B.Nonempty := π.nonempty_of_mem_parts hB
  rw [restrict_const hz hB hne]
  simp only [blockSign, dif_pos hne]
  have hph : ‖(if B = block0 π then star ω else (1 : ℂ))‖ = 1 := by
    split_ifs
    · rw [norm_star, hω]
    · exact norm_one
  unfold tiltBlock
  cases hc : z hne.choose
  · rw [if_pos rfl, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
    simp only [Bool.false_eq_true, if_false]
    congr 1; push_cast; ring
  · have hft : (fun _ : B => true) ≠ (fun _ => false) := by
      intro h; have := congrFun h ⟨_, hne.choose_spec⟩; simp at this
    rw [if_neg hft, if_pos rfl, norm_mul, hph, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
    simp only [if_true]
    congr 1; push_cast; ring

lemma tiltVec_coh (hN : 0 < N) (π : QPartition N) (s : Finset (Fin N) → ℝ) (ω : ℂ) :
    tiltVec π s ω (zeroStr N) * star (tiltVec π s ω (oneStr N)) = ω := by
  have h0 : tiltVec π s ω (zeroStr N) = ∏ B ∈ π.parts, ((Real.exp (s B / 2) : ℝ) : ℂ) :=
    prod_congr rfl fun B _ => by unfold tiltBlock; exact if_pos rfl
  have h1 : tiltVec π s ω (oneStr N) = ∏ B ∈ π.parts,
      (((Real.exp (-(s B) / 2) : ℝ) : ℂ) * (if B = block0 π then star ω else 1)) := by
    refine prod_congr rfl fun B hB => ?_
    have hne : B.Nonempty := π.nonempty_of_mem_parts hB
    have hft : (fun i : B => oneStr N i) ≠ (fun _ => false) := by
      intro h; have := congrFun h ⟨_, hne.choose_spec⟩; simp [oneStr] at this
    unfold tiltBlock
    rw [if_neg hft]
    exact if_pos rfl
  rw [h0, h1, Complex.star_def, map_prod, ← prod_mul_distrib]
  have e : ∀ B ∈ π.parts, ((Real.exp (s B / 2) : ℝ) : ℂ) * (starRingEnd ℂ)
      (((Real.exp (-(s B) / 2) : ℝ) : ℂ) * (if B = block0 π then (starRingEnd ℂ) ω else 1)) =
      if B = block0 π then ω else 1 := by
    intro B _
    rw [map_mul, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
      show s B / 2 + -s B / 2 = 0 by ring, Real.exp_zero, Complex.ofReal_one, one_mul]
    split_ifs
    · exact Complex.conj_conj ω
    · exact map_one _
  rw [prod_congr rfl e, prod_ite_eq' π.parts (block0 π) (fun _ => ω), if_pos (block0_mem hN π)]


/-! ### Part D: assembling the decomposition -/

lemma producible_of_finset {k : ℕ} (hN : 0 < N) (hk1 : 1 ≤ k) {ι : Type*} (S : Finset ι)
    (a : ι → ℝ) (ha : ∀ i ∈ S, 0 ≤ a i) (ψ : ι → Vec N) (π : ι → QPartition N)
    (hk : ∀ i ∈ S, ∀ B ∈ (π i).parts, B.card ≤ k) (hprod : ∀ i ∈ S, IsProductOver (π i) (ψ i))
    {σ : Op N} (hσ : σ = ∑ i ∈ S, ((a i : ℝ) : ℂ) • pureOp (ψ i)) (htr : σ.trace = 1) :
    IsKProducible k σ :=
  producible_of_sum hN hk1 (fun i : S => a i) (fun i => ha i i.2) (fun i => ψ i) (fun i => π i)
    (fun i => hk i i.2) (fun i => hprod i i.2)
    (by rw [hσ]; exact (sum_coe_sort S (fun i => ((a i : ℝ) : ℂ) • pureOp (ψ i))).symm) htr

lemma tiltVec_diag (π : QPartition N) (s : Finset (Fin N) → ℝ) {ω : ℂ} (hω : ‖ω‖ = 1)
    (z : Str N) : tiltVec π s ω z * star (tiltVec π s ω z) = ((muTilt π s z : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  unfold muTilt
  split_ifs with h
  · rw [tiltVec_bc_normsq s hω h]
  · rw [tiltVec_not_bc s ω h]; simp

lemma basis_sum (r : Str N → ℝ) (u v : Str N) :
    (∑ z, ((r z : ℝ) : ℂ) • pureOp (basisVec z)) u v = if u = v then ((r u : ℝ) : ℂ) else 0 := by
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, pureOp, basisVec, smul_eq_mul]
  split_ifs with h
  · subst h
    rw [sum_eq_single u]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · apply sum_eq_zero; intro z _
    by_cases hu : u = z
    · subst hu; simp [Ne.symm h]
    · simp [hu]

open ComplexOrder in
theorem main {N k : ℕ} (hN : 2 ≤ N) (hk1 : 1 ≤ k) {σ : Op N}
    (hpsd : σ.PosSemidef) (htr : σ.trace = 1) (hX : IsSingleCoherenceX σ)
    {c : QPartition N → ℝ} {s : QPartition N → Finset (Fin N) → ℝ} (hc0 : ∀ π, 0 ≤ c π)
    (hcs : ∑ π ∈ univ.filter (fun π => IsKPartition k π), c π = ‖σ (zeroStr N) (oneStr N)‖)
    (hpop : ∀ z : Str N,
      ∑ π ∈ univ.filter (fun π => IsKPartition k π), c π * muTilt π (s π) z ≤ (σ z z).re) :
    IsKProducible k σ := by
  have hN0 : 0 < N := by omega
  have hN1 : 1 ≤ N := by omega
  have h01 : zeroStr N ≠ oneStr N := by
    intro h
    have := congrFun h ⟨0, hN0⟩
    simp [zeroStr, oneStr] at this
  set K := (univ : Finset (QPartition N)).filter (fun π => IsKPartition k π) with hK
  set γ := σ (zeroStr N) (oneStr N) with hγ
  set ω : ℂ := if γ = 0 then 1 else γ / ((‖γ‖ : ℝ) : ℂ) with hω
  have hω1 : ‖ω‖ = 1 := by
    rw [hω]; split_ifs with h
    · simp
    · rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h)]
  have hγω : ((‖γ‖ : ℝ) : ℂ) * ω = γ := by
    rw [hω]; split_ifs with h
    · simp [h]
    · have : ((‖γ‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h)
      field_simp
  have hherm := hpsd.isHermitian
  have hre : ∀ u, (((σ u u).re : ℝ) : ℂ) = σ u u := fun u => hherm.coe_re_apply_self u
  set Θ := Θset N with hΘ
  have hΘpos : (0 : ℝ) < Θ.card := by exact_mod_cast Θset_card_pos
  refine producible_of_finset hN0 hk1 ((K ×ˢ Θ).disjSum (univ : Finset (Str N)))
    (Sum.elim (fun p => c p.1 / Θ.card)
      (fun z => (σ z z).re - ∑ π ∈ K, c π * muTilt π (s π) z))
    ?_ (Sum.elim (fun p => phaseVec p.2 (tiltVec p.1 (s p.1) ω)) basisVec)
    (Sum.elim (fun p => p.1) (fun _ => ⊥)) ?_ ?_ ?_ htr
  · intro i hi
    rcases i with ⟨π, θ⟩ | z
    · exact div_nonneg (hc0 _) hΘpos.le
    · simp only [Sum.elim_inr]; linarith [hpop z]
  · intro i hi
    rcases i with ⟨π, θ⟩ | z
    · rw [inl_mem_disjSum, mem_product, hK, mem_filter] at hi
      exact hi.1.2.2
    · exact bot_card_le hk1
  · intro i hi
    rcases i with ⟨π, θ⟩ | z
    · exact phaseVec_product (tiltVec_product _ _ _) θ
    · exact basis_product z
  · rw [sum_disjSum, sum_product]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have htw : ∀ π, ∑ θ ∈ Θ, ((c π / Θ.card : ℝ) : ℂ) • pureOp (phaseVec θ (tiltVec π (s π) ω))
        = ((c π : ℝ) : ℂ) • twirl (pureOp (tiltVec π (s π) ω)) := by
      intro π
      rw [twirl_pureOp, smul_sum]
      refine sum_congr rfl fun θ _ => ?_
      rw [smul_smul]; congr 1; push_cast; ring
    rw [sum_congr rfl fun π _ => htw π]
    ext u v
    rw [Matrix.add_apply, basis_sum, Matrix.sum_apply]
    simp only [Matrix.smul_apply, smul_eq_mul, lemma2_twirl hN1]
    by_cases huv : u = v
    · subst huv
      simp only [true_or, if_true, pureOp]
      rw [sum_congr rfl fun π _ => by rw [tiltVec_diag _ _ hω1]]
      conv_lhs => rw [← hre u]
      push_cast
      ring
    · simp only [huv, if_false, add_zero, false_or]
      by_cases hu0 : u = zeroStr N ∧ v = oneStr N
      · obtain ⟨rfl, rfl⟩ := hu0
        simp only [true_and, if_true, pureOp, tiltVec_coh hN0, Ne.symm h01, and_false,
          or_false, false_and]
        rw [← sum_mul]
        rw [show ∑ π ∈ K, ((c π : ℝ) : ℂ) = ((‖γ‖ : ℝ) : ℂ) by rw [← hcs]; push_cast; rfl]
        exact hγω.symm
      by_cases hu1 : u = oneStr N ∧ v = zeroStr N
      · obtain ⟨rfl, rfl⟩ := hu1
        have hc : ∀ π, tiltVec π (s π) ω (oneStr N) * star (tiltVec π (s π) ω (zeroStr N))
            = star ω := by
          intro π
          have h := congrArg star (tiltVec_coh hN0 π (s π) ω)
          rw [star_mul', star_star] at h
          rw [mul_comm]; exact h
        simp only [h01, Ne.symm h01, and_false, false_and, and_self, or_false, false_or,
          if_true, pureOp, hc]
        rw [← sum_mul]
        rw [show ∑ π ∈ K, ((c π : ℝ) : ℂ) = ((‖γ‖ : ℝ) : ℂ) by rw [← hcs]; push_cast; rfl]
        rw [← hherm.apply (oneStr N) (zeroStr N), ← hγ]
        conv_lhs => rw [← hγω]
        rw [star_mul', Complex.star_def, Complex.conj_ofReal]
      · simp only [hu0, hu1, or_self, if_false, mul_zero, sum_const_zero]
        exact hX u v huv hu0 hu1

end LGHZ26If

open Classical ComplexOrder in
theorem solution {N k : ℕ} (hN : 2 ≤ N) (hk1 : 1 ≤ k) (hkN : k < N) {σ : Op N}
    (hpsd : σ.PosSemidef) (htr : σ.trace = 1) (hX : IsSingleCoherenceX σ)
    {c : QPartition N → ℝ} {s : QPartition N → Finset (Fin N) → ℝ} (hc0 : ∀ π, 0 ≤ c π)
    (hcs : ∑ π ∈ univ.filter (fun π => IsKPartition k π), c π = ‖σ (zeroStr N) (oneStr N)‖)
    (hpop : ∀ z : Str N,
      ∑ π ∈ univ.filter (fun π => IsKPartition k π), c π * muTilt π (s π) z ≤ (σ z z).re) :
    IsKProducible k σ :=
  LGHZ26If.main hN hk1 hpsd htr hX hc0 hcs hpop
