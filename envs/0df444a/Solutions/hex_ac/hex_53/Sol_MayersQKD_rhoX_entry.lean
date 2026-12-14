-- Prove2me | solution 1 for MayersQKD.rhoX_entry
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T08:03:12.284305+00:00
-- url     : https://prove2.me/submissions/1b6f6b52-9e9d-48a6-baed-93a26a84e7e7

import Mathlib
import Definitions.hex_ad.hex_32.Def_MayersQKD_rhoX

open MayersBC MayersQKD

namespace P2M_ac535bdd
open Matrix

noncomputable def chi (a : ZMod 2) : ℂ := if a = 0 then 1 else -1

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

lemma chi_add (a b : ZMod 2) : chi (a + b) = chi a * chi b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [chi, show (1 + 1 : ZMod 2) = 0 from rfl]

lemma chi_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    chi (∑ i ∈ s, f i) = ∏ i ∈ s, chi (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chi]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, chi_add, ih]

lemma neg_one_pow_val (v : ZMod 2) : (-1 : ℂ) ^ v.val = chi v := by
  rcases zmod2_cases v with rfl | rfl
  · simp [chi]
  · simp [chi, show (1 : ZMod 2).val = 1 from rfl]

lemma univ_zmod2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide

lemma amp_overlap (t t' : Bool) (h : t ≠ t') (a b : ZMod 2) :
    ∑ x : ZMod 2, bb84Amp t' b x * (starRingEnd ℂ) (bb84Amp t a x) =
      chi (a * b) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  rw [univ_zmod2, Finset.sum_pair zero_ne_one]
  cases t <;> cases t' <;> simp at h <;>
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [bb84Amp, neg_one_pow_val, chi, Complex.conj_ofReal, neg_div, one_div]

lemma overlap {N : ℕ} (θ₁ θ₂ : Bases N) (h : ∀ i, θ₁ i ≠ θ₂ i) (a b : Bits N) :
    inner ℂ (bb84State θ₁ a) (bb84State θ₂ b) =
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ N * chi (a ⬝ᵥ b) := by
  simp only [PiLp.inner_apply, bb84State, RCLike.inner_apply, map_prod]
  simp only [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (y : ZMod 2) =>
    bb84Amp (θ₂ i) (b i) y * (starRingEnd ℂ) (bb84Amp (θ₁ i) (a i) y))]
  simp only [amp_overlap _ _ (h _), Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, dotProduct, chi_sum]
  ring

open Classical in
lemma chi_sum_sub {N : ℕ} (C : Submodule (ZMod 2) (Bits N)) [DecidablePred (· ∈ C)]
    (z : Bits N) :
    ∑ β ∈ Finset.univ.filter (fun β => β ∈ C), chi (z ⬝ᵥ β) =
      if (∀ β ∈ C, z ⬝ᵥ β = 0) then ((Finset.univ.filter (fun β => β ∈ C)).card : ℂ) else 0 := by
  split_ifs with h
  · rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro β hβ
    rw [h β (by simpa using hβ)]
    simp [chi]
  · push Not at h
    obtain ⟨w, hw, hzw⟩ := h
    set S := ∑ β ∈ Finset.univ.filter (fun β => β ∈ C), chi (z ⬝ᵥ β) with hSdef
    have hS : S = chi (z ⬝ᵥ w) * S := by
      calc S = ∑ β ∈ Finset.univ.filter (fun β => β ∈ C), chi (z ⬝ᵥ (β + w)) := by
            apply Finset.sum_nbij' (fun β => β - w) (fun β => β + w)
            · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
              exact C.sub_mem ha hw
            · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
              exact C.add_mem ha hw
            · intro a _; simp
            · intro a _; simp
            · intro a _; simp
        _ = ∑ β ∈ Finset.univ.filter (fun β => β ∈ C), chi (z ⬝ᵥ w) * chi (z ⬝ᵥ β) := by
            apply Finset.sum_congr rfl
            intro β _
            rw [dotProduct_add, chi_add, mul_comm]
        _ = chi (z ⬝ᵥ w) * S := by rw [hSdef, Finset.mul_sum]
    have hchi : chi (z ⬝ᵥ w) = -1 := by simp [chi, hzw]
    rw [hchi] at hS
    have h2 : (2 : ℂ) * S = 0 := by linear_combination hS
    rcases mul_eq_zero.mp h2 with h3 | h3
    · norm_num at h3
    · exact h3


lemma rowCode_iff {N r m : ℕ} (f : HashMatrix r m N) (z : Bits N) :
    z ∈ rowCode f ↔ ∀ c ∈ LinearMap.ker (Matrix.mulVecLin f), z ⬝ᵥ c = 0 := by
  constructor
  · intro hz c hc
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hc
    induction hz using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      have := congrFun hc i
      simpa [Matrix.mulVec, dotProduct] using this
    | zero => simp
    | add y w _ _ hy hw => rw [add_dotProduct, hy, hw, add_zero]
    | smul a y _ hy => rw [smul_dotProduct, hy, smul_zero]
  · intro hz
    let φ : Module.Dual (ZMod 2) (Bits N) :=
      { toFun := fun c => z ⬝ᵥ c
        map_add' := fun a b => dotProduct_add z a b
        map_smul' := fun a b => by simp [dotProduct_smul] }
    have hφ : φ ∈ (LinearMap.ker (Matrix.mulVecLin f)).dualAnnihilator := by
      rw [Submodule.mem_dualAnnihilator]
      intro c hc
      exact hz c hc
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hφ
    obtain ⟨ψ, hψ⟩ := hφ
    set a : Fin r ⊕ Fin m → ZMod 2 := fun i => ψ (Pi.single i 1) with ha
    have key : ∀ c : Bits N, z ⬝ᵥ c = (a ᵥ* f) ⬝ᵥ c := by
      intro c
      have h1 : z ⬝ᵥ c = ψ (f *ᵥ c) := by
        have := LinearMap.congr_fun hψ c
        simpa [φ, LinearMap.dualMap_apply] using this.symm
      rw [h1, ← Matrix.dotProduct_mulVec]
      rw [LinearMap.pi_apply_eq_sum_univ ψ (f *ᵥ c)]
      simp only [dotProduct, smul_eq_mul, ha]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_comm]
      congr 2
      funext j
      simp [Pi.single_apply, eq_comm]
    have hz' : z = a ᵥ* f := by
      funext j
      have := key (Pi.single j 1)
      simpa [dotProduct_single] using this
    rw [hz', Matrix.vecMul_eq_sum]
    refine Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ ?_)
    exact Submodule.subset_span ⟨i, rfl⟩

end P2M_ac535bdd

open Classical in
open P2M_ac535bdd in
theorem solution {N r m : ℕ} (θ θhat : Bases N) (hθ : ∀ i, θhat i ≠ θ i)
    (f : HashMatrix r m N) (hf : f.rank = r + m) (x : Fin r ⊕ Fin m → ZMod 2) (β : Bits N)
    (hβ : f.mulVec β = x) (α α' : Bits N) :
    matEntry θhat (rhoX f θ x) α α' =
      (1 / 2 : ℂ) ^ N *
        (if α + α' ∈ rowCode f then (-1 : ℂ) ^ ((α + α') ⬝ᵥ β).val else 0) := by
  set K := LinearMap.ker (Matrix.mulVecLin f) with hK
  have h1 : matEntry θhat (rhoX f θ x) α α' = (2 : ℂ) ^ ((r : ℤ) + m - N) *
      ∑ b ∈ coset f x,
        (inner ℂ (bb84State θ b) (bb84State θhat α') *
          inner ℂ (bb84State θhat α) (bb84State θ b)) := by
    simp only [matEntry, rhoX, stateSum, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sum_apply, InnerProductSpace.rankOne_apply, inner_smul_right, inner_sum]
  rw [h1]
  simp only [overlap θ θhat (fun i => (hθ i).symm), overlap θhat θ hθ]
  set c : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ with hc
  have hterm : ∀ b : Bits N, (c ^ N * chi (b ⬝ᵥ α')) * (c ^ N * chi (α ⬝ᵥ b)) =
      (c ^ N * c ^ N) * chi ((α + α') ⬝ᵥ b) := by
    intro b
    rw [add_dotProduct, chi_add, dotProduct_comm b α']
    ring
  simp only [hterm, ← Finset.mul_sum]
  have hshift : ∑ b ∈ coset f x, chi ((α + α') ⬝ᵥ b) =
      chi ((α + α') ⬝ᵥ β) * ∑ b ∈ Finset.univ.filter (fun b => b ∈ K), chi ((α + α') ⬝ᵥ b) := by
    rw [Finset.mul_sum]
    apply Finset.sum_nbij' (fun b => b - β) (fun b => b + β)
    · intro b hb
      simp only [coset, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hK, LinearMap.mem_ker,
        Matrix.mulVecLin_apply]
      rw [Matrix.mulVec_sub, hb, hβ, sub_self]
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hK, LinearMap.mem_ker,
        Matrix.mulVecLin_apply] at hb
      simp only [coset, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Matrix.mulVec_add, hb, hβ, zero_add]
    · intro b _; simp
    · intro b _; simp
    · intro b _
      rw [← chi_add, ← dotProduct_add]
      simp
  rw [hshift, chi_sum_sub K (α + α')]
  have hcc : c ^ N * c ^ N = (1 / 2 : ℂ) ^ N := by
    rw [← mul_pow, hc, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    push_cast; ring
  have hrank : Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin f)) = r + m := hf
  have hnull := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin f)
  rw [hrank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hnull
  have hcard : ((Finset.univ.filter (fun b => b ∈ K)).card : ℂ) = 2 ^ (N - (r + m)) := by
    have h2 : (Finset.univ.filter (fun b => b ∈ K)).card = Fintype.card K := by
      rw [Fintype.card_subtype]
    have h3 : Fintype.card K = 2 ^ Module.finrank (ZMod 2) K := by
      rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
    rw [h2, h3]
    have : Module.finrank (ZMod 2) K = N - (r + m) := by rw [hK]; omega
    rw [this]
    push_cast
    ring
  have hpow : (2 : ℂ) ^ ((r : ℤ) + m - N) * 2 ^ (N - (r + m)) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (two_ne_zero)]
    have : ((r : ℤ) + m - N) + ((N - (r + m) : ℕ) : ℤ) = 0 := by omega
    rw [this, zpow_zero]
  by_cases hP : α + α' ∈ rowCode f
  · rw [if_pos ((rowCode_iff f _).mp hP), if_pos hP, hcard, hcc, neg_one_pow_val]
    linear_combination ((1 / 2 : ℂ) ^ N * chi ((α + α') ⬝ᵥ β)) * hpow
  · rw [if_neg (fun h' => hP ((rowCode_iff f _).mpr h')), if_neg hP]
    simp
