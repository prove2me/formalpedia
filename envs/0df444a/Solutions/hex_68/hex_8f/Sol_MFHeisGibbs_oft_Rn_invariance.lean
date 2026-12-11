-- Prove2me | solution 1 for MFHeisGibbs.oft_Rn_invariance
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T04:54:36.939024+00:00
-- url     : https://prove2.me/submissions/97ecbefa-7db3-4920-9245-b327aaff01da

import Definitions.hex_ed.hex_66.Def_MFHeisGibbs_Generators
import Definitions.hex_f8.hex_e2.Def_MFHeisGibbs_KMS

open Matrix MFHeisGibbs
open scoped ComplexOrder

namespace RnAux

variable {n : ℕ}

def siteOp (i : Fin n) (g : Matrix Bool Bool ℂ) : Op n :=
  Matrix.of fun x y => if ∀ j, j ≠ i → x j = y j then g (x i) (y i) else 0

theorem pauliAt_eq (i : Fin n) (a : Fin 3) : pauliAt i a = siteOp i (pauli a) := rfl

theorem siteOp_mul (i : Fin n) (g h : Matrix Bool Bool ℂ) :
    siteOp i g * siteOp i h = siteOp i (g * h) := by
  ext x y
  rw [Matrix.mul_apply]
  have hsub : ∀ z, z ∉ ({Function.update x i false, Function.update x i true} : Finset _) →
      siteOp i g x z * siteOp i h z y = 0 := by
    intro z hz
    simp only [siteOp, Matrix.of_apply]
    rw [if_neg, zero_mul]
    intro hc; apply hz
    have : z = Function.update x i (z i) := by
      funext k; by_cases hk : k = i
      · subst hk; simp
      · rw [Function.update_of_ne hk]; exact (hc k hk).symm
    cases hzi : z i <;> rw [hzi] at this <;> simp [this]
  rw [← Finset.sum_subset (Finset.subset_univ _) (fun z _ hz => hsub z hz)]
  rw [Finset.sum_pair (by intro h; have := congrFun h i; simp at this)]
  have hx : ∀ b, ∀ k, k ≠ i → x k = Function.update x i b k := fun b k hk => by
    rw [Function.update_of_ne hk]
  have hy : ∀ b, (∀ k, k ≠ i → Function.update x i b k = y k) ↔ (∀ k, k ≠ i → x k = y k) :=
    fun b => forall₂_congr fun k hk => by rw [Function.update_of_ne hk]
  simp only [siteOp, Matrix.of_apply, if_pos (hx false), if_pos (hx true), Function.update_self,
    hy]
  by_cases hC : ∀ k, k ≠ i → x k = y k
  · simp only [if_pos hC, Matrix.mul_apply, Fintype.sum_bool]; exact add_comm _ _
  · simp only [if_neg hC]; simp

theorem siteOp_sub (i : Fin n) (g h : Matrix Bool Bool ℂ) :
    siteOp i (g - h) = siteOp i g - siteOp i h := by
  ext x y; simp only [siteOp, Matrix.of_apply, Matrix.sub_apply]; split_ifs <;> simp

theorem siteOp_sum_smul (i : Fin n) (k : Fin 3 → ℂ) (g : Fin 3 → Matrix Bool Bool ℂ) :
    siteOp i (∑ c, k c • g c) = ∑ c, k c • siteOp i (g c) := by
  ext x y; simp only [siteOp, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply]
  split_ifs <;> simp

theorem pauliAt_apply (i : Fin n) (a : Fin 3) (x y : Fin n → Bool) :
    pauliAt i a x y = if ∀ k, k ≠ i → x k = y k then pauli a (x i) (y i) else 0 := rfl

theorem pauliAt_mul_ne {i j : Fin n} (hij : i ≠ j) (a b : Fin 3) (x y : Fin n → Bool) :
    (pauliAt i a * pauliAt j b) x y =
      if ∀ k, k ≠ i → k ≠ j → x k = y k then pauli a (x i) (y i) * pauli b (x j) (y j) else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Function.update x i (y i))]
  · rw [pauliAt_apply, pauliAt_apply, if_pos (fun k hk => by rw [Function.update_of_ne hk]),
      Function.update_self, Function.update_of_ne hij.symm]
    by_cases hC : ∀ k, k ≠ i → k ≠ j → x k = y k
    · rw [if_pos hC, if_pos]
      intro k hk
      by_cases hki : k = i
      · subst hki; simp
      · rw [Function.update_of_ne hki]; exact hC k hki hk
    · rw [if_neg hC, if_neg, mul_zero]
      intro h; apply hC; intro k hki hkj
      have := h k hkj
      rwa [Function.update_of_ne hki] at this
  · intro z _ hz
    rw [pauliAt_apply, pauliAt_apply]
    by_cases h1 : ∀ k, k ≠ i → x k = z k
    · by_cases h2 : ∀ k, k ≠ j → z k = y k
      · exfalso; apply hz; funext k
        by_cases hki : k = i
        · subst hki; simp [h2 k hij]
        · rw [Function.update_of_ne hki]; exact (h1 k hki).symm
      · rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem pauliAt_comm_ne {i j : Fin n} (hij : i ≠ j) (a b : Fin 3) :
    pauliAt i a * pauliAt j b = pauliAt j b * pauliAt i a := by
  ext x y
  rw [pauliAt_mul_ne hij, pauliAt_mul_ne hij.symm]
  have hc : (∀ k, k ≠ i → k ≠ j → x k = y k) ↔ (∀ k, k ≠ j → k ≠ i → x k = y k) :=
    forall_congr' fun k => ⟨fun h a b => h b a, fun h a b => h b a⟩
  simp only [hc, mul_comm]

def E : Fin 3 → Fin 3 → Fin 3 → ℂ
  | 0, 1, 2 => Complex.I | 1, 2, 0 => Complex.I | 2, 0, 1 => Complex.I
  | 0, 2, 1 => -Complex.I | 1, 0, 2 => -Complex.I | 2, 1, 0 => -Complex.I
  | _, _, _ => 0

theorem E_antisymm (b a c : Fin 3) : E b c a = -E b a c := by
  fin_cases b <;> fin_cases a <;> fin_cases c <;> simp [E]

theorem E_herm (b a c : Fin 3) : star (E b c a) = E b a c := by
  fin_cases b <;> fin_cases a <;> fin_cases c <;> simp [E]

theorem pauli_comm (b a : Fin 3) :
    pauli b * pauli a - pauli a * pauli b = ∑ c, (2 * E b a c) • pauli c := by
  fin_cases b <;> fin_cases a <;> ext x y <;> cases x <;> cases y <;>
    simp [E, pauli, Fin.sum_univ_three, Matrix.mul_apply] <;> ring_nf <;> simp [Complex.I_sq]


/-- The commutator superoperator `ad_S = [S, ·]`. -/
noncomputable def ad (S : Op n) : Op n →ₗ[ℂ] Op n := LinearMap.mulLeft ℂ S - LinearMap.mulRight ℂ S

theorem ad_apply (S X : Op n) : ad S X = S * X - X * S := rfl

theorem ad_Stot_pauliAt (b a : Fin 3) (i : Fin n) :
    ad (Stot n b) (pauliAt i a) = ∑ c, E b a c • pauliAt i c := by
  rw [ad_apply, Stot, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · rw [pauliAt_eq, pauliAt_eq, siteOp_mul, siteOp_mul, ← siteOp_sub, pauli_comm,
      siteOp_sum_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [smul_smul, ← pauliAt_eq]; congr 1; ring
  · intro j _ hj; rw [pauliAt_comm_ne hj, sub_self]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem ad_Stot_Stot (b a : Fin 3) :
    ad (Stot n b) (Stot n a) = ∑ c, E b a c • Stot n c := by
  conv_lhs => arg 2; rw [Stot]
  rw [map_smul, map_sum]
  simp only [ad_Stot_pauliAt]
  simp only [Stot, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => by rw [mul_comm]

theorem ad_mul (S X Y : Op n) : ad S (X * Y) = ad S X * Y + X * ad S Y := by
  simp only [ad_apply]; noncomm_ring

theorem sum_E_symm {V : Type*} [AddCommGroup V] [Module ℂ V] (b : Fin 3) (M : Fin 3 → Fin 3 → V)
    (hM : ∀ a c, M a c = M c a) : ∑ a, ∑ c, E b a c • M a c = 0 := by
  have h : ∑ a, ∑ c, E b a c • M a c = -∑ a, ∑ c, E b a c • M a c := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    rw [E_antisymm, hM, neg_smul]
  have h2 : (2 : ℂ) • ∑ a, ∑ c, E b a c • M a c = 0 := by
    rw [two_smul]; nth_rewrite 2 [h]; exact add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

theorem ad_Stot_Hn (b : Fin 3) : ad (Stot n b) (Hn n) = 0 := by
  rw [Hn, map_smul, map_sum]
  simp only [ad_mul, ad_Stot_Stot, Finset.sum_mul, Finset.mul_sum, mul_smul_comm, smul_mul_assoc,
    ← Finset.sum_add_distrib, ← smul_add]
  rw [sum_E_symm b (fun a c => Stot n c * Stot n a + Stot n a * Stot n c)
    (fun a c => add_comm _ _), smul_zero]


theorem specProj_eq_cfc {H : Op n} (hH : H.IsHermitian) (E : ℝ) :
    specProj hH E = cfc (Set.indicator {E} (1 : ℝ → ℝ)) H := by
  classical
  rw [hH.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, specProj]
  have hd : (fun i => if hH.eigenvalues i = E then (1 : ℂ) else 0) =
      RCLike.ofReal ∘ (Set.indicator {E} (1 : ℝ → ℝ)) ∘ hH.eigenvalues := by
    funext i
    by_cases h : hH.eigenvalues i = E <;> simp [h, Function.comp_def]
  rw [hd]
  rfl

theorem Stot_comm_specProj (b : Fin 3) (E : ℝ) :
    Stot n b * specProj (Hn_isHermitian n) E = specProj (Hn_isHermitian n) E * Stot n b := by
  have hc : Commute (Hn n) (Stot n b) := by
    have h := ad_Stot_Hn (n := n) b
    rw [ad_apply, sub_eq_zero] at h
    exact h.symm
  rw [specProj_eq_cfc]
  exact (hc.cfc_real _).eq.symm

theorem ad_bohrComp (b : Fin 3) (A : Op n) (ν : ℝ) :
    ad (Stot n b) (bohrComp (Hn_isHermitian n) A ν) =
      bohrComp (Hn_isHermitian n) (ad (Stot n b) A) ν := by
  simp only [bohrComp, map_sum]
  refine Finset.sum_congr rfl fun E' _ => Finset.sum_congr rfl fun E _ => ?_
  split_ifs
  · simp only [ad_apply]
    have h1 := Stot_comm_specProj (n := n) b E'
    have h2 := Stot_comm_specProj (n := n) b E
    simp only [Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul]
    rw [← Matrix.mul_assoc (Stot n b), h1, ← h2]
    simp only [Matrix.mul_assoc]
  · simp

theorem bohrComp_sum_smul (A : Fin 3 → Op n) (k : Fin 3 → ℂ) (ν : ℝ) :
    bohrComp (Hn_isHermitian n) (∑ c, k c • A c) ν =
      ∑ c, k c • bohrComp (Hn_isHermitian n) (A c) ν := by
  let L : Op n →ₗ[ℂ] Op n :=
    { toFun := fun A => bohrComp (Hn_isHermitian n) A ν
      map_add' := fun A B => by
        simp only [bohrComp, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun E' _ => Finset.sum_congr rfl fun E _ => ?_
        split_ifs <;> simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c A => by
        simp only [bohrComp, Finset.smul_sum, RingHom.id_apply]
        refine Finset.sum_congr rfl fun E' _ => Finset.sum_congr rfl fun E _ => ?_
        split_ifs <;> simp }
  have h : ∀ A, bohrComp (Hn_isHermitian n) A ν = L A := fun A => rfl
  simp only [h, map_sum, map_smul]

theorem ad_sig (b a : Fin 3) (i : Fin n) (ν : ℝ) :
    ad (Stot n b) (sig i a ν) = ∑ c, E b a c • sig i c ν := by
  rw [sig, ad_bohrComp, ad_Stot_pauliAt, bohrComp_sum_smul]; rfl

theorem ad_conjTranspose {S : Op n} (hS : Sᴴ = S) (A : Op n) : ad S Aᴴ = -(ad S A)ᴴ := by
  simp only [ad_apply, conjTranspose_sub, conjTranspose_mul, hS, neg_sub]

theorem cancel_pair {S : Op n} (hS : Sᴴ = S) (b : Fin 3) (X : Op n) (A B : Fin 3 → Op n)
    (hA : ∀ a, ad S (A a) = ∑ c, E b a c • A c) (hB : ∀ a, ad S (B a) = ∑ c, E b a c • B c) :
    ∑ a, (ad S (A a)ᴴ * X * B a + (A a)ᴴ * X * ad S (B a)) = 0 := by
  simp only [ad_conjTranspose hS, hA, hB, conjTranspose_sum, conjTranspose_smul, Finset.sum_mul,
    Finset.mul_sum, smul_mul_assoc, mul_smul_comm, Finset.sum_add_distrib, neg_mul,
    Finset.sum_neg_distrib]
  rw [Finset.sum_comm, neg_add_eq_zero]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  rw [E_herm]


theorem ad_sandwich (S A X B : Op n) :
    ad S (A * X * B) - A * ad S X * B = ad S A * X * B + A * X * ad S B := by
  simp only [ad_apply]; noncomm_ring

theorem transF_ad (β s : ℝ) (f : ℝ → ℂ) (b : Fin 3) (X : Op n) :
    ad (Stot n b) (transF β s f n X) = transF β s f n (ad (Stot n b) X) := by
  rw [← sub_eq_zero]
  simp only [transF, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
    map_smul, ← Finset.sum_sub_distrib, ← smul_sub]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun ν _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun μ _ => ?_
  rw [← Finset.smul_sum]
  have h := cancel_pair (Stot_isHermitian n b) b X (fun a => sig i a ν) (fun a => sig i a μ)
    (fun a => ad_sig b a i ν) (fun a => ad_sig b a i μ)
  simp only [conjMap, LinearMap.coe_mk, AddHom.coe_mk, ad_sandwich, h, smul_zero]

theorem LF_ad (β s : ℝ) (f : ℝ → ℂ) (b : Fin 3) (X : Op n) :
    ad (Stot n b) (LF β s f n X) = LF β s f n (ad (Stot n b) X) := by
  have h1 : ad (Stot n b) (transF β s f n 1) = 0 := by
    rw [transF_ad, ad_apply, Matrix.mul_one, Matrix.one_mul, sub_self, map_zero]
  simp only [LF, lindbladOf, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, map_sub, map_smul, map_add, ad_mul, h1,
    transF_ad, zero_mul, mul_zero, zero_add, add_zero]

theorem mem_Rn_iff (X : Op n) : X ∈ Rn n ↔ ∀ b, ad (Stot n b) X = 0 := by
  show (∀ α, X * Stot n α = Stot n α * X) ↔ _
  simp only [ad_apply, sub_eq_zero]
  exact forall_congr' fun _ => eq_comm

/-- The Hilbert–Schmidt adjoint, as in `MFHeisGibbs.hsAdjoint`. -/
noncomputable def hsAdj (L : Module.End ℂ (Op n)) : Module.End ℂ (Op n) where
  toFun X := Matrix.of fun a b => trace ((L (Matrix.single a b 1))ᴴ * X)
  map_add' X Y := by ext a b; simp [mul_add, trace_add]
  map_smul' c X := by ext a b; simp [trace_smul]

theorem trace_hsAdj (L : Module.End ℂ (Op n)) (X Y : Op n) :
    trace (Yᴴ * L X) = trace ((hsAdj L Y)ᴴ * X) := by
  have hX : X = ∑ a, ∑ b, X a b • Matrix.single a b (1 : ℂ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single X]
    simp only [Matrix.smul_single, smul_eq_mul, mul_one]
  have hl : trace (Yᴴ * L X) = ∑ a, ∑ b, X a b * trace (Yᴴ * L (Matrix.single a b 1)) := by
    conv_lhs => rw [hX]
    simp only [map_sum, map_smul, Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul,
      smul_eq_mul]
  have hct : ∀ A B : Op n, trace (Aᴴ * B) = ∑ c, ∑ b, star (A b c) * B b c := by
    intro A B; simp [Matrix.trace, Matrix.mul_apply]
  have hst : ∀ A : Op n, star (trace (Aᴴ * Y)) = trace (Yᴴ * A) := by
    intro A; rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  have hr : trace ((hsAdj L Y)ᴴ * X) =
      ∑ c, ∑ b, trace (Yᴴ * L (Matrix.single b c 1)) * X b c := by
    rw [hct]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← hst]
    rfl
  rw [hl, hr, Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => mul_comm _ _

theorem trace_ad_left {S : Op n} (hS : Sᴴ = S) (V Z : Op n) :
    trace ((ad S V)ᴴ * Z) = trace (Vᴴ * ad S Z) := by
  simp only [ad_apply, conjTranspose_sub, conjTranspose_mul, hS, Matrix.sub_mul, Matrix.mul_sub,
    trace_sub, Matrix.mul_assoc]
  rw [trace_mul_comm S (Vᴴ * Z), Matrix.mul_assoc]

theorem hsAdj_LF_Rn (β s : ℝ) (f : ℝ → ℂ) (Y : Op n) (hY : Y ∈ Rn n) :
    hsAdj (LF β s f n) Y ∈ Rn n := by
  rw [mem_Rn_iff] at hY ⊢
  intro b
  have key : ∀ Z, trace ((ad (Stot n b) (hsAdj (LF β s f n) Y))ᴴ * Z) = 0 := by
    intro Z
    rw [trace_ad_left (Stot_isHermitian n b), ← trace_hsAdj, ← LF_ad,
      ← trace_ad_left (Stot_isHermitian n b), hY b, conjTranspose_zero, Matrix.zero_mul,
      trace_zero]
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (key _)

end RnAux

open MFHeisGibbs RnAux

theorem solution (f : ℝ → ℂ) (hf : KMSRel f) (β : ℝ) (hβ : 0 < β) (s : ℝ)
    (hs : 0 < s) (n : ℕ) (hn : 2 ≤ n) :
    (∀ X ∈ Rn n, LF β s f n X ∈ Rn n) ∧
      (∀ X ∈ hsPerp (Rn n), LF β s f n X ∈ hsPerp (Rn n)) := by
  refine ⟨fun X hX => ?_, fun X hX Y hY => ?_⟩
  · rw [mem_Rn_iff] at hX ⊢
    intro b
    rw [LF_ad, hX b, map_zero]
  · rw [trace_hsAdj]
    exact hX _ (hsAdj_LF_Rn β s f Y hY)
