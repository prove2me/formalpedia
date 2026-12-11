-- Prove2me | solution 1 for MFInterchange.lemma_F_1
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T04:41:51.309095+00:00
-- url     : https://prove2.me/submissions/16eaf93f-ad7c-4d12-a24c-9441c47a9852

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy

/-!
# Lemma F.1 (MFInterchange): the SU(d) Casimir gap

`L_SU(d)` has kernel `comm(SU(d))`, satisfies the KMS Poincaré inequality `−L ≥ 1` on
`comm(SU(d))^{⊥ρ}`, and has spectral gap exactly `1`.

Proof outline.
* Every `Λ^tot_α = L(λ_α)`, `L(M) = ∑_u M^{(u)}`, commutes with `H` (a sum of swaps), so its Bohr
  decomposition is concentrated at `ω = 0` where the Metropolis weight is `1`; hence
  `L_SU = −(1/4d) ∑_α ad²_{Λ_α}`.  Completeness of the Gell–Mann family
  (`∑_α Tr(λ_α M) λ_α = 2M − (2/d) Tr(M) 1`) rewrites this as `L_SU = −(1/2d) K` with the
  `gl(d)` Casimir `K = ∑_{a,b} ε_{ab} ε_{ba}`, `ε_{ab} = ad_{L(e_{ab})}`.
* Weights: on matrix units `|x⟩⟨y|` the Cartan operators `ε_{aa}` act by `μ = wt(x) − wt(y)`.
  On a weight space with `μ ≠ 0`, `⟨X, K X⟩ = ∑ ‖ε_{ba}X‖² ≥ (∑ μ_a² + ½∑|μ_a − μ_b|)‖X‖²
  ≥ 2d‖X‖²` (commutation relations + an integer inequality).  An eigenvector of `K` with nonzero
  eigenvalue `c` has a weight component which is again an eigenvector; if its weight is `0`, some
  `ε_{ba}` moves it to a nonzero weight (`K` commutes with all `ε`).  Hence `c ≥ 2d`.
* The spectral theorem (on the Euclidean space of matrix entries) turns the eigenvalue bound into
  the Hilbert–Schmidt Poincaré inequality on `(ker K)^⊥`; the KMS version follows by
  `Z = ρ^{1/4} O ρ^{1/4}` since `ρ` commutes with every `L(M)` and with every `Q(U)`.
* `ker K = {X : [L(M), X] = 0 ∀ M} = comm(SU(d))`: one direction differentiates
  `t ↦ Q(e^{tK})` (`K` skew-Hermitian, rescaled to determinant one), the other writes
  `U = e^M` (continuous functional calculus) and `Q(e^M) = e^{L(M)}`.
* `L(e_{01})` is an eigenvector with `L_SU(L(e_{01})) = −L(e_{01})`.
-/

open Matrix Filter Topology

namespace F1Aux
open MFInterchange

variable {d n : ℕ}

/-! ### Product operators -/

/-- The product operator `A_1 ⊗ ⋯ ⊗ A_n`. -/
def tprod (A : Fin n → Matrix (Fin d) (Fin d) ℂ) : Op d n :=
  Matrix.of fun x y => ∏ w, A w (x w) (y w)

theorem tprod_mul (A B : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    tprod A * tprod B = tprod (fun w => A w * B w) := by
  ext x y
  simp only [tprod, Matrix.mul_apply, Matrix.of_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.prod_mul_distrib]

theorem tprod_one : tprod (fun _ => (1 : Matrix (Fin d) (Fin d) ℂ)) = (1 : Op d n) := by
  ext x y
  simp only [tprod, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.prod_boole]
  simp [funext_iff]

theorem siteOp_eq (u : Fin n) (M : Matrix (Fin d) (Fin d) ℂ) :
    siteOp u M = tprod (fun w => if w = u then M else 1) := by
  ext x y
  simp only [siteOp, tprod, Matrix.of_apply]
  rw [Fintype.prod_eq_mul_prod_compl u, if_pos rfl]
  have h : ∏ w ∈ {u}ᶜ, (if w = u then M else 1) (x w) (y w) =
      ∏ w ∈ {u}ᶜ, (if x w = y w then (1 : ℂ) else 0) := by
    refine Finset.prod_congr rfl fun w hw => ?_
    have : w ≠ u := by simpa using hw
    rw [if_neg this, Matrix.one_apply]
  rw [h, Finset.prod_boole]
  by_cases hc : ∀ j, j ≠ u → x j = y j
  · rw [if_pos hc, if_pos (fun w hw => hc w (by simpa using hw)), mul_one]
  · rw [if_neg hc, if_neg (fun h' => hc fun j hj => h' j (by simpa using hj)), mul_zero]

theorem siteOp_mul (u : Fin n) (A B : Matrix (Fin d) (Fin d) ℂ) :
    siteOp u A * siteOp u B = siteOp u (A * B) := by
  rw [siteOp_eq, siteOp_eq, siteOp_eq, tprod_mul]
  congr 1; funext w
  split_ifs <;> simp

theorem siteOp_comm {u v : Fin n} (h : u ≠ v) (A B : Matrix (Fin d) (Fin d) ℂ) :
    siteOp u A * siteOp v B = siteOp v B * siteOp u A := by
  rw [siteOp_eq, siteOp_eq, tprod_mul, tprod_mul]
  congr 1; funext w
  by_cases hu : w = u
  · subst hu; rw [if_pos rfl, if_neg h]; simp
  · rw [if_neg hu]; simp

theorem siteOp_add (u : Fin n) (A B : Matrix (Fin d) (Fin d) ℂ) :
    siteOp u (A + B) = siteOp u A + siteOp u B := by
  ext x y; simp only [siteOp, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp

theorem siteOp_smul (u : Fin n) (c : ℂ) (A : Matrix (Fin d) (Fin d) ℂ) :
    siteOp u (c • A) = c • siteOp u A := by
  ext x y; simp only [siteOp, Matrix.of_apply, Matrix.smul_apply]; split_ifs <;> simp

theorem siteOp_zero (u : Fin n) : siteOp u (0 : Matrix (Fin d) (Fin d) ℂ) = 0 := by
  ext x y; simp [siteOp]

theorem siteOp_sub (u : Fin n) (A B : Matrix (Fin d) (Fin d) ℂ) :
    siteOp u (A - B) = siteOp u A - siteOp u B := by
  ext x y; simp only [siteOp, Matrix.of_apply, Matrix.sub_apply]; split_ifs <;> simp

theorem siteOp_one (u : Fin n) : siteOp u (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  rw [siteOp_eq, ← tprod_one]
  congr 1; funext w; split_ifs <;> rfl

theorem siteOp_conjTranspose (u : Fin n) (A : Matrix (Fin d) (Fin d) ℂ) :
    (siteOp u A)ᴴ = siteOp u Aᴴ := by
  ext x y
  simp only [siteOp, Matrix.conjTranspose_apply, Matrix.of_apply]
  have : (∀ j, j ≠ u → y j = x j) ↔ (∀ j, j ≠ u → x j = y j) :=
    ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
  by_cases h : ∀ j, j ≠ u → x j = y j
  · rw [if_pos (this.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (this.mp h')), if_neg h, star_zero]

/-- `siteOp u` as a ring hom. -/
noncomputable def siteHom (u : Fin n) : Matrix (Fin d) (Fin d) ℂ →+* Op d n where
  toFun := siteOp u
  map_one' := siteOp_one u
  map_mul' A B := (siteOp_mul u A B).symm
  map_zero' := siteOp_zero u
  map_add' := siteOp_add u

theorem siteOp_continuous (u : Fin n) :
    Continuous (siteOp (d := d) u) := by
  refine continuous_pi fun x => continuous_pi fun y => ?_
  simp only [siteOp, Matrix.of_apply]
  split_ifs
  · exact (continuous_apply (y u)).comp ((continuous_apply (x u)).comp continuous_id)
  · exact continuous_const

theorem siteOp_exp (u : Fin n) (M : Matrix (Fin d) (Fin d) ℂ) :
    siteOp u (NormedSpace.exp M) = NormedSpace.exp (siteOp u M) := by
  open scoped Matrix.Norms.Operator in
  exact NormedSpace.map_exp (siteHom (d := d) u) (siteOp_continuous u) M

/-! ### The total generators `L(M) = ∑_u M^{(u)}` -/

/-- `L(M) = ∑_u M^{(u)}`. -/
noncomputable def Lt (M : Matrix (Fin d) (Fin d) ℂ) : Op d n := ∑ u, siteOp u M

theorem Lt_add (A B : Matrix (Fin d) (Fin d) ℂ) : (Lt (A + B) : Op d n) = Lt A + Lt B := by
  simp only [Lt, siteOp_add, Finset.sum_add_distrib]

theorem Lt_smul (c : ℂ) (A : Matrix (Fin d) (Fin d) ℂ) : (Lt (c • A) : Op d n) = c • Lt A := by
  simp only [Lt, siteOp_smul, Finset.smul_sum]

theorem Lt_sub (A B : Matrix (Fin d) (Fin d) ℂ) : (Lt (A - B) : Op d n) = Lt A - Lt B := by
  rw [sub_eq_add_neg, Lt_add, show -B = (-1 : ℂ) • B by simp, Lt_smul]; simp [sub_eq_add_neg]

theorem Lt_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin d) (Fin d) ℂ) :
    (Lt (∑ i ∈ s, f i) : Op d n) = ∑ i ∈ s, Lt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Lt, siteOp_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Lt_add, ih]

theorem Lt_one : (Lt (1 : Matrix (Fin d) (Fin d) ℂ) : Op d n) = (n : ℂ) • 1 := by
  rw [Lt]
  simp only [siteOp_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ]

theorem Lt_neg (A : Matrix (Fin d) (Fin d) ℂ) : (Lt (-A) : Op d n) = -Lt A := by
  rw [show -A = (-1 : ℂ) • A by simp, Lt_smul]; simp

theorem Lt_conjTranspose (A : Matrix (Fin d) (Fin d) ℂ) : (Lt A : Op d n)ᴴ = Lt Aᴴ := by
  simp only [Lt, Matrix.conjTranspose_sum, siteOp_conjTranspose]

theorem Lt_bracket (A B : Matrix (Fin d) (Fin d) ℂ) :
    (Lt A : Op d n) * Lt B - Lt B * Lt A = Lt (A * B - B * A) := by
  classical
  simp only [Lt, Finset.sum_mul_sum]
  rw [Finset.sum_comm (f := fun v u => siteOp v B * siteOp u A), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single u]
  · rw [siteOp_mul, siteOp_mul, siteOp_sub]
  · intro v _ hv
    rw [siteOp_comm (Ne.symm hv), sub_self]
  · simp

/-! ### Exponentials -/

theorem exp_Lt_partial (M : Matrix (Fin d) (Fin d) ℂ) (s : Finset (Fin n)) :
    NormedSpace.exp (∑ u ∈ s, siteOp u M) =
      tprod (fun w => if w ∈ s then NormedSpace.exp M else 1) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, NormedSpace.exp_zero, Finset.notMem_empty, if_false]
    exact tprod_one.symm
  | insert v s hv ih =>
    rw [Finset.sum_insert hv]
    have hc : Commute (siteOp v M) (∑ u ∈ s, siteOp u M) :=
      Commute.sum_right _ _ _ fun u hu => siteOp_comm (fun h => hv (by rwa [h])) M M
    rw [Matrix.exp_add_of_commute _ _ hc, ih, ← siteOp_exp, siteOp_eq, tprod_mul]
    congr 1; funext w
    by_cases h1 : w = v
    · subst h1; simp [hv]
    · simp [h1]

theorem exp_Lt (M : Matrix (Fin d) (Fin d) ℂ) :
    NormedSpace.exp (Lt M : Op d n) = tensorPow n (NormedSpace.exp M) := by
  rw [Lt, exp_Lt_partial]
  ext x y
  simp [tprod, tensorPow]


/-! ### Characterisation of `comm(SU(d))` through the generators -/

theorem exists_exp_eq (U : Matrix (Fin d) (Fin d) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    ∃ M : Matrix (Fin d) (Fin d) ℂ, NormedSpace.exp M = U := by
  open scoped Matrix.Norms.L2Operator in
  have hn : IsStarNormal U := by
    refine ⟨?_⟩
    have h1 : star U * U = 1 := hU.1
    have h2 : U * star U = 1 := hU.2
    show star U * U = U * star U
    rw [h1, h2]
  open scoped Matrix.Norms.L2Operator in
  have hunit : IsUnit U := ⟨⟨U, star U, hU.2, hU.1⟩, rfl⟩
  open scoped Matrix.Norms.L2Operator in
  refine ⟨cfc Complex.log U, ?_⟩
  open scoped Matrix.Norms.L2Operator in
  have hfin := Matrix.finite_spectrum (R := ℂ) U
  open scoped Matrix.Norms.L2Operator in
  rw [← CFC.complex_exp_eq_normedSpace_exp (p := IsStarNormal),
    ← cfc_comp' Complex.exp Complex.log U (Complex.continuous_exp.continuousOn) (hfin.continuousOn _)]
  open scoped Matrix.Norms.L2Operator in
  rw [cfc_congr (g := fun x => x), cfc_id' ℂ U]
  intro z hz
  exact Complex.exp_log (fun h => spectrum.zero_notMem ℂ hunit (h ▸ hz))

theorem comm_of_comm_exp {ι : Type} [Fintype ι] [DecidableEq ι] (X A : Matrix ι ι ℂ)
    (h : ∀ t : ℝ, X * NormedSpace.exp (t • A) = NormedSpace.exp (t • A) * X) : X * A = A * X := by
  open scoped Matrix.Norms.Operator in
  have h1 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) A 0
  open scoped Matrix.Norms.Operator in
  have h2 := (h1.const_mul X).sub (h1.mul_const X)
  open scoped Matrix.Norms.Operator in
  have h3 : HasDerivAt (fun t : ℝ => X * NormedSpace.exp (t • A) - NormedSpace.exp (t • A) * X) 0 0 := by
    simp_rw [h, sub_self]; exact hasDerivAt_const _ _
  open scoped Matrix.Norms.Operator in
  have := h2.unique h3
  simp only [zero_smul, NormedSpace.exp_zero, mul_one] at this
  exact sub_eq_zero.mp this

theorem tensorPow_smul (c : ℂ) (U : Matrix (Fin d) (Fin d) ℂ) :
    tensorPow n (c • U) = c ^ n • tensorPow n U := by
  ext x y
  simp [tensorPow, Finset.prod_mul_distrib, Finset.prod_const]

theorem mem_commSU_iff (X : Op d n) :
    X ∈ commSU d n ↔ ∀ U : Matrix.specialUnitaryGroup (Fin d) ℂ, Q n U * X = X * Q n U := by
  unfold commSU
  rw [Subalgebra.mem_toSubmodule, Subalgebra.mem_centralizer_iff, Set.forall_mem_range]

theorem comm_unitary (hd : 1 ≤ d) (X : Op d n) (hX : X ∈ commSU d n)
    (U : Matrix (Fin d) (Fin d) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    X * tensorPow n U = tensorPow n U * X := by
  have hdet : ‖U.det‖ = 1 := CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary hU)
  have hdet0 : U.det ≠ 0 := by intro h; rw [h, norm_zero] at hdet; exact zero_ne_one hdet
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (U.det)⁻¹ (by omega : 0 < d)
  have hc1 : ‖c‖ = 1 := by
    have : ‖c‖ ^ d = 1 := by rw [← norm_pow, hc, norm_inv, hdet, inv_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).mp this
  have hc0 : c ≠ 0 := by intro h; rw [h, norm_zero] at hc1; exact zero_ne_one hc1
  have hcc : c * star c = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc1]; simp
  have hcU : c • U ∈ Matrix.specialUnitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff]
      have h2 : U * star U = 1 := hU.2
      rw [star_smul, smul_mul_smul_comm, h2, hcc, one_smul]
    · rw [Matrix.det_smul, Fintype.card_fin, hc, inv_mul_cancel₀ hdet0]
  have h := (mem_commSU_iff X).mp hX ⟨c • U, hcU⟩
  simp only [Q] at h
  rw [tensorPow_smul, Matrix.smul_mul, Matrix.mul_smul] at h
  exact (smul_right_injective _ (pow_ne_zero n hc0) h).symm

theorem Lt_rsmul (t : ℝ) (A : Matrix (Fin d) (Fin d) ℂ) : (Lt (t • A) : Op d n) = t • Lt A := by
  rw [← Complex.coe_smul, Lt_smul, Complex.coe_smul]

theorem comm_Lt_of_skew (hd : 1 ≤ d) (X : Op d n) (hX : X ∈ commSU d n)
    (K : Matrix (Fin d) (Fin d) ℂ) (hK : Kᴴ = -K) : X * Lt K = Lt K * X := by
  apply comm_of_comm_exp
  intro t
  have hU : NormedSpace.exp (t • K) ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change NormedSpace.exp (t • K) * (NormedSpace.exp (t • K))ᴴ = 1
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hK, star_trivial, smul_neg,
      ← Matrix.exp_add_of_commute _ _ ((Commute.refl (t • K)).neg_right), add_neg_cancel,
      NormedSpace.exp_zero]
  have h := comm_unitary hd X hX _ hU
  rwa [← exp_Lt, Lt_rsmul] at h

theorem comm_Lt (hd : 1 ≤ d) (X : Op d n) (hX : X ∈ commSU d n) (M : Matrix (Fin d) (Fin d) ℂ) :
    X * Lt M = Lt M * X := by
  set K1 : Matrix (Fin d) (Fin d) ℂ := (1 / 2 : ℂ) • (M - Mᴴ)
  set K2 : Matrix (Fin d) (Fin d) ℂ := (Complex.I / 2) • (M + Mᴴ)
  have h1 : K1ᴴ = -K1 := by
    simp only [K1, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
    rw [← smul_neg, neg_sub]; congr 1; simp
  have h2 : K2ᴴ = -K2 := by
    simp only [K2, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose]
    rw [← neg_smul, add_comm]; congr 1
    simp [Complex.conj_I]; ring
  have hM : M = K1 + (-Complex.I) • K2 := by
    simp only [K1, K2, smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring_nf; rw [Complex.I_sq]; ring
  have hL : (Lt M : Op d n) = Lt K1 + (-Complex.I) • Lt K2 := by
    rw [← Lt_smul, ← Lt_add, ← hM]
  rw [hL, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    comm_Lt_of_skew hd X hX K1 h1, comm_Lt_of_skew hd X hX K2 h2]

theorem mem_commSU_of_comm (X : Op d n) (h : ∀ M : Matrix (Fin d) (Fin d) ℂ, X * Lt M = Lt M * X) :
    X ∈ commSU d n := by
  rw [mem_commSU_iff]
  intro U
  obtain ⟨M, hM⟩ := exists_exp_eq (U : Matrix (Fin d) (Fin d) ℂ) U.2.1
  simp only [Q]
  rw [← hM, ← exp_Lt]
  exact ((Commute.exp_right (h M)).eq).symm

theorem commSU_iff (hd : 1 ≤ d) (X : Op d n) :
    X ∈ commSU d n ↔ ∀ M : Matrix (Fin d) (Fin d) ℂ, X * Lt M = Lt M * X :=
  ⟨fun hX M => comm_Lt hd X hX M, mem_commSU_of_comm X⟩

/-- abstract Casimir commutation -/
theorem casimir_comm {R : Type*} [Ring R] (E : Fin d → Fin d → R)
    (h : ∀ a b c e, E a b * E c e - E c e * E a b =
      (if b = c then E a e else 0) - (if e = a then E c b else 0)) (c e : Fin d) :
    (∑ a, ∑ b, E a b * E b a) * E c e = E c e * ∑ a, ∑ b, E a b * E b a := by
  rw [← sub_eq_zero, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have key : ∀ a b, E a b * E b a * E c e - E c e * (E a b * E b a) =
      E a b * (E b a * E c e - E c e * E b a) + (E a b * E c e - E c e * E a b) * E b a := by
    intro a b; noncomm_ring
  simp_rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, key, h, mul_sub, sub_mul,
    mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  abel

/-! ### The operators `ε_{ab} = ad_{L(e_{ab})}` and the Casimir -/

/-- `ad_A(X) = AX − XA`. -/
noncomputable def ad (A : Op d n) : Module.End ℂ (Op d n) :=
  LinearMap.mulLeft ℂ A - LinearMap.mulRight ℂ A

theorem ad_apply (A X : Op d n) : ad A X = A * X - X * A := rfl

theorem ad_sub (A B : Op d n) : ad (A - B) = ad A - ad B := by
  ext1 X; simp only [ad_apply, LinearMap.sub_apply]; noncomm_ring

theorem ad_zero : ad (0 : Op d n) = 0 := by
  ext1 X; simp [ad_apply]

theorem ad_smul (c : ℂ) (A : Op d n) : ad (c • A) = c • ad A := by
  ext1 X; simp only [ad_apply, LinearMap.smul_apply, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

theorem ad_neg (A : Op d n) : ad (-A) = -ad A := by
  ext1 X; simp only [ad_apply, LinearMap.neg_apply]; noncomm_ring

theorem ad_comm (P R : Op d n) : ad P * ad R - ad R * ad P = ad (P * R - R * P) := by
  ext1 X; simp only [ad_apply, LinearMap.sub_apply, Module.End.mul_apply]; noncomm_ring

/-- The matrix unit `e_{ab}`. -/
def eu (a b : Fin d) : Matrix (Fin d) (Fin d) ℂ := Matrix.single a b 1

/-- `ε_{ab} = ad_{L(e_{ab})}`. -/
noncomputable def eps (a b : Fin d) : Module.End ℂ (Op d n) := ad (Lt (eu a b))

/-- The Casimir `K = ∑_{a,b} ε_{ab} ε_{ba}`. -/
noncomputable def Kas : Module.End ℂ (Op d n) := ∑ a : Fin d, ∑ b : Fin d, eps a b * eps b a

theorem eu_mul (a b c e : Fin d) :
    eu a b * eu c e = if b = c then eu a e else 0 := by
  unfold eu
  split_ifs with h
  · subst h; rw [Matrix.single_mul_single_same, mul_one]
  · exact Matrix.single_mul_single_of_ne _ _ _ _ h _

theorem eps_comm (a b c e : Fin d) :
    (eps a b : Module.End ℂ (Op d n)) * eps c e - eps c e * eps a b =
      (if b = c then eps a e else 0) - (if e = a then eps c b else 0) := by
  unfold eps
  rw [ad_comm, Lt_bracket, eu_mul, eu_mul]
  have h0 : (Lt (0 : Matrix (Fin d) (Fin d) ℂ) : Op d n) = 0 := by simp [Lt, siteOp_zero]
  split_ifs <;> simp [Lt_sub, ad_sub, h0, ad_zero, Lt_neg, ad_neg]

theorem Kas_comm (c e : Fin d) : (Kas : Module.End ℂ (Op d n)) * eps c e = eps c e * Kas :=
  casimir_comm _ eps_comm c e

theorem Kas_eps_apply (c e : Fin d) (X : Op d n) : Kas (eps c e X) = eps c e (Kas X) := by
  have h := congrArg (fun f : Module.End ℂ (Op d n) => f X) (Kas_comm c e)
  simpa using h

/-! ### Hilbert–Schmidt pairing -/

/-- `⟨X, Y⟩_HS = Tr(X†Y)`. -/
noncomputable def hs (X Y : Op d n) : ℂ := Matrix.trace (Xᴴ * Y)

theorem hs_ad (A X Y : Op d n) : hs X (ad A Y) = hs (ad Aᴴ X) Y := by
  unfold hs
  rw [ad_apply, ad_apply, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.trace_sub, Matrix.trace_sub]
  congr 1
  · rw [Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]

theorem eu_conjTranspose (a b : Fin d) : (eu a b)ᴴ = eu b a := by
  simp [eu, Matrix.conjTranspose_single]

theorem hs_eps (a b : Fin d) (X Y : Op d n) : hs X (eps a b Y) = hs (eps b a X) Y := by
  unfold eps
  rw [hs_ad, Lt_conjTranspose, eu_conjTranspose]

theorem hs_Kas (X : Op d n) :
    hs X (Kas X) = ∑ a : Fin d, ∑ b : Fin d, hs (eps b a X) (eps b a X) := by
  simp only [Kas, LinearMap.sum_apply, Module.End.mul_apply]
  unfold hs
  simp only [Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  exact hs_eps a b X _

theorem hs_Kas_symm (X Y : Op d n) : hs X (Kas Y) = hs (Kas X) Y := by
  simp only [Kas, LinearMap.sum_apply, Module.End.mul_apply]
  unfold hs
  simp only [Matrix.mul_sum, Matrix.trace_sum, Matrix.conjTranspose_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have h1 := hs_eps a b X (eps b a Y)
  have h2 := hs_eps b a (eps b a X) Y
  unfold hs at h1 h2
  rw [h1, h2]

section
open scoped ComplexOrder

theorem hs_self_re_nonneg (X : Op d n) : 0 ≤ (hs X X).re := by
  unfold hs
  have h := (Matrix.posSemidef_conjTranspose_mul_self X).trace_nonneg
  exact (Complex.nonneg_iff.mp h).1

theorem hs_self_im (X : Op d n) : (hs X X).im = 0 := by
  unfold hs
  have h := (Matrix.posSemidef_conjTranspose_mul_self X).trace_nonneg
  exact ((Complex.nonneg_iff.mp h).2).symm

theorem hs_self_pos (X : Op d n) (hX : X ≠ 0) : 0 < (hs X X).re := by
  refine lt_of_le_of_ne (hs_self_re_nonneg X) (fun h => hX ?_)
  have h0 : hs X X = 0 := Complex.ext h.symm (hs_self_im X)
  unfold hs at h0
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h0

end

theorem int_ineq {d : ℕ} (μ : Fin d → ℤ) (hμ : μ ≠ 0) (hsum : ∑ c, μ c = 0) :
    4 * (d : ℤ) ≤ ∑ a, ∑ b, |μ a - μ b| + 2 * ∑ a, μ a ^ 2 := by
  classical
  obtain ⟨p, hp⟩ := Function.ne_iff.mp hμ
  replace hp : μ p ≠ 0 := hp
  obtain ⟨q, hqp, hq⟩ : ∃ q, q ≠ p ∧ μ q ≠ 0 := by
    by_contra! h
    have : ∑ c, μ c = μ p := Finset.sum_eq_single p (fun b _ hb => h b hb) (by simp)
    exact hp (this ▸ hsum)
  have hp1 : 1 ≤ |μ p| := Int.one_le_abs hp
  have hq1 : 1 ≤ |μ q| := Int.one_le_abs hq
  have hS : 2 ≤ ∑ b, |μ b| := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun b => |μ b|)
      (Finset.subset_univ ({p, q} : Finset (Fin d))) (fun _ _ _ => abs_nonneg _)
    rw [Finset.sum_pair (Ne.symm hqp)] at h
    linarith
  have hper : ∀ a, 2 + (if μ a ≠ 0 then (d : ℤ) else 0) ≤ ∑ b, |μ a - μ b| + 2 * μ a ^ 2 := by
    intro a
    by_cases ha : μ a = 0
    · rw [if_neg (not_not.mpr ha), ha]
      simp only [zero_sub, abs_neg]
      nlinarith
    · rw [if_pos ha]
      have h1 : |∑ b, (μ a - μ b)| ≤ ∑ b, |μ a - μ b| := Finset.abs_sum_le_sum_abs _ _
      rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        sub_zero, nsmul_eq_mul, abs_mul, Nat.abs_cast] at h1
      have h2 : 1 ≤ |μ a| := Int.one_le_abs ha
      have h3 : 1 ≤ μ a ^ 2 := by nlinarith [sq_abs (μ a)]
      nlinarith
  have hsumq : 2 * (d : ℤ) ≤ ∑ a, (if μ a ≠ 0 then (d : ℤ) else 0) := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun a => if μ a ≠ 0 then (d : ℤ) else 0)
      (Finset.subset_univ ({p, q} : Finset (Fin d)))
      (fun _ _ _ => by split_ifs <;> positivity)
    rw [Finset.sum_pair (Ne.symm hqp), if_pos hp, if_pos hq] at h
    linarith
  have htot := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hper a
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at htot
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htot
  linarith

/-! ### Entry formulas and weights -/

theorem sum_agree (u : Fin n) (x : Fin n → Fin d) (F : (Fin n → Fin d) → ℂ) :
    ∑ z, (if (∀ j, j ≠ u → x j = z j) then F z else 0) = ∑ c, F (Function.update x u c) := by
  classical
  rw [← Finset.sum_filter]
  have hs : Finset.univ.filter (fun z : Fin n → Fin d => ∀ j, j ≠ u → x j = z j) =
      Finset.univ.image (fun c => Function.update x u c) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      refine ⟨z u, funext fun j => ?_⟩
      by_cases hj : j = u
      · subst hj; simp
      · rw [Function.update_of_ne hj]; exact h j hj
    · rintro ⟨c, rfl⟩ j hj
      rw [Function.update_of_ne hj]
  rw [hs, Finset.sum_image (fun a _ b _ h => Function.update_injective x u h)]

theorem siteOp_mul_apply (u : Fin n) (M : Matrix (Fin d) (Fin d) ℂ) (X : Op d n)
    (x y : Fin n → Fin d) :
    (siteOp u M * X) x y = ∑ c, M (x u) c * X (Function.update x u c) y := by
  simp only [Matrix.mul_apply, siteOp, Matrix.of_apply, ite_mul, zero_mul]
  rw [sum_agree u x (fun z => M (x u) (z u) * X z y)]
  simp

theorem mul_siteOp_apply (u : Fin n) (M : Matrix (Fin d) (Fin d) ℂ) (X : Op d n)
    (x y : Fin n → Fin d) :
    (X * siteOp u M) x y = ∑ c, X x (Function.update y u c) * M c (y u) := by
  simp only [Matrix.mul_apply, siteOp, Matrix.of_apply, mul_ite, mul_zero]
  have h : ∀ z : Fin n → Fin d, (∀ j, j ≠ u → z j = y j) ↔ (∀ j, j ≠ u → y j = z j) :=
    fun z => ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
  simp_rw [h]
  rw [sum_agree u y (fun z => X x z * M (z u) (y u))]
  simp

theorem eps_apply (a b : Fin d) (X : Op d n) (x y : Fin n → Fin d) :
    eps a b X x y = ∑ u, (if x u = a then X (Function.update x u b) y else 0) -
      ∑ u, (if y u = b then X x (Function.update y u a) else 0) := by
  simp only [eps, ad_apply, Lt, Finset.sum_mul, Finset.mul_sum, Matrix.sub_apply,
    Matrix.sum_apply, siteOp_mul_apply, mul_siteOp_apply, eu, Matrix.single_apply]
  congr 1
  · refine Finset.sum_congr rfl fun u _ => ?_
    by_cases h : x u = a
    · simp [h]
    · have h' : ¬ a = x u := fun e => h e.symm
      simp [h, h']
  · refine Finset.sum_congr rfl fun u _ => ?_
    by_cases h : y u = b
    · simp [h, eq_comm]
    · have h' : ¬ b = y u := fun e => h e.symm
      simp [h, h']

/-- The weight `wt(x)_c = #{u : x_u = c}`. -/
def wt (x : Fin n → Fin d) : Fin d → ℤ := fun c => ∑ u, if x u = c then 1 else 0

theorem wt_update (x : Fin n → Fin d) (u : Fin n) (b : Fin d) :
    wt (Function.update x u b) = wt x - Pi.single (x u) 1 + Pi.single b 1 := by
  classical
  funext c
  simp only [wt, Pi.add_apply, Pi.sub_apply, Pi.single_apply]
  have h1 : (fun w => if Function.update x u b w = c then (1 : ℤ) else 0) =
      Function.update (fun w => if x w = c then (1 : ℤ) else 0) u (if b = c then 1 else 0) := by
    funext w
    by_cases hw : w = u
    · subst hw; simp
    · simp [Function.update_of_ne hw]
  have h2 : Finset.univ \ {u} = Finset.univ.erase u := by ext; simp
  rw [h1, Finset.sum_update_of_mem (Finset.mem_univ u),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ u), h2]
  split_ifs <;> (try subst_vars) <;> first | ring1 | (exfalso; simp_all)

/-- The weight projection `π_μ`. -/
noncomputable def mask (μ : Fin d → ℤ) : Module.End ℂ (Op d n) where
  toFun X := Matrix.of fun x y => if wt x - wt y = μ then X x y else 0
  map_add' X Y := by ext x y; simp only [Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp
  map_smul' c X := by ext x y; simp only [Matrix.of_apply, Matrix.smul_apply]; split_ifs <;> simp

theorem mask_apply (μ : Fin d → ℤ) (X : Op d n) (x y : Fin n → Fin d) :
    mask μ X x y = if wt x - wt y = μ then X x y else 0 := rfl

theorem eps_mask (a b : Fin d) (μ : Fin d → ℤ) (X : Op d n) :
    eps a b (mask μ X) = mask (μ + Pi.single a 1 - Pi.single b 1) (eps a b X) := by
  ext x y
  rw [eps_apply, mask_apply, eps_apply]
  simp only [mask_apply]
  set ν := μ + Pi.single a 1 - Pi.single b 1 with hνdef
  have c1 : ∀ u, x u = a → (wt (Function.update x u b) - wt y = μ ↔ wt x - wt y = ν) := by
    intro u hu
    rw [wt_update, hu]
    constructor
    · intro h; rw [hνdef, ← h]; abel
    · intro h
      have : wt x = ν + wt y := by rw [← h]; abel
      rw [this, hνdef]; abel
  have c2 : ∀ u, y u = b → (wt x - wt (Function.update y u a) = μ ↔ wt x - wt y = ν) := by
    intro u hu
    rw [wt_update, hu]
    constructor
    · intro h; rw [hνdef, ← h]; abel
    · intro h
      have : wt x = ν + wt y := by rw [← h]; abel
      rw [this, hνdef]; abel
  by_cases hν : wt x - wt y = ν
  · rw [if_pos hν]
    congr 1
    · refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : x u = a
      · rw [if_pos hu, if_pos hu, if_pos ((c1 u hu).mpr hν)]
      · rw [if_neg hu, if_neg hu]
    · refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : y u = b
      · rw [if_pos hu, if_pos hu, if_pos ((c2 u hu).mpr hν)]
      · rw [if_neg hu, if_neg hu]
  · rw [if_neg hν]
    rw [sub_eq_zero]
    rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro u _
      by_cases hu : y u = b
      · rw [if_pos hu, if_neg (fun h => hν ((c2 u hu).mp h))]
      · rw [if_neg hu]
    · intro u _
      by_cases hu : x u = a
      · rw [if_pos hu, if_neg (fun h => hν ((c1 u hu).mp h))]
      · rw [if_neg hu]

theorem eps_diag_apply (a : Fin d) (X : Op d n) (x y : Fin n → Fin d) :
    eps a a X x y = ((wt x a - wt y a : ℤ) : ℂ) * X x y := by
  rw [eps_apply]
  have h1 : ∀ u, (if x u = a then X (Function.update x u a) y else 0) =
      (if x u = a then (1 : ℂ) else 0) * X x y := by
    intro u
    by_cases h : x u = a
    · rw [if_pos h, if_pos h, one_mul, ← h, Function.update_eq_self]
    · rw [if_neg h, if_neg h, zero_mul]
  have h2 : ∀ u, (if y u = a then X x (Function.update y u a) else 0) =
      (if y u = a then (1 : ℂ) else 0) * X x y := by
    intro u
    by_cases h : y u = a
    · rw [if_pos h, if_pos h, one_mul, ← h, Function.update_eq_self]
    · rw [if_neg h, if_neg h, zero_mul]
  simp only [h1, h2, ← Finset.sum_mul, ← sub_mul, wt]
  push_cast
  congr 1

theorem eps_diag_mask (a : Fin d) (μ : Fin d → ℤ) (X : Op d n) :
    eps a a (mask μ X) = ((μ a : ℤ) : ℂ) • mask μ X := by
  ext x y
  rw [eps_diag_apply, Matrix.smul_apply, mask_apply, smul_eq_mul]
  split_ifs with h
  · rw [← h]; simp
  · simp

theorem Kas_mask (μ : Fin d → ℤ) (X : Op d n) : Kas (mask μ X) = mask μ (Kas X) := by
  simp only [Kas, LinearMap.sum_apply, Module.End.mul_apply, eps_mask, map_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  congr 2
  abel


/-! ### Lower bound on weight spaces and the eigenvalue bound -/

theorem hs_sub (X Y Z : Op d n) : hs X (Y - Z) = hs X Y - hs X Z := by
  unfold hs; rw [Matrix.mul_sub, Matrix.trace_sub]

theorem hs_smul_right (X Y : Op d n) (c : ℂ) : hs X (c • Y) = c * hs X Y := by
  unfold hs; rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

theorem hs_smul_left (X Y : Op d n) (c : ℂ) : hs (c • X) Y = star c * hs X Y := by
  unfold hs; rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

theorem mask_mask (μ : Fin d → ℤ) (X : Op d n) : mask μ (mask μ X) = mask μ X := by
  ext x y; simp only [mask_apply]; split_ifs <;> rfl

theorem wt_sum (x : Fin n → Fin d) : ∑ c, wt x c = n := by
  simp only [wt]
  rw [Finset.sum_comm]
  simp

theorem bound_weight (μ : Fin d → ℤ) (hμ : μ ≠ 0) (hsum : ∑ c, μ c = 0) (X : Op d n)
    (hX : mask μ X = X) : (2 * d : ℝ) * (hs X X).re ≤ (hs X (Kas X)).re := by
  set h := (hs X X).re with hh
  have h0 : 0 ≤ h := hs_self_re_nonneg X
  set N : Fin d → Fin d → ℝ := fun a b => (hs (eps a b X) (eps a b X)).re with hN
  have hK : (hs X (Kas X)).re = ∑ a, ∑ b, N b a := by
    rw [hs_Kas]; simp [hN, Complex.re_sum]
  have hN0 : ∀ a b, 0 ≤ N a b := fun a b => hs_self_re_nonneg _
  have heps : ∀ a, eps a a X = ((μ a : ℤ) : ℂ) • X := by
    intro a; conv_lhs => rw [← hX]
    rw [eps_diag_mask, hX]
  have hdiag : ∀ a, N a a = (μ a : ℝ) ^ 2 * h := by
    intro a
    simp only [hN, heps, hs_smul_left, hs_smul_right]
    rw [show star ((μ a : ℤ) : ℂ) = ((μ a : ℤ) : ℂ) by simp, ← mul_assoc]
    rw [show ((μ a : ℤ) : ℂ) * ((μ a : ℤ) : ℂ) = (((μ a : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.re_ofReal_mul]
  have hrel : ∀ a b, N b a - N a b = ((μ a : ℝ) - μ b) * h := by
    intro a b
    have e1 := hs_eps a b X (eps b a X)
    have e2 := hs_eps b a X (eps a b X)
    have hc := congrArg (fun f : Module.End ℂ (Op d n) => f X) (eps_comm a b b a)
    simp only [LinearMap.sub_apply, Module.End.mul_apply, if_true] at hc
    simp only [hN]
    rw [← e1, ← e2, ← Complex.sub_re, ← hs_sub, hc, heps, heps, hs_sub, hs_smul_right,
      hs_smul_right, ← sub_mul]
    rw [show ((μ a : ℤ) : ℂ) - ((μ b : ℤ) : ℂ) = (((μ a : ℝ) - μ b : ℝ) : ℂ) by push_cast; ring,
      Complex.re_ofReal_mul]
  have hpair : ∀ a b, (|(μ a : ℝ) - μ b| + if a = b then 2 * (μ a : ℝ) ^ 2 else 0) * h ≤
      N b a + N a b := by
    intro a b
    by_cases hab : a = b
    · subst hab; rw [if_pos rfl, hdiag, sub_self, abs_zero]; nlinarith
    · rw [if_neg hab, add_zero]
      calc |(μ a : ℝ) - μ b| * h = |((μ a : ℝ) - μ b) * h| := by rw [abs_mul, abs_of_nonneg h0]
        _ = |N b a - N a b| := by rw [hrel]
        _ ≤ N b a + N a b := abs_sub_le_iff.mpr ⟨by linarith [hN0 a b], by linarith [hN0 b a]⟩
  have hsum2 : ∑ a, ∑ b, (N b a + N a b) = 2 * ∑ a, ∑ b, N b a := by
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun a b => N a b)]; ring
  have hlow := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) =>
    Finset.sum_le_sum (fun b (_ : b ∈ Finset.univ) => hpair a b))
  rw [hsum2] at hlow
  simp only [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    if_true] at hlow
  have hI : (4 * d : ℝ) ≤ ∑ a, ∑ b, |(μ a : ℝ) - μ b| + 2 * ∑ a, (μ a : ℝ) ^ 2 := by
    have := int_ineq μ hμ hsum
    exact_mod_cast this
  rw [hK]
  rw [← Finset.mul_sum] at hlow
  nlinarith [mul_le_mul_of_nonneg_right hI h0]


theorem hs_self_eq (X : Op d n) : hs X X = ((hs X X).re : ℂ) :=
  Complex.ext (by simp) (by simp [hs_self_im])

theorem eig_weight (μ : Fin d → ℤ) (hμ : μ ≠ 0) (X : Op d n) (hX : mask μ X = X) (hX0 : X ≠ 0)
    (c : ℂ) (hc : Kas X = c • X) : (2 * d : ℝ) ≤ c.re := by
  obtain ⟨x, y, hxy⟩ : ∃ x y, X x y ≠ 0 := by
    by_contra! h; exact hX0 (Matrix.ext fun i j => h i j)
  have hw : wt x - wt y = μ := by
    by_contra h
    have := congrFun (congrFun (congrArg (fun M : Op d n => M) hX) x) y
    rw [mask_apply, if_neg h] at this
    exact hxy this.symm
  have hsum : ∑ c, μ c = 0 := by
    rw [← hw]; simp only [Pi.sub_apply, Finset.sum_sub_distrib, wt_sum, sub_self]
  have hb := bound_weight μ hμ hsum X hX
  rw [hc, hs_smul_right, hs_self_eq, Complex.re_mul_ofReal, Complex.ofReal_re] at hb
  have hpos := hs_self_pos X hX0
  nlinarith

theorem eig_bound (X : Op d n) (hX0 : X ≠ 0) (c : ℂ) (hc : Kas X = c • X) (hc0 : c ≠ 0) :
    (2 * d : ℝ) ≤ c.re := by
  classical
  obtain ⟨x, y, hxy⟩ : ∃ x y, X x y ≠ 0 := by
    by_contra! h; exact hX0 (Matrix.ext fun i j => h i j)
  set μ := wt x - wt y with hμdef
  set X' := mask μ X with hX'
  have hX'0 : X' ≠ 0 := by
    intro h
    have := congrArg (fun M : Op d n => M x y) h
    simp only [hX', mask_apply, Matrix.zero_apply] at this
    rw [if_pos hμdef.symm] at this
    exact hxy this
  have hX'm : mask μ X' = X' := mask_mask μ X
  have hcX' : Kas X' = c • X' := by rw [hX', Kas_mask, hc, map_smul]
  by_cases hμ : μ = 0
  · have hne : Kas X' ≠ 0 := by rw [hcX']; exact smul_ne_zero hc0 hX'0
    obtain ⟨a, b, hab⟩ : ∃ a b, eps a b (eps b a X') ≠ 0 := by
      by_contra! h
      apply hne
      simp only [Kas, LinearMap.sum_apply, Module.End.mul_apply, h, Finset.sum_const_zero]
    set Y := eps b a X' with hY
    have hY0 : Y ≠ 0 := by intro h; rw [h, map_zero] at hab; exact hab rfl
    have hba : b ≠ a := by
      intro h
      apply hY0
      rw [hY, h, ← hX'm, eps_diag_mask, hμ]
      simp
    set ν : Fin d → ℤ := μ + Pi.single b 1 - Pi.single a 1
    have hYm : mask ν Y = Y := by
      rw [hY, ← hX'm, eps_mask, mask_mask]
    have hν : ν ≠ 0 := by
      intro h
      have := congrFun h b
      simp [ν, hμ, Pi.single_apply, hba] at this
    have hcY : Kas Y = c • Y := by rw [hY, Kas_eps_apply, hcX', map_smul]
    exact eig_weight ν hν Y hYm hY0 c hcY
  · exact eig_weight μ hμ X' hX'm hX'0 c hcX'

/-! ### The adjoint eigenvector -/

theorem eps_Lt (a b : Fin d) (M : Matrix (Fin d) (Fin d) ℂ) :
    eps a b (Lt M : Op d n) = Lt (eu a b * M - M * eu a b) := by
  rw [eps, ad_apply, Lt_bracket]

theorem eu_sum_sq : ∑ a : Fin d, ∑ b : Fin d, eu a b * eu b a = (d : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  simp only [eu_mul, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Finset.smul_sum]
  rw [show ∑ a : Fin d, eu a a = 1 by
    ext i j
    by_cases h : i = j
    · subst h; simp [eu, Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply]
    · simp [eu, Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply, ite_and, h]]
  rw [← Nat.cast_smul_eq_nsmul ℂ]

theorem eu_sum_conj (M : Matrix (Fin d) (Fin d) ℂ) :
    ∑ a : Fin d, ∑ b : Fin d, eu a b * M * eu b a = Matrix.trace M • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  ext i j
  simp only [eu, Matrix.sum_apply, Matrix.mul_apply, Matrix.single_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.trace, Matrix.diag]
  by_cases h : i = j
  · subst h; simp [Finset.sum_ite_eq, Finset.sum_ite_eq', ite_and]
  · simp [Finset.sum_ite_eq, Finset.sum_ite_eq', ite_and, h, Ne.symm h]

theorem Kas_Lt (M : Matrix (Fin d) (Fin d) ℂ) :
    Kas (Lt M : Op d n) = Lt ((2 * d : ℂ) • M - (2 * Matrix.trace M) • 1) := by
  simp only [Kas, LinearMap.sum_apply, Module.End.mul_apply, eps_Lt, ← Lt_sum]
  congr 1
  have e : ∀ a b, eu a b * (eu b a * M - M * eu b a) - (eu b a * M - M * eu b a) * eu a b =
      eu a b * eu b a * M - eu a b * M * eu b a - eu b a * M * eu a b + M * (eu b a * eu a b) := by
    intro a b; noncomm_ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [← Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun a b => eu b a * M * eu a b),
    Finset.sum_comm (f := fun a b => eu b a * eu a b)]
  rw [eu_sum_sq, eu_sum_conj]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_eq_mul]
  ring

theorem Kas_eigvec (hd : 2 ≤ d) :
    Kas (Lt (eu ⟨0, by omega⟩ ⟨1, by omega⟩) : Op d n) =
      (2 * d : ℂ) • Lt (eu ⟨0, by omega⟩ ⟨1, by omega⟩) := by
  rw [Kas_Lt, ← Lt_smul]
  congr 1
  have : Matrix.trace (eu (⟨0, by omega⟩ : Fin d) ⟨1, by omega⟩) = 0 := by
    simp [eu, Matrix.trace_single_eq_of_ne]
  rw [this]; simp

theorem eigvec_ne_zero (hd : 2 ≤ d) (hn : 1 ≤ n) :
    (Lt (eu ⟨0, by omega⟩ ⟨1, by omega⟩) : Op d n) ≠ 0 := by
  intro h
  set i0 : Fin n := ⟨0, by omega⟩
  set c0 : Fin d := ⟨0, by omega⟩
  set c1 : Fin d := ⟨1, by omega⟩
  have h01 : c0 ≠ c1 := by simp [c0, c1, Fin.ext_iff]
  set x : Fin n → Fin d := fun _ => c1
  set y : Fin n → Fin d := Function.update x i0 c0
  have key : (Lt (eu c0 c1) : Op d n) y x = 1 := by
    rw [Lt, Matrix.sum_apply, Finset.sum_eq_single i0]
    · have hc : ∀ j, j ≠ i0 → y j = x j := fun j hj => by simp [y, Function.update_of_ne hj]
      simp only [siteOp, Matrix.of_apply, if_pos hc, eu, y, Function.update_self]
      simp [x, Matrix.single_apply]
    · intro u _ hu
      simp only [siteOp, Matrix.of_apply]
      rw [if_neg]
      intro hc
      have := hc i0 (Ne.symm hu)
      simp [y, x] at this
      exact h01 this
    · simp
  rw [h] at key
  simp at key


/-! ### Completeness of the Gell–Mann family -/

theorem gm_linInd (hd : 1 ≤ d) (G : GellMann d) :
    LinearIndependent ℂ (fun o : Option (Fin (d ^ 2 - 1)) => o.elim (1 : Matrix (Fin d) (Fin d) ℂ) G.gm) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fintype.sum_option] at hg
  simp only [Option.elim] at hg
  have htr := congrArg Matrix.trace hg
  rw [Matrix.trace_add, Matrix.trace_sum, Matrix.trace_smul, Matrix.trace_one] at htr
  simp only [Matrix.trace_smul, G.traceless, smul_zero, Finset.sum_const_zero, add_zero,
    Fintype.card_fin, smul_eq_mul, mul_zero, Matrix.trace_zero] at htr
  have hdne : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hnone : g none = 0 := by
    rcases mul_eq_zero.mp htr with h | h
    · exact h
    · exact absurd (by exact_mod_cast h) hdne
  intro o
  cases o with
  | none => exact hnone
  | some β =>
    have h2 := congrArg (fun M => Matrix.trace (M * G.gm β)) hg
    simp [Matrix.add_mul, Matrix.sum_mul, Matrix.trace_sum, G.orth, hnone] at h2
    exact h2

theorem gm_complete (hd : 1 ≤ d) (G : GellMann d) (M : Matrix (Fin d) (Fin d) ℂ) :
    ∑ α, Matrix.trace (G.gm α * M) • G.gm α =
      (2 : ℂ) • M - ((2 : ℂ) / d * Matrix.trace M) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have hli := gm_linInd hd G
  have hcard : Fintype.card (Option (Fin (d ^ 2 - 1))) =
      Module.finrank ℂ (Matrix (Fin d) (Fin d) ℂ) := by
    rw [Fintype.card_option, Fintype.card_fin, Module.finrank_matrix, Fintype.card_fin,
      Module.finrank_self]
    have : 1 ≤ d ^ 2 := Nat.one_le_pow _ _ (by omega)
    rw [mul_one, ← pow_two]; omega
  let B := basisOfLinearIndependentOfCardEqFinrank hli hcard
  let L1 : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
    ∑ α, LinearMap.smulRight ((Matrix.traceLinearMap (Fin d) ℂ ℂ).comp
      (LinearMap.mulLeft ℂ (G.gm α))) (G.gm α)
  let L2 : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
    (2 : ℂ) • LinearMap.id - ((2 : ℂ) / d) •
      LinearMap.smulRight (Matrix.traceLinearMap (Fin d) ℂ ℂ) (1 : Matrix (Fin d) (Fin d) ℂ)
  have hdne : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hL : L1 = L2 := by
    refine B.ext fun o => ?_
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    cases o with
    | none =>
      simp only [Option.elim, L1, L2, LinearMap.sum_apply, LinearMap.smulRight_apply,
        LinearMap.comp_apply, LinearMap.mulLeft_apply, Matrix.traceLinearMap_apply, Matrix.mul_one,
        G.traceless, zero_smul, Finset.sum_const_zero, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply, Matrix.trace_one, Fintype.card_fin, smul_smul]
      rw [div_mul_cancel₀ _ hdne, sub_self]
    | some β =>
      simp only [Option.elim, L1, L2, LinearMap.sum_apply, LinearMap.smulRight_apply,
        LinearMap.comp_apply, LinearMap.mulLeft_apply, Matrix.traceLinearMap_apply, G.orth,
        ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true, LinearMap.sub_apply,
        LinearMap.smul_apply, LinearMap.id_apply, G.traceless, smul_zero, sub_zero]
  have := congrArg (fun L => L M) hL
  simpa [L1, L2, smul_smul] using this


/-! ### The Casimir in Gell–Mann form -/

theorem ad_add (A B : Op d n) : ad (A + B) = ad A + ad B := by
  ext1 X; simp only [ad_apply, LinearMap.add_apply]; noncomm_ring

/-- `M ↦ ad_{L(M)}` as a linear map. -/
noncomputable def Dl : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Module.End ℂ (Op d n) where
  toFun M := ad (Lt M)
  map_add' A B := by simp only [Lt_add, ad_add]
  map_smul' c A := by simp only [Lt_smul, ad_smul, RingHom.id_apply]

theorem Dl_apply (M : Matrix (Fin d) (Fin d) ℂ) : (Dl M : Module.End ℂ (Op d n)) = ad (Lt M) := rfl

theorem Dl_one : (Dl (1 : Matrix (Fin d) (Fin d) ℂ) : Module.End ℂ (Op d n)) = 0 := by
  rw [Dl_apply, Lt_one]
  ext1 X; simp [ad_apply]

theorem casimir_gm (hd : 1 ≤ d) (G : GellMann d) :
    ∑ α, ad (Lt (G.gm α)) * ad (Lt (G.gm α)) = (2 : ℂ) • (Kas : Module.End ℂ (Op d n)) := by
  have hexp : ∀ α, G.gm α = ∑ a, ∑ b, (G.gm α a b) • eu a b := by
    intro α
    conv_lhs => rw [Matrix.matrix_eq_sum_single (G.gm α)]
    simp [eu, Matrix.smul_single]
  have hcoef : ∀ a b, ∑ α, (G.gm α a b) • G.gm α =
      (2 : ℂ) • eu b a - ((2 : ℂ) / d * Matrix.trace (eu b a)) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    intro a b
    rw [← gm_complete hd G]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [eu, Matrix.trace_mul_single]; simp
  have step1 : ∑ α, ad (Lt (G.gm α)) * ad (Lt (G.gm α)) =
      ∑ a, ∑ b, (Dl (eu a b) : Module.End ℂ (Op d n)) * Dl (∑ α, (G.gm α a b) • G.gm α) := by
    simp only [← Dl_apply]
    have h1 : ∀ α, (Dl (G.gm α) : Module.End ℂ (Op d n)) * Dl (G.gm α) =
        ∑ a, ∑ b, G.gm α a b • ((Dl (eu a b) : Module.End ℂ (Op d n)) * Dl (G.gm α)) := by
      intro α
      conv_lhs => arg 1; rw [hexp α]
      simp only [map_sum, map_smul, Finset.sum_mul, smul_mul_assoc]
    simp only [h1, map_sum, map_smul, Finset.mul_sum, mul_smul_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
  rw [step1]
  simp only [hcoef, map_sub, map_smul, Dl_one, smul_zero, sub_zero, mul_smul_comm, ← Finset.smul_sum]
  rfl


/-! ### Bohr components of operators commuting with `H` -/

section Bohr
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem ham_mul_specProj {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (E : ℝ) :
    H * MFHeisGibbs.specProj hH E = (E : ℂ) • MFHeisGibbs.specProj hH E := by
  unfold MFHeisGibbs.specProj
  set U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hu : Uᴴ * U = 1 := hH.eigenvectorUnitary.property.1
  have hh : H = U * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := hH.spectral_theorem
  have hd : diagonal (RCLike.ofReal ∘ hH.eigenvalues) *
      diagonal (fun k => if hH.eigenvalues k = E then (1 : ℂ) else 0) =
      (E : ℂ) • diagonal (fun k => if hH.eigenvalues k = E then (1 : ℂ) else 0) := by
    rw [diagonal_mul_diagonal, ← diagonal_smul]
    congr 1; funext k
    by_cases h : hH.eigenvalues k = E <;> simp [h]
  calc H * (U * diagonal (fun k => if hH.eigenvalues k = E then (1 : ℂ) else 0) * Uᴴ)
      = U * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ *
        (U * diagonal (fun k => if hH.eigenvalues k = E then (1 : ℂ) else 0) * Uᴴ) :=
        congrArg (· * (U * diagonal (fun k => if hH.eigenvalues k = E then (1 : ℂ) else 0) * Uᴴ)) hh
    _ = U * (diagonal (RCLike.ofReal ∘ hH.eigenvalues) * (Uᴴ * U) *
        diagonal (fun k => if hH.eigenvalues k = E then (1 : ℂ) else 0)) * Uᴴ := by
        simp only [mul_assoc]
    _ = _ := by rw [hu, mul_one, hd, Matrix.mul_smul, Matrix.smul_mul]

theorem specProj_mul_ham {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (E : ℝ) :
    MFHeisGibbs.specProj hH E * H = (E : ℂ) • MFHeisGibbs.specProj hH E := by
  have hsp : (MFHeisGibbs.specProj hH E)ᴴ = MFHeisGibbs.specProj hH E := by
    have hr : star (fun k ↦ if hH.eigenvalues k = E then (1 : ℂ) else 0) =
        (fun k ↦ if hH.eigenvalues k = E then (1 : ℂ) else 0) := by
      funext k
      by_cases h : hH.eigenvalues k = E <;> simp [Pi.star_apply, h]
    simp [MFHeisGibbs.specProj, Matrix.conjTranspose_mul, Matrix.mul_assoc, hr]
  have h := congrArg Matrix.conjTranspose (ham_mul_specProj hH E)
  rw [conjTranspose_mul, hsp, hH.eq, conjTranspose_smul, hsp] at h
  simpa using h

theorem sum_specProj {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    ∑ E ∈ MFHeisGibbs.specFinset hH, MFHeisGibbs.specProj hH E = 1 := by
  unfold MFHeisGibbs.specProj
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hd : ∑ E ∈ MFHeisGibbs.specFinset hH,
      Matrix.diagonal (fun k => if hH.eigenvalues k = E then (1 : ℂ) else 0) = 1 := by
    rw [← Matrix.diagonal_one]
    ext i j
    rw [Matrix.sum_apply]
    simp only [Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp only [if_true]
      rw [Finset.sum_ite_eq]
      simp [MFHeisGibbs.specFinset]
    · simp [hij]
  rw [hd, Matrix.mul_one]
  exact hH.eigenvectorUnitary.property.2

theorem specProj_block_zero {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (A : Matrix ι ι ℂ)
    (hA : Commute H A) {E E' : ℝ} (hne : E' ≠ E) :
    MFHeisGibbs.specProj hH E' * A * MFHeisGibbs.specProj hH E = 0 := by
  have h : ((E' : ℂ) - E) • (MFHeisGibbs.specProj hH E' * A * MFHeisGibbs.specProj hH E) = 0 := by
    have e1 : MFHeisGibbs.specProj hH E' * (H * A - A * H) * MFHeisGibbs.specProj hH E =
        (MFHeisGibbs.specProj hH E' * H) * A * MFHeisGibbs.specProj hH E -
          MFHeisGibbs.specProj hH E' * A * (H * MFHeisGibbs.specProj hH E) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [hA.eq, sub_self, Matrix.mul_zero, Matrix.zero_mul, specProj_mul_ham, ham_mul_specProj] at e1
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul] at e1
    rw [sub_smul, e1]
  rcases smul_eq_zero.mp h with h1 | h1
  · exact absurd (by exact_mod_cast sub_eq_zero.mp h1) hne
  · exact h1

theorem bohrComp_comm {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (A : Matrix ι ι ℂ)
    (hA : Commute H A) (ω : ℝ) :
    MFHeisGibbs.bohrComp hH A ω = if ω = 0 then A else 0 := by
  unfold MFHeisGibbs.bohrComp
  split_ifs with hω
  · subst hω
    have hA' : A = ∑ E' ∈ MFHeisGibbs.specFinset hH, ∑ E ∈ MFHeisGibbs.specFinset hH,
        MFHeisGibbs.specProj hH E' * A * MFHeisGibbs.specProj hH E := by
      conv_lhs => rw [← Matrix.one_mul A, ← Matrix.mul_one (1 * A), ← sum_specProj hH]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun E' _ => ?_
      rw [Finset.mul_sum]
    conv_rhs => rw [hA']
    refine Finset.sum_congr rfl fun E' _ => Finset.sum_congr rfl fun E _ => ?_
    split_ifs with h
    · rfl
    · exact (specProj_block_zero hH A hA (fun e => h (by rw [e, sub_self]))).symm
  · refine Finset.sum_eq_zero fun E' _ => Finset.sum_eq_zero fun E _ => ?_
    split_ifs with h
    · exact specProj_block_zero hH A hA (fun e => hω (by rw [← h, e, sub_self]))
    · rfl

theorem daviesGen_comm [Nonempty ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ) {J : Type}
    [Fintype J] (A : J → Matrix ι ι ℂ) (hA : ∀ j, Commute H (A j)) :
    DaviesMFHeis.daviesGen hH (DaviesMFHeis.metropolis β) A = ∑ j, DaviesMFHeis.dissipator (A j) := by
  unfold DaviesMFHeis.daviesGen
  have h0 : (0 : ℝ) ∈ MFHeisGibbs.bohrFreqs hH := by
    unfold MFHeisGibbs.bohrFreqs
    obtain ⟨i⟩ := (inferInstance : Nonempty ι)
    refine Finset.mem_image.mpr ⟨(hH.eigenvalues i, hH.eigenvalues i), ?_, sub_self _⟩
    simp [MFHeisGibbs.specFinset]
  rw [Finset.sum_eq_single (0 : ℝ)]
  · simp only [bohrComp_comm hH _ (hA _), if_true]
    simp [DaviesMFHeis.metropolis]
  · intro ω _ hω
    simp only [bohrComp_comm hH _ (hA _), if_neg hω]
    have : DaviesMFHeis.dissipator (0 : Matrix ι ι ℂ) = 0 := by
      ext1 X; simp [DaviesMFHeis.dissipator]
    simp [this]
  · intro h; exact absurd h0 h

end Bohr


/-! ### `H` commutes with the generators; the Davies generator `L_SU` -/

theorem perm_left (π : Equiv.Perm (Fin n)) (X : Op d n) (x y : Fin n → Fin d) :
    (P d π * X) x y = X (x ∘ π) y := by
  classical
  have key (w : Fin n → Fin d) : x = w ∘ π.symm ↔ w = x ∘ π := by
    constructor
    · rintro rfl; ext; simp
    · rintro rfl; ext; simp
  simp only [Matrix.mul_apply, P, QAlgorithms.Schur.tensorPermutation, Matrix.of_apply, key,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem perm_right (π : Equiv.Perm (Fin n)) (X : Op d n) (x y : Fin n → Fin d) :
    (X * P d π) x y = X x (y ∘ π.symm) := by
  classical
  simp only [Matrix.mul_apply, P, QAlgorithms.Schur.tensorPermutation, Matrix.of_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem P_siteOp (σ : Equiv.Perm (Fin n)) (u : Fin n) (M : Matrix (Fin d) (Fin d) ℂ) :
    P d σ * siteOp u M = siteOp (σ u) M * P d σ := by
  ext x y
  rw [perm_left, perm_right]
  simp only [siteOp, Matrix.of_apply, Function.comp_apply, Equiv.symm_apply_apply]
  have hiff : (∀ j, j ≠ u → x (σ j) = y j) ↔ (∀ j, j ≠ σ u → x j = y (σ.symm j)) := by
    constructor
    · intro h j hj
      have := h (σ.symm j) (fun e => hj (by rw [← e]; simp))
      simpa using this
    · intro h j hj
      have := h (σ j) (fun e => hj (σ.injective e))
      simpa using this
  by_cases hc : ∀ j, j ≠ u → x (σ j) = y j
  · rw [if_pos hc, if_pos (hiff.mp hc)]
  · rw [if_neg hc, if_neg (fun h => hc (hiff.mpr h))]

theorem P_Lt (σ : Equiv.Perm (Fin n)) (M : Matrix (Fin d) (Fin d) ℂ) :
    P d σ * Lt M = Lt M * P d σ := by
  simp only [Lt, Finset.mul_sum, Finset.sum_mul, P_siteOp]
  exact Equiv.sum_comp σ (fun u => siteOp u M * P d σ)

theorem Ham_comm_Lt (M : Matrix (Fin d) (Fin d) ℂ) : Commute (Ham d n) (Lt M) := by
  unfold Ham
  refine Commute.smul_left (Commute.sum_left _ _ _ fun i _ => Commute.sum_left _ _ _ fun j _ => ?_) _
  split_ifs
  · exact P_Lt (Equiv.swap i j) M
  · exact Commute.zero_left _

theorem dissipator_herm (r : ℝ) (A : Op d n) (hA : Aᴴ = A) :
    DaviesMFHeis.dissipator ((r : ℂ) • A) = ((-(r ^ 2 / 2) : ℝ) : ℂ) • (ad A * ad A) := by
  ext1 X
  simp only [DaviesMFHeis.dissipator, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, LinearMap.smul_apply, LinearMap.add_apply,
    Module.End.mul_apply, ad_apply, Matrix.conjTranspose_smul, hA, Complex.star_def,
    Complex.conj_ofReal]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_assoc, smul_sub, smul_add]
  push_cast
  module

theorem LSU_eq (hd : 1 ≤ d) (G : GellMann d) (β : ℝ) :
    LSU G β n = (-(1 / (2 * d)) : ℂ) • (Kas : Module.End ℂ (Op d n)) := by
  have : Nonempty (Fin n → Fin d) := ⟨fun _ => ⟨0, by omega⟩⟩
  unfold LSU
  rw [daviesGen_comm _ β (fun α => ((Real.sqrt (2 * d) : ℂ))⁻¹ • Ltot G n α)
    (fun α => (Ham_comm_Lt (G.gm α)).smul_right _)]
  have hc : ((Real.sqrt (2 * d) : ℂ))⁻¹ = (((Real.sqrt (2 * d))⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  have hherm : ∀ α, (Ltot G n α)ᴴ = Ltot G n α := by
    intro α; rw [Ltot, ← Lt, Lt_conjTranspose, (G.herm α).eq]
  simp only [hc, dissipator_herm _ _ (hherm _)]
  rw [← Finset.smul_sum]
  have hL : ∀ α, Ltot G n α = Lt (G.gm α) := fun α => rfl
  simp only [hL]
  rw [casimir_gm hd G, smul_smul]
  congr 1
  have h2d : (0 : ℝ) ≤ 2 * d := by positivity
  rw [inv_pow, Real.sq_sqrt h2d]
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  push_cast
  field_simp


/-! ### Spectral Poincaré inequality -/

theorem poincare_gen {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (T : E →ₗ[ℂ] E) (hT : T.IsSymmetric) (g : ℝ)
    (heig : ∀ (v : E) (c : ℂ), v ≠ 0 → T v = c • v → c ≠ 0 → g ≤ c.re) (z : E)
    (hz : ∀ k, T k = 0 → inner ℂ k z = 0) : g * ‖z‖ ^ 2 ≤ (inner ℂ z (T z)).re := by
  set b := hT.eigenvectorBasis rfl
  set ev := hT.eigenvalues rfl
  have hTb : ∀ i, T (b i) = (ev i : ℂ) • b i := fun i => hT.apply_eigenvectorBasis rfl i
  have h2 : ∀ i, inner ℂ (b i) (T z) = (ev i : ℂ) * inner ℂ (b i) z := by
    intro i
    rw [← hT (b i) z, hTb, inner_smul_left]
    simp
  have hre : (inner ℂ z (T z)).re = ∑ i, ev i * ‖inner ℂ (b i) z‖ ^ 2 := by
    rw [← b.sum_inner_mul_inner z (T z), Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h2, ← inner_conj_symm (b i) z, mul_left_comm, Complex.mul_conj', Complex.norm_conj,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre, ← b.sum_sq_norm_inner_right z, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hev : ev i = 0
  · have hk : T (b i) = 0 := by rw [hTb, hev]; simp
    rw [hz _ hk, hev]; simp
  · have hb0 : b i ≠ 0 := b.orthonormal.ne_zero i
    have hg := heig (b i) (ev i) hb0 (hTb i) (by exact_mod_cast hev)
    rw [Complex.ofReal_re] at hg
    exact mul_le_mul_of_nonneg_right hg (sq_nonneg _)

/-- The Euclidean space of matrix entries. -/
abbrev EOp (d n : ℕ) := EuclideanSpace ℂ ((Fin n → Fin d) × (Fin n → Fin d))

/-- Matrix to entry vector. -/
def toE (X : Op d n) : EOp d n := WithLp.toLp 2 (fun p => X p.1 p.2)

/-- Entry vector to matrix. -/
def ofE (v : EOp d n) : Op d n := Matrix.of fun x y => WithLp.ofLp v (x, y)

theorem ofE_toE (X : Op d n) : ofE (toE X) = X := by ext x y; rfl

theorem toE_ofE (v : EOp d n) : toE (ofE v) = v := by
  ext p; rfl

theorem inner_toE (X Y : Op d n) : inner ℂ (toE X) (toE Y) = hs X Y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  unfold hs
  simp only [toE, dotProduct, Pi.star_apply, Fintype.sum_prod_type, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

/-- `Kas` transported to the Euclidean space. -/
noncomputable def KE : EOp d n →ₗ[ℂ] EOp d n where
  toFun v := toE (Kas (ofE v))
  map_add' v w := by
    have : ofE (v + w) = ofE v + ofE w := by ext x y; rfl
    rw [this, map_add]; ext p; rfl
  map_smul' c v := by
    have : ofE (c • v) = c • ofE v := by ext x y; rfl
    rw [this, map_smul]; ext p; rfl

theorem hs_poincare (Z : Op d n) (hZ : ∀ Y, Kas Y = 0 → hs Y Z = 0) :
    (2 * d : ℝ) * (hs Z Z).re ≤ (hs Z (Kas Z)).re := by
  have hsymm : (KE : EOp d n →ₗ[ℂ] EOp d n).IsSymmetric := by
    intro v w
    change inner ℂ (toE (Kas (ofE v))) w = inner ℂ v (toE (Kas (ofE w)))
    conv_lhs => rw [← toE_ofE w]
    conv_rhs => rw [← toE_ofE v]
    rw [inner_toE, inner_toE, hs_Kas_symm]
  have heig : ∀ (v : EOp d n) (c : ℂ), v ≠ 0 → KE v = c • v → c ≠ 0 → (2 * d : ℝ) ≤ c.re := by
    intro v c hv hc hc0
    have hv' : ofE v ≠ 0 := by
      intro h; apply hv; rw [← toE_ofE v, h]; ext p; rfl
    have hK : Kas (ofE v) = c • ofE v := by
      have := congrArg ofE hc
      change ofE (toE (Kas (ofE v))) = ofE (c • v) at this
      rw [ofE_toE] at this
      rw [this]; ext x y; rfl
    exact eig_bound _ hv' c hK hc0
  have hz : ∀ k, KE k = 0 → inner ℂ k (toE Z) = 0 := by
    intro k hk
    have hK : Kas (ofE k) = 0 := by
      have := congrArg ofE hk
      change ofE (toE (Kas (ofE k))) = ofE 0 at this
      rw [ofE_toE] at this
      rw [this]; ext x y; rfl
    rw [← toE_ofE k, inner_toE]
    exact hZ _ hK
  have h := poincare_gen KE hsymm _ heig (toE Z) hz
  rw [@norm_sq_eq_re_inner ℂ, inner_toE] at h
  change (2 * d : ℝ) * (hs Z Z).re ≤ (inner ℂ (toE Z) (toE (Kas (ofE (toE Z))))).re at h
  rw [ofE_toE, inner_toE] at h
  exact h


/-! ### Gibbs powers and the KMS inner product -/

theorem trace_exp_pos (hd : 1 ≤ d) (β : ℝ) :
    0 < (Matrix.trace (NormedSpace.exp ((-(β : ℂ)) • Ham d n))).re := by
  classical
  have : Nonempty (Fin n → Fin d) := ⟨fun _ => ⟨0, by omega⟩⟩
  set a : ℂ := -(β : ℂ) / 2 with ha
  set E : Op d n := NormedSpace.exp (a • Ham d n) with hE
  have hsplit : NormedSpace.exp ((-(β : ℂ)) • Ham d n) = E * E := by
    rw [hE, ← Matrix.exp_add_of_commute _ _ ((Commute.refl _).smul_left _ |>.smul_right _),
      ← add_smul]
    congr 2
    rw [ha]; ring
  have hherm : Eᴴ = E := by
    rw [hE, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, (Ham_isHermitian d n).eq]
    congr 2
    rw [ha]; simp [Complex.conj_ofReal]
  have hne : E ≠ 0 := (Matrix.isUnit_exp _).ne_zero
  rw [hsplit, ← hherm]
  open scoped ComplexOrder in
  have hnn : 0 ≤ Matrix.trace (Eᴴ * E) := (Matrix.posSemidef_conjTranspose_mul_self E).trace_nonneg
  have hnz : Matrix.trace (Eᴴ * E) ≠ 0 := by
    rw [Ne, Matrix.trace_conjTranspose_mul_self_eq_zero_iff]; exact hne
  open scoped ComplexOrder in
  have hpos : 0 < Matrix.trace (Eᴴ * E) := lt_of_le_of_ne hnn (Ne.symm hnz)
  rw [hherm] at hpos ⊢
  open scoped ComplexOrder in
  exact (Complex.pos_iff.mp hpos).1

theorem gibbsPow_mul (hd : 1 ≤ d) (β s t : ℝ) :
    SysBathGibbs.gibbsPow β (Ham d n) s * SysBathGibbs.gibbsPow β (Ham d n) t =
      SysBathGibbs.gibbsPow β (Ham d n) (s + t) := by
  have hZ := trace_exp_pos (n := n) hd β
  unfold SysBathGibbs.gibbsPow
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← Matrix.exp_add_of_commute _ _ ((Commute.refl _).smul_left _ |>.smul_right _),
    ← add_smul, ← Complex.ofReal_mul, ← Real.rpow_add hZ]
  congr 3
  · ring
  · push_cast; ring

theorem gibbsPow_zero (β : ℝ) : SysBathGibbs.gibbsPow β (Ham d n) 0 = 1 := by
  unfold SysBathGibbs.gibbsPow
  simp

theorem gibbsPow_herm (β s : ℝ) :
    (SysBathGibbs.gibbsPow β (Ham d n) s)ᴴ = SysBathGibbs.gibbsPow β (Ham d n) s := by
  unfold SysBathGibbs.gibbsPow
  rw [Matrix.conjTranspose_smul, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul,
    (Ham_isHermitian d n).eq]
  simp [Complex.conj_ofReal]

theorem kmsInner_eq (hd : 1 ≤ d) (β : ℝ) (A B : Op d n) :
    SysBathGibbs.kmsInner β (Ham d n) A B =
      Matrix.trace ((SysBathGibbs.gibbsPow β (Ham d n) (1 / 4) * A *
          SysBathGibbs.gibbsPow β (Ham d n) (1 / 4))ᴴ *
        (SysBathGibbs.gibbsPow β (Ham d n) (1 / 4) * B *
          SysBathGibbs.gibbsPow β (Ham d n) (1 / 4))) := by
  set R := SysBathGibbs.gibbsPow β (Ham d n) (1 / 4) with hR
  have hRR : R * R = SysBathGibbs.gibbsPow β (Ham d n) (1 / 2) := by
    rw [hR, gibbsPow_mul hd]; norm_num
  have hRh : Rᴴ = R := gibbsPow_herm β _
  unfold SysBathGibbs.kmsInner
  rw [← hRR]
  calc Matrix.trace (R * R * Aᴴ * (R * R) * B)
      = Matrix.trace (R * (R * Aᴴ * R * R * B)) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((R * Aᴴ * R * R * B) * R) := Matrix.trace_mul_comm _ _
    _ = _ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hRh]
      simp only [Matrix.mul_assoc]

theorem gibbsPow_comm_Lt (β s : ℝ) (M : Matrix (Fin d) (Fin d) ℂ) :
    SysBathGibbs.gibbsPow β (Ham d n) s * Lt M = Lt M * SysBathGibbs.gibbsPow β (Ham d n) s := by
  unfold SysBathGibbs.gibbsPow
  exact ((((Ham_comm_Lt M).smul_left _).exp_left).smul_left _).eq

theorem P_tensorPow (σ : Equiv.Perm (Fin n)) (U : Matrix (Fin d) (Fin d) ℂ) :
    P d σ * tensorPow n U = tensorPow n U * P d σ := by
  ext x y
  rw [perm_left, perm_right]
  simp only [tensorPow, Matrix.of_apply, Function.comp_apply]
  rw [← Equiv.prod_comp σ (fun w => U (x w) (y (σ.symm w)))]
  simp

theorem Ham_comm_tensorPow (U : Matrix (Fin d) (Fin d) ℂ) : Commute (Ham d n) (tensorPow n U) := by
  unfold Ham
  refine Commute.smul_left (Commute.sum_left _ _ _ fun i _ => Commute.sum_left _ _ _ fun j _ => ?_) _
  split_ifs
  · exact P_tensorPow (Equiv.swap i j) U
  · exact Commute.zero_left _

theorem gibbsPow_mem_commSU (β s : ℝ) :
    SysBathGibbs.gibbsPow β (Ham d n) s ∈ commSU d n := by
  rw [mem_commSU_iff]
  intro U
  have h : Commute (Ham d n) (Q n U) := Ham_comm_tensorPow _
  unfold SysBathGibbs.gibbsPow
  exact (((h.smul_left _).exp_left).smul_left _).eq.symm

theorem commSU_mul_mem {X Y : Op d n} (hX : X ∈ commSU d n) (hY : Y ∈ commSU d n) :
    X * Y ∈ commSU d n := by
  unfold commSU at hX hY ⊢
  rw [Subalgebra.mem_toSubmodule] at hX hY ⊢
  exact Subalgebra.mul_mem _ hX hY

theorem eps_sandwich (a b : Fin d) (A B X : Op d n)
    (hA : ∀ M, A * Lt M = Lt M * A) (hB : ∀ M, B * Lt M = Lt M * B) :
    A * eps a b X * B = eps a b (A * X * B) := by
  simp only [eps, ad_apply]
  rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [show A * (Lt (eu a b) * X) * B = Lt (eu a b) * (A * X * B) by
    rw [← Matrix.mul_assoc, hA]; simp only [Matrix.mul_assoc]]
  rw [show A * (X * Lt (eu a b)) * B = A * X * B * Lt (eu a b) by
    simp only [Matrix.mul_assoc]; rw [hB]]

theorem Kas_sandwich (A B X : Op d n)
    (hA : ∀ M, A * Lt M = Lt M * A) (hB : ∀ M, B * Lt M = Lt M * B) :
    A * Kas X * B = Kas (A * X * B) := by
  simp only [Kas, LinearMap.sum_apply, Module.End.mul_apply, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [eps_sandwich a b A B _ hA hB, eps_sandwich b a A B _ hA hB]

/-! ### Kernel -/

theorem comm_of_eps (X : Op d n) (h : ∀ a b, eps a b X = 0) (M : Matrix (Fin d) (Fin d) ℂ) :
    X * Lt M = Lt M * X := by
  have hM : M = ∑ a, ∑ b, (M a b) • eu a b := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single M]
    simp [eu, Matrix.smul_single]
  rw [hM, Lt_sum]
  simp only [Lt_sum, Lt_smul, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have := h a b
  rw [eps, ad_apply, sub_eq_zero] at this
  rw [this]

theorem eps_of_comm (X : Op d n) (h : ∀ M : Matrix (Fin d) (Fin d) ℂ, X * Lt M = Lt M * X)
    (a b : Fin d) : eps a b X = 0 := by
  rw [eps, ad_apply, h, sub_self]

theorem ker_Kas (hd : 1 ≤ d) (X : Op d n) : Kas X = 0 ↔ X ∈ commSU d n := by
  rw [commSU_iff hd]
  constructor
  · intro hK
    apply comm_of_eps
    have h0 := hs_Kas X
    rw [hK] at h0
    have h1 : (hs X 0).re = 0 := by simp [hs]
    rw [h0, Complex.re_sum] at h1
    simp only [Complex.re_sum] at h1
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => Finset.sum_nonneg
      fun b _ => hs_self_re_nonneg (eps b a X))).mp h1
    intro b a
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hs_self_re_nonneg (eps b a X))).mp
      (h2 a (Finset.mem_univ a)) b (Finset.mem_univ b)
    by_contra hne
    exact absurd h3 (ne_of_gt (hs_self_pos _ hne))
  · intro h
    simp [Kas, LinearMap.sum_apply, Module.End.mul_apply, eps_of_comm X h]


/-! ### Main results -/

theorem LSU_coef_ne (hd : 1 ≤ d) : (-(1 / (2 * d)) : ℂ) ≠ 0 := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  simp [hd']

theorem ker_LSU (hd : 1 ≤ d) (G : GellMann d) (β : ℝ) :
    LinearMap.ker (LSU G β n) = commSU d n := by
  rw [LSU_eq hd, LinearMap.ker_smul _ _ (LSU_coef_ne hd)]
  ext X
  rw [LinearMap.mem_ker]
  exact ker_Kas hd X

theorem kms_poincare (hd : 2 ≤ d) (G : GellMann d) (β : ℝ) (O : Op d n)
    (hO : O ∈ kmsPerp β (Ham d n) (commSU d n)) :
    kmsN β O ^ 2 ≤ (kms β O (-(LSU G β n O))).re := by
  have hd1 : 1 ≤ d := by omega
  set R := SysBathGibbs.gibbsPow β (Ham d n) (1 / 4) with hR
  set S := SysBathGibbs.gibbsPow β (Ham d n) (-1 / 4) with hS
  have hRS : R * S = 1 := by
    rw [hR, hS, gibbsPow_mul hd1, show (1 / 4 : ℝ) + -1 / 4 = 0 by norm_num, gibbsPow_zero]
  have hSR : S * R = 1 := by
    rw [hR, hS, gibbsPow_mul hd1, show (-1 / 4 : ℝ) + 1 / 4 = 0 by norm_num, gibbsPow_zero]
  set Z := R * O * R with hZ
  have horth : ∀ Y, Kas Y = 0 → hs Y Z = 0 := by
    intro Y hY
    have hYc := (ker_Kas hd1 Y).mp hY
    have hmem : S * Y * S ∈ commSU d n :=
      commSU_mul_mem (commSU_mul_mem (gibbsPow_mem_commSU β _) hYc)
        (gibbsPow_mem_commSU β _)
    have h0 : SysBathGibbs.kmsInner β (Ham d n) (S * Y * S) O = 0 := hO _ hmem
    rw [kmsInner_eq hd1] at h0
    have hW : R * (S * Y * S) * R = Y := by
      rw [show R * (S * Y * S) * R = (R * S) * Y * (S * R) by simp only [Matrix.mul_assoc], hRS,
        hSR, Matrix.one_mul, Matrix.mul_one]
    rw [← hR, hW] at h0
    exact h0
  have hP := hs_poincare Z horth
  have hkN : kmsN β O ^ 2 = (hs Z Z).re := by
    unfold kmsN SysBathGibbs.kmsNorm SysBathGibbs.hsNorm
    exact Real.sq_sqrt (hs_self_re_nonneg Z)
  have hRc : ∀ M, R * Lt M = Lt M * R := fun M => gibbsPow_comm_Lt β _ M
  have hk : kms β O (-(LSU G β n O)) =
      ((1 / (2 * d) : ℝ) : ℂ) * hs Z (Kas Z) := by
    unfold kms
    rw [kmsInner_eq hd1, ← hR, LSU_eq hd1, LinearMap.smul_apply, neg_smul, neg_neg,
      Matrix.mul_smul, Matrix.smul_mul, Kas_sandwich R R O hRc hRc]
    change hs Z _ = _
    rw [hs_smul_right]
    push_cast; ring
  rw [hkN, hk, Complex.re_ofReal_mul]
  have hdpos : (0 : ℝ) < 2 * d := by positivity
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hdpos]
  linarith

theorem LSU_eig_bound (hd : 1 ≤ d) (G : GellMann d) (β : ℝ) {μ : ℂ} (hμ : μ ≠ 0) {X : Op d n}
    (hX : X ≠ 0) (hE : LSU G β n X = μ • X) : 1 ≤ -μ.re := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  rw [LSU_eq hd, LinearMap.smul_apply] at hE
  have hK : Kas X = (-(2 * d) * μ : ℂ) • X := by
    have := congrArg (fun Y => (-(2 * d : ℂ)) • Y) hE
    simp only [smul_smul] at this
    rw [show -(2 * (d : ℂ)) * -(1 / (2 * d)) = 1 by field_simp, one_smul] at this
    rw [this]
  have hc0 : (-(2 * d) * μ : ℂ) ≠ 0 := mul_ne_zero (by simp [hd']) hμ
  have hb := eig_bound X hX _ hK hc0
  have hre : (-(2 * d) * μ : ℂ).re = -(2 * d) * μ.re := by
    rw [show (-(2 * d : ℂ)) = ((-(2 * d) : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
  rw [hre] at hb
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  nlinarith

theorem LSU_eigvec (hd : 2 ≤ d) (G : GellMann d) (β : ℝ) :
    LSU G β n (Lt (eu ⟨0, by omega⟩ ⟨1, by omega⟩)) =
      (-1 : ℂ) • Lt (eu ⟨0, by omega⟩ ⟨1, by omega⟩) := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  rw [LSU_eq (by omega), LinearMap.smul_apply, Kas_eigvec hd, smul_smul]
  congr 1
  field_simp

theorem gap_LSU (hd : 2 ≤ d) (hn : 1 ≤ n) (G : GellMann d) (β : ℝ) :
    DaviesMFHeis.gap (LSU G β n) = 1 := by
  apply le_antisymm
  · have hmem : (-1 : ℂ) ∈ DaviesMFHeis.eigsOn (LSU G β n) ⊤ \ {0} :=
      ⟨⟨_, Submodule.mem_top, eigvec_ne_zero hd hn, LSU_eigvec hd G β⟩, by norm_num⟩
    have := sInf_le (Set.mem_image_of_mem (fun μ : ℂ => ((-μ.re : ℝ) : EReal)) hmem)
    unfold DaviesMFHeis.gap DaviesMFHeis.gapOn
    refine this.trans (le_of_eq ?_)
    norm_num
  · unfold DaviesMFHeis.gap DaviesMFHeis.gapOn
    apply le_sInf
    rintro _ ⟨μ, ⟨⟨X, _, hX, hE⟩, hμ⟩, rfl⟩
    have h2 := EReal.coe_le_coe_iff.mpr (LSU_eig_bound (by omega) G β hμ hX hE)
    exact h2

end F1Aux

open MFInterchange F1Aux

theorem solution (d n : ℕ) (hd : 2 ≤ d) (hn : 2 ≤ n) (G : GellMann d) (β : ℝ) (hβ : 0 < β) :
    LinearMap.ker (LSU G β n) = commSU d n ∧
    (∀ O ∈ kmsPerp β (Ham d n) (commSU d n), kmsN β O ^ 2 ≤ (kms β O (-(LSU G β n O))).re) ∧
    DaviesMFHeis.gap (LSU G β n) = 1 :=
  ⟨ker_LSU (by omega) G β, fun O hO => kms_poincare hd G β O hO, gap_LSU hd (by omega) G β⟩
