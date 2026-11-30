-- Prove2me | solution 1 for ResPCDegreeSize.Main.corollary_3_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:08:22.652563+00:00
-- url     : https://prove2.me/submissions/22eeb46e-66aa-44c5-94a1-913284f7a8e4

import Mathlib
import Definitions.hex_db.hex_60.Def_ResPCDegreeSize_Main_PolynomialCalculus
import Definitions.hex_15.hex_34.Def_ResPCDegreeSize_Main_RankMaps
import Theorems.hex_5f.hex_76.Thm_ResPCDegreeSize_Main_lemma_3_3
import Theorems.hex_57.hex_9a.Thm_ResPCDegreeSize_Main_lemma_2_3
import Theorems.hex_1c.hex_72.Thm_ResPCDegreeSize_Main_equation_13

open MvPolynomial
open scoped TensorProduct

namespace ResPCDegreeSize.AuxC35
open ResPCDegreeSize.Main

theorem derivable_mono' {n p : ℕ} {Q Q' : Set (Poly n p)} {D D' : ℕ} (hQ : Q ⊆ Q')
    (hD : D ≤ D') {f : Poly n p} (h : PCDerivable Q D f) : PCDerivable Q' D' f := by
  induction h with
  | ax hf hd => exact .ax (hQ hf) (hd.trans hD)
  | zero => exact .zero
  | lin a b _ _ ih1 ih2 => exact .lin a b ih1 ih2
  | mulX i _ hd ih => exact .mulX i ih (hd.trans hD)

theorem derivable_degree' {n p : ℕ} {Q : Set (Poly n p)} {D : ℕ}
    {f : Poly n p} (h : PCDerivable Q D f) : f.totalDegree ≤ D := by
  induction h with
  | ax hf hd => exact hd
  | zero => simp
  | lin a b _ _ ih1 ih2 =>
    apply (totalDegree_add _ _).trans
    apply max_le
    · exact (totalDegree_mul _ _).trans (by simpa using ih1)
    · exact (totalDegree_mul _ _).trans (by simpa using ih2)
  | mulX i _ hd ih => exact hd

theorem totalDegree_map_le' {n : ℕ} {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (x : MvPolynomial (Fin n) R) : (map f x).totalDegree ≤ x.totalDegree := by
  unfold totalDegree
  exact Finset.sup_mono (support_map_subset _ _)

noncomputable section

variable {n p : ℕ} [Fact p.Prime]

/-- `F_p[x] → E[x]` as an `F_p`-linear map. -/
def mE (E : Type) [Field E] [Algebra (ZMod p) E] :
    Poly n p →ₗ[ZMod p] MvPolynomial (Fin n) E where
  toFun x := MvPolynomial.map (algebraMap (ZMod p) E) x
  map_add' := by intros; simp
  map_smul' := by
    intro c x
    simp only [smul_eq_C_mul, map_mul, map_C, RingHom.id_apply]
    rw [Algebra.smul_def, MvPolynomial.algebraMap_apply]

theorem mE_apply (E : Type) [Field E] [Algebra (ZMod p) E] (x : Poly n p) :
    mE (n := n) E x = MvPolynomial.map (algebraMap (ZMod p) E) x := rfl

variable (Q : Set (Poly n p)) (D : ℕ) (E : Type) [Field E] [Algebra (ZMod p) E]

/-- `F_p[x]/C_D → E[x]/C_D^E`. -/
def psi : (Poly n p ⧸ CD Q D) →ₗ[ZMod p] (MvPolynomial (Fin n) E ⧸ extendScalars E (CD Q D)) :=
  (CD Q D).liftQ (((extendScalars E (CD Q D)).mkQ.restrictScalars (ZMod p)) ∘ₗ mE E) (by
    intro x hx
    simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.coe_restrictScalars, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span ⟨x, hx, rfl⟩)

/-- `Φ : E ⊗ (F_p[x]/C_D) → E[x]/C_D^E`. -/
def Phi : E ⊗[ZMod p] (Poly n p ⧸ CD Q D) →ₗ[E]
    (MvPolynomial (Fin n) E ⧸ extendScalars E (CD Q D)) :=
  (psi Q D E).liftBaseChange E

theorem Phi_tmul (e : E) (y : Poly n p) :
    Phi Q D E (e ⊗ₜ (Submodule.Quotient.mk y)) =
      Submodule.Quotient.mk (e • MvPolynomial.map (algebraMap (ZMod p) E) y) := by
  simp [Phi, psi, LinearMap.liftBaseChange_tmul, mE_apply]

/-- The inverse direction `E[x] → E ⊗ (F_p[x]/C_D)`. -/
def Gmap : MvPolynomial (Fin n) E →ₗ[E] E ⊗[ZMod p] (Poly n p ⧸ CD Q D) :=
  ((CD Q D).mkQ.baseChange E) ∘ₗ
    (MvPolynomial.algebraTensorAlgEquiv (σ := Fin n) (ZMod p) E).symm.toLinearMap

theorem Gmap_map (y : Poly n p) :
    Gmap Q D E (MvPolynomial.map (algebraMap (ZMod p) E) y) = (1 : E) ⊗ₜ Submodule.Quotient.mk y := by
  have : (MvPolynomial.algebraTensorAlgEquiv (σ := Fin n) (ZMod p) E).symm
      (MvPolynomial.map (algebraMap (ZMod p) E) y) = (1 : E) ⊗ₜ y := by
    rw [AlgEquiv.symm_apply_eq, MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]
  simp only [Gmap, LinearMap.coe_comp, Function.comp_apply]
  erw [this]
  simp

def Gbar : (MvPolynomial (Fin n) E ⧸ extendScalars E (CD Q D)) →ₗ[E]
    E ⊗[ZMod p] (Poly n p ⧸ CD Q D) :=
  (extendScalars E (CD Q D)).liftQ (Gmap Q D E) (by
    unfold extendScalars
    rw [Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker]
    rw [Gmap_map]
    simp [(Submodule.Quotient.mk_eq_zero _).mpr hy])

theorem Gbar_Phi (w : E ⊗[ZMod p] (Poly n p ⧸ CD Q D)) : Gbar Q D E (Phi Q D E w) = w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul e x =>
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [Phi_tmul]
    simp only [Gbar, Submodule.liftQ_apply, map_smul, Gmap_map]
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  | add x y hx hy => simp [map_add, hx, hy]

theorem Phi_injective : Function.Injective (Phi Q D E) :=
  Function.LeftInverse.injective (Gbar_Phi Q D E)

variable {t : ℕ}

/-- `Θ : E ⊗ (F_p[x]/C_D)^t → (E[x]/C_D^E)^t`, injective. -/
def Theta : E ⊗[ZMod p] (Fin t → Poly n p ⧸ CD Q D) →ₗ[E]
    (Fin t → MvPolynomial (Fin n) E ⧸ extendScalars E (CD Q D)) :=
  (LinearMap.pi fun j => Phi Q D E ∘ₗ LinearMap.proj j) ∘ₗ
    (TensorProduct.piRight (ZMod p) E E (fun _ : Fin t => Poly n p ⧸ CD Q D)).toLinearMap

theorem Theta_injective : Function.Injective (Theta (t := t) Q D E) := by
  intro x y hxy
  apply (TensorProduct.piRight (ZMod p) E E (fun _ : Fin t => Poly n p ⧸ CD Q D)).injective
  funext j
  apply Phi_injective Q D E
  have := congrFun hxy j
  simpa [Theta] using this

/-- `ι : E ⊗ V_k → E[x]`. -/
def iota (k : ℕ) : E ⊗[ZMod p] (V n p k) →ₗ[E] MvPolynomial (Fin n) E :=
  (mE E ∘ₗ (V n p k).subtype).liftBaseChange E

theorem iota_mem (k : ℕ) (u : E ⊗[ZMod p] (V n p k)) :
    iota E k u ∈ MvPolynomial.restrictTotalDegree (Fin n) E k := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul e v =>
    simp only [iota, LinearMap.liftBaseChange_tmul, LinearMap.coe_comp, Function.comp_apply,
      Submodule.coe_subtype, mE_apply]
    apply Submodule.smul_mem
    rw [mem_restrictTotalDegree]
    exact (totalDegree_map_le' _ _).trans ((mem_restrictTotalDegree _ _ _).mp v.2)
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

theorem Theta_single {s k : ℕ} (g : Fin s → Poly n p) (h : Fin t → Poly n p) (i : Fin s)
    (u : E ⊗[ZMod p] (V n p k)) (j : Fin t) :
    Theta Q D E ((multMaps Q D g h k i).baseChange E u) j =
      Submodule.Quotient.mk
        (MvPolynomial.map (algebraMap (ZMod p) E) (g i * h j) * iota E k u) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul e v =>
    simp only [Theta, LinearMap.baseChange_tmul, LinearMap.coe_comp, Function.comp_apply,
      LinearEquiv.coe_coe, TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul,
      LinearMap.pi_apply, LinearMap.coe_proj, Function.eval]
    simp only [multMaps, mulMap, LinearMap.pi_apply, LinearMap.coe_comp, Function.comp_apply,
      Submodule.coe_subtype, LinearMap.mulLeft_apply, Submodule.mkQ_apply]
    rw [Phi_tmul]
    simp only [iota, LinearMap.liftBaseChange_tmul, LinearMap.coe_comp, Function.comp_apply,
      Submodule.coe_subtype, mE_apply, map_mul, mul_smul_comm]
  | add x y hx hy =>
    rw [map_add, map_add, Pi.add_apply, hx, hy, map_add, mul_add]
    rfl

theorem Theta_comb {s k : ℕ} (g : Fin s → Poly n p) (h : Fin t → Poly n p) (μ : Fin s → E)
    (u : E ⊗[ZMod p] (V n p k)) (j : Fin t) :
    Theta Q D E (∑ i, μ i • (multMaps Q D g h k i).baseChange E u) j =
      Submodule.Quotient.mk (∑ i, μ i •
        (MvPolynomial.map (algebraMap (ZMod p) E) (g i * h j) * iota E k u)) := by
  rw [map_sum, Finset.sum_apply]
  simp only [map_smul, Pi.smul_apply, Theta_single]
  rw [← Submodule.mkQ_apply, map_sum]
  simp [map_smul]


theorem kernel_incl {s t a b k : ℕ}
    (hQ : boolAxioms n p ⊆ Q)
    (g : Fin s → Poly n p) (h : Fin t → Poly n p)
    (hg : ∀ i, (g i).totalDegree ≤ a) (hh : ∀ j, (h j).totalDegree ≤ b)
    (h20 : b + k + p * a ≤ D) :
    LinearMap.ker (mapLam (multMaps Q D g h k)) ≤
      LinearMap.ker (mapLamPow (multMaps Q D g h k)) := by
  set E := FpLam p s
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have : CharP (MvPolynomial (Fin n) E) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (MvPolynomial (Fin n) E)).injective p
  set CE := extendScalars E (CD Q D)
  set mp := MvPolynomial.map (σ := Fin n) (algebraMap (ZMod p) E)
  intro u hu
  rw [LinearMap.mem_ker] at hu ⊢
  have hT : ∀ (μ : Fin s → E), Theta Q D E (∑ i, μ i • (multMaps Q D g h k i).baseChange E u) =
      fun j => Submodule.Quotient.mk (∑ i, μ i • (mp (g i * h j) * iota E k u)) := by
    intro μ; funext j; exact Theta_comb Q D E g h μ u j
  have hlam : mapLam (multMaps Q D g h k) u =
      ∑ i, lam p i • (multMaps Q D g h k i).baseChange E u := by
    unfold mapLam; rw [LinearMap.sum_apply]; rfl
  have hlamp : mapLamPow (multMaps Q D g h k) u =
      ∑ i, (lam p i ^ p) • (multMaps Q D g h k i).baseChange E u := by
    unfold mapLamPow; rw [LinearMap.sum_apply]; rfl
  rw [hlamp]
  apply Theta_injective Q D E
  rw [map_zero, hT]
  funext j
  rw [hlam] at hu
  have hu' := congrFun (congrArg (Theta Q D E) hu) j
  rw [hT, map_zero] at hu'
  simp only [Pi.zero_apply, Submodule.Quotient.mk_eq_zero] at hu' ⊢
  -- notation
  set H := mp (h j) * iota E k u with hH
  set q := ∑ i, lam p i • mp (g i) with hq
  have hdegH : H.totalDegree ≤ b + k := by
    refine (totalDegree_mul _ _).trans (add_le_add ((totalDegree_map_le' _ _).trans (hh j)) ?_)
    exact (mem_restrictTotalDegree _ _ _).mp (iota_mem E k u)
  have hqmem : q ∈ MvPolynomial.restrictTotalDegree (Fin n) E a := by
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    rw [mem_restrictTotalDegree]; exact (totalDegree_map_le' _ _).trans (hg i)
  have hdegq : q.totalDegree ≤ a := (mem_restrictTotalDegree _ _ _).mp hqmem
  have hY : q * H ∈ CE := by
    have : ∑ i, lam p i • (mp (g i * h j) * iota E k u) = q * H := by
      rw [hq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_mul_assoc, hH, map_mul, mul_assoc]
    rw [← this]; exact hu'
  -- step 1: q^p * H ∈ CE
  have h1 : q ^ p * H ∈ CE := by
    have := (lemma_2_3 Q hQ D E).2 (q * H) (q ^ (p - 1)) hY (by
      refine le_trans (add_le_add ((totalDegree_mul _ _).trans (add_le_add hdegq hdegH))
        ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hdegq))) ?_
      have : a + (b + k) + (p - 1) * a = b + k + p * a := by
        obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
        simp only [Nat.add_sub_cancel]; ring
      omega)
    have e : q * H * q ^ (p - 1) = q ^ p * H := by
      have hqp : q ^ p = q ^ (p - 1) * q := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [hqp]; ring
    rwa [e] at this
  -- step 2: Frobenius
  have hfrob : q ^ p = ∑ i, (lam p i ^ p) • (mp (g i)) ^ p := by
    rw [hq, sum_pow_char]
    simp [smul_pow]
  -- step 3: correction terms
  have h3 : ∀ i, mp (g i ^ p - g i) * ((lam p i ^ p) • H) ∈ CE := by
    intro i
    have hd13 := equation_13 (g i) (hg i)
    have hCD : g i ^ p - g i ∈ CD Q D :=
      derivable_mono' hQ (by nlinarith [h20]) hd13
    have hmem : mp (g i ^ p - g i) ∈ CE := Submodule.subset_span ⟨_, hCD, rfl⟩
    apply (lemma_2_3 Q hQ D E).2 _ _ hmem
    have h2 : ((lam p i ^ p) • H).totalDegree ≤ b + k := by
      rw [smul_eq_C_mul]
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]; exact hdegH
    have := add_le_add ((totalDegree_map_le' (n := n) (algebraMap (ZMod p) E) (g i ^ p - g i)).trans (derivable_degree' hd13)) h2
    exact this.trans (by omega)
  have hfinal : ∑ i, (lam p i ^ p) • (mp (g i * h j) * iota E k u) =
      q ^ p * H - ∑ i, mp (g i ^ p - g i) * ((lam p i ^ p) • H) := by
    rw [hfrob, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_mul, map_sub, map_pow, hH, smul_mul_assoc, mul_smul_comm]
    rw [← smul_sub]
    congr 1
    ring
  rw [hfinal]
  exact sub_mem h1 (Submodule.sum_mem _ fun i _ => h3 i)

end

theorem finrank_range_eq_of_ker_eq {K U X Y : Type*} [Field K] [AddCommGroup U] [Module K U]
    [FiniteDimensional K U] [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    (f : U →ₗ[K] X) (f' : U →ₗ[K] Y) (h : LinearMap.ker f = LinearMap.ker f') :
    Module.finrank K (LinearMap.range f) = Module.finrank K (LinearMap.range f') := by
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have h2 := LinearMap.finrank_range_add_finrank_ker f'
  rw [h] at h1; omega

theorem rank_part {p s : ℕ} [Fact p.Prime] {U W : Type*}
    [AddCommGroup U] [Module (ZMod p) U] [FiniteDimensional (ZMod p) U]
    [AddCommGroup W] [Module (ZMod p) W]
    (M : Fin s → U →ₗ[ZMod p] W)
    (h16 : LinearMap.ker (mapLam M) ≤ LinearMap.ker (mapLamPow M)) :
    ∃ c : Fin s → ZMod p,
      (1 - 1 / (p : ℝ)) * (Module.finrank (ZMod p) (LinearMap.range (LinearMap.pi M)) : ℝ) ≤
        (Module.finrank (ZMod p) (LinearMap.range (∑ i, c i • M i)) : ℝ) := by
  set W' : Submodule (ZMod p) W := ⨆ i, LinearMap.range (M i) with hW'
  have hmem : ∀ i x, M i x ∈ W' := fun i x =>
    (le_iSup (fun i => LinearMap.range (M i)) i) (LinearMap.mem_range_self _ x)
  let M' : Fin s → U →ₗ[ZMod p] W' := fun i => (M i).codRestrict W' (hmem i)
  have hcomp : ∀ i, W'.subtype ∘ₗ M' i = M i := fun i =>
    LinearMap.subtype_comp_codRestrict _ _ _
  have hinj : Function.Injective (W'.subtype.baseChange (FpLam p s)) := by
    rw [LinearMap.baseChange_eq_ltensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
  have hkerinj : LinearMap.ker (W'.subtype.baseChange (FpLam p s)) = ⊥ :=
    LinearMap.ker_eq_bot.mpr hinj
  have hL : mapLam M = W'.subtype.baseChange (FpLam p s) ∘ₗ mapLam M' := by
    apply LinearMap.ext; intro x
    simp only [mapLam, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
      map_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [← hcomp i]
    rw [LinearMap.baseChange_comp]; rfl
  have hLp : mapLamPow M = W'.subtype.baseChange (FpLam p s) ∘ₗ mapLamPow M' := by
    apply LinearMap.ext; intro x
    simp only [mapLamPow, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
      map_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [← hcomp i]
    rw [LinearMap.baseChange_comp]; rfl
  have h16' : LinearMap.ker (mapLam M') ≤ LinearMap.ker (mapLamPow M') := by
    rw [← LinearMap.ker_comp_of_ker_eq_bot (mapLam M') hkerinj, ← hL,
      ← LinearMap.ker_comp_of_ker_eq_bot (mapLamPow M') hkerinj, ← hLp]
    exact h16
  obtain ⟨-, -, c, hc⟩ := ResPCDegreeSize.Main.lemma_3_3 M' h16'
  refine ⟨c, ?_⟩
  have hpi : Module.finrank (ZMod p) (LinearMap.range (LinearMap.pi M)) =
      Module.finrank (ZMod p) (LinearMap.range (LinearMap.pi M')) := by
    apply finrank_range_eq_of_ker_eq
    rw [LinearMap.ker_pi, LinearMap.ker_pi]
    congr 1; funext i
    exact (LinearMap.ker_codRestrict _ _ _).symm
  have hsum : ∑ i, c i • M i = W'.subtype ∘ₗ ∑ i, c i • M' i := by
    apply LinearMap.ext; intro x
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [← hcomp i]
    rfl
  have hs : Module.finrank (ZMod p) (LinearMap.range (∑ i, c i • M i)) =
      Module.finrank (ZMod p) (LinearMap.range (∑ i, c i • M' i)) := by
    apply finrank_range_eq_of_ker_eq
    rw [hsum, LinearMap.ker_comp_of_ker_eq_bot _ (Submodule.ker_subtype W')]
  rw [hpi, hs]; exact hc

end ResPCDegreeSize.AuxC35

open ResPCDegreeSize.Main

theorem solution {n p s t a b k D : ℕ} [Fact p.Prime]
    (Q : Set (Poly n p)) (hQ : boolAxioms n p ⊆ Q)
    (g : Fin s → Poly n p) (h : Fin t → Poly n p)
    (hg : ∀ i, (g i).totalDegree ≤ a) (hh : ∀ j, (h j).totalDegree ≤ b)
    (h20 : b + k + p * a ≤ D) :
    LinearMap.ker (mapLam (multMaps Q D g h k)) ≤ LinearMap.ker (mapLamPow (multMaps Q D g h k)) ∧
    ∃ c : Fin s → ZMod p,
      (1 - 1 / (p : ℝ)) *
          (Module.finrank (ZMod p) (LinearMap.range (LinearMap.pi (multMaps Q D g h k))) : ℝ) ≤
        (Module.finrank (ZMod p) (LinearMap.range (∑ i, c i • multMaps Q D g h k i)) : ℝ) := by
  have hker := ResPCDegreeSize.AuxC35.kernel_incl Q D hQ g h hg hh h20
  exact ⟨hker, ResPCDegreeSize.AuxC35.rank_part (multMaps Q D g h k) hker⟩
