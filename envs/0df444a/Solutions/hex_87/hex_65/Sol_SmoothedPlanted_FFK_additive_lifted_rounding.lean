-- Prove2me | solution 1 for SmoothedPlanted.FFK.additive_lifted_rounding
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-18T08:46:26.346764+00:00
-- url     : https://prove2.me/submissions/e9a6aaa6-9a64-438e-898e-3f447de037c8
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_70.hex_af.Thm_SmoothedPlanted_FFK_weak_lifted_threshold
import Definitions.hex_17.hex_08.Def_SmoothedPlanted_FFK_SuccessEvent
import Definitions.hex_a6.hex_8c.Def_SmoothedPlanted_FFK_Incompatibility

open scoped BigOperators
open MeasureTheory ProbabilityTheory

noncomputable section
open SmoothedPlanted.FFK Matrix
namespace Repair

-- The mass bound for positive k comes from garyholm's proof of Lemma 42
-- (Prove2Me a8c881a7-aab8-4746-bd79-32a7c1767d13).
lemma sum_split_diag {V : Type} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) (v : V) :
    ∑ w, M v w = (∑ w, if v ≠ w then M v w else 0) + M v v := by
  have h : ∀ w, M v w = (if v ≠ w then M v w else 0) + (if v = w then M v w else 0) := by
    intro w; by_cases h : v = w <;> simp [h]
  conv_lhs => rw [Finset.sum_congr rfl (fun w _ => h w)]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq]; simp

lemma mass_le {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ) (Δ : ℝ)
    (hk : 1 ≤ k) (M : Gram V) (hM : thetaFeasible G k Δ M) : mass M ≤ k := by
  classical
  obtain ⟨hP, h1, hdiag, hnn, hoff, -⟩ := hM
  set s := mass M with hs
  have s0 : 0 ≤ s := Finset.sum_nonneg (fun v _ => hnn v v)
  let u : Option V → ℝ := fun o => match o with | none => -s | some _ => 1
  have hq := hP.dotProduct_mulVec_nonneg u
  have hsym : ∀ v, M (some v) none = M none (some v) := by
    intro v; have := hP.1.apply none (some v); simpa using this
  have hexp : star u ⬝ᵥ (Matrix.mulVec M u) = s^2 - 2*s*s + (s + ∑ v, ∑ w, if v ≠ w then M (some v) (some w) else 0) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_option, star_trivial, u]
    have e1 : ∑ v, M none (some v) = s := by rw [hs, mass]; exact Finset.sum_congr rfl (fun v _ => hdiag v)
    have e2 : ∑ v : V, (M (some v) none * -s + ∑ w, M (some v) (some w) * 1) =
        -s*s + (s + ∑ v, ∑ w, if v ≠ w then M (some v) (some w) else 0) := by
      rw [Finset.sum_add_distrib]
      simp only [hsym, mul_one]
      rw [← Finset.sum_mul, e1]
      have : ∑ v : V, ∑ w, M (some v) (some w) = ∑ v, ((∑ w, if v ≠ w then M (some v) (some w) else 0) + M (some v) (some v)) :=
        Finset.sum_congr rfl (fun v _ => sum_split_diag (fun a b => M (some a) (some b)) v)
      rw [this, Finset.sum_add_distrib, hs, mass]; ring
    simp only [mul_one, one_mul] at e2 ⊢
    rw [e2, h1]
    rw [e1]; ring
  rw [hexp] at hq
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  nlinarith


variable {n q k : ℕ} {B ε R : ℝ}
abbrev L (n q : ℕ) := Fin n × Fin q
def u {I : Type} : Option I → ℝ := fun i => if i.isSome then 0 else 1
def v {I : Type} : Option I → ℝ := fun i => if i.isSome then 1 else 2

lemma psd {I : Type} [Fintype I] (w : I → ℝ) : (vecMulVec w w).PosSemidef := by
  simpa using posSemidef_vecMulVec_self_star w

lemma singletonCase (G : SimpleGraph (L n q)) (hb : 0 ≤ B) :
    ∃ M : Gram (L n q), liftedFeasible G 1 B M ∧ theta G 1 B ≤ mass M + 1 ∧
      (∅ : Finset (Fin n)) = roundedSet M := by
  classical
  let M : Gram (L n q) := vecMulVec u u
  refine ⟨M,⟨⟨psd u,by simp [M,u,vecMulVec],?_,?_,?_,?_⟩,?_⟩,?_,?_⟩
  · simp [M,u,vecMulVec]
  · simp [M,u,vecMulVec]
  · simp [M,u,vecMulVec]
  · simpa [M,u,vecMulVec] using hb
  · simp [variableMass,M,u,vecMulVec]
  · have hz : mass M = 0 := by simp [mass,M,u,vecMulVec]
    rw [hz,zero_add]
    apply Real.sSup_le _ zero_le_one
    rintro _ ⟨N,hN,rfl⟩
    simpa using mass_le G 1 B le_rfl N hN.1
  ext i
  norm_num [roundedSet,variableMass,M,u,vecMulVec]

lemma sumBound {I : Type} [Fintype I] (F H : I → I → ℝ)
    (s ε b R : ℝ) (he : 0 ≤ ε) (hb : 1 ≤ b)
    (hr : 2 + 2 * (Fintype.card I : ℝ)^2 ≤ R) (hs : s = 1 + R*ε)
    (hF : ∑ i, ∑ j, F i j ≤ b + 2*ε)
    (hH : ∀ i j, s * H i j ≤ F i j + 2*ε) :
    s * (∑ i, ∑ j, H i j) ≤ s*b := by
  have h : s * (∑ i, ∑ j, H i j) ≤ ∑ i, ∑ j, (F i j + 2*ε) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hH i j
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  have hr0 : 0 ≤ R := by nlinarith
  rw [hs] at h ⊢
  linarith [mul_le_mul_of_nonneg_right hr he,
    le_mul_of_one_le_right (mul_nonneg hr0 he) hb]
end Repair
open Repair
theorem solution (q : ℕ) (hq : 1 ≤ q) :
    ∃ alg : RecoveryInput q → List Bool,
      Nonempty (Turing.TM2ComputableInPolyTime encodeInput id alg) ∧
      (∀ x, (alg x).length = x.n) ∧
      ∀ x : RecoveryInput q, 1 ≤ x.k → x.k ≤ x.n →
        ∃ M : Gram (Fin x.n × Fin q),
          liftedFeasible (incompatibility x.labels) x.k ((x.budget : ℝ) + 1) M ∧
          theta (incompatibility x.labels) x.k ((x.budget : ℝ) + 1) ≤ mass M + 1 ∧
          outputSet x.n (alg x) = roundedSet M := by
  classical
  obtain ⟨alg,ht,hl,h1,hw⟩ := weak_lifted_threshold q hq
  refine ⟨alg,ht,hl,?_⟩
  intro x hk hn
  by_cases h : x.k = 1
  · rw [h,h1 x h]
    exact singletonCase _ (by positivity)
  have hk2 : 2 ≤ x.k := by omega
  let G := incompatibility x.labels
  let B := (x.budget : ℝ) + 1
  let R := 5 + 2 * ((x.n : ℝ) * q)^2 + 2 * q
  let ε := (2 * ((x.n : ℝ) + 1) * R)⁻¹
  let s := 1 + R*ε
  have hr : 5 ≤ R := by unfold R; nlinarith [sq_nonneg ((x.n : ℝ) * q)]
  have hr0 : 0 < R := by linarith
  have he : 0 < ε := by unfold ε; positivity
  have hs : 0 < s := by unfold s; positivity
  have hd : 2 + 2 * (Fintype.card (L x.n q) : ℝ)^2 ≤ R := by
    simp only [L,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,R]
    linarith [(Nat.cast_nonneg (α := ℝ) q)]
  obtain ⟨X,hpsd,h00,hdiag,hlo,hoff,hedge,hcap,hobj,hbits⟩ := hw x hk2 hn
  let Z : Gram (L x.n q) := X + ε • (1 : Gram (L x.n q)) + ε • vecMulVec v v +
    ((R-5)*ε) • vecMulVec u u
  let M := s⁻¹ • Z
  have hZ (i j) : s * M i j = Z i j := by
    simp only [M,Matrix.smul_apply,smul_eq_mul]
    rw [← mul_assoc,mul_inv_cancel₀ hs.ne',one_mul]
  have hmd (i : L x.n q) : s * M (some i) (some i) = X (some i) (some i) + 2*ε := by
    rw [hZ]; simp [Z,vecMulVec,u,v]; ring
  have hvm (i : Fin x.n) : s * variableMass M i = variableMass X i + q * (2*ε) := by
    simp only [variableMass,Finset.mul_sum,hmd,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hu (i j : L x.n q) : X (some i) (some j) + ε ≤ s * M (some i) (some j) ∧
      s * M (some i) (some j) ≤ X (some i) (some j) + 2*ε := by
    by_cases hij : i = j
    · subst j; rw [hmd]; constructor <;> linarith
    rw [hZ]
    simp [Z,u,v,vecMulVec,hij]
    linarith
  have hfeas : liftedFeasible G x.k B M := by
    refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
    · exact ((hpsd.add ((psd v).smul he.le)).add
        ((psd u).smul (mul_nonneg (sub_nonneg.mpr hr) he.le))).smul (inv_nonneg.mpr hs.le)
    · apply mul_left_cancel₀ hs.ne'
      rw [hZ]
      simp [Z,h00,u,v,vecMulVec,s]
      ring
    · intro i
      apply mul_left_cancel₀ hs.ne'
      rw [hmd,hZ]
      simp [Z,hdiag,u,v,vecMulVec]
      ring
    · intro i j
      apply nonneg_of_mul_nonneg_right _ hs
      exact le_trans (by linarith [hlo i j]) (hu i j).1
    · have hk' : (2:ℝ) ≤ x.k := by exact_mod_cast hk2
      apply le_of_mul_le_mul_left _ hs
      refine sumBound (fun i j => if i ≠ j then X (some i) (some j) else 0)
        (fun i j => if i ≠ j then M (some i) (some j) else 0)
        s ε _ R he.le (by nlinarith) hd rfl (hoff.trans (by change _ + ε ≤ _; linarith)) ?_
      intro i j
      split <;> first | exact (hu i j).2 | linarith
    · rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
      apply le_of_mul_le_mul_left _ hs
      refine sumBound (fun i j => if G.Adj i j then X (some i) (some j) else 0)
        (fun i j => if G.Adj i j then M (some i) (some j) else 0)
        s ε _ R he.le (by unfold B; linarith [Nat.cast_nonneg (α := ℝ) x.budget]) hd rfl ?_ ?_
      · exact ((div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mp hedge).trans (by
          change (B + ε)*2 ≤ B*2 + 2*ε; linarith)
      intro i j
      split <;> first | exact (hu i j).2 | linarith
    intro i
    apply le_of_mul_le_mul_left _ hs
    rw [hvm,mul_one]
    have hrq : 1 + 2*(q:ℝ) ≤ R := by unfold R; nlinarith [sq_nonneg ((x.n:ℝ)*q)]
    apply le_trans (add_le_add_left (hcap i) _)
    change 1 + ε + _ ≤ 1 + R*ε
    linarith [mul_le_mul_of_nonneg_right hrq he.le]
  refine ⟨M,hfeas,?_,?_⟩
  · have hm : mass M ≤ x.n := by
      unfold mass
      rw [Fintype.sum_prod_type]
      simpa [variableMass] using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hfeas.2 i))
    have happrox : mass X ≤ s * mass M := by
      unfold mass
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by rw [hmd]; linarith
    have heq : R*ε*((x.n:ℝ)+1) = 1/2 := by unfold ε; field_simp
    have hgap : s * mass M ≤ mass M + 1/2 := by
      unfold s
      linarith [mul_le_mul_of_nonneg_left (hm.trans (le_add_of_nonneg_right zero_le_one))
        (mul_nonneg hr0.le he.le)]
    apply Real.sSup_le
    · rintro _ ⟨Y,hY,rfl⟩
      linarith [hobj Y hY]
    exact add_nonneg (Finset.sum_nonneg fun i _ => hfeas.1.2.2.2.1 i i) zero_le_one
  ext i
  rw [hbits]
  simp only [roundedSet,Finset.mem_filter,Finset.mem_univ,true_and]
  change s ≤ 2 * (variableMass X i + q * (2*ε)) ↔ _
  rw [← hvm]
  constructor
  · intro hz
    apply le_of_mul_le_mul_left _ hs
    linarith
  intro hz
  linarith [mul_le_mul_of_nonneg_left hz hs.le]
end
