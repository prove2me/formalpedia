-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Support21.P18.common_unitary_construction
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T15:17:31.288054+00:00
-- url     : https://prove2.me/submissions/41dbb686-43a2-40b0-b597-f6efd786217a

import Definitions.hex_13.hex_19.Def_QAlgorithms_Papers_Independent_Support21_P18
noncomputable section

open QAlgorithms
open QAlgorithms.Papers.Independent.Support21.P18

open MeasureTheory Filter

open scoped ComplexConjugate Matrix ComplexOrder Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

attribute [local instance] Classical.decEq

namespace Anti
open Finset Matrix
abbrev Ket := EuclideanSpace ℂ (Fin 2)
variable {L : ℕ}
def orth (u v : Ket) : Prop :=
  ∀ p q : Bool, (∑ b : Bool, (if p then v else u) (bitIndex b) *
    conj ((if q then v else u) (bitIndex b))) = if p = q then 1 else 0

lemma basis (u : Ket) (hu : IsState u) : orth u (theta u) ∧ orth (theta u) u := by
  have h : u 0 * conj (u 0) + u 1 * conj (u 1) = 1 := by
    have m := EuclideanSpace.norm_sq_eq u
    rw [show ‖u‖ = 1 from hu,one_pow,Fin.sum_univ_two] at m
    rw [Complex.mul_conj,Complex.mul_conj,← Complex.ofReal_add,
        Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,← m,Complex.ofReal_one]
  constructor <;> intro p q <;> cases p <;> cases q <;>
    simp [theta,bitIndex] <;> first | (ring; done) | linear_combination h

def tile (u v : Ket) (S : Finset (Fin L)) (i : Fin L) := if i ∈ S then v else u
def word (u v : Ket) (S : Finset (Fin L)) (x : Qubits L) :=
  ∏ i, tile u v S i (bitIndex (x i))

def D (L j : ℕ) := powersetCard j (univ : Finset (Fin L))
def w (L j : ℕ) : ℂ := (Real.sqrt (Nat.choose L j : ℝ) : ℂ)⁻¹

lemma expand (u v : Ket) (j : ℕ) (x : Qubits L) :
    braceKet L j u v x = w L j * ∑ S ∈ D L j, word u v S x := by
  have hf : D L j = univ.filter (fun S : Finset (Fin L) => S.card = j) := by
    ext; simp [D]
  rw [hf,sum_filter]
  have h (S : Finset (Fin L)) (i : Fin L) : tile u v S i (bitIndex (x i)) = if i ∈ S then v (bitIndex (x i)) else u (bitIndex (x i)) := by unfold tile; split <;> rfl
  simp only [braceKet,word,w,h]

def d (N M : ℕ) : ℂ := ((N+M+1).choose M : ℂ)
def wt (N M : ℕ) (j : Fin (M+1)) : ℂ := ((N+M-j.val).choose N : ℂ) / d N M
lemma dpos (N M : ℕ) : d N M ≠ 0 := by
  unfold d
  exact_mod_cast (Nat.choose_pos (show M ≤ N+M+1 by omega)).ne'

lemma squares (N M : ℕ) (j : Fin (M+1)) :
    (notAmplitude N M j.val : ℂ) * conj (notAmplitude N M j.val : ℂ) = wt N M j := by
  rw [Complex.conj_ofReal,← sq,← Complex.ofReal_pow]
  unfold notAmplitude
  rw [mul_pow,mul_pow,← pow_mul,mul_comm j.val,pow_mul,neg_sq,one_pow,one_pow,
    one_mul,inv_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  simp [wt,d,div_eq_mul_inv]

lemma hockey (N M k : ℕ) (hk : N ≤ k) :
    (∑ j : Fin (M+1), ((N+M-j.val).choose k : ℂ)) = ((N+M+1).choose (k+1) : ℂ) := by
  have h : (∑ j : Fin (M+1), (N+M-j.val).choose k) = (N+M+1).choose (k+1) := by
    rw [← Nat.sum_Icc_choose]
    trans ∑ i ∈ Icc N (N+M), i.choose k
    · apply sum_bij (fun j _ => N+M-j.val)
      · intro j _; rw [mem_Icc]; omega
      · intro j _ i _ he; apply Fin.ext; omega
      · intro i hi
        rw [mem_Icc] at hi
        exact ⟨⟨N+M-i, by omega⟩,mem_univ _,by simp; omega⟩
      · intros; rfl
    · symm
      apply sum_subset (Icc_subset_Icc hk le_rfl)
      intro i hi h
      simp only [mem_Icc] at *
      exact Nat.choose_eq_zero_of_lt (by omega)
  exact_mod_cast h

lemma mass (N M : ℕ) : (∑ j, wt N M j) = 1 := by
  unfold wt
  rw [← Finset.sum_div,hockey N M N le_rfl]
  have eq : (N+M+1).choose (N+1) = (N+M+1).choose M :=
    Nat.choose_symm_of_eq_add (by omega)
  rw [eq]
  exact div_self (dpos N M)

end Anti
namespace Gate
open Anti Finset
variable {N M L : ℕ}
abbrev V (I : Type) := EuclideanSpace ℂ I
def s (L j : ℕ) : ℂ := (Real.sqrt (L.choose j:ℝ) : ℂ)
lemma sn {j : ℕ} (hj : j ≤ L) : s L j ≠ 0 := by
  have h : 0 < (L.choose j:ℝ) := by exact_mod_cast Nat.choose_pos hj
  unfold s
  exact_mod_cast (Real.sqrt_pos.2 h).ne'

lemma splitWord (S : Finset (Fin L)) (f g : Fin L → ℂ) :
    (∏ i, if i ∈ S then f i else g i) = (∏ i ∈ S, f i) * ∏ i ∈ univ \ S, g i := by
  rw [prod_ite]
  simp [Finset.sdiff_eq_filter]

lemma powAdd (L : ℕ) (u v : Ket) (z : ℂ) :
    physicalPower L (conj z • v + u) =
    ∑ j : Fin (L+1), (conj z ^ j.val * s L j.val) • braceKet L j.val u v := by
  ext x
  simp [physicalPower]
  rw [prod_add,sum_powerset,card_univ,Fintype.card_fin,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ => ?_
  rw [expand,← mul_assoc, mul_assoc _ (s L j.val) _,show s L j.val * w L j.val = 1 from mul_inv_cancel₀ (sn (Nat.le_of_lt_succ j.isLt)),mul_one,Finset.mul_sum]
  refine sum_congr rfl fun S hS => ?_
  have h := (mem_powersetCard.mp hS).2
  have ht (i : Fin L) : tile u v S i (bitIndex (x i)) = if i ∈ S then v (bitIndex (x i)) else u (bitIndex (x i)) := by unfold tile; split <;> rfl
  simp only [word,ht,splitWord,prod_mul_distrib,prod_const,h,mul_assoc]

lemma inn {I : Type} [Fintype I] (u v : V I) :
    inner ℂ u v = ∑ x, v x * conj (u x) := by
  simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct]

lemma innB (a u v : Ket) (j : ℕ) (hj : j ≤ L) :
    inner ℂ (physicalPower L a) (braceKet L j u v) =
    s L j * (inner ℂ a v ^ j * inner ℂ a u ^ (L-j)) := by
  rw [inn]
  simp only [expand,mul_assoc,← Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  have he (S : Finset (Fin L)) (hs : S ∈ D L j) :
      (∑ x, word u v S x * conj (physicalPower L a x)) =
      inner ℂ a v ^ j * inner ℂ a u ^ (L-j) := by
    simp only [physicalPower,word,map_prod,← prod_mul_distrib]
    rw [← Fintype.prod_sum (κ := fun _ : Fin L => Bool)
      (fun i b => tile u v S i (bitIndex b) * conj (a (bitIndex b)))]
    have hh (i : Fin L) : (∑ b, tile u v S i (bitIndex b) * conj (a (bitIndex b))) =
        if i ∈ S then inner ℂ a v else inner ℂ a u := by
      unfold tile
      split <;> simp [inn,bitIndex,Fin.sum_univ_two,add_comm]
    simp only [hh,splitWord,prod_const,card_sdiff_of_subset (subset_univ S),card_univ,
      Fintype.card_fin,(mem_powersetCard.mp hs).2]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,← mul_assoc]
  congr 1
  change (s L j)⁻¹ * _ = _
  rw [inv_mul_eq_iff_eq_mul₀ (sn hj)]
  simp [D,s,← Complex.ofReal_mul,Real.mul_self_sqrt]

lemma innT {I J : Type} [Fintype I] [Fintype J] (a u : V I) (b v : V J) :
    inner ℂ (tensorVec a b) (tensorVec u v) = inner ℂ a u * inner ℂ b v := by
  simp only [inn,tensorVec,Fintype.sum_prod_type,map_mul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
def A (N M : ℕ) : ℂ := s (N+M) N * (s (N+M+1) M)⁻¹

lemma amp (N M : ℕ) (j : Fin (M+1)) :
    (notAmplitude N M j.val:ℂ) * s (N+M) j.val * s M j.val =
    A N M * (-1) ^ j.val * (M.choose j.val:ℂ) := by
  have e : (N+M).choose j.val * (N+M-j.val).choose N = (N+M).choose N * M.choose j.val := by
    have h := Nat.choose_mul (n := N+M) (k := N+M-j.val) (s := N) (by omega)
    rwa [Nat.choose_symm (show j.val ≤ N+M by omega),Nat.add_sub_cancel_left,
      show N+M-j.val-N=M-j.val by omega,Nat.choose_symm (show j.val ≤ M by omega)] at h
  have g : s (N+M) j.val * s (N+M-j.val) N = s (N+M) N * s M j.val := by
    simp only [s,← Complex.ofReal_mul,← Real.sqrt_mul (Nat.cast_nonneg _),← Nat.cast_mul,e]
  have h : s M j.val * s M j.val = (M.choose j.val:ℂ) := by
    simp [s,← Complex.ofReal_mul,Real.mul_self_sqrt]
  simp only [notAmplitude,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_neg,
    Complex.ofReal_one,Complex.ofReal_inv]
  change (-1:ℂ)^j.val * s (N+M-j.val) N * (s (N+M+1) M)⁻¹ * s (N+M) j.val * s M j.val = _
  rw [← h,A]
  linear_combination (-1:ℂ)^j.val * (s (N+M+1) M)⁻¹ * s M j.val * g

def probe (N M : ℕ) (a b : Ket) := tensorVec (physicalPower (N+M) a) (physicalPower M b)
def det (a b v : Ket) := inner ℂ a v * inner ℂ b (theta v) - inner ℂ a (theta v) * inner ℂ b v

lemma against (N M : ℕ) (a b v : Ket) :
    inner ℂ (probe N M a b) (quantumOutput N M v) =
    A N M * inner ℂ a v ^ N * det a b v ^ M := by
  unfold probe quantumOutput det
  rw [inner_sum,sub_eq_add_neg,add_comm (inner ℂ a v * _),add_pow,← Fin.sum_univ_eq_sum_range,Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [inner_smul_right,innT,innB _ _ _ _ (by omega),innB _ _ _ _ (by omega),
    show N+M-j.val=N+(M-j.val) by omega,pow_add,neg_eq_neg_one_mul,mul_pow,mul_pow,mul_pow]
  linear_combination (inner ℂ a v ^ N * inner ℂ a v ^ (M-j.val) * inner ℂ a (theta v) ^ j.val *
    inner ℂ b v ^ j.val * inner ℂ b (theta v) ^ (M-j.val)) * amp N M j

open Polynomial
lemma extract (L : ℕ) (f : Fin (L+1) → ℂ) (p : Polynomial ℂ)
    (h : ∀ z : ℂ, (∑ j, f j * z ^ j.val) = p.eval z) (j : Fin (L+1)) :
    f j = p.coeff j.val := by
  have hh : ∑ j, C (f j) * X ^ j.val = p := by
    apply Polynomial.funext
    intro z
    simpa [Polynomial.eval_finsetSum] using h z
  rw [← hh,finsetSum_coeff]
  simp [Fin.val_inj]

lemma detEq (a b u v : Ket) (hu : IsState u) (hv : IsState v) : det a b v = det a b u := by
  have h (x : Ket) (hx : IsState x) : det a b x =
      (conj (a 1) * conj (b 0) - conj (a 0) * conj (b 1)) := by
    have e := (basis x hx).1 false false
    simp [bitIndex] at e
    simp [det,inn,Fin.sum_univ_two,theta]
    linear_combination (conj (a 1)*conj (b 0) - conj (a 0)*conj (b 1)) * e
  rw [h u hu,h v hv]

lemma special (u v : Ket) (hu : IsState u) (hv : IsState v) (z t : ℂ) :
    det (conj z • theta u + u) (conj t • u + theta u) v = 1 + (-z)*t := by
  rw [detEq _ _ u v hu hv]
  have hh : inner ℂ u u = 1 := by simp [inner_self_eq_norm_sq_to_K,show ‖u‖ = 1 from hu]
  have ht : inner ℂ (theta u) (theta u) = 1 := by
    rw [inn]
    simpa [Fin.sum_univ_two,bitIndex,add_comm] using (basis u hu).2 false false
  have hp : inner ℂ u (theta u) = 0 := by simp [inn,theta,Fin.sum_univ_two]; ring
  have hq : inner ℂ (theta u) u = 0 := by simp [inn,theta,Fin.sum_univ_two]; ring
  simp only [det,inner_add_left,inner_smul_left,hh,ht,hp,hq,starRingEnd_self_apply]
  simp [sub_eq_add_neg]

lemma rightSum (a : V (Qubits (N+M))) (b c : Ket) (t : ℂ) (Y : V (Qubits (N+M) × Qubits M)) :
    inner ℂ (tensorVec a (physicalPower M (conj t • c + b))) Y =
    ∑ j : Fin (M+1), (s M j.val * inner ℂ (tensorVec a (braceKet M j.val b c)) Y) * t ^ j.val := by
  rw [powAdd,show tensorVec a (∑ j : Fin (M+1), (conj t ^ j.val * s M j.val) • braceKet M j.val b c) =
    ∑ j : Fin (M+1), (conj t ^ j.val * s M j.val) • tensorVec a (braceKet M j.val b c) by
      ext; simp [tensorVec,Finset.mul_sum,mul_left_comm],sum_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_left]
  simp [s]
  ring

lemma leftSum {I : Type} [Fintype I] (a b : Ket) (c : V I) (z : ℂ) (Y : V (Qubits L × I)) :
    inner ℂ (tensorVec (physicalPower L (conj z • b + a)) c) Y =
    ∑ j : Fin (L+1), (s L j.val * inner ℂ (tensorVec (braceKet L j.val a b) c) Y) * z ^ j.val := by
  rw [powAdd,show tensorVec (∑ j : Fin (L+1), (conj z ^ j.val * s L j.val) • braceKet L j.val a b) c =
    ∑ j : Fin (L+1), (conj z ^ j.val * s L j.val) • tensorVec (braceKet L j.val a b) c by
      ext; simp [tensorVec,Finset.sum_mul,mul_assoc],sum_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_left]
  simp [s]
  ring

lemma unique (L : ℕ) (f g : Fin (L+1) → ℂ)
    (h : ∀ z : ℂ, (∑ j, f j * z ^ j.val) = ∑ j, g j * z ^ j.val) (j : Fin (L+1)) :
    f j = g j := by
  refine (extract L f (∑ i, C (g i) * X ^ i.val) ?_ j).trans ?_
  · intro z
    simp [Polynomial.eval_finsetSum,h z]
  · rw [finsetSum_coeff]
    simp [Fin.val_inj]

lemma half (N M : ℕ) (u v : Ket) (hu : IsState u) (hv : IsState v) (z : ℂ) (j : Fin (M+1)) :
    s M j.val * inner ℂ (tensorVec (physicalPower (N+M) (conj z • theta u + u))
      (braceKet M j.val (theta u) u)) (quantumOutput N M v) =
    A N M * inner ℂ (conj z • theta u + u) v ^ N * (-z)^j.val * (M.choose j.val : ℂ) := by
  let a := conj z • theta u + u
  apply unique M (fun i => s M i.val * inner ℂ (tensorVec (physicalPower (N+M) a)
    (braceKet M i.val (theta u) u)) (quantumOutput N M v))
    (fun i => A N M * inner ℂ a v ^ N * (-z)^i.val * (M.choose i.val : ℂ)) _ j
  intro t
  have h := against N M a (conj t • u + theta u) v
  rw [special u v hu hv z t,probe,rightSum,add_comm (1:ℂ),add_pow,← Fin.sum_univ_eq_sum_range,Finset.mul_sum] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [one_pow,mul_pow]
  ring

lemma diagonal (N M : ℕ) (u v : Ket) (hu : IsState u) (hv : IsState v) (j : Fin (M+1)) :
    inner ℂ (tensorVec (braceKet (N+M) j.val u (theta u))
      (braceKet M j.val (theta u) u)) (quantumOutput N M v) =
    (notAmplitude N M j.val:ℂ) * inner ℂ u v ^ N := by
  let k : Fin (N+M+1) := ⟨j.val,by omega⟩
  let b := braceKet M j.val (theta u) u
  let Y := quantumOutput N M v
  let f := fun i : Fin (N+M+1) => s M j.val *
    (s (N+M) i.val * inner ℂ (tensorVec (braceKet (N+M) i.val u (theta u)) b) Y)
  let p := C (A N M * (-1)^j.val * (M.choose j.val : ℂ)) *
    (X * C (inner ℂ (theta u) v) + C (inner ℂ u v)) ^ N
  have h (z : ℂ) : (∑ i, f i * z ^ i.val) = (p * X ^ j.val).eval z := by
    have e := half N M u v hu hv z j
    rw [leftSum,Finset.mul_sum,inner_add_left,inner_smul_left] at e
    simp only [starRingEnd_self_apply] at e
    unfold f b Y
    simp only [mul_assoc]
    simp only [mul_assoc] at e
    rw [e]
    simp only [p,eval_mul,eval_C,eval_pow,eval_X,eval_add]
    rw [neg_eq_neg_one_mul z,mul_pow]
    ring
  have he := extract (N+M) f (p * X ^ j.val) h k
  have hc : (p * X ^ j.val).coeff k.val = p.eval 0 := by
    simpa only [k,zero_add,coeff_zero_eq_eval_zero] using coeff_mul_X_pow p j.val 0
  rw [hc] at he
  simp only [f,b,Y,k,p,eval_mul,eval_C,eval_pow,eval_X,eval_add,zero_mul,zero_add,← amp N M j] at he
  apply mul_left_cancel₀ (sn (L := M) (j := j.val) (by omega))
  apply mul_left_cancel₀ (sn (L := N+M) (j := j.val) (by omega))
  linear_combination he

lemma gram (N M : ℕ) (u v : Ket) (hu : IsState u) (hv : IsState v) :
    inner ℂ (quantumOutput N M u) (quantumOutput N M v) = inner ℂ u v ^ N := by
  conv_lhs => lhs; unfold quantumOutput
  rw [sum_inner]
  calc
    _ = ∑ j, wt N M j * inner ℂ u v ^ N := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_left,diagonal N M u v hu hv j,← squares]
      ring
    _ = _ := by rw [← Finset.sum_mul,mass,one_mul]

lemma extendGram {I J : Type} [Fintype I] (f g : J → V I)
    (h : ∀ i j, inner ℂ (g i) (g j) = inner ℂ (f i) (f j)) :
    ∃ L : V I →ₗᵢ[ℂ] V I, ∀ j, L (f j) = g j := by
  let F := Finsupp.linearCombination ℂ f
  let G := Finsupp.linearCombination ℂ g
  have e (a b : J →₀ ℂ) : inner ℂ (G a) (G b) = inner ℂ (F a) (F b) := by
    simp only [G,F,Finsupp.linearCombination_apply,Finsupp.sum,sum_inner,inner_sum,
      inner_smul_left,inner_smul_right,h]
  have hr : F.rangeRestrict.range = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨v,a,rfl⟩
    exact ⟨a,rfl⟩
  obtain ⟨R,hR⟩ := LinearMap.exists_rightInverse_of_surjective F.rangeRestrict hr
  have inv (x : F.range) : F (R x) = x.val :=
    congrArg Subtype.val (DFunLike.congr_fun hR x)
  have iso (x y : F.range) : inner ℂ ((G.comp R) x) ((G.comp R) y) = inner ℂ x y := by
    rw [LinearMap.comp_apply,LinearMap.comp_apply,e,inv,inv]
    rfl
  let L : F.range →ₗᵢ[ℂ] V I := ⟨G.comp R, by
    intro x
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ),← inner_self_eq_norm_sq (𝕜 := ℂ),iso]⟩
  refine ⟨L.extend,fun j => ?_⟩
  let a : J →₀ ℂ := Finsupp.single j 1
  have ha : F a = f j := by simp [F,a]
  have hb : G a = g j := by simp [G,a]
  let x : F.range := F.rangeRestrict a
  have hx : x.val = f j := ha
  rw [← hx,LinearIsometry.extend_apply,← hb]
  change G (R x) = G a
  rw [← sub_eq_zero,← map_sub,← inner_self_eq_zero (𝕜 := ℂ),e,map_sub,inv,hx,ha,sub_self,inner_zero_left]

lemma toUnitary {I : Type} [Fintype I] [DecidableEq I] (L : V I →ₗᵢ[ℂ] V I) :
    ∃ U : Matrix.unitaryGroup I ℂ, ∀ x, act U.val x = L x := by
  let A : Matrix I I ℂ := Matrix.of fun i j => L (ket j) i
  have hu : A ∈ Matrix.unitaryGroup I ℂ := by
    rw [Matrix.mem_unitaryGroup_iff',Matrix.star_eq_conjTranspose]
    ext i j
    have e := L.inner_map_map (ket i) (ket j)
    rw [inn,inn] at e
    simpa [Matrix.mul_apply,A,mul_comm,ket,Pi.single_apply,Matrix.one_apply,eq_comm] using e
  refine ⟨⟨A,hu⟩,fun x => ?_⟩
  have ex : ∑ i, x i • ket i = x := by ext; simp [ket,Pi.single_apply]
  conv_rhs => rw [← ex,map_sum]
  ext i
  simp [act,A,Matrix.mulVec,dotProduct,mul_comm]

lemma input (N M : ℕ) (u v : Ket) (X : V (Qubits M × Qubits M)) (hx : IsState X) :
    inner ℂ (gateInput N M u X) (gateInput N M v X) = inner ℂ u v ^ N := by
  let e := (Equiv.prodCongr (qubitsAppendEquiv N M) (Equiv.refl (Qubits M))).trans
    (Equiv.prodAssoc _ _ _)
  have h : inner ℂ (physicalPower N u) (physicalPower N v) = inner ℂ u v ^ N := by
    rw [inn]
    simp only [physicalPower,map_prod,← prod_mul_distrib]
    rw [← Fintype.prod_sum (κ := fun _ : Fin N => Bool)
      (fun _ b => v (bitIndex b) * conj (u (bitIndex b)))]
    rw [inn]
    simp [bitIndex,Fin.sum_univ_two,add_comm]
  have g : inner ℂ X X = 1 := by simp [show ‖X‖ = 1 from hx]
  rw [← mul_one (inner ℂ u v ^ N),← h,← g,← innT,inn,inn,← e.sum_comp]
  rfl
end Gate

theorem solution (N M : ℕ) (hN : 1 ≤ N) (hM : 1 ≤ M) :
    (∀ psi phi : EuclideanSpace ℂ (Fin 2), IsState psi → IsState phi →
      inner ℂ (quantumOutput N M psi) (quantumOutput N M phi) =
        inner ℂ psi phi ^ N) ∧
    ∃ X : EuclideanSpace ℂ (Qubits M × Qubits M), IsState X ∧
      ∃ U : Matrix.unitaryGroup (Qubits (N + M) × Qubits M) ℂ,
        ∀ psi : EuclideanSpace ℂ (Fin 2), IsState psi →
          act U.val (gateInput N M psi X) = quantumOutput N M psi := by
  refine ⟨Gate.gram N M,?_⟩
  let X : Gate.V (Qubits M × Qubits M) := ket (fun _ => false,fun _ => false)
  have hx : IsState X := by simp [IsState,X,ket]
  let f := fun u : {u : Anti.Ket // IsState u} => gateInput N M u.val X
  let g := fun u : {u : Anti.Ket // IsState u} => quantumOutput N M u.val
  have he (u v : {u : Anti.Ket // IsState u}) : inner ℂ (g u) (g v) = inner ℂ (f u) (f v) :=
    (Gate.gram N M u.val v.val u.property v.property).trans (Gate.input N M u.val v.val X hx).symm
  obtain ⟨L,hL⟩ := Gate.extendGram f g he
  obtain ⟨U,hU⟩ := Gate.toUnitary L
  exact ⟨X,hx,U,fun u hu => (hU _).trans (hL ⟨u,hu⟩)⟩

end
