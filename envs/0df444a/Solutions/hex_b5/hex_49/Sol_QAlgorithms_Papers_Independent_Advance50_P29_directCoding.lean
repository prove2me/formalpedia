-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Advance50.P29.directCoding
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T18:02:21.944053+00:00
-- url     : https://prove2.me/submissions/35d20404-3e21-4fb9-a62a-33c8abfaac3d

import Theorems.hex_37.hex_95.Thm_QAlgorithms_Papers_Independent_Advance50_P29_blockCoherentCapacity
import Definitions.hex_68.hex_41.Def_QAlgorithms_Papers_Independent_Advance50_P29
noncomputable section

open QAlgorithms
open QAlgorithms.Papers.Independent.Advance50.P29

open QAlgorithms MeasureTheory Filter

open QAlgorithms.Papers.Independent.Information100.P22
  (densityPurification coherentInformation singleUseInformation mixed)

open QAlgorithms.Papers.Independent.Information100.P27 (shannon)

open QAlgorithms.Papers.Independent.Dependency50.P48 (wordProbability)

open QAlgorithms.Papers.Independent.Bridge50.P43 (tensorDensity)

open scoped Matrix ComplexConjugate ComplexOrder Topology

attribute [local instance] Classical.propDecidable

variable {I J E L : Type} [Fintype I] [DecidableEq I]

variable [Fintype J] [DecidableEq J] [Fintype E] [DecidableEq E]

variable [Fintype L] [DecidableEq L]

open Matrix

namespace RecoveryChain

theorem allWords (A : L → Matrix J I ℂ) (n : ℕ) :
    piSuperop (fun _ : Fin n => krausApply A) =
    krausApply (fun w : Fin n → L => tensorKraus A w) := by
  have single (a b : I) (x y : J) :
      krausApply A (Matrix.single a b 1) x y = ∑ l, A l x a * star (A l y b) := by
    simp [krausApply,Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply,
      Matrix.single_apply,ite_and,mul_ite,ite_mul]
  funext X
  ext x y
  simp only [piSuperop,Matrix.of_apply,single]
  have e (a b : Fin n → I) :
      (∏ i, ∑ l, A l (x i) (a i) * star (A l (y i) (b i))) =
      ∑ w : Fin n → L, tensorKraus A w x a * star (tensorKraus A w y b) := by
    rw [Fintype.prod_sum (κ := fun _ : Fin n => L)
      (fun i l => A l (x i) (a i) * star (A l (y i) (b i)))]
    simp [Finset.prod_mul_distrib,tensorKraus]
  simp only [e,Finset.mul_sum,krausApply,Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply,
    Finset.sum_mul]
  simp_rw [show ∀ f : (Fin n → I) → (Fin n → L) → ℂ,
    (∑ a, ∑ w, f a w) = ∑ w, ∑ a, f a w from fun _ => Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

end RecoveryChain
open Matrix

namespace Block
namespace Exchange
attribute [local instance] Classical.decEq
variable {K F X : Type*} [Fintype K] [Fintype F] [Fintype X] [DecidableEq K] [DecidableEq F]

def g (z : ℂ) : ℝ := z.re * Real.logb 2 z.re

lemma spectral (M : Matrix K K ℂ) (h : M.IsHermitian) :
    vnEntropy M = -((M.charpoly.roots.map g).sum) := by
  let V : Matrix K K ℂ := h.eigenvectorUnitary
  have hv : Vᴴ * V = 1 := h.eigenvectorUnitary.property.1
  have hh (f : ℝ → ℝ) : cfc f M =
      V * diagonal (fun i => (f (h.eigenvalues i):ℂ)) * Vᴴ := by
    rw [h.cfc_eq,Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply]
    rfl
  rw [vnEntropy,hh,trace_mul_cycle,hv,Matrix.one_mul,trace_diagonal,Complex.re_sum,
    h.roots_charpoly_eq_eigenvalues]
  simp only [Multiset.map_map,Function.comp_def,g,RCLike.ofReal_eq_complex_ofReal,Complex.ofReal_re]
  rfl

lemma gram (M : Matrix K F ℂ) :
    vnEntropy (M * Mᴴ) = vnEntropy (Mᴴ * M) := by
  rw [spectral _ (isHermitian_mul_conjTranspose_self _),
    spectral _ (isHermitian_conjTranspose_mul_self _)]
  have h := charpoly_mul_comm' M Mᴴ
  have r := congrArg Polynomial.roots h
  rw [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
      (charpoly_monic _).ne_zero),Polynomial.roots_mul (mul_ne_zero
      (pow_ne_zero _ Polynomial.X_ne_zero) (charpoly_monic _).ne_zero)] at r
  have e := congrArg (fun a : Multiset ℂ => (a.map g).sum) r
  have hz : g 0 = 0 := by simp [g]
  have zeros (n : ℕ) : ((n • ({0} : Multiset ℂ)).map g).sum = 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul,Multiset.map_add,Multiset.sum_add,ih]; simp [hz]
  simpa [zeros] using e

end Exchange
end Block
namespace Direct
open scoped MatrixOrder Matrix.Norms.L2Operator
abbrev Mat (I : Type) := Matrix I I ℂ
lemma root (X : Mat I) (h : X.PosSemidef) :
    (cfc Real.sqrt X).PosSemidef ∧ cfc Real.sqrt X * cfc Real.sqrt X = X := by
  have he : CFC.sqrt X = cfc Real.sqrt X := by
    rw [CFC.sqrt_eq_real_sqrt X h.nonneg,cfcₙ_eq_cfc (hf0 := Real.sqrt_zero)]
  rw [← he]
  exact ⟨nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _),
    (CFC.sqrt_eq_iff _ _ h.nonneg (CFC.sqrt_nonneg _)).mp rfl⟩

end Direct
namespace Embed
def col (A : L → Matrix J I ℂ) (ρ : Matrix I I ℂ) : Matrix (I × J) L ℂ :=
  Matrix.of fun i a => (A a * cfc Real.sqrt ρ) i.2 i.1

lemma env (A : L → Matrix J I ℂ) (ρ : Matrix I I ℂ) :
    exchangeEntropy (krausApply A) ρ = vnEntropy ((col A ρ)ᴴ * col A ρ) := by
  rw [← Block.Exchange.gram]
  unfold exchangeEntropy
  congr 1
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [idTensorSuperop,krausApply,Matrix.of_apply,Matrix.sum_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply,pureDensity,densityPurification,col,star_sum,star_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intros
  simp only [← starRingEnd_apply]
  ring

lemma pair (A : L → Matrix J I ℂ) (ρ : Matrix I I ℂ) (hρ : ρ.PosSemidef) (a b : L) :
    ((col A ρ)ᴴ * col A ρ) a b = ((A a)ᴴ * A b * ρ).trace := by
  let S := cfc Real.sqrt ρ
  obtain ⟨hs,h2⟩ := Direct.root ρ hρ
  have e : ((col A ρ)ᴴ * col A ρ) a b = ((A a * S)ᴴ * (A b * S)).trace := by
    simp only [col,Matrix.mul_apply,conjTranspose_apply,Matrix.of_apply,Fintype.sum_prod_type,
      trace,Matrix.diag_apply,S]
  rw [e,conjTranspose_mul,← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc,
    show Sᴴ = S from hs.isHermitian.eq,show S * S = ρ from h2,Matrix.mul_assoc,trace_mul_comm]

end Embed

lemma pure_zero [Nonempty I] (A : L → Matrix J I ℂ) :
    ∃ ρ : Matrix I I ℂ, IsDensityMatrix ρ ∧ coherentInformation (krausApply A) ρ = 0 := by
  let i : I := Classical.choice inferInstance
  let X : Matrix I I ℂ := Matrix.single i i 1
  have hp : X.PosSemidef := by
    simpa [X] using (Matrix.posSemidef_conjTranspose_mul_self X)
  have ht : X.trace = 1 := by
    unfold X
    rw [← Matrix.one_mul (Matrix.single i i (1:ℂ)),Matrix.trace_mul_single]; simp
  refine ⟨X,⟨hp,ht⟩,?_⟩
  let W : Matrix J L ℂ := Matrix.of fun j l => A l j i
  have hw : krausApply A X = W * Wᴴ := by
    ext x y
    simp [X,W,krausApply,Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply,
      Matrix.single_apply,ite_and,mul_ite,ite_mul]
  have he : (Embed.col A X)ᴴ * Embed.col A X = Wᴴ * W := by
    ext a b
    rw [Embed.pair _ _ hp]
    unfold X
    rw [Matrix.trace_mul_single]
    simp [Matrix.mul_apply,W]
  change vnEntropy (krausApply A X) - exchangeEntropy _ _ = 0
  rw [hw,Embed.env,he,Block.Exchange.gram,sub_self]

lemma direct_of_block [Nonempty I] [Nonempty J] (N : Superop I J) (hN : IsChannel N)
    (hblock : ∀ (m : ℕ), 0 < m → ∀ ρ : Matrix (Fin m → I) (Fin m → I) ℂ,
      IsDensityMatrix ρ →
      coherentInformation (piSuperop (fun _ : Fin m => N)) ρ / (m:ℝ) ≤ limsupCodeCapacity N) :
    regularizedInformation N ≤ limsupCodeCapacity N := by
  obtain ⟨l,A,_,ha⟩ := hN
  have bounds (t : ℕ) : 0 ≤ blockCoherentMaximumRate N t ∧
      blockCoherentMaximumRate N t ≤ limsupCodeCapacity N := by
    let m := t+1
    let P := piSuperop (fun _ : Fin m => N)
    let S := {r : ℝ | ∃ ρ : Matrix (Fin m → I) (Fin m → I) ℂ,
      IsDensityMatrix ρ ∧ r = coherentInformation P ρ}
    have h0 : (0:ℝ) ∈ S := by
      have e : P = krausApply (fun w : Fin m → Fin l => tensorKraus A w) := by
        unfold P
        rw [show N = krausApply A from funext ha,RecoveryChain.allWords]
      obtain ⟨ρ,hρ,h⟩ := pure_zero (fun w : Fin m → Fin l => tensorKraus A w)
      exact ⟨ρ,hρ,by rw [e,h]⟩
    have hpos : 0 < (t:ℝ)+1 := by positivity
    have hb (r : ℝ) (hr : r ∈ S) : r ≤ limsupCodeCapacity N * (t+1:ℝ) := by
      obtain ⟨ρ,hρ,rfl⟩ := hr
      apply (div_le_iff₀ hpos).mp
      have h := hblock m (Nat.succ_pos t) ρ hρ
      simpa only [m,Nat.cast_add,Nat.cast_one] using h
    change 0 ≤ sSup S / (t+1:ℝ) ∧ sSup S / (t+1:ℝ) ≤ _
    exact ⟨div_nonneg (le_csSup ⟨_,hb⟩ h0) hpos.le,
      (div_le_iff₀ hpos).mpr (csSup_le ⟨0,h0⟩ hb)⟩
  exact limsup_le_of_le (isCoboundedUnder_le_of_eventually_le _ (x := (0:ℝ))
    (Eventually.of_forall fun t => (bounds t).1)) (Eventually.of_forall fun t => (bounds t).2)

theorem solution [Nonempty I] [Nonempty J] (N : Superop I J) (hN : IsChannel N) :
    regularizedInformation N ≤ limsupCodeCapacity N := by
  exact direct_of_block N hN (blockCoherentCapacity N hN)

end
