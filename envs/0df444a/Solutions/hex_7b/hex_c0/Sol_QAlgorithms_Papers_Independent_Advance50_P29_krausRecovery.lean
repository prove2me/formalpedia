-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Advance50.P29.krausRecovery
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T17:29:57.038515+00:00
-- url     : https://prove2.me/submissions/942a84a7-b8d5-4e25-a5ff-732fcdfffff9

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
namespace FidelitySum
def lift (A : Matrix I I ℂ) : Matrix (I × I) (I × I) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then A p.2 q.2 else 0

lemma applyLift (A : L → Matrix I I ℂ) (X : Matrix (I × I) (I × I) ℂ) :
    idTensorSuperop (R := I) (krausApply A) X =
    ∑ l, lift (A l) * X * (lift (A l))ᴴ := by
  ext ⟨i,j⟩ ⟨k,m⟩
  simp only [idTensorSuperop,krausApply,Matrix.of_apply,Matrix.sum_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply,lift]
  apply Finset.sum_congr rfl
  intro l _
  simp [Fintype.sum_prod_type,ite_mul,mul_ite,apply_ite]

lemma pos (v : EuclideanSpace ℂ (I × I)) (A : Matrix I I ℂ) :
    0 ≤ (pureDensity v * (lift A * pureDensity v * (lift A)ᴴ)).trace.re := by
  let M : Matrix (I × I) Unit ℂ := Matrix.of (fun i _ => v i)
  have e : pureDensity v = M * Mᴴ := by
    ext i j
    simp [M,pureDensity,mul_apply]
  rw [e,Matrix.mul_assoc M Mᴴ,trace_mul_comm M]
  have h := (posSemidef_self_mul_conjTranspose (Mᴴ * lift A * M)).trace_nonneg
  simp only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc] at h ⊢
  exact (Complex.nonneg_iff.mp h).1
end FidelitySum
open Matrix Finset
namespace SpectralWords
abbrev Mat (X : Type) := Matrix X X ℂ
variable {Y : Mat I}
end SpectralWords
open SpectralWords
namespace Reduced
open Matrix
set_option maxHeartbeats 1000000
lemma posTrace {A B : Mat I} (a : A.PosSemidef) (b : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  let U : Mat I := a.isHermitian.eigenvectorUnitary
  let d := a.isHermitian.eigenvalues
  have eq : A = U * diagonal (fun i => (d i:ℂ)) * Uᴴ := by
    refine a.isHermitian.spectral_theorem.trans ?_
    rw [Unitary.conjStarAlgAut_apply]
    rfl
  rw [eq, Matrix.mul_assoc _ Uᴴ B, trace_mul_cycle, Matrix.mul_assoc Uᴴ,
    ← Matrix.mul_assoc Uᴴ B]
  have p := b.conjTranspose_mul_mul_same U
  rw [Matrix.trace,Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  rw [diag_apply,mul_diagonal]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  exact mul_nonneg (Complex.nonneg_iff.mp (show 0 ≤ (Uᴴ * B * U) i i from p.diag_nonneg)).1 (a.eigenvalues_nonneg i)

lemma window {S : Mat I} (h : S.IsHermitian) (a b : ℝ) (hb : 0 ≤ b) :
    let P := cfc (fun x : ℝ => if a ≤ x ∧ x ≤ b then 1 else 0) S
    Pᴴ = P ∧ P * P = P ∧ ((b:ℂ) • (1:Mat I) - P * S * P).PosSemidef := by
  let U : Mat I := h.eigenvectorUnitary
  let d := h.eigenvalues
  let e := fun i => if a ≤ d i ∧ d i ≤ b then (1:ℂ) else 0
  have hu : Uᴴ * U = 1 := h.eigenvectorUnitary.property.1
  have hu' : U * Uᴴ = 1 := h.eigenvectorUnitary.property.2
  have hs : S = U * diagonal (fun i => (d i:ℂ)) * Uᴴ := by
    refine h.spectral_theorem.trans ?_
    rw [Unitary.conjStarAlgAut_apply]
    rfl
  have hp : cfc (fun x : ℝ => if a ≤ x ∧ x ≤ b then 1 else 0) S =
      U * diagonal e * Uᴴ := by
    rw [h.cfc_eq,Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply]
    simp only [Function.comp_def,apply_ite,Complex.ofReal_one,Complex.ofReal_zero,RCLike.ofReal_eq_complex_ofReal]
    rfl
  have mul (x y : I → ℂ) :
      U * diagonal x * Uᴴ * (U * diagonal y * Uᴴ) =
      U * diagonal (fun i => x i * y i) * Uᴴ := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ Uᴴ,hu,Matrix.mul_one,
      Matrix.mul_assoc U,diagonal_mul_diagonal]
  dsimp only
  rw [hp]
  refine ⟨?_,?_,?_⟩
  · rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul,
      ← Matrix.mul_assoc]
    have he : (diagonal e)ᴴ = diagonal e := by
      ext i j
      by_cases hij : i = j
      · subst j; simp [e,apply_ite]
      · simp [conjTranspose_apply,diagonal_apply,hij,Ne.symm hij]
    rw [he]
  · rw [mul,show (fun i => e i * e i) = e by funext i; unfold e; split <;> simp]
  · rw [hs,mul,mul]
    have hd : (diagonal (fun i : I => (b:ℂ)) -
        diagonal (fun i => e i * (d i:ℂ) * e i)).PosSemidef := by
      rw [diagonal_sub]
      apply PosSemidef.diagonal
      intro i
      change 0 ≤ (b:ℂ) - e i * (d i:ℂ) * e i
      unfold e
      split
      · rename_i hi
        simpa [Complex.ofReal_sub] using Complex.zero_le_real.mpr (sub_nonneg.mpr hi.2)
      · simpa using Complex.zero_le_real.mpr hb
    have hh := hd.mul_mul_conjTranspose_same U
    have eq : diagonal (fun _ : I => (b:ℂ)) = (b:ℂ) • (1 : Mat I) := by
      ext i j
      simp [diagonal_apply,Matrix.one_apply,mul_ite]
    rw [eq,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hu'] at hh
    exact hh

end Reduced

namespace RecoveryChain
open FidelitySum
variable {K : Type} [Fintype K]
lemma chan (A : K → Matrix J I ℂ) (hA : IsKrausFamily A) : IsChannel (krausApply A) := by
  let e := Fintype.equivFin K
  refine ⟨_,fun i => A (e.symm i),?_,?_⟩
  · exact (e.symm.sum_comp (fun i => (A i)ᴴ * A i)).trans hA
  · intro X
    exact (e.symm.sum_comp (fun i => A i * X * (A i)ᴴ)).symm

lemma hasDec [Nonempty I] (J : Type) [DecidableEq J] [Fintype J] :
    ∃ D : Superop J I, IsChannel D := by
  obtain ⟨i⟩ := ‹Nonempty I›
  let A := fun j : J => (Matrix.single i j (1:ℂ) : Matrix I J ℂ)
  refine ⟨_,chan A ?_⟩
  simp only [IsKrausFamily,A,conjTranspose_single,star_one,single_mul_single_same,one_mul,
    sum_single_eq_diagonal,diagonal_one]

lemma comp (A : L → Matrix J I ℂ) (D : K → Matrix I J ℂ) :
    krausApply D ∘ krausApply A = krausApply (fun u : L × K => D u.2 * A u.1) := by
  funext X
  simp only [Function.comp_apply,krausApply,Matrix.mul_sum,Matrix.sum_mul,
    Fintype.sum_prod_type,conjTranspose_mul,Matrix.mul_assoc]
  rw [Finset.sum_comm]

lemma traceDec (D : K → Matrix I J ℂ) (hD : IsKrausFamily D) (X : Mat J) :
    (krausApply D X).trace = X.trace := by
  rw [krausApply,trace_sum]
  simp only [trace_mul_cycle (D _) X]
  rw [← trace_sum,← Matrix.sum_mul,show ∑ i, (D i)ᴴ * D i = 1 from hD,Matrix.one_mul]

lemma boundMatrix (X : Mat I) (h : X.IsHermitian) :
    ∃ r : ℝ, ((r:ℂ) • (1:Mat I) - X).PosSemidef := by
  let U : Mat I := h.eigenvectorUnitary
  let d := h.eigenvalues
  let r := ∑ i, |d i|
  have hu : U * Uᴴ = 1 := h.eigenvectorUnitary.property.2
  have hs : X = U * diagonal (fun i => (d i:ℂ)) * Uᴴ := by
    refine h.spectral_theorem.trans ?_
    rw [Unitary.conjStarAlgAut_apply]; rfl
  have hd : (diagonal (fun _ : I => (r:ℂ)) - diagonal (fun i => (d i:ℂ))).PosSemidef := by
    rw [diagonal_sub]
    apply PosSemidef.diagonal
    intro i
    have hle : d i ≤ r := (le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |d j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i))
    exact (show 0 ≤ (r:ℂ) - (d i:ℂ) by rw [← Complex.ofReal_sub]; exact Complex.zero_le_real.mpr (sub_nonneg.mpr hle))
  have ht := hd.mul_mul_conjTranspose_same U
  have he : diagonal (fun _ : I => (r:ℂ)) = (r:ℂ) • (1:Mat I) := by
    ext i j; simp [diagonal_apply,Matrix.one_apply,mul_ite]
  rw [he,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hu,← hs] at ht
  exact ⟨r,ht⟩

def vals (N : Superop I J) (rho : Mat I) :=
  {f | ∃ D : Superop J I, IsChannel D ∧ f = stateEntanglementFidelity (D ∘ N) rho}

lemma bounded (A : L → Matrix J I ℂ) (rho : Mat I) :
    BddAbove (vals (krausApply A) rho) := by
  let v := densityPurification rho
  let X := pureDensity v
  let M : Matrix (I × I) Unit ℂ := Matrix.of (fun i _ => v i)
  have e : X = M * Mᴴ := by ext i j; simp [X,pureDensity,M,Matrix.mul_apply]
  have hx : X.PosSemidef := e.symm ▸ posSemidef_self_mul_conjTranspose M
  obtain ⟨r,hr⟩ := boundMatrix X hx.isHermitian
  refine ⟨r * (idTensorSuperop (R := I) (krausApply A) X).trace.re,?_⟩
  rintro _ ⟨D,⟨n,E,hE,h⟩,rfl⟩
  have he : D = krausApply E := funext h
  subst D
  let Y := idTensorSuperop (R := I) (krausApply E ∘ krausApply A) X
  have hy : Y.PosSemidef := by
    unfold Y
    rw [comp,applyLift]
    exact posSemidef_sum _ fun i _ => hx.mul_mul_conjTranspose_same _
  have ht : Y.trace = (idTensorSuperop (R := I) (krausApply A) X).trace := by
    simp only [Y,Matrix.trace,Fintype.sum_prod_type,diag_apply,idTensorSuperop,
      Matrix.of_apply,Function.comp_apply]
    exact Finset.sum_congr rfl fun i _ => traceDec E hE _
  have z := Reduced.posTrace hr hy
  rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,trace_sub,trace_smul,smul_eq_mul,ht,
    Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at z
  exact sub_nonneg.mp z


def score (rho : Mat I) (A : Mat I) :=
  let X := pureDensity (densityPurification rho)
  (X * (lift A * X * (lift A)ᴴ)).trace.re

lemma eval (rho : Mat I) (A : L → Matrix J I ℂ) (D : K → Matrix I J ℂ) :
    stateEntanglementFidelity (krausApply D ∘ krausApply A) rho =
    ∑ i, ∑ j, score rho (D j * A i) := by
  simp only [comp,stateEntanglementFidelity,applyLift,Matrix.mul_sum,trace_sum,
    Complex.re_sum,Fintype.sum_prod_type,score]


end RecoveryChain
open RecoveryChain
namespace Direct
open Matrix 
set_option maxHeartbeats 1200000
open scoped MatrixOrder
lemma root (X : Mat I) (h : X.PosSemidef) :
    (cfc Real.sqrt X).PosSemidef ∧ cfc Real.sqrt X * cfc Real.sqrt X = X := by
  have he : CFC.sqrt X = cfc Real.sqrt X := by
    rw [CFC.sqrt_eq_real_sqrt X h.nonneg,cfcₙ_eq_cfc (hf0 := Real.sqrt_zero)]
  rw [← he]
  exact ⟨nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _),
    (CFC.sqrt_eq_iff _ _ h.nonneg (CFC.sqrt_nonneg _)).mp rfl⟩

lemma diagProd (U : Mat I) (hu : Uᴴ * U = 1) (f g : I → ℂ) :
    U * diagonal f * Uᴴ * (U * diagonal g * Uᴴ) =
      U * diagonal (fun i => f i * g i) * Uᴴ := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ Uᴴ,hu,Matrix.mul_one,
      Matrix.mul_assoc U,diagonal_mul_diagonal]

lemma absolute (D : Mat I) (h : D.IsHermitian) :
    ∃ Z : Mat I, Z.trace.re = traceNorm D ∧ (Z-D).PosSemidef ∧ (Z+D).PosSemidef := by
  let U : Mat I := h.eigenvectorUnitary
  let d := h.eigenvalues
  let Z := U * diagonal (fun i => ((|d i|:ℝ):ℂ)) * Uᴴ
  have hu : Uᴴ * U = 1 := h.eigenvectorUnitary.property.1
  have hd : D = U * diagonal (fun i => (d i:ℂ)) * Uᴴ := by
    refine h.spectral_theorem.trans ?_
    rw [Unitary.conjStarAlgAut_apply]; rfl
  have hz : Z.PosSemidef := (PosSemidef.diagonal (fun i => Complex.zero_le_real.mpr
    (abs_nonneg (d i)))).mul_mul_conjTranspose_same U
  have he : Z * Z = Dᴴ * D := by
    unfold Z
    rw [h.eq,hd,diagProd U hu,diagProd U hu]
    simp only [← Complex.ofReal_mul,abs_mul_abs_self]
  refine ⟨Z,?_,?_,?_⟩
  · have hr := CFC.sqrt_unique he hz.nonneg
    rw [CFC.sqrt_eq_real_sqrt _ (posSemidef_conjTranspose_mul_self D).nonneg,
      cfcₙ_eq_cfc (hf0 := Real.sqrt_zero)] at hr
    rw [traceNorm,hr]
  · unfold Z
    rw [hd,← Matrix.sub_mul,← Matrix.mul_sub,diagonal_sub]
    apply PosSemidef.mul_mul_conjTranspose_same
    apply PosSemidef.diagonal
    intro i
    exact (show 0 ≤ ((|d i|:ℝ):ℂ) - (d i:ℂ) by
      rw [← Complex.ofReal_sub]; exact Complex.zero_le_real.mpr (sub_nonneg.mpr (le_abs_self _)))
  · unfold Z
    rw [hd,← Matrix.add_mul,← Matrix.mul_add,diagonal_add]
    apply PosSemidef.mul_mul_conjTranspose_same
    apply PosSemidef.diagonal
    intro i
    exact (show 0 ≤ ((|d i|:ℝ):ℂ) + (d i:ℂ) by
      rw [← Complex.ofReal_add]; exact Complex.zero_le_real.mpr (by linarith [neg_le_abs (d i)]))

lemma frob (X : Mat I) : (frobeniusSq X:ℂ) = (Xᴴ * X).trace := by
  simp only [frobeniusSq,Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self,Matrix.trace,
    Matrix.diag_apply,Matrix.mul_apply,conjTranspose_apply,← starRingEnd_apply]
  rw [Finset.sum_comm]

lemma ps (A B D : Mat I) (ha : A.PosSemidef) (hb : B.PosSemidef)
    (r : ℝ) (hr : 0 ≤ r) (he : D = (r:ℂ) • (A*A - B*B)) :
    r * frobeniusSq (A-B) ≤ traceNorm D := by
  have h := ha.isHermitian.sub hb.isHermitian
  have hd : D.IsHermitian := by
    rw [he]
    unfold Matrix.IsHermitian
    simp [conjTranspose_smul,ha.isHermitian.eq,hb.isHermitian.eq]
  obtain ⟨Z,hz,hm,hp⟩ := absolute D hd
  let U : Mat I := h.eigenvectorUnitary
  let t := h.eigenvalues
  let T := diagonal (fun i => (t i:ℂ))
  let f := fun X : Mat I => Uᴴ * X * U
  have hu : Uᴴ * U = 1 := h.eigenvectorUnitary.property.1
  have hv : U * Uᴴ = 1 := h.eigenvectorUnitary.property.2
  have mul (X Y) : f (X*Y) = f X * f Y := by
    unfold f
    rw [← Matrix.mul_assoc _ (Uᴴ * Y) U,← Matrix.mul_assoc _ Uᴴ Y,
      Matrix.mul_assoc _ U Uᴴ,hv,Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  have tr (X) : (f X).trace = X.trace := by
    unfold f
    rw [trace_mul_cycle,hv,Matrix.one_mul]
  have lin (X Y) : f (X-Y) = f X - f Y := by simp [f,Matrix.mul_sub,Matrix.sub_mul]
  have eq : f (A-B) = T := by
    have hs : A-B = U*T*Uᴴ := by
      refine h.spectral_theorem.trans ?_
      rw [Unitary.conjStarAlgAut_apply]; rfl
    unfold f
    rw [hs,← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.one_mul,Matrix.mul_assoc,hu,Matrix.mul_one]
  have hd' : f D = (r:ℂ) • (f A * T + T * f B) := by
    rw [he,show f ((r:ℂ) • (A*A - B*B)) = (r:ℂ) • f (A*A - B*B) by
      simp only [f,Matrix.mul_smul,Matrix.smul_mul],lin,mul,mul,← eq,lin,
      Matrix.mul_sub,Matrix.sub_mul,sub_add_sub_cancel]
  have ht : frobeniusSq (A-B) = (T*T).trace.re := by
    rw [← Complex.ofReal_re (frobeniusSq _),frob,h.eq,← tr,mul,eq]
  rw [ht,← hz,← tr Z,Matrix.trace,Matrix.trace,Complex.re_sum,Complex.re_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have pos (X : Mat I) (hx : X.PosSemidef) : 0 ≤ (f X i i).re :=
    (Complex.nonneg_iff.mp (show 0 ≤ f X i i from (hx.conjTranspose_mul_mul_same U).diag_nonneg)).1
  have u := pos _ hm
  have v := pos _ hp
  rw [lin,Matrix.sub_apply,Complex.sub_re] at u
  rw [show f (Z+D) = f Z + f D by simp [f,Matrix.mul_add,Matrix.add_mul],
    Matrix.add_apply,Complex.add_re] at v
  have z := congrArg (fun X : Mat I => (X i i).re) eq
  rw [lin] at z
  simp only [Matrix.sub_apply,Complex.sub_re,T,diagonal_apply_eq,Complex.ofReal_re] at z
  have dd : (f D i i).re = r * ((f A i i).re * t i + t i * (f B i i).re) := by
    rw [hd']
    simp [T,Matrix.smul_apply,Matrix.mul_diagonal,Matrix.diagonal_mul]
  rw [dd] at u v
  simp only [diag_apply,T,diagonal_mul_diagonal,diagonal_apply_eq,← Complex.ofReal_mul,Complex.ofReal_re]
  rcases le_total 0 (t i) with hi|hi
  · nlinarith [mul_nonneg (mul_nonneg hr hi) (pos _ hb),congrArg (fun x => r * t i * x) z]
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hr (pos _ ha)) hi,congrArg (fun x => r * t i * x) z]

lemma polar (W : Matrix J I ℂ) :
    ∃ D : Matrix I J ℂ, (D*W).PosSemidef ∧ (D*W)*(D*W) = Wᴴ*W ∧
      (Dᴴ*D)*(Dᴴ*D) = Dᴴ*D := by
  have p := posSemidef_conjTranspose_mul_self W
  let h := p.isHermitian
  let U : Mat I := h.eigenvectorUnitary
  let d := h.eigenvalues
  let s := fun i => Real.sqrt (d i)
  let g := fun i => ((s i:ℂ)⁻¹)
  let R := U * diagonal g * Uᴴ
  have hu : Uᴴ * U = 1 := h.eigenvectorUnitary.property.1
  have hd : Wᴴ*W = U * diagonal (fun i => (d i:ℂ)) * Uᴴ := by
    refine h.spectral_theorem.trans ?_
    rw [Unitary.conjStarAlgAut_apply]; rfl
  have hs (i : I) : (s i:ℂ) * (s i:ℂ) = (d i:ℂ) := by
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (p.eigenvalues_nonneg i)]
  have hr : Rᴴ = R := by
    have hg : (diagonal g)ᴴ = diagonal g := by
      ext i j
      by_cases e : i = j
      · subst j; simp [g]
      · simp [conjTranspose_apply,diagonal_apply,e,Ne.symm e]
    unfold R
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,hg,Matrix.mul_assoc]
  let D := R * Wᴴ
  have e : D*W = U * diagonal (fun i => (s i:ℂ)) * Uᴴ := by
    unfold D R
    rw [Matrix.mul_assoc _ Wᴴ,hd,diagProd U hu]
    have eg : (fun i => g i * (d i:ℂ)) = fun i => (s i:ℂ) := by
      funext i
      rw [← hs i]
      unfold g
      by_cases z : (s i:ℂ) = 0
      · simp [z]
      rw [← mul_assoc,inv_mul_cancel₀ z,one_mul]
    rw [eg]
  refine ⟨D,?_,?_,?_⟩
  · rw [e]
    exact (PosSemidef.diagonal (fun i => Complex.zero_le_real.mpr (Real.sqrt_nonneg (d i)))).mul_mul_conjTranspose_same _
  · rw [e,diagProd U hu,hd,funext hs]
  · have q : R*R * (Wᴴ*W) * (R*R) = R*R := by
      unfold R
      rw [hd,diagProd U hu,diagProd U hu,diagProd U hu]
      have eg : (fun i => g i * g i * (d i:ℂ) * (g i * g i)) = fun i => g i * g i := by
        funext i
        rw [← hs i]
        unfold g
        by_cases z : (s i:ℂ) = 0
        · simp [z]
        field_simp
      rw [eg]
    have ed : Dᴴ*D = W*(R*R)*Wᴴ := by
      unfold D
      rw [conjTranspose_mul,conjTranspose_conjTranspose,hr]
      simp only [Matrix.mul_assoc]
    rw [ed]
    calc
      _ = W * (R*R * (Wᴴ*W) * (R*R)) * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [q]

lemma sc (ρ : Mat I) (hp : ρ.PosSemidef) (B : Mat I) :
    RecoveryChain.score ρ B = Complex.normSq (B * ρ).trace := by
  let S := cfc Real.sqrt ρ
  let M : Matrix (I × I) Unit ℂ := Matrix.of (fun i _ => S i.2 i.1)
  let F := FidelitySum.lift B
  obtain ⟨hs,h2⟩ := root ρ hp
  have e : pureDensity (densityPurification ρ) = M * Mᴴ := by
    ext i j
    simp [M,pureDensity,densityPurification,S,Matrix.mul_apply]
  have hm (i j : I) : (F*M) (i,j) () = (B*S) j i := by
    simp [M,F,FidelitySum.lift,Matrix.mul_apply,Fintype.sum_prod_type,ite_mul]
  have ht : (Mᴴ * F * M) () () = (B*ρ).trace := by
    have he : S * Sᴴ = ρ := by rw [hs.isHermitian.eq]; exact h2
    rw [Matrix.mul_assoc,Matrix.mul_apply,← he,← Matrix.mul_assoc,trace_mul_comm,
      Matrix.trace,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [diag_apply,Matrix.mul_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [hm]; rfl
  unfold RecoveryChain.score
  dsimp only
  rw [e]
  change ((M * Mᴴ) * (F * (M * Mᴴ) * Fᴴ)).trace.re = _
  have hex : ((M * Mᴴ) * (F * (M * Mᴴ) * Fᴴ)).trace =
      ((Mᴴ*F*M)*(Mᴴ*F*M)ᴴ).trace := by
    rw [Matrix.mul_assoc M Mᴴ,trace_mul_comm M]
    simp only [Matrix.mul_assoc,conjTranspose_mul,conjTranspose_conjTranspose]
  rw [hex]
  have u (K : Mat Unit) : (K*Kᴴ).trace.re = Complex.normSq (K () ()) := by
    simp [Matrix.trace,Matrix.mul_apply,← starRingEnd_apply,Complex.mul_conj]
  rw [u,ht]

variable (C : CodeProjection I)

lemma props : (codeDensity C).PosSemidef ∧
    codeDensity C * C.projector = codeDensity C ∧
    (C.dimension:ℂ) • (codeDensity C * codeDensity C) = codeDensity C := by
  have hp := posSemidef_conjTranspose_mul_self C.projector
  rw [C.hermitian.eq,C.idempotent] at hp
  have hn : 0 ≤ (C.dimension:ℂ)⁻¹ := by
    simpa using Complex.zero_le_real.mpr (show 0 ≤ (C.dimension:ℝ)⁻¹ by positivity)
  have hd : (C.dimension:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr C.positive.ne'
  refine ⟨hp.smul hn,?_,?_⟩
  · rw [codeDensity,Matrix.smul_mul,C.idempotent]
  · rw [codeDensity,Matrix.smul_mul,Matrix.mul_smul,C.idempotent,smul_smul,mul_inv_cancel₀ hd,one_smul]

lemma distance (X : Mat I) (hx : X * C.projector = X) (z : ℂ) :
    C.dimension * frobeniusSq X - Complex.normSq X.trace ≤
    C.dimension * frobeniusSq (X - z • C.projector) := by
  have e : C.dimension * frobeniusSq (X - z • C.projector) =
      C.dimension * frobeniusSq X - Complex.normSq X.trace +
      Complex.normSq (X.trace - C.dimension * z) := by
    apply Complex.ofReal_injective
    have ht : (Xᴴ * C.projector).trace = Xᴴ.trace := by
      have h := congrArg Matrix.conjTranspose hx
      rw [conjTranspose_mul,C.hermitian.eq] at h
      rw [trace_mul_comm,h]
    simp only [Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_natCast,
      Complex.normSq_eq_conj_mul_self,frob,conjTranspose_sub,conjTranspose_smul,C.hermitian.eq,
      Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,C.idempotent,
      trace_sub,trace_smul,ht,trace_conjTranspose,C.trace_eq,smul_eq_mul,← starRingEnd_apply,
      map_sub,map_mul,map_natCast]
    rw [trace_mul_comm C.projector X,hx]
    ring
  rw [e]
  exact le_add_of_nonneg_right (Complex.normSq_nonneg _)

def W (A : L → Matrix J I ℂ) : Matrix J (I × L) ℂ :=
  Matrix.of fun x y => (A y.2 * codeDensity C) x y.1
def slice (D : Matrix (I × L) J ℂ) (i : L) : Matrix I J ℂ :=
  Matrix.of fun x y => D (x,i) y
def part (X : Mat (I × L)) (i j : L) : Mat I := Matrix.of fun x y => X (x,i) (y,j)

lemma gram (A : L → Matrix J I ℂ) (i j : L) :
    part ((W C A)ᴴ * W C A) i j = codeDensity C * (A i)ᴴ * A j * codeDensity C := by
  have h : part ((W C A)ᴴ * W C A) i j = (A i * codeDensity C)ᴴ * (A j * codeDensity C) := by
    ext x y; rfl
  rw [h,conjTranspose_mul,(props C).1.isHermitian.eq,Matrix.mul_assoc _ (A j)]

lemma mass (A : L → Matrix J I ℂ) :
    (krausApply A (codeDensity C)).trace.re =
    C.dimension * ((W C A)ᴴ * W C A).trace.re := by
  have h : (krausApply A (codeDensity C)).trace =
      (C.dimension:ℂ) * ((W C A)ᴴ * W C A).trace := by
    rw [krausApply,trace_sum,show ((W C A)ᴴ * W C A).trace =
        ∑ i, (part ((W C A)ᴴ * W C A) i i).trace by
          simp only [Matrix.trace,diag_apply,part,Matrix.of_apply,Fintype.sum_prod_type]
          rw [Finset.sum_comm],Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [gram,trace_mul_cycle _ _ (codeDensity C),← Matrix.mul_assoc,
      ← smul_eq_mul,← trace_smul,← Matrix.smul_mul,← Matrix.smul_mul,(props C).2.2,
      Matrix.mul_assoc (A i),trace_mul_comm (A i)]
  rw [h]
  simp

lemma parts (X : Mat (I × L)) :
    frobeniusSq X = ∑ j, ∑ i, frobeniusSq (part X i j) := by
  simp only [frobeniusSq,part,Matrix.of_apply,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp_rw [show ∀ f : I → L → ℝ, (∑ x, ∑ j, f x j) = ∑ j, ∑ x, f x j from fun _ => Finset.sum_comm]
  rw [Finset.sum_comm]
lemma compareState (A : L → Matrix J I ℂ) :
    ∃ Z : Mat L, (kronecker C.projector Z).PosSemidef ∧
    decoupling A C.dimension (codeDensity C) =
      (C.dimension:ℂ) • ((W C A)ᴴ * W C A -
        kronecker C.projector Z * kronecker C.projector Z) := by
  let G := (W C A)ᴴ * W C A
  have hg : (traceLeft G).PosSemidef := by
    have e : traceLeft G = ∑ k : I, G.submatrix (fun i => (k,i)) (fun i => (k,i)) := by
      ext i j; simp [traceLeft,Matrix.sum_apply]
    rw [e]
    exact posSemidef_sum _ fun _ _ => (posSemidef_conjTranspose_mul_self _).submatrix _
  have h0 : 0 ≤ (C.dimension:ℂ)⁻¹ := by
    simpa using Complex.zero_le_real.mpr (show 0 ≤ (C.dimension:ℝ)⁻¹ by positivity)
  obtain ⟨hz,h2⟩ := root _ (hg.smul h0)
  have hp := posSemidef_conjTranspose_mul_self C.projector
  rw [C.hermitian.eq,C.idempotent] at hp
  refine ⟨_,hp.kronecker hz,?_⟩
  unfold Matrix.kronecker
  rw [← Matrix.mul_kronecker_mul,C.idempotent,h2]
  ext ⟨x,i⟩ ⟨y,j⟩
  have h : G (x,i) (y,j) = (codeDensity C * (A i)ᴴ * A j * codeDensity C) x y :=
    congrArg (fun M : Mat I => M x y) (gram C A i j)
  have t : traceLeft G i j = (codeDensity C * (A i)ᴴ * A j * codeDensity C).trace :=
    congrArg Matrix.trace (gram C A i j)
  simp only [decoupling,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,kronecker_apply]
  unfold G at h t
  rw [h,t]
  simp only [codeDensity,Matrix.smul_apply,smul_eq_mul]
  ring

lemma family [Nonempty I] (D : Matrix (I × L) J ℂ) (hd : Dᴴ*D*(Dᴴ*D) = Dᴴ*D) :
    ∃ E : J → Matrix I J ℂ, IsKrausFamily (Sum.elim (slice D) E) := by
  obtain ⟨u⟩ := ‹Nonempty I›
  let Q := (1 : Mat J) - Dᴴ * D
  let F := fun j : J => (single u j (1:ℂ) : Matrix I J ℂ)
  have hq : Qᴴ * Q = Q := by
    unfold Q
    rw [conjTranspose_sub,conjTranspose_one,conjTranspose_mul,conjTranspose_conjTranspose,
      Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,hd,sub_self,sub_zero]
  have hf : ∑ j, (F j)ᴴ * F j = 1 := by
    simp only [F,conjTranspose_single,star_one,single_mul_single_same,one_mul,
      sum_single_eq_diagonal,diagonal_one]
  have h : ∑ i, (slice D i)ᴴ * slice D i = Dᴴ * D := by
    ext x y
    simp only [Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_prod_type,conjTranspose_apply,
      slice,Matrix.of_apply]
    rw [Finset.sum_comm]
  refine ⟨fun j => F j * Q,?_⟩
  have g (j : J) : (F j * Q)ᴴ * (F j * Q) = Qᴴ * ((F j)ᴴ * F j) * Q := by
    simp [Matrix.mul_assoc]
  simp only [IsKrausFamily,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,h,g]
  rw [← Matrix.sum_mul,← Matrix.mul_sum,hf,Matrix.mul_one,hq]
  unfold Q
  abel

end Direct
open Direct

theorem solution [Nonempty I] [Nonempty J] (A : L → Matrix J I ℂ)
    (hA : KrausTraceBound A) (C : CodeProjection I) :
    (krausApply A (codeDensity C)).trace.re - traceNorm (decoupling A C.dimension (codeDensity C)) ≤
      recoveredEntanglementFidelity (krausApply A) (codeDensity C) := by
  obtain ⟨D,hD,h2,hd⟩ := polar (W C A)
  obtain ⟨Z,hZ,he⟩ := compareState C A
  let Y := D * W C A
  let T := kronecker C.projector Z
  have hh : decoupling A C.dimension (codeDensity C) =
      (C.dimension:ℂ) • (Y*Y - T*T) := by unfold Y T; rw [h2]; exact he
  have bound := ps Y T (decoupling A C.dimension (codeDensity C)) hD hZ (C.dimension:ℝ) (by positivity)
    (by simpa only [Complex.ofReal_natCast] using hh)
  obtain ⟨E,hE⟩ := family D hd
  let F := Sum.elim (Direct.slice D) E
  have hf : stateEntanglementFidelity (krausApply F ∘ krausApply A) (codeDensity C) ≤
      recoveredEntanglementFidelity (krausApply A) (codeDensity C) :=
    le_csSup (RecoveryChain.bounded A (codeDensity C)) ⟨_,RecoveryChain.chan _ hE,rfl⟩
  have hy : frobeniusSq Y = ((W C A)ᴴ * W C A).trace.re := by
    rw [← Complex.ofReal_re (frobeniusSq Y),frob,hD.isHermitian.eq,h2]
  rw [mass,← hy]
  apply le_trans (sub_le_sub_left bound _)
  apply le_trans _ hf
  rw [parts,parts,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,RecoveryChain.eval]
  apply Finset.sum_le_sum
  intro j _
  rw [Fintype.sum_sum_type]
  apply le_trans _ (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => FidelitySum.pos _ _))
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  have e : part Y i j = Direct.slice D i * A j * codeDensity C := by
    rw [Matrix.mul_assoc]
    ext x y
    simp only [Y,part,Matrix.of_apply,Matrix.mul_apply,Direct.slice,W]
  have eq : part (Y-T) i j = part Y i j - Z i j • C.projector := by
    ext x y
    simp [T,part,kronecker_apply,mul_comm]
  have eh : part Y i j * C.projector = part Y i j := by
    rw [e,Matrix.mul_assoc _ (codeDensity C),(props C).2.1]
  rw [eq,sc _ (props C).1]
  change _ ≤ Complex.normSq (Direct.slice D i * A j * codeDensity C).trace
  rw [← e]
  linarith [distance C (part Y i j) eh (Z i j)]

end
