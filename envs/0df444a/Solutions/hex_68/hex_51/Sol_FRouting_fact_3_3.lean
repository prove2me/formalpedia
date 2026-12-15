-- Prove2me | solution 1 for FRouting.fact_3_3
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-15T20:05:14.246725+00:00
-- url     : https://prove2.me/submissions/09196030-b18e-4c67-9122-38631b91be0b

import Definitions.hex_b4.hex_b4.Def_PeresTerno_kraus_basics
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_30.hex_67.Def_WildeQIT_fidelity

import Mathlib
set_option autoImplicit false
noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace RoutingFidelity
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
private theorem proj_le {P : Matrix I I ℂ} (hp : Pᴴ=P) (pp : P*P=P) : P≤1 := by
  apply Matrix.le_iff.mpr
  have pos := posSemidef_conjTranspose_mul_self (1-P)
  rwa [conjTranspose_sub,conjTranspose_one,hp,show (1-P)*(1-P)=1-P by noncomm_ring [pp]] at pos

/-- Left polar factor for a rectangular matrix, including singular Gram matrices. -/
theorem left_factor (X : Matrix I J ℂ) :
    let R := CFC.sqrt (X*Xᴴ)
    ∃ W : Matrix I J ℂ, R*W=X ∧ X*Wᴴ=R ∧ W*Wᴴ≤1 ∧ Wᴴ*W≤1 := by
  intro R
  have rr : R*R=X*Xᴴ := CFC.sqrt_mul_sqrt_self _ (posSemidef_self_mul_conjTranspose X).nonneg
  have H : R.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1
  let U := H.eigenvectorUnitary
  let T := Unitary.conjStarAlgAut ℂ _ U
  let d := H.eigenvalues
  let diag (f : I → ℝ) : Matrix I I ℂ := diagonal (fun i => (f i:ℂ))
  let j i := (d i)⁻¹
  let p i : ℝ := if d i=0 then 0 else 1
  let L := T (diag j)
  let P := T (diag p)
  have spec : R=T (diag d) := H.spectral_theorem
  have mult (f g : I → ℝ) : T (diag f)*T (diag g)=T (diag (fun i => f i*g i)) := by
    rw [← map_mul]; simp [diag,diagonal_mul_diagonal]
  have herm (f : I → ℝ) : (T (diag f))ᴴ=T (diag f) := by
    change star (T (diag f))=_
    rw [← map_star]; simp [diag,Matrix.star_eq_conjTranspose]
  have rl : R*L=P := by
    rw [spec]; dsimp only [L,P]; rw [mult]; congr 2; funext i
    by_cases h : d i=0 <;> simp [p,j,h]
  have hl : Lᴴ=L := herm j
  have hp : Pᴴ=P := herm p
  have lr : L*R=P := by simpa only [conjTranspose_mul,hl,hp,H.eq] using congrArg Matrix.conjTranspose rl
  have act (f : I → ℝ) (hf : ∀ i,d i=0 → f i=0) : P*T (diag f)=T (diag f) := by
    dsimp only [P]; rw [mult]; congr 2; funext i
    by_cases h : d i=0 <;> simp [p,h,hf]
  have pr : P*R=R := by rw [spec]; exact act d (fun _ h => h)
  have pl : P*L=L := act j (fun i hi => by simp [j,hi])
  have pp : P*P=P := act p (fun i hi => by simp [p,hi])
  let W := L*X
  have gram : W*Wᴴ=P := by
    dsimp [W]; rw [conjTranspose_mul,show Lᴴ=L from herm j]
    calc
      _ = L*(X*Xᴴ)*L := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [← rr,← Matrix.mul_assoc,lr,pr,rl]
  have px : P*X=X := by
    have h : (1-P)*(X*Xᴴ)=0 := by rw [← rr,← Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,pr,sub_self,Matrix.zero_mul]
    have h' := (mul_self_mul_conjTranspose_eq_zero X (1-P)).mp h
    rwa [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero,eq_comm] at h'
  have rwx : R*W=X := by change R*(L*X)=_; rw [← Matrix.mul_assoc,rl,px]
  have pw : P*W=W := by change P*(L*X)=_; rw [← Matrix.mul_assoc,pl]
  have rp : R*P=R := by simpa only [conjTranspose_mul,hl,hp,H.eq] using congrArg Matrix.conjTranspose pr
  refine ⟨W,rwx,?_,by rw [gram]; exact proj_le hp pp,proj_le (by simp) ?_⟩
  · calc
      X*Wᴴ = R*(W*Wᴴ) := by rw [← Matrix.mul_assoc,rwx]
      _ = _ := by rw [gram,rp]
  · calc
      _ = Wᴴ*((W*Wᴴ)*W) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [gram,pw]
private lemma trace_positive {A B : Matrix I I ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    0≤(A*B).trace.re := by
  obtain ⟨X,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  rw [Matrix.mul_assoc,trace_mul_comm]
  exact (Complex.nonneg_iff.mp (hb.mul_mul_conjTranspose_same X).trace_nonneg).1

private lemma trace_bounded {A Z : Matrix I I ℂ} (h : A≤1) (hz : Z.PosSemidef) :
    (A*Z).trace.re ≤ Z.trace.re := by
  have hp := trace_positive (Matrix.le_iff.mp h) hz
  simpa [Matrix.sub_mul] using hp

private lemma trace_cross (W V : Matrix I J ℂ) (hw : W*Wᴴ≤1) (hv : V*Vᴴ≤1)
    {Z : Matrix I I ℂ} (hz : Z.PosSemidef) : (W*Vᴴ*Z).trace.re ≤ Z.trace.re := by
  have pos := trace_positive (posSemidef_self_mul_conjTranspose (W-V)) hz
  have eq : (V*Wᴴ*Z).trace.re = (W*Vᴴ*Z).trace.re := by
    have h := congrArg (fun M : Matrix I I ℂ => M.trace.re)
      (show (W*Vᴴ*Z)ᴴ = Z*V*Wᴴ by simp [hz.1.eq,Matrix.mul_assoc])
    simpa only [Matrix.trace_conjTranspose,RCLike.star_def,Complex.conj_re,
      trace_mul_comm Z (V*Wᴴ),Matrix.mul_assoc] using h.symm
  simp only [conjTranspose_sub,Matrix.mul_sub,Matrix.sub_mul,trace_sub,Complex.sub_re,eq] at pos
  linarith [trace_bounded hw hz,trace_bounded hv hz]

private def rootFidelity (A B : Matrix I I ℂ) : ℝ :=
  (CFC.sqrt (CFC.sqrt A*B*CFC.sqrt A)).trace.re

private lemma root_eq {A B : Matrix I I ℂ} (_ha : A.PosSemidef) (_hb : B.PosSemidef) :
    rootFidelity A B = (CFC.sqrt (CFC.sqrt A*B*CFC.sqrt A)).trace.re := rfl

private def krausApply {A B K : Type*} [Fintype A] [Fintype K] (M : K → Matrix B A ℂ)
    (ρ : Matrix A A ℂ) : Matrix B B ℂ := ∑ k,M k*ρ*(M k)ᴴ

/-- Any common purification amplitudes give a lower bound on root fidelity. -/
theorem overlap_le_root (X Y : Matrix I J ℂ) :
    (X*Yᴴ).trace.re ≤ rootFidelity (X*Xᴴ) (Y*Yᴴ) := by
  let R := CFC.sqrt (X*Xᴴ)
  have hR : R.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1
  let B := R*Y
  have gram : B*Bᴴ = R*(Y*Yᴴ)*R := by simp [B,conjTranspose_mul,hR.eq,Matrix.mul_assoc]
  obtain ⟨W,hX,_,hW,_⟩ := left_factor X
  obtain ⟨V,hY,_,hV,_⟩ := left_factor B
  let Z := CFC.sqrt (B*Bᴴ)
  have hZ : Z.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have adj : Bᴴ=Vᴴ*Z := by simpa only [conjTranspose_mul,show (CFC.sqrt (B*Bᴴ))ᴴ=Z from hZ.1.eq] using (congrArg Matrix.conjTranspose hY).symm
  have eq : (X*Yᴴ).trace=(W*Vᴴ*Z).trace := by
    calc
      _ = (R*W*Yᴴ).trace := by rw [show R*W=X from hX]
      _ = (W*(Yᴴ*R)).trace := by rw [Matrix.mul_assoc,trace_mul_comm]; simp [Matrix.mul_assoc]
      _ = _ := by rw [show Yᴴ*R=Bᴴ by simp [B,hR.eq],adj,Matrix.mul_assoc]
  rw [root_eq (posSemidef_self_mul_conjTranspose X) (posSemidef_self_mul_conjTranspose Y),eq]
  change _ ≤ (CFC.sqrt (R*(Y*Yᴴ)*R)).trace.re
  rw [← gram]
  exact trace_cross W V hW hV hZ

private lemma root_mono_right {A B C : Matrix I I ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hc : C.PosSemidef) (h : B≤C) : rootFidelity A B ≤ rootFidelity A C := by
  let R := CFC.sqrt A
  have hh : R.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1
  have hz := (Matrix.le_iff.mp h).mul_mul_conjTranspose_same R
  have order : R*B*R ≤ R*C*R := Matrix.le_iff.mpr (by simpa [hh.eq,Matrix.mul_sub,Matrix.sub_mul] using hz)
  have tr := (Complex.nonneg_iff.mp (Matrix.le_iff.mp (CFC.sqrt_le_sqrt _ _ order)).trace_nonneg).1
  simpa only [root_eq ha hb,root_eq ha hc,trace_sub,Complex.sub_re,sub_nonneg,R] using tr

/-- A pair of subnormalized amplitudes attains the fidelity, with the second
Gram matrix dominated by the specified second argument. -/
theorem overlap_witness {A B : Matrix I I ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    ∃ X Y : Matrix I I ℂ,X*Xᴴ=A ∧ Y*Yᴴ≤B ∧ (X*Yᴴ).trace.re=rootFidelity A B := by
  let X := CFC.sqrt A
  let S := CFC.sqrt B
  have hx : X.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1
  have hs : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1
  have xx : X*X=A := CFC.sqrt_mul_sqrt_self _ ha.nonneg
  have ss : S*S=B := CFC.sqrt_mul_sqrt_self _ hb.nonneg
  let F := X*S
  obtain ⟨W,_,eq,_,bound⟩ := left_factor F
  refine ⟨X,S*Wᴴ,by rw [hx.eq,xx],?_,?_⟩
  · have h := (Matrix.le_iff.mp bound).mul_mul_conjTranspose_same S
    apply Matrix.le_iff.mpr
    simpa only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,hs.eq,ss,conjTranspose_mul,
      conjTranspose_conjTranspose,Matrix.mul_assoc] using h
  · have gg : F*Fᴴ=X*B*X := by simp only [F,conjTranspose_mul,hs.eq,hx.eq,Matrix.mul_assoc,← Matrix.mul_assoc S S,ss]
    have tr := congrArg (fun M : Matrix I I ℂ => M.trace.re) eq
    rw [root_eq ha hb]
    rw [gg] at tr
    have cc := congrArg (fun M : Matrix I I ℂ => M.trace.re)
      (show (F*Wᴴ)ᴴ=W*S*X by simp only [F,conjTranspose_mul,conjTranspose_conjTranspose,hx.eq,hs.eq,Matrix.mul_assoc])
    simp only [trace_conjTranspose,RCLike.star_def,Complex.conj_re] at cc
    simp only [conjTranspose_mul,conjTranspose_conjTranspose,hs.eq]
    rw [trace_mul_comm X (W*S),← cc]
    exact tr

/-- Root fidelity increases under a trace-preserving Kraus map. -/
theorem root_fidelity_kraus {A B K : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype K] [DecidableEq K] (M : K → Matrix B A ℂ) (hm : ∑ k,(M k)ᴴ*M k=1)
    (ρ σ : Matrix A A ℂ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    rootFidelity ρ σ ≤ rootFidelity (krausApply M ρ) (krausApply M σ) := by
  obtain ⟨X,Y,hx,hy,he⟩ := overlap_witness hρ hσ
  let L (F : Matrix A A ℂ) : Matrix B (K×A) ℂ := fun i z => (M z.1*F) i z.2
  have gram (F G : Matrix A A ℂ) : L F*(L G)ᴴ = krausApply M (F*Gᴴ) := by
    have h : krausApply M (F*Gᴴ) = ∑ k,(M k*F)*(M k*G)ᴴ := by
      simp only [krausApply,conjTranspose_mul,Matrix.mul_assoc]
    rw [h]; ext i j
    change (∑ z : K×A, (M z.1*F) i z.2 * star ((M z.1*G) j z.2)) = _
    simp only [Fintype.sum_prod_type,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply]
  have tp (Z : Matrix A A ℂ) : (krausApply M Z).trace=Z.trace := by
    unfold krausApply
    rw [trace_sum]
    simp_rw [trace_mul_cycle (M _) Z _]
    rw [← trace_sum,← Matrix.sum_mul,hm,Matrix.one_mul]
  have h := overlap_le_root (L X) (L Y)
  rw [gram,gram,gram,tp,he,hx] at h
  have pos {C : Matrix A A ℂ} (hC : C.PosSemidef) : (krausApply M C).PosSemidef :=
    posSemidef_sum _ (fun k _ => hC.mul_mul_conjTranspose_same _)
  apply h.trans (root_mono_right (pos hρ) (pos (posSemidef_self_mul_conjTranspose Y)) (pos hσ) ?_)
  have sub : krausApply M (σ-Y*Yᴴ) = krausApply M σ - krausApply M (Y*Yᴴ) := by
    simp only [krausApply,Matrix.mul_sub,Matrix.sub_mul,Finset.sum_sub_distrib]
  exact Matrix.le_iff.mpr (sub ▸ pos (Matrix.le_iff.mp hy))

private theorem wilde_eq {n : Type} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    WildeQIT.rootFidelity A B = rootFidelity B A := by
  have hA : (CFC.sqrt A).IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1
  have hB : (CFC.sqrt B).IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1
  simp only [WildeQIT.rootFidelity,WildeQIT.traceNorm,rootFidelity,conjTranspose_mul,hA.eq,hB.eq,
    Matrix.mul_assoc,← Matrix.mul_assoc (CFC.sqrt A) (CFC.sqrt A),CFC.sqrt_mul_sqrt_self A ha.nonneg]

end RoutingFidelity
end

open scoped ComplexOrder
open WildeQIT
theorem solution {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (E : QChannel a b) (ρ σ : Matrix a a ℂ) (hρ : PeresTerno.IsDensityMatrix ρ)
    (hσ : PeresTerno.IsDensityMatrix σ) :
    rootFidelity ρ σ ≤ rootFidelity (E.apply ρ) (E.apply σ) := by
  classical
  have pos (A : Matrix a a ℂ) (ha : A.PosSemidef) : (E.apply A).PosSemidef :=
    Matrix.posSemidef_sum _ (fun i _ => ha.mul_mul_conjTranspose_same (E.K i))
  rw [RoutingFidelity.wilde_eq hρ.1 hσ.1,RoutingFidelity.wilde_eq (pos ρ hρ.1) (pos σ hσ.1)]
  exact RoutingFidelity.root_fidelity_kraus E.K E.complete σ ρ hσ.1 hρ.1
