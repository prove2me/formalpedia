-- Prove2me | solution 1 for GL2QFT.Circuits.qftModN_prepN_uniform
-- status  : ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-11-30T05:23:50.725019+00:00
-- url     : https://prove2.me/submissions/130dc2dc-bc8a-48b9-99bd-468f5d9a4bf4

import Definitions.hex_cd.hex_b5.Def_GL2QFT_Circuits_CyclicInterval
import Theorems.hex_40.hex_8f.Thm_GL2QFT_Circuits_uniformlyImplementsOn_adjoint
import Theorems.hex_db.hex_0e.Thm_GL2QFT_Circuits_uniformlyImplementsOn_seq
import Theorems.hex_40.hex_42.Thm_GL2QFT_Circuits_uniformlyImplementsOn_restrict
import Theorems.hex_dd.hex_12.Thm_GL2QFT_Circuits_uniformlyImplementsOn_eq
import Theorems.hex_d0.hex_19.Thm_GL2QFT_Circuits_cyclicInterval_proposal_uniform
import Theorems.hex_62.hex_56.Thm_GL2QFT_Circuits_cyclicInterval_reflections_uniform
/-! Prepare the cyclic interval with a dyadic proposal followed by a single
Grover iterate. The exact reflection and Gram calculations are adapted from
the accepted exceptional-amplification proof and the cyclic Fourier
orthogonality proof in this mission. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.CyclicInterval QAlgorithms QAlgorithms.Complexity
open scoped Matrix
namespace IntervalMath

def zeroPhase {n : ℕ} : Matrix (Qubits n) (Qubits n) ℂ :=
  Matrix.diagonal fun x => if x=(fun _ => false) then (-1:ℂ) else 1
lemma padTo_injective {m n : ℕ} (h : m ≤ n) : Function.Injective (padTo n (m := m)) := by
  intro a b hab
  funext i
  have hi := congrFun hab ⟨i.val, lt_of_lt_of_le i.isLt h⟩
  simpa [padTo, i.isLt] using hi

lemma conj_entry {n : ℕ} (F : Matrix (Qubits n) (Qubits n) ℂ) (hFF : F*Fᴴ=1)
    (i j : Qubits n) : ((F*(@zeroPhase n))*Fᴴ) i j =
      (1 : Matrix (Qubits n) (Qubits n) ℂ) i j -
      2*(F i (fun _ => false))*star (F j (fun _ => false)) := by
  classical
  let z : Qubits n := fun _ => false
  let E : Matrix (Qubits n) (Qubits n) ℂ := Matrix.diagonal fun k => if k=z then 1 else 0
  have he : @zeroPhase n = 1-(E+E) := by
    ext a b
    by_cases h : a=b
    · subst b; by_cases ha : a=(fun _ => false) <;> norm_num [zeroPhase,E,z,Matrix.diagonal_apply,Matrix.one_apply,ha]
    · simp [zeroPhase,E,Matrix.diagonal_apply,Matrix.one_apply,h]
  have houter : (F*E*Fᴴ) i j = F i z * star (F j z) := by
    rw [Matrix.mul_apply,Finset.sum_eq_single z]
    · simp [E,Matrix.mul_diagonal,Matrix.conjTranspose_apply]
    · intro k _ hk; simp [E,Matrix.mul_diagonal,hk]
    · simp
  rw [he,mul_sub,mul_add,mul_one,sub_mul,add_mul,hFF,Matrix.sub_apply,Matrix.add_apply,houter]
  ring

def embedded {I Z : Type} [Fintype I] [DecidableEq Z] (f : I → Z) (w : I → ℂ) (z : Z) :=
  ∑ i, if f i=z then w i else 0

lemma embedded_at {I Z : Type} [Fintype I] [DecidableEq Z] (f : I → Z) (hf : Function.Injective f)
    (w : I → ℂ) (i : I) : embedded f w (f i)=w i := by
  classical
  unfold embedded
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hf.ne hj]
  · simp

lemma embedded_norm {I Z : Type} [Fintype I] [Fintype Z] [DecidableEq Z] (f : I → Z)
    (hf : Function.Injective f) (w : I → ℂ) :
    star (embedded f w) ⬝ᵥ embedded f w = star w ⬝ᵥ w := by
  classical
  change (∑ z, star (embedded f w z)*embedded f w z) = ∑ i, star (w i)*w i
  calc _ = ∑ z, ∑ i : I, if f i=z then star (w i)*w i else 0 := by
         refine Finset.sum_congr rfl fun z _ => ?_
         by_cases h : ∃ i, f i=z
         · obtain ⟨i,rfl⟩ := h
           rw [embedded_at f hf]
           exact (embedded_at f hf (fun j => star (w j)*w j) i).symm
         · push_neg at h; simp [embedded,h]
       _ = _ := by rw [Finset.sum_comm]; simp
lemma code_injective {n w : ℕ} [NeZero n] (hn : n ≤ 2^w) :
    Function.Injective (zmodCode w n) := by
  intro x y h
  apply ZMod.val_injective
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k< w
  · exact congrFun h ⟨k,hk⟩
  · have hb : 2^w ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow ((ZMod.val_lt x).trans_le (hn.trans hb)),
      Nat.testBit_lt_two_pow ((ZMod.val_lt y).trans_le (hn.trans hb))]
lemma scale (n : ℕ) [NeZero n] :
    (FieldData.isqrt n * FieldData.isqrt n) * (n : ℂ) = 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hs := Real.sq_sqrt hn.le
  have hsp := Real.sqrt_pos.2 hn
  simp only [FieldData.isqrt]
  norm_cast
  field_simp
  nlinarith

lemma scale_star (n : ℕ) : star (FieldData.isqrt n) = FieldData.isqrt n := by
  simp [FieldData.isqrt, RCLike.star_def]



def accept (A : CyclicInterval.Data) (D : FieldData) (v : Word A D → ℂ) (z : Word A D) :=
  if good A D z then v z else 0
def boost (A : CyclicInterval.Data) (D : FieldData) (F : Matrix (Word A D) (Word A D) ℂ) :=
  (F*zeroReflection A D*Fᴴ)*(rejectReflection A D*F)
lemma boosted_column (A : CyclicInterval.Data) (D : FieldData) (F : Matrix (Word A D) (Word A D) ℂ)
    (hL : Fᴴ*F=1) (hR : F*Fᴴ=1) (i : Word A D) :
    let v := fun j => F j (fun _ => false)
    let g := accept A D v
    boost A D F i (fun _ => false) = 2*g i + (1-4*(star g ⬝ᵥ g))*v i := by
  classical
  let z : Word A D := fun _ => false
  let v := fun i => F i z
  let g := accept A D v
  let s := fun j : Word A D => if good A D j then (1:ℂ) else -1
  have hn : (∑ j, star (v j)*v j)=1 := by
    have hh := congrFun (congrFun hL z) z
    simpa only [v,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply_eq] using hh
  have hsign (j : Word A D) : s j*v j=2*g j-v j := by
    by_cases h : good A D j <;> simp [s,g,accept,h] <;> ring
  have hinner : (∑ j, star (v j)*(s j*v j)) = 2*(star g ⬝ᵥ g)-1 := by
    rw [← hn]
    change _=2*(∑ j, star (g j)*g j) - ∑ j, star (v j)*v j
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : good A D j <;> simp [s,g,accept,h] <;> ring
  change boost A D F i z = 2*g i + (1-4*(star g ⬝ᵥ g))*v i
  unfold boost
  rw [Matrix.mul_apply]
  have piece (j : Word A D) :
      (F * (zeroReflection A D) * Fᴴ) i j * (rejectReflection A D * F) j z =
      ((if i=j then (1:ℂ) else 0)*(s j*v j) - (2*v i)*(star (v j)*(s j*v j))) := by
    rw [show zeroReflection A D = @zeroPhase (A.W D+1) from rfl]
    rw [conj_entry _ hR,Matrix.one_apply,rejectReflection,Matrix.diagonal_mul]
    change ((if i=j then (1:ℂ) else 0)-2*v i*star (v j))*(s j*v j)=_
    ring
  simp_rw [piece]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,hinner]
  have hid : (∑ j, (if i=j then (1:ℂ) else 0)*(s j*v j)) = s i*v i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  rw [hid,hsign]; ring


lemma encoding_inj (A : CyclicInterval.Data) (D : FieldData) (hd : A.P D) : Function.Injective (encoded A D) :=
  (padTo_injective (Nat.le_succ (A.W D))).comp (code_injective (A.fits D hd).2)

def target (A : CyclicInterval.Data) (D : FieldData) : Word A D → ℂ :=
  embedded (encoded A D) (fun _ => FieldData.isqrt (A.N D))

lemma target_at (A : CyclicInterval.Data) (D : FieldData) (hd : A.P D) (j : ZMod (A.N D)) :
    target A D (encoded A D j)=FieldData.isqrt (A.N D) := embedded_at _ (encoding_inj A D hd) _ j

lemma target_away (A : CyclicInterval.Data) (D : FieldData) (x : Word A D) (h : ¬good A D x) : target A D x=0 := by
  unfold target embedded
  apply Finset.sum_eq_zero
  intro j _
  simp [show encoded A D j≠x from fun he => h ⟨j,he⟩]

lemma boosted (A : CyclicInterval.Data) (D : FieldData) (hd : A.P D) (F : Matrix (Word A D) (Word A D) ℂ)
    (hL : Fᴴ*F=1) (hR : F*Fᴴ=1)
    (hf : ∀ x,good A D x → F x (fun _ => false)=(1/2:ℂ)*FieldData.isqrt (A.N D))
    (x : Word A D) : boost A D F x (fun _ => false)=target A D x := by
  let v := fun j => F j (fun _ => false)
  have ha : accept A D v=(1/2:ℂ) • target A D := by
    funext z
    by_cases hg : good A D z
    · rcases hg with ⟨j,rfl⟩
      simp [accept,v,show good A D (encoded A D j) from ⟨j,rfl⟩,hf _ ⟨j,rfl⟩,target_at A D hd]
    · simp [accept,hg,target_away A D _ hg]
  have hnorm : star (target A D) ⬝ᵥ target A D=1 := by
    rw [target,embedded_norm _ (encoding_inj A D hd)]
    simp only [dotProduct,Pi.star_apply,scale_star,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul]
    rw [mul_comm];apply scale
  have hh : star (accept A D v) ⬝ᵥ accept A D v=(1/4:ℂ) := by
    rw [ha,star_smul,smul_dotProduct,dotProduct_smul,hnorm];norm_num
  have H := boosted_column A D F hL hR x
  change boost A D F x (fun _ => false)=2*accept A D v x+(1-4*(star (accept A D v) ⬝ᵥ accept A D v))*v x at H
  rw [H,hh,ha]
  change 2*((1/2:ℂ)*target A D x)+(1-4*(1/4:ℂ))*v x=target A D x
  ring

end IntervalMath
end
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 950000
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.CyclicInterval QAlgorithms QAlgorithms.Complexity
open scoped Matrix
namespace IntervalMath
lemma norm_mulVec_le_of_iso {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    (Φ : Matrix Y X ℂ) (hiso : Φ.conjTranspose * Φ = 1) (ψ : EuclideanSpace ℂ X) :
    ‖WithLp.toLp 2 (Φ.mulVec (WithLp.ofLp ψ))‖ ≤ ‖ψ‖ := by
  have hsq : ‖WithLp.toLp 2 (Φ.mulVec (WithLp.ofLp ψ))‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hnorm : ∀ z : ℂ, ‖z‖ ^ 2 = (star z * z).re := by
      intro z
      rw [RCLike.star_def, mul_comm, Complex.mul_conj]
      norm_cast
      exact (Complex.normSq_eq_norm_sq z).symm
    have h_lhs : (∑ i : Y, ‖(WithLp.toLp 2 (Φ.mulVec (WithLp.ofLp ψ))) i‖ ^ 2) =
        ∑ i : Y, (star ((Φ.mulVec (WithLp.ofLp ψ)) i) * (Φ.mulVec (WithLp.ofLp ψ)) i).re :=
      Finset.sum_congr rfl fun i _ => hnorm _
    have h_rhs : (∑ j : X, ‖ψ j‖ ^ 2) = ∑ j : X, (star (ψ j) * ψ j).re :=
      Finset.sum_congr rfl fun j _ => hnorm _
    rw [h_lhs, h_rhs]
    have hsum : (∑ i : Y, star ((Φ.mulVec (WithLp.ofLp ψ)) i) * (Φ.mulVec (WithLp.ofLp ψ)) i) =
        ∑ j : X, star (ψ j) * ψ j := by
      simp only [Matrix.mulVec, dotProduct, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      calc ∑ x : X, ∑ y : Y, ∑ z : X, star (ψ z) * star (Φ y z) * (Φ y x * ψ x)
          = ∑ x : X, ∑ z : X, (∑ y : Y, star (Φ y z) * Φ y x) * (star (ψ z) * ψ x) := by
            apply Finset.sum_congr rfl; intro x _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro z _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro y _
            ring
        _ = ∑ x : X, ∑ z : X, (if z = x then (1 : ℂ) else 0) * (star (ψ z) * ψ x) := by
            apply Finset.sum_congr rfl; intro x _
            apply Finset.sum_congr rfl; intro z _
            have hm : (∑ y : Y, star (Φ y z) * Φ y x) = if z = x then 1 else 0 := by
              have h := congrFun (congrFun hiso z) x
              simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
            rw [hm]
        _ = ∑ x : X, star (ψ x) * ψ x := by
            apply Finset.sum_congr rfl; intro x _
            simp
    have hre := congrArg Complex.re hsum
    simpa [Complex.re_sum] using hre
  exact le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg _) hsq.le
lemma signed_diag {X : Type} [Fintype X] [DecidableEq X] (f : X → Bool) :
    let S : Matrix X X ℂ := Matrix.diagonal fun x => if f x then -1 else 1
    Sᴴ*S=1 ∧ S*Sᴴ=1 := by
  dsimp only
  rw [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  constructor <;> ext i j <;> by_cases hij : i=j
  · subst j; cases hh : f i <;> simp [hh]
  · simp [Matrix.diagonal_apply,Matrix.one_apply,hij]
  · subst j; cases hh : f i <;> simp [hh]
  · simp [Matrix.diagonal_apply,Matrix.one_apply,hij]

lemma zeroUnit (A : CyclicInterval.Data) : unitary A (zeroReflection A) := by
  intro D hd
  simpa only [zeroReflection,decide_eq_true_eq] using
    signed_diag (fun x : Word A D => decide (x=(fun _ => false)))
lemma rejectUnit (A : CyclicInterval.Data) : unitary A (rejectReflection A) := by
  intro D hd
  have hh := signed_diag (fun x : Word A D => decide (¬good A D x))
  simpa only [rejectReflection,decide_eq_true_eq,ite_not] using hh

def prodU {A : CyclicInterval.Data} (g f : Family A) : Family A := fun D => g D*f D
def adjU {A : CyclicInterval.Data} (f : Family A) : Family A := fun D => (f D)ᴴ
lemma mulUnit {A : CyclicInterval.Data} {g f : Family A} (hu : unitary A f) (hv : unitary A g) :
    unitary A (prodU g f) := by
  intro D hd
  have h := hu D hd;have h' := hv D hd
  simp only [prodU,Matrix.conjTranspose_mul]
  constructor
  · rw [Matrix.mul_assoc,←Matrix.mul_assoc ((g D)ᴴ),h'.1,one_mul,h.1]
  · rw [Matrix.mul_assoc,←Matrix.mul_assoc (f D),h.2,one_mul,h'.2]
lemma adjUnit {A : CyclicInterval.Data} {f : Family A} (hu : unitary A f) : unitary A (adjU f) := by
  intro D hd;simpa only [adjU,Matrix.conjTranspose_conjTranspose] using And.intro (hu D hd).2 (hu D hd).1
lemma seqU {A : CyclicInterval.Data} {f g : Family A} (hf : implements A f) (hg : implements A g) (hu : unitary A f) :
    implements A (prodU g f) :=
  uniformlyImplementsOn_seq hf hg (fun D hd => norm_mulVec_le_of_iso _ (hu D hd).1)

lemma amplified (A : CyclicInterval.Data) :
    ∃ F : Family A,implements A F ∧ ∀ D,A.P D → ∀ x,F D x (fun _ => false)=target A D x := by
  obtain ⟨f,hf,hu,hgood⟩ := cyclicInterval_proposal_uniform A
  obtain ⟨hz,hr⟩ := cyclicInterval_reflections_uniform A
  have ha : implements A (adjU f) := uniformlyImplementsOn_adjoint hf (by
    intro D hd;constructor
    · calc _ = _ := (hu D hd).1
           _ = _ := by ext i j;simp [Matrix.one_apply]
    · calc _ = _ := (hu D hd).2
           _ = _ := by ext i j;simp [Matrix.one_apply])
  have h1 := seqU hf hr hu
  have u1 := mulUnit hu (rejectUnit A)
  have h2 := seqU h1 ha u1
  have u2 := mulUnit u1 (adjUnit hu)
  have h3 := seqU h2 hz u2
  have h4 := seqU h3 hf (mulUnit u2 (zeroUnit A))
  refine ⟨fun D => boost A D (f D),uniformlyImplementsOn_eq h4 (fun D _ => by simp only [prodU,adjU,boost,Matrix.mul_assoc]),?_⟩
  intro D hd
  exact boosted A D hd _ (hu D hd).1 (hu D hd).2 (hgood D hd)

lemma pad_repeat {m : ℕ} (n : ℕ) (x : Qubits m) : padTo n (padTo (m+1) x)=padTo n x := by
  funext i;by_cases h : i.val< m
  · simp [padTo,h,show i.val< m+1 by omega]
  · by_cases hh : i.val< m+1 <;> simp [padTo,h,hh]
lemma pad_zero (m n : ℕ) : padTo n (fun _ : Fin m => false)=(fun _ => false) := by
  funext i;unfold padTo;split <;> rfl

theorem uniform (A : CyclicInterval.Data) :
    UniformlyImplementsOn A.P (fun _ (_ : Unit) (_ : Fin 0) => false) (fun D => zmodCode (A.W D) (A.N D))
      (fun D => Matrix.of fun (_ : ZMod (A.N D)) (_ : Unit) => FieldData.isqrt (A.N D)) := by
  obtain ⟨F,hF,hcol⟩ := amplified A
  let iX := fun (D : FieldData) (_ : Unit) => (fun _ => false : Word A D)
  have hr := uniformlyImplementsOn_restrict iX (encoded A) hF (fun _ _ => Function.injective_of_subsingleton _)
    (fun D hd => encoding_inj A D hd) (fun D hd _ y h => by
      change F D y (fun _ => false)=0
      rw [hcol D hd,target_away A D y (fun ⟨j,hj⟩ => h j hj)])
  let M := fun D => Matrix.of fun (_ : ZMod (A.N D)) (_ : Unit) => FieldData.isqrt (A.N D)
  have hM := uniformlyImplementsOn_eq (Φ' := M) hr (fun D hd => by
    ext j x
    change F D (encoded A D j) (fun _ => false)=_
    rw [hcol D hd,target_at A D hd];rfl)
  obtain ⟨W,C,f,c,hf,hp,hs,himpl⟩ := hM
  refine ⟨W,C,f,c,hf,hp,hs,?_⟩
  intro D hd k
  obtain ⟨hi,ho,hh⟩ := himpl D hd k
  have hm : A.W D+1≤ W D k := ho
  refine ⟨Nat.zero_le _,by omega,?_⟩
  simpa only [id_eq,iX,encoded,pad_zero,pad_repeat] using hh

end IntervalMath
end

open Classical
open GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity

open GL2QFT.Circuits

theorem solution
    {P : FieldData → Prop} (N W : FieldData → ℕ) [∀ D, NeZero (N D)]
    (hN : ∀ D, P D → 1 ≤ N D ∧ N D ≤ 2 ^ W D)
    (hfN : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → f D.encData = LocalHamiltonian.encBin (N D))
    (hfW : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → f D.encData = encNat (W D))
    (hWbnd : ∃ c : ℕ, ∀ D, P D → W D ≤ c * (Nat.log 2 D.q + 2) ^ c) :
    UniformlyImplementsOn P (fun _ (_ : Unit) (_ : Fin 0) => false) (fun D => zmodCode (W D) (N D))
      (fun D => Matrix.of fun (_ : ZMod (N D)) (_ : Unit) => FieldData.isqrt (N D)) := by
  let A : CyclicInterval.Data := ⟨P,N,W,inferInstance,hN,hfN,hfW,hWbnd⟩
  exact IntervalMath.uniform A

