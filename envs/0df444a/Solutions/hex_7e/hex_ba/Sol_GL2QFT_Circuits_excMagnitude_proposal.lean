-- Prove2me | solution 1 for GL2QFT.Circuits.excMagnitude_proposal
-- status  : ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-11-30T03:42:07.95963+00:00
-- url     : https://prove2.me/submissions/2b500259-6eca-4a17-a27d-7abac17e750e

import Theorems.hex_e4.hex_f3.Thm_GL2QFT_Circuits_excOffer_seeds
import Theorems.hex_38.hex_2a.Thm_GL2QFT_Circuits_excOffer_routing
import Theorems.hex_db.hex_0e.Thm_GL2QFT_Circuits_uniformlyImplementsOn_seq
import Theorems.hex_dd.hex_12.Thm_GL2QFT_Circuits_uniformlyImplementsOn_eq

/-! The exceptional proposal splits into a five-channel binary packet and an
integer-label permutation. Linear circuit composition and block identities
adapt the GL2QFT mission's accepted circuit-combinator proofs. -/
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms
open scoped Matrix
namespace ExceptionalAmplification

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

lemma block_mul {A X : Type} [Fintype A] [Fintype X] [DecidableEq A]
    (F G : A → Matrix X X ℂ) :
    subMat F * subMat G = subMat (fun a => F a * G a) := by
  classical
  ext ⟨a,i⟩ ⟨b,j⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single b]
  · by_cases h : a=b
    · subst b; simp [subMat,Matrix.mul_apply]
    · simp [subMat,h]
  · intro c _ hc; simp [subMat,hc]
  · simp

lemma block_star {A X : Type} [DecidableEq A] (F : A → Matrix X X ℂ) :
    (subMat F)ᴴ = subMat (fun a => (F a)ᴴ) := by
  ext ⟨a,i⟩ ⟨b,j⟩; by_cases h : a=b
  · subst b; simp [subMat,Matrix.conjTranspose_apply]
  · simp [subMat,Matrix.conjTranspose_apply,h,Ne.symm h]

lemma block_one {A X : Type} [DecidableEq A] [DecidableEq X] :
    subMat (fun _ : A => (1 : Matrix X X ℂ)) = 1 := by
  ext ⟨a,i⟩ ⟨b,j⟩
  by_cases h : a=b
  · subst b; simp [subMat,Matrix.one_apply]
  · simp [subMat,Matrix.one_apply,h]

abbrev Family (c : ℕ) := ∀ D : FieldData, D.Lab → Matrix (Suffix D c) (Suffix D c) ℂ
abbrev ImplementsBlocks {c : ℕ} (F : Family c) :=
  UniformlyImplementsOn (fun D => 2<D.q) (fun D => ambientCode D c) (fun D => ambientCode D c)
    (fun D => subMat (F D))
abbrev UnitaryBlocks {c : ℕ} (F : Family c) := ∀ (D : FieldData) (_ : 2<D.q) (γ : D.Lab),
    (F D γ)ᴴ * F D γ=1 ∧ F D γ * (F D γ)ᴴ=1

def product {c : ℕ} (B A : Family c) : Family c := fun D γ => B D γ*A D γ
def reverse {c : ℕ} (F : Family c) : Family c := fun D γ => (F D γ)ᴴ

lemma product_unit {c : ℕ} {A B : Family c} (hA : UnitaryBlocks A) (hB : UnitaryBlocks B) :
    UnitaryBlocks (product B A) := by
  intro D hd γ
  unfold product
  obtain ⟨hAl,hAr⟩ := hA D hd γ
  obtain ⟨hBl,hBr⟩ := hB D hd γ
  rw [Matrix.conjTranspose_mul]; constructor
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc (B D γ)ᴴ,hBl,one_mul,hAl]
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc (A D γ),hAr,one_mul,hBr]

lemma full_unit {c : ℕ} {A : Family c} (h : UnitaryBlocks A) (D : FieldData) (hd : 2<D.q) :
    (subMat (A D))ᴴ*subMat (A D)=1 ∧ subMat (A D)*(subMat (A D))ᴴ=1 := by
  rw [block_star,block_mul,block_mul]; constructor
  · simpa only [(h D hd _).1] using (block_one (A := D.Lab) (X := Suffix D c))
  · simpa only [(h D hd _).2] using (block_one (A := D.Lab) (X := Suffix D c))

lemma compose {c : ℕ} {A B : Family c} (hA : ImplementsBlocks A) (hB : ImplementsBlocks B)
    (h : UnitaryBlocks A) : ImplementsBlocks (product B A) := by
  have hseq := uniformlyImplementsOn_seq hA hB (fun D hd => norm_mulVec_le_of_iso _ (full_unit h D hd).1)
  exact uniformlyImplementsOn_eq hseq fun D _ => block_mul _ _

end ExceptionalAmplification
namespace ExceptionalParity
lemma root_carry (D : FieldData) (γ α : D.Lab) (h : 2*α=γ) :
    2*α.val = γ.val + (D.q-1)*(slot D α).toNat := by
  let m := D.q-1
  have hm : 0 < m := by dsimp [m]; have := D.one_lt_q; omega
  have hv : (2*α.val)%m = γ.val := by
    have ht : ((2*α.val:ℕ):D.Lab)=γ := by push_cast; simpa using h
    simpa only [ZMod.val_natCast] using congrArg ZMod.val ht
  have hl : α.val < m := ZMod.val_lt _
  change 2*α.val=γ.val+m*(decide (m≤2*α.val)).toNat
  by_cases hc : m≤2*α.val
  · rw [Nat.mod_eq_sub_mod hc,Nat.mod_eq_of_lt (by omega)] at hv
    simp [hc]; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hv
    have hg : γ.val < m := ZMod.val_lt _
    simp [hc,hv,hg]

end ExceptionalParity
end
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms
open GL2QFT.Circuits.Exceptional.Offers
open scoped Matrix
namespace OfferTransfer

lemma flag_phys (D : FieldData) (γ : D.Lab) (o : Out D) :
    physical D 0 γ o (rejectionWire D 0)=false := by
  have h : 3*D.labW+1 < suffixWidth D 0 := by
    unfold suffixWidth; simp only [Nat.zero_add]; nlinarith [sq_nonneg (D.labW : ℤ)]
  have hn : ¬ (Fin.natAdd D.labW (rejectionWire D 0)).val < 4*D.labW+1 := by
    change ¬D.labW+(suffixWidth D 0-1)<_; omega
  simp only [physical,padTo,dif_neg hn]

lemma candidate_eq (D : FieldData) (γ α : D.Lab) (b : Bool) (hr : 2*α=γ) (hs : slot D α=b) :
    candidate D γ b = α := by
  have h := ExceptionalParity.root_carry D γ α hr
  rw [hs] at h
  simp [candidate,← h]

lemma prefix_pos (D : FieldData) (h : Channel D) : 0 < prefixWeight D h := by
  have hr : 0 < rankCount D := by unfold rankCount; positivity
  rcases h with u|b|j|j <;> simp only [prefixWeight] <;> positivity

lemma success (D : FieldData) (α : D.Lab) (h : Channel D) :
    amplitude D α h false = rowWeight D α h/2 := by
  have hn := (prefix_pos D h).ne'
  simp [amplitude,coin]; field_simp

lemma weight_matches (D : FieldData) (γ α : D.Lab) (o : Out D) :
    (sourceFor D γ α o).elim 0 (rowWeight D α) = columnWeight D γ α o := by
  rcases o with (δ|δ|p|k)|μ
  · by_cases h : δ=α <;> simp [sourceFor,columnWeight,rowWeight,h]
  · by_cases h' : δ=α
    · subst δ; by_cases h : 2*α=γ <;> simp [sourceFor,columnWeight,rowWeight,h]
    · by_cases h : 2*δ=γ <;> simp [sourceFor,columnWeight,rowWeight,h,h']
  · by_cases h : p.1.1+p.1.2=γ <;> simp [sourceFor,columnWeight,rowWeight,h]
  · by_cases h : D.restrLab k.1=γ <;> simp [sourceFor,columnWeight,rowWeight,h]
  · rfl

lemma is_perm {X : Type} [Fintype X] [DecidableEq X] (p : Equiv.Perm X)
    (x y : X) : ((permMat p)ᴴ) x y = permMat p.symm x y := by
  by_cases h : y=p x
  · have hh : x=p.symm y := by rw [h,Equiv.symm_apply_apply]
    simp only [Matrix.conjTranspose_apply,permMat,Matrix.of_apply,if_pos h,if_pos hh,star_one]
  · have hh : x≠p.symm y := by intro e; apply h; rw [e,Equiv.apply_symm_apply]
    simp only [Matrix.conjTranspose_apply,permMat,Matrix.of_apply,if_neg h,if_neg hh,star_zero]

lemma pick_perm {X : Type} [Fintype X] [DecidableEq X] (p : Equiv.Perm X)
    (A : Matrix X X ℂ) (x y : X) : (permMat p*A) x y=A (p.symm x) y := by
  classical
  have step (i : X) : permMat p x i * A i y = if i=p.symm x then A i y else 0 := by
    by_cases h : i=p.symm x
    · subst i; simp [permMat]
    · have hh : x≠p i := by intro e; apply h; rw [e,Equiv.symm_apply_apply]
      simp [permMat,h,hh]
  simp [Matrix.mul_apply,step]

lemma permutation_unit {X : Type} [Fintype X] [DecidableEq X] (p : Equiv.Perm X) :
    (permMat p)ᴴ * permMat p=1 ∧ permMat p * (permMat p)ᴴ=1 := by
  have adj : (permMat p)ᴴ=permMat p.symm := Matrix.ext (is_perm p)
  rw [adj]
  constructor <;> ext i j <;> rw [pick_perm] <;> simp [permMat,Matrix.one_apply]

lemma seed_column (D : FieldData) (γ α : D.Lab) (p : Equiv.Perm (Suffix D 0))
    (S : Matrix (Suffix D 0) (Suffix D 0) ℂ)
    (hs : ∀ z, S z (fun _ => false)=∑ h : Channel D, ∑ t : Bool,
      if seed D h t=z then (amplitude D α h t:ℂ) else 0) (z : Suffix D 0) :
    (permMat p * S) z (fun _ => false)=∑ h : Channel D, ∑ t : Bool,
      (if p (seed D h t)=z then (1:ℂ) else 0) * (amplitude D α h t:ℂ) := by
  rw [pick_perm,hs]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun t _ => ?_
  by_cases he : p (seed D h t)=z
  · have hh := p.apply_eq_iff_eq_symm_apply.mp he
    simp [he,hh]
  · have hh := mt p.apply_eq_iff_eq_symm_apply.mpr he
    simp [he,hh]

lemma evaluate (D : FieldData) (γ α : D.Lab) (z : Suffix D 0) :
    (∑ h : Channel D, ∑ t : Bool, (∑ o : Out D,
      if physical D 0 γ o=z ∧ t=false ∧ sourceFor D γ α o=some h then (1:ℂ) else 0)
      * (amplitude D α h t:ℂ)) =
      (1/2:ℂ)*∑ o : Out D, if physical D 0 γ o=z then (columnWeight D γ α o:ℂ) else 0 := by
  simp only [Finset.sum_mul,Fintype.sum_bool,reduceCtorEq,not_false_eq_true,and_false,
    false_and,if_false,zero_mul,Finset.sum_const_zero,zero_add,add_zero,true_and]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  by_cases hz : physical D 0 γ o=z
  · have hm := weight_matches D γ α o
    cases h : sourceFor D γ α o with
    | none => simp [hz,h] at hm ⊢; simp [← hm]
    | some j => simp [h] at hm
                simp [hz,h,← hm,success]; ring
  · simp [hz]

theorem main (b : Bool) :
    ∃ (c : ℕ) (F : ∀ D : FieldData, D.Lab → Matrix (Suffix D c) (Suffix D c) ℂ),
      UniformlyImplementsOn (fun D => 2<D.q) (fun D => ambientCode D c)
        (fun D => ambientCode D c) (fun D => subMat (F D)) ∧
      (∀ (D : FieldData) (_ : 2<D.q) (γ : D.Lab), (F D γ)ᴴ * F D γ=1 ∧ F D γ * (F D γ)ᴴ=1) ∧
      ∀ D : FieldData, 2<D.q → ProposesWeight D c b (F D) := by
  obtain ⟨S,hS,uS,hs⟩ := excOffer_seeds b
  obtain ⟨P,hP,hp⟩ := excOffer_routing b
  let B : Offers.Family := fun D γ => permMat (P D γ)
  have uP : Offers.Unitary B := fun D _ γ => permutation_unit (P D γ)
  refine ⟨0,ExceptionalAmplification.product B S,ExceptionalAmplification.compose hS hP uS,
    ExceptionalAmplification.product_unit uS uP,?_⟩
  intro D hd
  constructor
  · intro γ α ha hb z
    by_cases hz : z (rejectionWire D 0)=false
    · simp only [hz,Bool.false_eq_true,if_false]
      rw [show ExceptionalAmplification.product B S D γ=permMat (P D γ)*S D γ from rfl,
        seed_column D γ (candidate D γ b) (P D γ) (S D γ) (hs D hd γ),
        candidate_eq D γ α b ha hb]
      simp_rw [hp.1 D hd γ α ha hb _ _ z hz]
      exact evaluate D γ α z
    · have hf (o : Out D) : physical D 0 γ o≠z := by
        intro he; exact hz (he ▸ flag_phys D γ o)
      have ht : z (rejectionWire D 0)=true := by cases he : z (rejectionWire D 0) <;> simp_all
      simp [ht,hf]
  · intro γ he o
    change (permMat (P D γ)*S D γ) _ _=0
    rw [seed_column D γ (candidate D γ b) (P D γ) (S D γ) (hs D hd γ)]
    simp [hp.2 D hd γ he _ _ o]

end OfferTransfer

end

open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms
open scoped Matrix in
theorem solution (b : Bool) :
    ∃ (c : ℕ) (F : ∀ D : FieldData, D.Lab → Matrix (Suffix D c) (Suffix D c) ℂ),
      UniformlyImplementsOn (fun D => 2 < D.q) (fun D => ambientCode D c)
        (fun D => ambientCode D c) (fun D => subMat (F D)) ∧
      (∀ (D : FieldData) (_ : 2 < D.q) (γ : D.Lab),
        (F D γ)ᴴ * F D γ = 1 ∧ F D γ * (F D γ)ᴴ = 1) ∧
      ∀ D : FieldData, 2 < D.q → ProposesWeight D c b (F D) := OfferTransfer.main b
