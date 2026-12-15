-- Prove2me | solution 1 for NoisyOWMPC.Supplement.theorem_6_2
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-15T20:04:27.973783+00:00
-- url     : https://prove2.me/submissions/079e88b2-b78d-4947-a709-f7f8837c93da

import Mathlib
import Definitions.hex_0f.hex_52.Def_NoisyOWMPC_SecErr
import Definitions.hex_02.hex_80.Def_NoisyOWMPC_NoisePreserving
section
namespace NoisyOWMPC
variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ i, Fintype (Y i)]

/-- The output alphabet `Z = ∏_{i′ ≠ i} Y_{i′}` of the channel `E = C_{−i}` (Ishai, Lu, Zafar, STOC
2027 submission (manuscript sha256 3a9569fa…), §5.2.1 Parameters, p.24: "abbreviate `E = C_{−i}`
and `Z = ∏_{i′≠i} Y_{i′}`"), indexed by the observer set `[k] ∖ {i}`. -/
abbrev ZOut (Y : Fin k → Type) (i : Fin k) : Type :=
  ∀ j : {j : Fin k // j ∈ Finset.univ.erase i}, Y j

/-- The transition probability `E(z | x) = ∏_{j ≠ i} C_j(z_j | x)` of `E = C_{−i}` (p.24). -/
def otherP (C : ∀ j, DMC X (Y j)) (i : Fin k) (x : X) (z : ZOut Y i) : ℝ :=
  ∏ j : {j : Fin k // j ∈ Finset.univ.erase i}, (C j).P x (z j)


end NoisyOWMPC
end

section
namespace NoisyOWMPC.AccessGap
open Classical
noncomputable section
variable {k n : ℕ} {X : Type} {Y : Fin k → Type} [∀ j,Fintype (Y j)] {i : Fin k}

def splitOutputs (i : Fin k) (Y : Fin k → Type) : (∀ j, Y j) ≃ Y i × ZOut Y i where
  toFun w := (w i,fun j => w j)
  invFun v j := if h : j=i then h.symm ▸ v.1 else v.2 ⟨j,by simpa using h⟩
  left_inv w := by
    funext j; by_cases h : j=i
    · subst j; simp
    · simp [h]
  right_inv v := by
    apply Prod.ext
    · simp
    · funext j; simp [(Finset.mem_erase.mp j.property).1]

theorem joint_factor (C : ∀ j, DMC X (Y j)) (a : X) (w : ∀ j, Y j) :
    jointP C a w = (C i).P a (w i) * otherP C i a (fun j => w j) := by
  unfold jointP otherP
  rw [← Finset.prod_subtype (Finset.univ.erase i) (fun _ => Iff.rfl) (fun j => (C j).P a (w j))]
  exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm

end
end NoisyOWMPC.AccessGap

end

section
namespace NoisyOWMPC.ReleaseRecovery
open Classical Finset
noncomputable section
variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ i,Fintype (Y i)]

theorem preserved_on_support (C : ∀ i,DMC X (Y i)) (i : Fin k) (β : X → Y i → Bool)
    (hβ : NoisePreservingAt C i β) (K : (∀ j,Y j) → Y i → ℝ) (st : IsStoch K)
    (law : ∀ x z, ∑ y,jointP C x y * K y z = (C i).P x z)
    (x : X) (y : ∀ j,Y j) (z : Y i) (hy : 0 < jointP C x y) (hz : 0 < K y z) :
    β x z = β x (y i) := by
  let W (a : ∀ j,Y j) (b : Y i) := jointP C x a * K a b
  let I (a : ∀ j,Y j) (b : Y i) := if β x b = β x (a i) then (1:ℝ) else 0
  have non a b : 0 ≤ W a b := mul_nonneg (prod_nonneg fun j _ => (C j).nonneg _ _) (st.1 a b)
  have upper a b : W a b * I a b ≤ W a b := by unfold I; split <;> simp [non]
  have total : ∑ a,∑ b,W a b=1 := by
    rw [sum_comm]; simp only [W,law,DMC.sum_one]
  have same := hβ.2.1 K st law x
  change ∑ a,∑ b,W a b * I a b=1 at same
  by_contra neq
  have strict : W y z*I y z < W y z := by
    simp [I,neq,W,mul_pos hy hz]
  have inner : ∑ b,W y b*I y b < ∑ b,W y b :=
    sum_lt_sum (fun b _ => upper y b) ⟨z,mem_univ _,strict⟩
  have diff : ∑ a,∑ b,W a b*I a b < ∑ a,∑ b,W a b :=
    sum_lt_sum (fun a _ => sum_le_sum fun b _ => upper a b) ⟨y,mem_univ _,inner⟩
  linarith

end
end NoisyOWMPC.ReleaseRecovery

end

section
namespace NoisyOWMPC.Necessity
open Classical Finset Relation
noncomputable section
variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ j,Fintype (Y j)]
variable (C : ∀ j,DMC X (Y j)) (i : Fin k)

def ExactKernel (K : (∀ j,Y j) → Y i → ℝ) : Prop :=
  IsStoch K ∧ ∀ x z, ∑ y,jointP C x y*K y z=(C i).P x z

def Edge (x : X) (a b : Y i) : Prop :=
  ∃ K, ExactKernel C i K ∧ ∃ y, y i=a ∧ 0 < jointP C x y ∧ 0 < K y b

def SplitSupport : Prop := ∃ (x : X) (a b : Y i), 0 < (C i).P x a ∧ 0 < (C i).P x b ∧
  ¬ EqvGen (Edge C i x) a b

private theorem mass_nontrivial {A : Type} [Fintype A] (p : A → ℝ) (hp : ∀ a,0 ≤ p a)
    (one : ∑ a,p a=1) (f : A → Bool) :
    (0 < ∑ a,p a*(if f a then 1 else 0) ∧ (∑ a,p a*(if f a then 1 else 0)) < 1) ↔
      (∃ a,0 < p a ∧ f a=true) ∧ ∃ b,0 < p b ∧ f b=false := by
  let u := fun a => p a*(if f a then (1:ℝ) else 0)
  let v := fun a => p a*(if f a then (0:ℝ) else 1)
  have id : (∑ a,u a)+(∑ a,v a)=1 := by
    rw [← one,← sum_add_distrib]; apply sum_congr rfl; intro a _; cases h : f a <;> simp [u,v,h]
  have both : (0 < ∑ a,u a ∧ (∑ a,u a)<1) ↔ (0 < ∑ a,u a ∧ 0 < ∑ a,v a) := by constructor <;> rintro ⟨ha,hb⟩ <;> exact ⟨ha,by linarith⟩
  rw [show (∑ a,p a*(if f a then 1 else 0)) = ∑ a,u a from rfl,both]
  have U a : 0 ≤ u a := by cases h : f a <;> simp [u,h,hp]
  have V a : 0 ≤ v a := by cases h : f a <;> simp [v,h,hp]
  rw [sum_pos_iff_of_nonneg (fun a _ => U a),sum_pos_iff_of_nonneg (fun a _ => V a)]
  simp only [mem_univ,true_and,exists_prop]
  constructor
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    exact ⟨⟨a,by cases h : f a <;> simp_all [u]⟩,⟨b,by cases h : f b <;> simp_all [v]⟩⟩
  · rintro ⟨⟨a,h,ha⟩,⟨b,g,hb⟩⟩
    exact ⟨⟨a,by simpa [u,ha] using h⟩,⟨b,by simpa [v,hb] using g⟩⟩

theorem noise_iff_split : (∃ β,NoisePreservingAt C i β) ↔ SplitSupport C i := by
  constructor
  · rintro ⟨β,hβ⟩
    obtain ⟨x,hx⟩ := hβ.1
    obtain ⟨⟨a,ha,ta⟩,⟨b,hb,tb⟩⟩ := (mass_nontrivial _ ((C i).nonneg x) ((C i).sum_one x) _).mp hx
    refine ⟨x,a,b,ha,hb,?_⟩
    have inv (u v) (path : EqvGen (Edge C i x) u v) : β x u=β x v := by
      induction path with
      | rel u v edge =>
        obtain ⟨K,hK,y,rfl,hy,hz⟩ := edge
        exact (ReleaseRecovery.preserved_on_support C i β hβ K hK.1 hK.2 x y v hy hz).symm
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ h g => exact h.trans g
    intro path; have eq := inv a b path; simp_all
  · rintro ⟨x,a,b,ha,hb,sep⟩
    let β (u : X) (z : Y i) := decide (u=x ∧ 0 < (C i).P u z ∧ EqvGen (Edge C i x) a z)
    refine ⟨β,⟨x,(mass_nontrivial _ ((C i).nonneg x) ((C i).sum_one x) _).mpr
      ⟨⟨a,ha,by simp [β,ha,EqvGen.refl]⟩,⟨b,hb,by simp [β,sep]⟩⟩⟩,?_,?_⟩
    · intro K st law u
      have each y z : jointP C u y*K y z*(if β u z=β u (y i) then 1 else 0) = jointP C u y*K y z := by
        by_cases h : 0 < jointP C u y*K y z
        · have nn : 0 ≤ jointP C u y := prod_nonneg fun j _ => (C j).nonneg _ _
          have hy := pos_of_mul_pos_left h (st.1 y z)
          have hz := pos_of_mul_pos_right h nn
          have py : 0 < (C i).P u (y i) := by
            apply lt_of_le_of_ne ((C i).nonneg _ _); intro zero
            exact hy.ne' (prod_eq_zero (mem_univ i) zero.symm)
          have pz : 0 < (C i).P u z := by
            rw [← law]; exact h.trans_le (single_le_sum (f:=fun v => jointP C u v*K v z)
              (fun v _ => mul_nonneg (prod_nonneg fun j _ => (C j).nonneg _ _) (st.1 _ _)) (mem_univ y))
          have eq : β u z=β u (y i) := by
            by_cases e : u=x
            · subst u
              have ed : EqvGen (Edge C i x) (y i) z := EqvGen.rel _ _ ⟨K,⟨st,law⟩,y,rfl,hy,hz⟩
              have iff : EqvGen (Edge C i x) a z ↔ EqvGen (Edge C i x) a (y i) :=
                ⟨fun g => EqvGen.trans _ _ _ g (EqvGen.symm _ _ ed),fun g => EqvGen.trans _ _ _ g ed⟩
              simp [β,py,pz,iff]
            · simp [β,e]
          simp [eq]
        · have zero := le_antisymm (le_of_not_gt h) (mul_nonneg (prod_nonneg fun j _ => (C j).nonneg _ _) (st.1 y z))
          simp [zero]
      simp_rw [each]; rw [sum_comm]; simp only [law,DMC.sum_one]
    · intro u z zero; simp [β,zero]
end
end NoisyOWMPC.Necessity

end

section
namespace NoisyOWMPC.Necessity
open Classical Finset AccessGap
noncomputable section
variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ j,Fintype (Y j)]
variable (C : ∀ j,DMC X (Y j)) (i : Fin k)

theorem projection_exact : ExactKernel C i (fun y z => if y i=z then 1 else 0) := by
  refine ⟨⟨fun _ _ => by dsimp only; split <;> norm_num,fun _ => by simp⟩,?_⟩
  intro x z
  let f := fun v : Y i × ZOut Y i => ((C i).P x v.1*otherP C i x v.2)*(if v.1=z then 1 else 0)
  have eq y : jointP C x y * (if y i=z then (1:ℝ) else 0) = f (splitOutputs i Y y) := by
    rw [joint_factor (i:=i)]; rfl
  simp_rw [eq]; rw [Equiv.sum_comp,Fintype.sum_prod_type]
  have one : ∑ v,otherP C i x v=1 := by unfold otherP; rw [← Fintype.prod_sum]; simp [DMC.sum_one]
  simp [f,mul_ite,Finset.sum_ite_irrel,← mul_sum,one]

private theorem midpoint (K L) (hK : ExactKernel C i K) (hL : ExactKernel C i L) :
    ExactKernel C i (fun y z => (K y z+L y z)/2) := by
  refine ⟨⟨fun a b => by linarith [hK.1.1 a b,hL.1.1 a b],?_⟩,?_⟩
  · intro y; rw [← sum_div,sum_add_distrib,hK.1.2,hL.1.2]; norm_num
  · intro x z; simp only [← mul_div_assoc,mul_add,← sum_div,sum_add_distrib,hK.2,hL.2]; ring

/-- One receiver kernel simultaneously realizes every coordinate that can be
positive in any channel-preserving kernel. It is independent of the input. -/
theorem exists_max_kernel : ∃ K, ExactKernel C i K ∧ ∀ L, ExactKernel C i L →
    ∀ y z,0 < L y z → 0 < K y z := by
  let B := ((∀ j,Y j) × Y i)
  have cover (S : Finset B) : ∃ K, ExactKernel C i K ∧ ∀ p ∈ S, ∀ L, ExactKernel C i L →
      0 < L p.1 p.2 → 0 < K p.1 p.2 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨_,projection_exact C i,by simp⟩
    | insert p S _ ih =>
      obtain ⟨K,hK,old⟩ := ih
      by_cases possible : ∃ L, ExactKernel C i L ∧ 0 < L p.1 p.2
      · obtain ⟨L,hL,hp⟩ := possible
        refine ⟨_,midpoint C i K L hK hL,?_⟩
        intro q mem T hT pos
        rcases mem_insert.mp mem with rfl|inside
        · linarith [hK.1.1 q.1 q.2]
        · linarith [old q inside T hT pos,hL.1.1 q.1 q.2]
      · refine ⟨K,hK,?_⟩
        intro q mem T hT pos
        rcases mem_insert.mp mem with rfl|inside
        · exact (possible ⟨T,hT,pos⟩).elim
        · exact old q inside T hT pos
  obtain ⟨K,hK,H⟩ := cover univ
  exact ⟨K,hK,fun L hL y z => H (y,z) (mem_univ _) L hL⟩

def coupling (K : (∀ j,Y j) → Y i → ℝ) (x : X) (a b : Y i) :=
  ∑ y,if y i=a then jointP C x y*K y b else 0

theorem coupling_pos (K : (∀ j,Y j) → Y i → ℝ) (hK : ExactKernel C i K) (x : X) (a b : Y i) :
    0 < coupling C i K x a b ↔ ∃ y, y i=a ∧ 0 < jointP C x y ∧ 0 < K y b := by
  have nn y : 0 ≤ jointP C x y := prod_nonneg fun j _ => (C j).nonneg _ _
  unfold coupling; rw [sum_pos_iff_of_nonneg (fun y _ => by split <;> first | exact mul_nonneg (nn y) (hK.1.1 _ _) | exact le_rfl)]
  constructor
  · rintro ⟨y,_,pos⟩; split at pos
    · rename_i h; exact ⟨y,h,pos_of_mul_pos_left pos (hK.1.1 _ _),pos_of_mul_pos_right pos (nn y)⟩
    · linarith
  · rintro ⟨y,h,a',b'⟩; exact ⟨y,mem_univ _,by rw [if_pos h]; exact mul_pos a' b'⟩

theorem coupling_marginals (K : (∀ j,Y j) → Y i → ℝ) (hK : ExactKernel C i K) (x : X) :
    (∀ a,∑ b,coupling C i K x a b=(C i).P x a) ∧ (∀ b,∑ a,coupling C i K x a b=(C i).P x b) := by
  constructor
  · intro a; unfold coupling; rw [sum_comm,← (projection_exact C i).2 x a]
    apply sum_congr rfl; intro y _; by_cases h : y i=a <;> simp [h,← mul_sum,hK.1.2]
  · intro b; unfold coupling; rw [sum_comm,← hK.2 x b]; simp

theorem max_coupling_graph : ∃ K, ExactKernel C i K ∧
    ∀ x a b,Edge C i x a b ↔ 0 < coupling C i K x a b := by
  obtain ⟨K,hK,all⟩ := exists_max_kernel C i
  refine ⟨K,hK,?_⟩; intro x a b; rw [coupling_pos C i K hK]
  constructor
  · rintro ⟨L,hL,y,h,hy,hz⟩; exact ⟨y,h,hy,all L hL y b hz⟩
  · intro ed; exact ⟨K,hK,ed⟩
end
end NoisyOWMPC.Necessity

end

section
namespace NoisyOWMPC.Necessity
open Classical Finset Relation
noncomputable section
variable {A B : Type} [Fintype A] [Fintype B]

def energy (Q : A → B → ℝ) (f : A → ℝ) (g : B → ℝ) := ∑ a,∑ b,Q a b*(f a-g b)^2

private theorem term_le (Q : A → B → ℝ) (nn : ∀ a b,0 ≤ Q a b) (f : A → ℝ) (g : B → ℝ) a b :
    Q a b*(f a-g b)^2 ≤ energy Q f g :=
  (single_le_sum (f:=fun j => Q a j*(f a-g j)^2) (fun j _ => mul_nonneg (nn _ _) (sq_nonneg _)) (mem_univ b)).trans
    (single_le_sum (f:=fun i => ∑ j,Q i j*(f i-g j)^2)
      (fun i _ => sum_nonneg fun j _ => mul_nonneg (nn _ _) (sq_nonneg _)) (mem_univ a))

private theorem jump (Q : A → A → ℝ) (nn : ∀ a b,0 ≤ Q a b) {a b : A} (e : 0 < Q a b) (f g : A → ℝ) :
    (f a-g b)^2 ≤ (Q a b)⁻¹ * energy Q f g := by
  rw [← div_eq_inv_mul,le_div_iff₀ e,mul_comm]; exact term_le Q nn f g a b

private theorem path_bound (Q : A → A → ℝ) (nn : ∀ a b,0 ≤ Q a b)
    (loop : ∀ a b,0 < Q a b → 0 < Q a a) {a b : A} (path : EqvGen (fun a b => 0 < Q a b) a b) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ f g : A → ℝ, (g a-g b)^2 ≤ H*energy Q f g := by
  induction path with
  | refl => exact ⟨0,le_rfl,by simp⟩
  | rel u v h =>
    refine ⟨2*((Q u u)⁻¹+(Q u v)⁻¹),by have := loop u v h; positivity,?_⟩
    intro f g
    nlinarith [jump Q nn (loop u v h) f g,jump Q nn h f g,sq_nonneg ((f u-g u)+(f u-g v))]
  | symm u v _ ih =>
    obtain ⟨H,hH,h⟩ := ih; exact ⟨H,hH,fun f g => by nlinarith only [h f g]⟩
  | trans u v w _ _ ih ik =>
    obtain ⟨H,hH,h⟩ := ih; obtain ⟨J,hJ,j⟩ := ik
    refine ⟨2*(H+J),by positivity,?_⟩; intro f g
    nlinarith only [h f g,j f g,sq_nonneg ((g u-g v)-(g v-g w))]

theorem comparison_of_connected (p : A → ℝ) (Q : A → A → ℝ) (hp : ∀ a,0 ≤ p a)
    (nn : ∀ a b,0 ≤ Q a b) (loop : ∀ a,0 < p a → 0 < Q a a)
    (row : ∀ a, ∑ b,Q a b=p a)
    (conn : ∀ a b,0 < p a → 0 < p b → EqvGen (fun a b => 0 < Q a b) a b) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ f g : A → ℝ, energy (fun a b => p a*p b) f g ≤ H*energy Q f g := by
  have diag a b (h : 0 < Q a b) := loop a (h.trans_le ((single_le_sum (fun j _ => nn a j) (mem_univ b)).trans_eq (row a)))
  have cell a b : ∃ H : ℝ,0 ≤ H ∧ ∀ f g : A → ℝ,p a*p b*(f a-g b)^2 ≤ H*energy Q f g := by
    by_cases pos : 0 < p a*p b
    · have ha := pos_of_mul_pos_left pos (hp b)
      obtain ⟨H,hH,h⟩ := path_bound Q nn diag (conn a b ha (pos_of_mul_pos_right pos (hp a)))
      have hloop := loop a ha
      refine ⟨p a*p b*(2*((Q a a)⁻¹+H)),by positivity,?_⟩
      intro f g; rw [mul_assoc (p a*p b)]
      apply mul_le_mul_of_nonneg_left _ pos.le
      nlinarith only [jump Q nn hloop f g,h f g,sq_nonneg ((f a-g a)-(g a-g b))]
    · have z := le_antisymm (le_of_not_gt pos) (mul_nonneg (hp _) (hp _))
      exact ⟨0,le_rfl,by simp [z]⟩
  choose H hn hb using cell
  refine ⟨max 1 (∑ a,∑ b,H a b),le_max_left ..,?_⟩
  intro f g
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right 1 _) (sum_nonneg fun a _ => sum_nonneg fun b _ =>
    mul_nonneg (nn a b) (sq_nonneg (f a-g b))))
  simp_rw [sum_mul]; exact sum_le_sum fun a _ => sum_le_sum fun b _ => hb a b f g
end
end NoisyOWMPC.Necessity

end

section
namespace NoisyOWMPC.Necessity
open Classical Finset
noncomputable section
variable {A B : Type} [Fintype A] [Fintype B]

def avg (p : A → ℝ) (f : A → ℝ) := ∑ a,p a*f a
def variance (p : A → ℝ) (f : A → ℝ) := avg p (fun a => (f a)^2) - (avg p f)^2
def Gap (p : A → ℝ) (Q : A → A → ℝ) (c : ℝ) :=
  ∀ f g : A → ℝ, c*(variance p f+variance p g)+(avg p f-avg p g)^2 ≤ energy Q f g

def Law (p : A → ℝ) := (∀ a,0 ≤ p a) ∧ ∑ a,p a=1
def Joining (p : A → ℝ) (Q : A → A → ℝ) :=
  (∀ a b,0 ≤ Q a b) ∧ (∀ a,∑ b,Q a b=p a) ∧ (∀ b,∑ a,Q a b=p b)

def weighted (Q : A → A → ℝ) (v : A → A → ℝ) := ∑ a,∑ b,Q a b*v a b

theorem weighted_add (Q : A → A → ℝ) (u v : A → A → ℝ) :
    weighted Q (fun a b => u a b+v a b) = weighted Q u+weighted Q v := by simp [weighted,mul_add,sum_add_distrib]

theorem weighted_scale (Q : A → A → ℝ) (k : ℝ) (u : A → A → ℝ) :
    weighted Q (fun a b => k*u a b) = k*weighted Q u := by
  unfold weighted; simp_rw [mul_left_comm _ k,← mul_sum]

theorem weighted_left (p : A → ℝ) (Q : A → A → ℝ) (hQ : Joining p Q) (f : A → ℝ) :
    weighted Q (fun a _ => f a) = avg p f := by simp [weighted,avg,← sum_mul,hQ.2.1]

theorem weighted_right (p : A → ℝ) (Q : A → A → ℝ) (hQ : Joining p Q) (g : A → ℝ) :
    weighted Q (fun _ b => g b) = avg p g := by
  unfold weighted; rw [sum_comm]; simp [avg,← sum_mul,hQ.2.2]

theorem independent_joining (p : A → ℝ) (hp : Law p) : Joining p (fun a b => p a*p b) :=
  ⟨fun a b => mul_nonneg (hp.1 _) (hp.1 _),fun a => by simp [← mul_sum,hp.2],
    fun b => by simp [← sum_mul,hp.2]⟩

theorem independent_energy (p : A → ℝ) (hp : Law p) (f g : A → ℝ) :
    energy (fun a b => p a*p b) f g = variance p f+variance p g+(avg p f-avg p g)^2 := by
  have h (a b) : p a*p b*(f a-g b)^2 =
      p a*p b*(f a)^2+p a*p b*(g b)^2-2*((p a*f a)*(p b*g b)) := by ring
  have L := weighted_left p _ (independent_joining p hp) (fun a => (f a)^2)
  have R := weighted_right p _ (independent_joining p hp) (fun b => (g b)^2)
  unfold weighted at L R
  simp only [energy,h,sum_sub_distrib,sum_add_distrib,L,R,← mul_sum,← sum_mul,variance,avg,hp.2,mul_one]
  ring

private theorem energy_shift (p : A → ℝ) (hp : Law p) (Q : A → A → ℝ) (hQ : Joining p Q) (f g : A → ℝ) :
    energy Q (fun a => f a-avg p f) (fun b => g b-avg p g) =
      energy Q f g - (avg p f-avg p g)^2 := by
  let d := avg p f-avg p g
  have eq : (fun a b => ((f a-avg p f)-(g b-avg p g))^2) =
      fun a b => (f a-g b)^2+((-2*d)*f a+(2*d*g b+d^2*1)) := by funext a b; dsimp [d]; ring
  change weighted Q _ = _
  rw [eq,weighted_add,weighted_add,weighted_scale,weighted_add,weighted_scale,weighted_scale,
    weighted_left p Q hQ f,weighted_right p Q hQ g,weighted_left p Q hQ (fun _ => 1)]
  have one : avg p (fun _ => 1)=1 := by simp [avg,hp.2]
  rw [one]; change energy Q f g + _ = _; dsimp [d]; ring

theorem gap_of_comparison (p : A → ℝ) (hp : Law p) (Q : A → A → ℝ) (hQ : Joining p Q)
    (H : ℝ) (hH : 0 < H) (bound : ∀ f g,energy (fun a b => p a*p b) f g ≤ H*energy Q f g) :
    Gap p Q H⁻¹ := by
  intro f g
  have h := bound (fun a => f a-avg p f) (fun b => g b-avg p g)
  rw [energy_shift p hp _ (independent_joining p hp),energy_shift p hp Q hQ,independent_energy p hp] at h
  have hh := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hH.le)
  rw [← mul_assoc,inv_mul_cancel₀ hH.ne',one_mul] at hh
  linarith only [hh]
end
end NoisyOWMPC.Necessity

end

section
namespace NoisyOWMPC.Necessity
open Classical Finset
noncomputable section
variable {A B : Type} [Fintype A] [Fintype B]

def prodLaw (p : A → ℝ) (r : B → ℝ) (a : A × B) := p a.1*r a.2
def prodJoint (Q : A → A → ℝ) (R : B → B → ℝ) (u v : A × B) := Q u.1 v.1 * R u.2 v.2
theorem prod_avg (p : A → ℝ) (r : B → ℝ) (f : A × B → ℝ) :
    avg (prodLaw p r) f = avg p (fun a => avg r (fun b => f (a,b))) := by
  simp [avg,prodLaw,Fintype.sum_prod_type,mul_assoc,mul_sum]

theorem total_variance (p : A → ℝ) (r : B → ℝ) (f : A × B → ℝ) :
    variance (prodLaw p r) f = avg p (fun a => variance r (fun b => f (a,b))) +
      variance p (fun a => avg r (fun b => f (a,b))) := by
  simp only [variance,prod_avg]; simp only [avg,mul_sub,sum_sub_distrib]; ring

theorem prod_energy (Q : A → A → ℝ) (R : B → B → ℝ) (f g : A × B → ℝ) :
    energy (prodJoint Q R) f g = weighted Q (fun a a' =>
      energy R (fun b => f (a,b)) (fun b => g (a',b))) := by
  simp only [energy,weighted,Fintype.sum_prod_type,prodJoint,mul_assoc,mul_sum]
  apply sum_congr rfl; intro a _; rw [sum_comm]

theorem tensor_gap (p : A → ℝ) (r : B → ℝ) (Q : A → A → ℝ) (R : B → B → ℝ)
    (hq : Joining p Q) (c : ℝ) (h : Gap p Q c) (h' : Gap r R c) :
    Gap (prodLaw p r) (prodJoint Q R) c := by
  intro f g
  let F := fun a => avg r (fun b => f (a,b))
  let G := fun a => avg r (fun b => g (a,b))
  let V := fun a => variance r (fun b => f (a,b))
  let U := fun a => variance r (fun b => g (a,b))
  have outer := h F G
  have H : weighted Q (fun a a' => c*(V a+U a')+(F a-G a')^2) ≤ energy (prodJoint Q R) f g := by
    rw [prod_energy]; exact sum_le_sum fun a _ => sum_le_sum fun a' _ =>
      mul_le_mul_of_nonneg_left (h' (fun b => f (a,b)) (fun b => g (a',b))) (hq.1 a a')
  rw [weighted_add,weighted_scale,weighted_add,weighted_left p Q hq V,weighted_right p Q hq U] at H
  change c*(avg p V+avg p U)+energy Q F G ≤ _ at H
  rw [total_variance,total_variance,prod_avg,prod_avg]
  change c*((avg p V+variance p F)+(avg p U+variance p G))+(avg p F-avg p G)^2 ≤ _
  linarith only [outer,H]

theorem joining_prod (p : A → ℝ) (r : B → ℝ) (Q : A → A → ℝ) (R : B → B → ℝ)
    (h : Joining p Q) (g : Joining r R) : Joining (prodLaw p r) (prodJoint Q R) :=
  ⟨fun _ _ => mul_nonneg (h.1 _ _) (g.1 _ _),
    fun a => by simp [prodJoint,prodLaw,Fintype.sum_prod_type,← mul_sum,← sum_mul,h.2.1,g.2.1],
    fun a => by simp [prodJoint,prodLaw,Fintype.sum_prod_type,← mul_sum,← sum_mul,h.2.2,g.2.2]⟩

theorem equiv_gap {p : A → ℝ} {r : B → ℝ} {Q : A → A → ℝ} {R : B → B → ℝ}
    (e : A ≃ B) (law : ∀ a,r (e a)=p a) (joint : ∀ a b,R (e a) (e b)=Q a b) {c : ℝ}
    (h : Gap p Q c) : Gap r R c := by
  have mean (f : B → ℝ) : avg r f = avg p (fun a => f (e a)) := by unfold avg; rw [← Equiv.sum_comp e]; simp only [law]
  have var (f : B → ℝ) : variance r f=variance p (fun a => f (e a)) := by simp only [variance,mean]
  intro f g; rw [var,var,mean,mean]
  apply (h _ _).trans_eq
  unfold energy; conv_rhs => rw [← Equiv.sum_comp e]
  apply sum_congr rfl; intro a _; rw [← Equiv.sum_comp e]; simp only [joint]

end
end NoisyOWMPC.Necessity

end

section
namespace NoisyOWMPC.Necessity
open Classical Finset Relation
noncomputable section
variable {A X : Type} [Fintype A] [Fintype X]

def blockLaw (p : X → A → ℝ) {n : ℕ} (x : Fin n → X) (u : Fin n → A) := ∏ s,p (x s) (u s)
def blockJoint (Q : X → A → A → ℝ) {n : ℕ} (x : Fin n → X) (u v : Fin n → A) := ∏ s,Q (x s) (u s) (v s)

theorem word_gap (p : X → A → ℝ) (Q : X → A → A → ℝ) (c : ℝ)
    (hj : ∀ x,Joining (p x) (Q x)) (one : ∀ x,Gap (p x) (Q x) c) (n : ℕ) (x : Fin n → X) :
    Gap (blockLaw p x) (blockJoint Q x) c := by
  induction n with
  | zero => intro f g; simp [blockLaw,blockJoint,variance,avg,energy]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => A)
    let rest := fun s => x (Fin.succ s)
    apply equiv_gap e (p:=prodLaw (p (x 0)) (blockLaw p rest))
      (Q:=prodJoint (Q (x 0)) (blockJoint Q rest))
    · rintro ⟨a,w⟩; simp [blockLaw,prodLaw,e,rest,Fin.prod_univ_succ,Fin.consEquiv]
    · rintro ⟨a,w⟩ ⟨b,v⟩; simp [blockJoint,prodJoint,e,rest,Fin.prod_univ_succ,Fin.consEquiv]
    · exact tensor_gap _ _ _ _ (hj _) c (one _) (ih rest)

variable {k : ℕ} {Y : Fin k → Type} [∀ j,Fintype (Y j)]
variable (C : ∀ j,DMC X (Y j)) (i : Fin k)

theorem connected_channel_gap (unsplit : ¬ SplitSupport C i) :
    ∃ K, ExactKernel C i K ∧ ∃ c : ℝ,0 < c ∧ ∀ n (x : Fin n → X),
      Gap (blockLaw (C i).P x) (blockJoint (coupling C i K) x) c := by
  obtain ⟨K,hK,edges⟩ := max_coupling_graph C i
  let p := (C i).P
  let Q := coupling C i K
  have hj x : Joining (p x) (Q x) := ⟨fun a b => sum_nonneg (fun y _ => by
    split <;> first | exact mul_nonneg (prod_nonneg fun j _ => (C j).nonneg _ _) (hK.1.1 _ _) | exact le_rfl),
    coupling_marginals C i K hK x⟩
  have loop x a (pos : 0 < p x a) : 0 < Q x a a := by
    apply (edges x a a).mp
    let I := fun (y : ∀ j,Y j) (z : Y i) => if y i=z then (1:ℝ) else 0
    have hI : ExactKernel C i I := projection_exact C i
    have mass : 0 < ∑ y,jointP C x y*I y a := by rw [hI.2]; exact pos
    change 0 < ∑ y,jointP C x y*I y a at mass
    obtain ⟨y,_,hy⟩ := (sum_pos_iff_of_nonneg (fun y _ => mul_nonneg
      (show 0 ≤ jointP C x y from prod_nonneg fun j _ => (C j).nonneg _ _) (hI.1.1 y a))).mp mass
    have hz := pos_of_mul_pos_right hy (show 0 ≤ jointP C x y from prod_nonneg fun j _ => (C j).nonneg _ _)
    have eq : y i=a := by by_contra h; simp [I,h] at hz
    exact ⟨I,hI,y,eq,pos_of_mul_pos_left hy (hI.1.1 y a),hz⟩
  have conn x a b (ha : 0 < p x a) (hb : 0 < p x b) : EqvGen (fun a b => 0 < Q x a b) a b := by
    apply EqvGen.mono (fun u v => (edges x u v).mp)
    by_contra h; exact unsplit ⟨x,a,b,ha,hb,h⟩
  have atX x := comparison_of_connected (p x) (Q x) ((C i).nonneg x) (hj x).1 (loop x) (hj x).2.1 (conn x)
  choose H hH bound using atX
  let J := 1+∑ x,H x
  have nn x : 0 ≤ H x := le_trans zero_le_one (hH x)
  have jp : 0 < J := by dsimp [J]; linarith [sum_nonneg (s:=univ) (fun x _ => nn x)]
  refine ⟨K,hK,J⁻¹,inv_pos.mpr jp,?_⟩
  apply word_gap p Q _ hj
  intro x
  apply gap_of_comparison _ ⟨(C i).nonneg x,(C i).sum_one x⟩ _ (hj x) _ jp
  intro f g; apply (bound x f g).trans
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun a _ => sum_nonneg fun b _ => mul_nonneg ((hj x).1 a b) (sq_nonneg _))
  dsimp [J]; linarith [single_le_sum (fun a _ => nn a) (mem_univ x)]
end
end NoisyOWMPC.Necessity

end

section
namespace NoisyOWMPC.Necessity
open Classical Finset
noncomputable section
variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ j,Fintype (Y j)]
variable (C : ∀ j,DMC X (Y j)) (i : Fin k)

def disagreement {A : Type} [Fintype A] (Q : A → A → ℝ) (b : A → Bool) :=
  ∑ u,∑ v,Q u v*(if b u=b v then (0:ℝ) else 1)

theorem bit_energy {A : Type} [Fintype A] (Q : A → A → ℝ) (b : A → Bool) :
    disagreement Q b = energy Q (fun u => if b u then 1 else 0) (fun u => if b u then 1 else 0) := by
  apply sum_congr rfl; intro u _; apply sum_congr rfl; intro v _
  cases h : b u <;> cases g : b v <;> simp [h,g]

theorem block_coupling_law (K : (∀ j,Y j) → Y i → ℝ) {n : ℕ} (x : Fin n → X)
    (F : (Fin n → Y i) → (Fin n → Y i) → ℝ) :
    weighted (blockJoint (coupling C i K) x) F =
      ∑ w : Fin n → ∀ j,Y j, (∏ s,jointP C (x s) (w s)) *
        ∑ v : Fin n → Y i,(∏ s,K (w s) (v s))*F (fun s => w s i) v := by
  have point (u v : Fin n → Y i) :
      blockJoint (coupling C i K) x u v =
        ∑ w : Fin n → ∀ j,Y j, if (fun s => w s i)=u then
          (∏ s,jointP C (x s) (w s))*(∏ s,K (w s) (v s)) else 0 := by
    unfold blockJoint coupling; rw [Fintype.prod_sum]
    apply sum_congr rfl; intro w _
    rw [Fintype.prod_ite_zero,prod_mul_distrib]; simp only [funext_iff]; by_cases h : ∀ s,w s i=u s <;> simp [h]
  unfold weighted; simp_rw [point,sum_mul]
  conv_lhs => arg 2; intro u; rw [sum_comm]
  rw [sum_comm]; apply sum_congr rfl; intro w _
  rw [sum_comm,mul_sum]; apply sum_congr rfl; intro v _
  simp [ite_mul,mul_assoc]

def stable_decoder_property :=
  ∀ K,ExactKernel C i K → ∀ ε : ℝ,0 < ε →
    ∃ (n : ℕ) (x : Fin n → X) (b : (Fin n → Y i) → Bool),
      disagreement (blockJoint (coupling C i K) x) b <
        ε * disagreement (fun u v => blockLaw (C i).P x u * blockLaw (C i).P x v) b

theorem noise_of_stable_decoders (st : stable_decoder_property C i) : ∃ β,NoisePreservingAt C i β := by
  apply (noise_iff_split C i).mpr
  by_contra unsplit
  obtain ⟨K,hK,c,hc,all⟩ := connected_channel_gap C i unsplit
  obtain ⟨n,x,b,bad⟩ := st K hK c hc
  let p := blockLaw (C i).P x
  have hp : Law p := ⟨fun u => prod_nonneg (fun j _ => (C i).nonneg _ _),by
    dsimp [p,blockLaw]; rw [← Fintype.prod_sum]; simp [(C i).sum_one]⟩
  let f := fun u => if b u then (1:ℝ) else 0
  have gap := all n x f f
  rw [bit_energy,bit_energy,independent_energy p hp] at bad
  simp only [sub_self,zero_pow (by decide : 2 ≠ 0),add_zero] at gap bad
  exact (not_lt_of_ge gap) bad
end
end NoisyOWMPC.Necessity

end

section
namespace NoisyOWMPC.Necessity
open Classical Finset Relation
noncomputable section
variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ j,Fintype (Y j)]
variable (C : ∀ j,DMC X (Y j)) (i : Fin k)

theorem stable_decoders_iff : stable_decoder_property C i ↔ ∃ β,NoisePreservingAt C i β := by
  refine ⟨noise_of_stable_decoders C i,?_⟩
  intro bits
  obtain ⟨x,a,b,pa,pb,sep⟩ := (noise_iff_split C i).mp bits
  intro K hk ε he
  let f (z : Y i) := decide (EqvGen (Edge C i x) a z)
  let B := fun z : Fin 1 → Y i => f (z 0)
  let word := fun _ : Fin 1 => x
  refine ⟨1,word,B,?_⟩
  have prob u : blockLaw (C i).P word u = (C i).P x (u 0) := by simp [blockLaw,word,Fin.prod_univ_succ]
  have real0 : disagreement (blockJoint (coupling C i K) word) B=0 := by
    apply sum_eq_zero; intro u _; apply sum_eq_zero; intro v _
    have eq : blockJoint (coupling C i K) word u v=coupling C i K x (u 0) (v 0) := by
      simp [blockJoint,word,Fin.prod_univ_succ]
    rw [eq]; by_cases nz : 0 < coupling C i K x (u 0) (v 0)
    · obtain ⟨y,hy,hp,hz⟩ := (coupling_pos C i K hk x _ _).mp nz
      have ed : EqvGen (Edge C i x) (u 0) (v 0) := EqvGen.rel _ _ ⟨K,hk,y,hy,hp,hz⟩
      have iff : EqvGen (Edge C i x) a (u 0) ↔ EqvGen (Edge C i x) a (v 0) :=
        ⟨fun g => EqvGen.trans _ _ _ g ed,fun g => EqvGen.trans _ _ _ g (EqvGen.symm _ _ ed)⟩
      simp [B,f,iff]
    · have z : coupling C i K x (u 0) (v 0)=0 := le_antisymm (le_of_not_gt nz) (sum_nonneg fun y _ => by
        split <;> first | exact mul_nonneg (prod_nonneg fun j _ => (C j).nonneg _ _) (hk.1.1 _ _) | exact le_rfl)
      simp [z]
  rw [real0]; apply mul_pos he
  let H := fun (u v : Fin 1 → Y i) => (C i).P x (u 0)*(C i).P x (v 0)*(if B u=B v then (0:ℝ) else 1)
  have nn u v : 0 ≤ H u v := by dsimp [H]; split <;> simp [(C i).nonneg,mul_nonneg]
  have pos : 0 < H (fun _ => a) (fun _ => b) := by simp [H,B,f,EqvGen.refl,sep,mul_pos pa pb]
  unfold disagreement; simp_rw [prob]
  exact pos.trans_le ((single_le_sum (fun v _ => nn (fun _ => a) v) (mem_univ (fun _ => b))).trans
    (single_le_sum (fun u _ => sum_nonneg fun v _ => nn u v) (mem_univ (fun _ => a))))
end
end NoisyOWMPC.Necessity

end

section
namespace NoisyOWMPC.Necessity
open Classical Finset
noncomputable section

abbrev Reply := Bool × Bool
def payload (x : Bool × Bool) (b : Bool) := if b then x.2 else x.1
abbrev correctReply (x : Bool × Bool) (z : Reply) := z.2=payload x z.1
def flipScore (x : Bool × Bool) (u v : Reply) : ℤ :=
  if u.1=v.1 then 0 else if correctReply x u ∧ correctReply x v then 1 else -1

/-- In the ideal experiment, a simulator sees one selected payload. For either
selection and every fixing of its coins, the unseen independent bit makes the
signed two-opening test nonpositive on average. -/
theorem hidden_payload (branch : Bool) (S : Bool → Reply × Reply) :
    ∑ x : Bool × Bool,flipScore x (S (payload x branch)).1 (S (payload x branch)).2 ≤ 0 := by
  have cancel (b known : Bool) (u v : Reply) :
      flipScore (if b then (false,known) else (known,false)) u v +
      flipScore (if b then (true,known) else (known,true)) u v ≤ 0 := by
    revert b known u v; decide
  cases branch
  · simpa [Fintype.sum_prod_type,Fintype.sum_bool,payload,add_comm,add_left_comm,add_assoc] using
      add_le_add (cancel false false (S false).1 (S false).2) (cancel false true (S true).1 (S true).2)
  · simpa [Fintype.sum_prod_type,Fintype.sum_bool,payload,add_comm,add_left_comm,add_assoc] using
      add_le_add (cancel true false (S false).1 (S false).2) (cancel true true (S true).1 (S true).2)

theorem flip_le_payoff (x : Bool × Bool) (u v : Reply) :
    (if u.1=v.1 then (0:ℤ) else 1) ≤ flipScore x u v +
      2*((if correctReply x u then 0 else 1)+(if correctReply x v then 0 else 1)) := by
  revert x u v; decide

/-- For transfer from finite protocol experiments, the data include the sender's
input and coins, the public message, and hence its fixed channel word and decoder.
The bound on independently drawn observations concerns the same fixed sender data. -/
theorem stable_of_averaged_tests
    {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ j,Fintype (Y j)]
    (C : ∀ j,DMC X (Y j)) (i : Fin k)
    (tests : ∀ K,ExactKernel C i K → ∀ δ : ℝ,0 < δ →
      ∃ (n m : ℕ) (w : Fin m → ℝ) (x : Fin m → Fin n → X)
        (f : Fin m → (Fin n → Y i) → Bool), (∀ s,0 ≤ w s) ∧
        (∑ s,w s*disagreement (blockJoint (coupling C i K) (x s)) (f s)) ≤ δ ∧
        (1/4:ℝ) ≤ ∑ s,w s*disagreement (fun u v => blockLaw (C i).P (x s) u * blockLaw (C i).P (x s) v) (f s)) :
    stable_decoder_property C i := by
  intro K hK ε he
  obtain ⟨n,m,w,x,f,nn,small,large⟩ := tests K hK (ε/8) (by positivity)
  by_contra! none
  have point s := mul_le_mul_of_nonneg_left (none n (x s) (f s)) (nn s)
  have total := sum_le_sum (s:=univ) (fun s _ => point s)
  simp_rw [mul_left_comm (w _) ε,← mul_sum] at total
  linarith [mul_le_mul_of_nonneg_left large he.le]
end
end NoisyOWMPC.Necessity

end

section
namespace NoisyOWMPC.Necessity
open Classical LaconicBarrier KarpLiptonOM
noncomputable section

private def writer (two : Bool) : OracleTM where
  Γ := Option Bool
  ι := Function.Embedding.refl _
  Q := Fin 6
  q₀ := 0
  qaccept := 4
  qreject := 5
  qquery := 5
  qyes := 4
  qno := 4
  accept_ne_reject := by decide
  δ := fun q _ _ => if q=0 then (1,(none,.left),(none,.left)) else
    if q=1 then (if two then 2 else 3,(some (some true),.left),(none,.left)) else
    if q=2 then (3,(some (some true),.left),(none,.left)) else
    (4,(none,.right),(none,.right))

private theorem length_param (two : Bool) : PolyParam (fun _ => if two then 2 else 1) := by
  refine ⟨⟨1,fun l => by cases two <;> simp <;> omega⟩,2,writer two,?_⟩
  intro l
  let M := writer two
  let w := tupleEnc [unary l]
  let cfg := M.run ∅ 4 (M.init w)
  have result : cfg.state=M.qaccept ∧ cfg.work.bits M.ι=unary (if two then 2 else 1) := by
    cases two <;> simp [cfg,M,writer,OracleTM.run,OracleTM.init,OracleTM.step,Tape.move,Tape.bits,
      Function.iterate_succ_apply',unary,List.replicate_succ] <;> simp [List.takeWhile_cons] <;> first | exact ⟨_, rfl, rfl⟩ | rfl | decide
  let t := (w.length+2)^2
  have le : 4 ≤ t := by exact Nat.pow_le_pow_left (by omega : 2 ≤ w.length+2) 2
  have fixed : M.step ∅ cfg=cfg := by simp [OracleTM.step,result.1]
  have doneAt : M.run ∅ t (M.init w)=cfg := by
    rw [show t=(t-4)+4 by omega,OracleTM.run,Function.iterate_add_apply]
    exact Function.iterate_fixed fixed _
  change ((M.run ∅ t (M.init w)).state=M.qaccept ∨ (M.run ∅ t (M.init w)).state=M.qreject) ∧ (M.run ∅ t (M.init w)).work.bits M.ι=_
  rw [doneAt]; exact ⟨Or.inl result.1,result.2⟩

def randomOT {k : ℕ} (i : Fin k) : Functionality k where
  lx _ := 2
  r _ _ := 1
  lo _ _ := 2
  f _ j x ρ := fun b => if b=0 then ρ 0 else if j=i then (if ρ 0 then x 1 else x 0) else ρ 0

private def muxCircuit (useData : Bool) : MCircuit 3 where
  base := ⟨[.not 2,.and 0 3,.and 1 2,.or 4 5],by decide⟩
  outs := [2,if useData then 6 else 2]
  outs_wf := by cases useData <;> decide

theorem randomOT_poly {k : ℕ} (i : Fin k) : (randomOT i).IsPolyCircuit := by
  refine ⟨length_param true,fun _ => length_param false,fun _ => length_param true,3,?_⟩
  intro l j; refine ⟨muxCircuit (decide (j=i)),?_,?_⟩
  · change 4+2 ≤ (l+2)^3; exact (by decide : 4+2 ≤ 2^3).trans (Nat.pow_le_pow_left (by omega) 3)
  · intro (x : Fin 2 → Bool) (ρ : Fin 1 → Bool)
    by_cases h : j=i <;> cases h₀ : x 0 <;> cases h₁ : x 1 <;> cases hr : ρ 0 <;>
      simp [muxCircuit,randomOT,MCircuit.eval,MCircuit.wires,bits,List.ofFn_succ,h,h₀,h₁,hr,Fin.succ_zero_eq_one]
end
end NoisyOWMPC.Necessity

end

section
namespace NoisyOWMPC.Necessity
open Classical Finset Filter Topology
noncomputable section
variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ j,Fintype (Y j)]
variable (C : ∀ j,DMC X (Y j)) (i : Fin k)

def recvChoice (P : Protocol k X Y (randomOT i)) (l : ℕ) (τ : Fin (P.L l) → Bool)
    (v : Fin (P.N l) → Y i) : Bool :=
  match P.recv l i τ v with
  | some b => b (0 : Fin 2)
  | none => false

/-- The remaining protocol-to-decoder step uses only random one-out-of-two OT,
correctness, sender-alone security and security for all receivers together. -/
def OTTransfer : Prop :=
  ∀ P : Protocol k X Y (randomOT i), P.IsEfficient →
    (∃ e : ℕ → ℝ,Tendsto e atTop (𝓝 0) ∧ P.CorrErr C e) →
    (∃ e : ℕ → ℝ,Tendsto e atTop (𝓝 0) ∧ P.SecErr C true ∅ e) →
    (∃ e : ℕ → ℝ,Tendsto e atTop (𝓝 0) ∧ P.SecErr C false univ e) →
    ∀ K,ExactKernel C i K → ∀ δ : ℝ,0 < δ →
    ∃ (l m : ℕ) (w : Fin m → ℝ) (inputs : Fin m → Fin 2 → Bool) (coins : Fin m → P.RS l),
      let send := fun s => P.send l (inputs s) (coins s)
      let x := fun s => (send s).2
      let b := fun s => recvChoice i P l (send s).1
      Law w ∧ (∑ s,w s*disagreement (blockJoint (coupling C i K) (x s)) (b s)) ≤ δ ∧
        (1/4:ℝ) ≤ ∑ s,w s*disagreement (fun u v => blockLaw (C i).P (x s) u * blockLaw (C i).P (x s) v) (b s)
end
end NoisyOWMPC.Necessity
namespace NoisyOWMPC.Supplement

open Filter Topology

/-- Conditional reduction of Theorem 6.2 to the random-OT transfer property. -/
theorem theorem_6_2_of_OT_transfer {k : ℕ} (hk : 1 ≤ k) {X : Type} [Fintype X] {Y : Fin k → Type}
    [∀ i, Fintype (Y i)] (C : ∀ i, DMC X (Y i))
    (transfer : ∀ i,Necessity.OTTransfer C i)
    (hreal : ∀ F : Functionality k, F.IsPolyCircuit → ∃ P : Protocol k X Y F, P.IsEfficient ∧
      (∃ εcor : ℕ → ℝ, Tendsto εcor atTop (𝓝 0) ∧ P.CorrErr C εcor) ∧
      ∀ (withS : Bool) (J : Finset (Fin k)),
        ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ P.SecErr C withS J ε) :
    ∃ β : ∀ i, X → Y i → Bool, NoisePreserving C β := by
  classical
  have one (i : Fin k) : ∃ b,NoisePreservingAt C i b := by
    obtain ⟨P,eff,corr,sec⟩ := hreal (Necessity.randomOT i) (Necessity.randomOT_poly i)
    apply Necessity.noise_of_stable_decoders C i
    apply Necessity.stable_of_averaged_tests C i
    intro K hK δ hδ
    obtain ⟨l,m,w,input,coins,hw,small,large⟩ :=
      transfer i P eff corr (sec true ∅) (sec false Finset.univ) K hK δ hδ
    exact ⟨P.N l,m,w,(fun s => (P.send l (input s) (coins s)).2),
      (fun s => Necessity.recvChoice i P l (P.send l (input s) (coins s)).1),hw.1,small,large⟩
  choose β hβ using one
  exact ⟨β,hβ⟩

end NoisyOWMPC.Supplement


end

section
namespace NoisyOWMPC.Necessity
open Classical Finset
noncomputable section
variable {A S : Type} [Fintype A] [Fintype S]

def wrong (x : Bool × Bool) (r : Reply) : ℝ := if correctReply x r then 0 else 1

theorem payoff_bound (p : A → ℝ) (Q : A → A → ℝ) (h : Joining p Q)
    (x : Bool × Bool) (r : A → Reply) :
    disagreement Q (fun u => (r u).1) ≤ weighted Q (fun u v => (flipScore x (r u) (r v):ℝ)) +
      4*avg p (fun u => wrong x (r u)) := by
  let W := fun u => wrong x (r u)
  have hh : disagreement Q (fun u => (r u).1) ≤ weighted Q (fun u v =>
      (flipScore x (r u) (r v):ℝ)+2*(W u+W v)) := by
    apply sum_le_sum; intro u _; apply sum_le_sum; intro v _
    apply mul_le_mul_of_nonneg_left _ (h.1 u v)
    dsimp [W,wrong]; exact_mod_cast flip_le_payoff x (r u) (r v)
  rw [weighted_add,weighted_scale,weighted_add,weighted_left p Q h W,weighted_right p Q h W] at hh
  linarith only [hh]

theorem independent_agreement (p : A → ℝ) (hp : Law p) (b : A → Bool) :
    disagreement (fun u v => p u*p v) b +
      weighted (fun u v => p u*p v) (fun u v => if b u=b v then 1 else 0)=1 := by
  unfold disagreement weighted; rw [← sum_add_distrib]
  calc
    _ = ∑ u,∑ v,p u*p v := by
      apply sum_congr rfl; intro u _; rw [← sum_add_distrib]
      apply sum_congr rfl; intro v _; split <;> simp_all
    _ = 1 := by simp [← mul_sum,hp.2]

theorem receiver_sender_tests (W : S → ℝ) (hw : Law W) (p : S → A → ℝ)
    (Q : S → A → A → ℝ) (hp : ∀ s,Law (p s)) (hj : ∀ s,Joining (p s) (Q s))
    (x : S → Bool × Bool) (r : S → A → Reply) (η : ℝ) (quarter : η ≤ 1/4)
    (corr : (∑ s,W s*avg (p s) (fun u => wrong (x s) (r s u))) ≤ η)
    (recv : (∑ s,W s*weighted (Q s) (fun u v => (flipScore (x s) (r s u) (r s v):ℝ))) ≤ η)
    (send : (∑ s,W s*weighted (fun u v => p s u*p s v) (fun u v => if (r s u).1=(r s v).1 then 1 else 0)) ≤ 1/2+η) :
    (∑ s,W s*disagreement (Q s) (fun u => (r s u).1)) ≤ 5*η ∧
      (1/4:ℝ) ≤ ∑ s,W s*disagreement (fun u v => p s u*p s v) (fun u => (r s u).1) := by
  constructor
  · have bounds := sum_le_sum (s:=univ) (fun s _ =>
      mul_le_mul_of_nonneg_left (payoff_bound (p s) (Q s) (hj s) (x s) (r s)) (hw.1 s))
    simp_rw [mul_add,mul_left_comm (W _) 4,sum_add_distrib,← mul_sum] at bounds
    linarith only [bounds,corr,recv]
  · have bounds := sum_congr (s₁:=univ) rfl (fun s _ =>
      congrArg (fun a : ℝ => W s*a) (independent_agreement (p s) (hp s) (fun u => (r s u).1)))
    simp only [mul_add,sum_add_distrib,mul_one,hw.2] at bounds
    linarith only [send,bounds,quarter]
end
end NoisyOWMPC.Necessity

end

section
namespace NoisyOWMPC.Necessity
open Classical Finset Filter Topology
noncomputable section
variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ j,Fintype (Y j)]
variable (C : ∀ j,DMC X (Y j)) (i : Fin k)

def readReply (P : Protocol k X Y (randomOT i)) (l : ℕ) (τ : Fin (P.L l) → Bool)
    (u : Fin (P.N l) → Y i) : Reply :=
  (recvChoice i P l τ u,match P.recv l i τ u with
   | some v => v (1 : Fin 2)
   | none => false)

def OTSecurityTests : Prop :=
  ∀ P : Protocol k X Y (randomOT i), P.IsEfficient →
    (∃ e : ℕ → ℝ,Tendsto e atTop (𝓝 0) ∧ P.CorrErr C e) →
    (∃ e : ℕ → ℝ,Tendsto e atTop (𝓝 0) ∧ P.SecErr C true ∅ e) →
    (∃ e : ℕ → ℝ,Tendsto e atTop (𝓝 0) ∧ P.SecErr C false univ e) →
    ∀ K,ExactKernel C i K → ∀ η : ℝ,0 < η →
    ∃ (l m : ℕ) (w : Fin m → ℝ) (inputs : Fin m → Fin 2 → Bool) (coins : Fin m → P.RS l),
      let send := fun s => P.send l (inputs s) (coins s)
      let x := fun s => (send s).2
      let r := fun s => readReply i P l (send s).1
      let p := fun s => blockLaw (C i).P (x s)
      let Q := fun s => blockJoint (coupling C i K) (x s)
      let bits := fun s => (inputs s 0,inputs s 1)
      Law w ∧
        (∑ s,w s*avg (p s) (fun u => wrong (bits s) (r s u))) ≤ η ∧
        (∑ s,w s*weighted (Q s) (fun u v => (flipScore (bits s) (r s u) (r s v):ℝ))) ≤ η ∧
        (∑ s,w s*weighted (fun u v => p s u*p s v) (fun u v => if (r s u).1=(r s v).1 then 1 else 0)) ≤ 1/2+η

theorem transfer_of_security_tests (tests : OTSecurityTests C i) : OTTransfer C i := by
  intro P eff cor secS secR K hK δ hδ
  let η : ℝ := min (δ/5) (1/4)
  have pos : 0 < η := lt_min (by positivity) (by norm_num)
  obtain ⟨l,m,w,input,coins,hw,corr,recv,send⟩ := tests P eff cor secS secR K hK η pos
  let d := fun s => P.send l (input s) (coins s)
  let p := fun s => blockLaw (C i).P (d s).2
  let Q := fun s => blockJoint (coupling C i K) (d s).2
  have hp s : Law (p s) := ⟨fun _ => prod_nonneg (fun _ _ => (C i).nonneg _ _),by
    dsimp [p,blockLaw]; rw [← Fintype.prod_sum]; simp [(C i).sum_one]⟩
  have hj s : Joining (p s) (Q s) := by
    refine ⟨fun u v => prod_nonneg (fun t _ => ?_),?_,?_⟩
    · apply sum_nonneg; intro y _; split
      · exact mul_nonneg (prod_nonneg fun j _ => (C j).nonneg _ _) (hK.1.1 _ _)
      · exact le_rfl
    · intro u; dsimp [Q,p,blockJoint,blockLaw]; rw [← Fintype.prod_sum]
      simp [(coupling_marginals C i K hK _).1]
    · intro v; dsimp [Q,p,blockJoint,blockLaw]; rw [← Fintype.prod_sum (fun t a => coupling C i K ((d s).2 t) a (v t))]
      simp [(coupling_marginals C i K hK _).2]
  have est := receiver_sender_tests w hw p Q hp hj (fun s => (input s 0,input s 1))
    (fun s => readReply i P l (d s).1) η (min_le_right _ _) corr recv send
  exact ⟨l,m,w,input,coins,hw,est.1.trans (by linarith only [show η ≤ δ/5 from min_le_left _ _]),est.2⟩
end
end NoisyOWMPC.Necessity
namespace NoisyOWMPC.Supplement
open Filter Topology

/-- The published conclusion follows conditional on the three explicit random-OT test estimates. -/
theorem theorem_6_2_of_security_tests {k : ℕ} (hk : 1 ≤ k) {X : Type} [Fintype X] {Y : Fin k → Type}
    [∀ i, Fintype (Y i)] (C : ∀ i, DMC X (Y i))
    (tests : ∀ i,Necessity.OTSecurityTests C i)
    (hreal : ∀ F : Functionality k, F.IsPolyCircuit → ∃ P : Protocol k X Y F, P.IsEfficient ∧
      (∃ εcor : ℕ → ℝ, Tendsto εcor atTop (𝓝 0) ∧ P.CorrErr C εcor) ∧
      ∀ (withS : Bool) (J : Finset (Fin k)),
        ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ P.SecErr C withS J ε) :
    ∃ β : ∀ i, X → Y i → Bool, NoisePreserving C β :=
  theorem_6_2_of_OT_transfer hk C (fun i => Necessity.transfer_of_security_tests C i (tests i)) hreal
end NoisyOWMPC.Supplement

end

section
namespace NoisyOWMPC.AccessGap
open Classical
noncomputable section
variable {A B U : Type} [Fintype A] [Fintype B] [Fintype U]

def mass (W : U → ℝ) (f : U → A) (a : A) := wprob W (fun u => f u=a)
def variation (P Q : A → ℝ) := (1/2:ℝ)*∑ a, |P a-Q a|
def mix (P : A → ℝ) (K : A → B → ℝ) (b : B) := ∑ a,P a*K a b

theorem mass_sum (W : U → ℝ) (f : U → A) : ∑ a,mass W f a=∑ u,W u := by
  classical
  unfold mass wprob; rw [Finset.sum_comm]; simp

theorem mass_pos {W : U → ℝ} (h : ∀ u,0 ≤ W u) (f : U → A) (a : A) : 0 ≤ mass W f a :=
  Finset.sum_nonneg fun u _ => by split <;> simp_all

theorem mass_id (W : A → ℝ) : mass W id=W := by classical funext a; simp [mass,wprob]

theorem sd_mass {V : Type} [Fintype V] (W : U → ℝ) (f : U → A) (R : V → ℝ) (g : V → A) :
    sdPush W f R g = variation (mass W f) (mass R g) := by
  classical
  unfold sdPush variation mass
  congr 1
  apply Finset.sum_subset (Finset.subset_univ _)
  intro a _ ha
  obtain ⟨hf,hg⟩ := Finset.notMem_union.mp ha
  have hf' (u) : f u ≠ a := fun e => hf (Finset.mem_image.mpr ⟨u,Finset.mem_univ _,e⟩)
  have hg' (v) : g v ≠ a := fun e => hg (Finset.mem_image.mpr ⟨v,Finset.mem_univ _,e⟩)
  simp [wprob,hf',hg']

end
end NoisyOWMPC.AccessGap
end
section

namespace NoisyOWMPC.Necessity
open Classical Finset AccessGap
noncomputable section

private theorem regroup {A U : Type} [Fintype A] [Fintype U] (W : U → ℝ) (g : U → A) (f : A → ℝ) :
    ∑ u,W u*f (g u) = ∑ a,mass W g a*f a := by
  classical
  simp only [mass,wprob,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]; simp

theorem bounded_test_sd {A U V : Type} [Fintype A] [Fintype U] [Fintype V]
    (W : U → ℝ) (g : U → A) (R : V → ℝ) (h : V → A) (f : A → ℝ) (hf : ∀ a, |f a| ≤ 1) :
    |(∑ u,W u*f (g u))-(∑ v,R v*f (h v))| ≤ 2*sdPush W g R h := by
  rw [regroup W g f,regroup R h f,← sum_sub_distrib,sd_mass]
  simp only [← sub_mul]
  unfold variation
  rw [← mul_assoc,show (2:ℝ)*(1/2)=1 by norm_num,one_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum; intro a _
  rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hf a)

variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ j,Fintype (Y j)]
variable (C : ∀ j,DMC X (Y j)) (i : Fin k)

theorem receiver_block_marginal {n : ℕ} (x : Fin n → X) (f : (Fin n → Y i) → ℝ) :
    ∑ d : Fin n → ∀ j,Y j,(∏ t,jointP C (x t) (d t))*f (fun t => d t i) =
      avg (blockLaw (C i).P x) f := by
  let e := (Equiv.piCongrRight (fun _ : Fin n => splitOutputs i Y)).trans
    (Equiv.arrowProdEquivProdArrow _ _ _)
  let z := fun w : Fin n → ZOut Y i => ∏ t, otherP C i (x t) (w t)
  have one : ∑ w,z w=1 := by
    dsimp [z]; rw [← Fintype.prod_sum]
    have each a : ∑ v,otherP C i a v=1 := by unfold otherP; rw [← Fintype.prod_sum]; simp [DMC.sum_one]
    simp [each]
  let h := fun v : (Fin n → Y i) × (Fin n → ZOut Y i) => (blockLaw (C i).P x v.1*z v.2)*f v.1
  have each d : (∏ t,jointP C (x t) (d t))*f (fun t => d t i)=h (e d) := by
    simp_rw [joint_factor (i:=i)]; rw [prod_mul_distrib]; rfl
  simp_rw [each]; rw [Equiv.sum_comp,Fintype.sum_prod_type]
  simp [h,avg,← sum_mul,← mul_sum,one]

def replyValue : Option (Fin 2 → Bool) → Reply
  | none => (false,false)
  | some b => (b 0,b 1)

theorem ot_correctness_bound (P : Protocol k X Y (randomOT i)) {e : ℕ → ℝ}
    (cor : P.CorrErr C e) (l : ℕ) (x : Fin 2 → Bool) :
    (∑ s,P.wS l s * avg (blockLaw (C i).P (P.send l x s).2)
      (fun u => wrong (x 0,x 1) (readReply i P l (P.send l x s).1 u))) ≤ 2*e l := by
  let F := randomOT i
  let f : (∀ j,Option (Fin (F.lo j l) → Bool)) → ℝ :=
    fun o => wrong (x 0,x 1) (replyValue (o i))
  have hf o : |f o| ≤ 1 := by dsimp [f,wrong]; split <;> norm_num
  have ideal (ρ : ∀ j,Fin (F.r j l) → Bool) : f (fun j => some (F.f l j x (ρ j))) = 0 := by
    cases hr : ρ i (0 : Fin 1) <;> simp [f,F,randomOT,replyValue,wrong,correctReply,payload,hr]
  have dist := bounded_test_sd (P.realW C l x) (fun ω j => P.out l x ω j)
    (unifW (∀ j,Fin (F.r j l) → Bool)) (fun ρ j => some (F.f l j x (ρ j))) f hf
  simp only [ideal,mul_zero,sum_const_zero,sub_zero] at dist
  have upper := (le_abs_self _).trans (dist.trans (mul_le_mul_of_nonneg_left (cor l x) (by norm_num)))
  rw [Fintype.sum_prod_type] at upper
  apply le_trans (le_of_eq _) upper
  apply sum_congr rfl; intro s _
  rw [← receiver_block_marginal, mul_sum]
  apply sum_congr rfl; intro d _
  change _ = (P.wS l s * _) * _
  rw [mul_assoc]
  congr 1
  congr 1
  unfold f Protocol.out readReply recvChoice
  dsimp only
  cases P.recv l i (P.send l x s).1 (fun t => d t i) <;> rfl

end
end NoisyOWMPC.Necessity

end
section
namespace NoisyOWMPC.Necessity
open Classical Finset
noncomputable section

private theorem group_on {A B : Type} [Fintype A] (w : A → ℝ) (g : A → B) (f : B → ℝ)
    (s : Finset B) (cover : ∀ a,g a ∈ s) :
    ∑ a,w a*f (g a)=∑ b ∈ s,wprob w (fun a => g a=b)*f b := by
  classical
  simp only [wprob,sum_mul,ite_mul,zero_mul]; rw [sum_comm]; simp [cover]

theorem bounded_string_test {A B V : Type} [Fintype A] [Fintype V] (w : A → ℝ) (g : A → B)
    (r : V → ℝ) (h : V → B) (f : B → ℝ) (hf : ∀ b,|f b| ≤ 1) :
    |(∑ a,w a*f (g a))-(∑ v,r v*f (h v))| ≤ 2*sdPush w g r h := by
  classical
  let s := univ.image g ∪ univ.image h
  rw [group_on w g f s (by intro a; simp [s]),group_on r h f s (by intro a; simp [s]),← sum_sub_distrib]
  unfold sdPush
  rw [← mul_assoc,show (2:ℝ)*(1/2)=1 by norm_num,one_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum; intro b _; rw [← sub_mul,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf b)

/-- Replace signed reference coins by genuine uniform draws of honest coins.
One choice of representatives works for every bounded view-dependent statistic. -/
theorem honest_sender_law {A U B : Type} [Fintype A] [Fintype U] [Nonempty U]
    (w : A → ℝ) (enc : A → B) (sample : U → B) (δ : ℝ) (small : δ < 1/2)
    (close : sdPush (unifW U) sample w enc ≤ δ) :
    ∃ draw : U → A, ∀ F : A → ℝ, (∀ a, |F a| ≤ 1) →
      (∀ a b,enc a=enc b → F a=F b) →
      |(∑ u,unifW U u*F (draw u))-(∑ a,w a*F a)| ≤ 2*δ := by
  classical
  have existsA : Nonempty A := by
    by_contra none
    letI : IsEmpty A := ⟨fun a => none ⟨a⟩⟩
    have H := bounded_string_test (unifW U) sample w enc (fun _ => (1:ℝ)) (by simp)
    have nz : (Fintype.card U : ℝ) ≠ 0 := by positivity
    simp [unifW,nz] at H
    linarith
  let pick (b : B) : A := if e : ∃ a,enc a=b then e.choose else existsA.some
  have rep a : enc (pick (enc a))=enc a := by
    dsimp [pick]; rw [dif_pos (show ∃ t,enc t=enc a from ⟨a,rfl⟩)]; exact (show ∃ t,enc t=enc a from ⟨a,rfl⟩).choose_spec
  refine ⟨fun u => pick (sample u),?_⟩
  intro F bound factor
  have H := bounded_string_test (unifW U) sample w enc (fun b => F (pick b)) (fun b => bound _)
  simp only [show ∀ a,F (pick (enc a))=F a from fun a => factor _ _ (rep a)] at H
  exact H.trans (by linarith)

open LaconicBarrier
theorem efficient_sender_law {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type}
    [∀ j,Fintype (Y j)] {F : Functionality k} (P : Protocol k X Y F)
    (eff : P.IsEfficient) (l : ℕ) (small : (2:ℝ)^(-(l:ℤ)) < 1/2)
    (x : Fin (F.lx l) → Bool) :
    ∃ (n : ℕ) (draw : (Fin n → Bool) → P.RS l), ∀ f : P.RS l → ℝ, (∀ a,|f a| ≤ 1) →
      (∀ a b, QAdvFew.PoQOracle.tup [P.encRS l a,bits (P.send l x a).1,wordEnc X (P.send l x a).2] =
        QAdvFew.PoQOracle.tup [P.encRS l b,bits (P.send l x b).1,wordEnc X (P.send l x b).2] → f a=f b) →
      |(∑ u,unifW _ u*f (draw u))-(∑ a,P.wS l a*f a)| ≤ 2*(2:ℝ)^(-(l:ℤ)) := by
  obtain ⟨S,_,close⟩ := eff.2.2.1
  exact ⟨S.coins l,honest_sender_law _ _ _ _ small (close l x)⟩

end
end NoisyOWMPC.Necessity

end
section
namespace NoisyOWMPC.Necessity
open Classical Finset LaconicBarrier
noncomputable section
private def tag (s tail : List Bool) := s.flatMap (fun b => [true,b]) ++ false :: false :: tail

private theorem tag_inj {s t u v : List Bool} (eq : tag s u=tag t v) : s=t ∧ u=v := by
  induction s generalizing t with
  | nil => cases t <;> simpa [tag] using eq
  | cons a s ih =>
    cases t with
    | nil => simp [tag] at eq
    | cons b t =>
      change true :: a :: tag s u=true :: b :: tag t v at eq
      have ⟨ab,rest⟩ := List.cons.inj (List.cons.inj eq).2
      obtain ⟨rfl,rfl⟩ := ih rest
      simp [ab]

private theorem sym_inj {A : Type} [Fintype A] {a b : A}
    (eq : symEnc A (symWidth A) a=symEnc A (symWidth A) b) : a=b := by
  let w := symWidth A
  let e := Fintype.equivFin A
  change List.ofFn (fun j : Fin w => (e a).val.testBit (w-1-j)) =
    List.ofFn (fun j : Fin w => (e b).val.testBit (w-1-j)) at eq
  apply e.injective; apply Fin.ext; apply Nat.eq_of_testBit_eq
  intro j; by_cases hj : j<w
  · have atj := congrFun (List.ofFn_injective eq) (⟨w-1-j,by omega⟩ : Fin w)
    simpa [show w-1-(w-1-j)=j by omega] using atj
  · have bound (u : A) : (e u).val < 2^j := (e u).isLt.trans_le
        ((Nat.lt_size_self (Fintype.card A)).le.trans (Nat.pow_le_pow_right (by decide) (show w ≤ j by omega)))
    rw [Nat.testBit_lt_two_pow (bound a),Nat.testBit_lt_two_pow (bound b)]

private theorem word_inj {A : Type} [Fintype A] {n : ℕ} {u v : Fin n → A}
    (eq : wordEnc A u=wordEnc A v) : u=v := by
  induction n with
  | zero => exact funext fun j => j.elim0
  | succ n ih =>
    simp only [wordEnc,List.ofFn_succ,List.flatten_cons] at eq
    have ⟨head,tail⟩ := List.append_inj eq (by simp [symEnc,KarpLiptonOM.binW])
    have hh := sym_inj head
    have ht : (fun j : Fin n => u j.succ)=(fun j => v j.succ) := ih tail
    exact funext fun j => Fin.cases hh (fun t => congrFun ht t) j

variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ j,Fintype (Y j)]
variable (C : ∀ j,DMC X (Y j)) (i : Fin k)
theorem honest_ot_correctness (P : Protocol k X Y (randomOT i)) (eff : P.IsEfficient)
    {e : ℕ → ℝ} (cor : P.CorrErr C e) (l : ℕ) (small : (2:ℝ)^(-(l:ℤ)) < 1/2) (x : Fin 2 → Bool) :
    ∃ (n : ℕ) (draw : (Fin n → Bool) → P.RS l),
      let f := fun s => avg (blockLaw (C i).P (P.send l x s).2)
        (fun u => wrong (x 0,x 1) (readReply i P l (P.send l x s).1 u))
      (∀ g : P.RS l → ℝ, (∀ s,|g s| ≤ 1) → (∀ a b,P.send l x a=P.send l x b → g a=g b) →
        |(∑ u,unifW _ u*g (draw u))-(∑ a,P.wS l a*g a)| ≤ 2*(2:ℝ)^(-(l:ℤ))) ∧
      (∑ u,unifW _ u*f (draw u)) ≤ 2*e l+2*(2:ℝ)^(-(l:ℤ)) := by
  obtain ⟨n,draw,test⟩ := efficient_sender_law P eff l small x
  refine ⟨n,draw,?_⟩
  dsimp only
  have transfer g (bound : ∀ s,|g s| ≤ (1:ℝ)) (factor : ∀ a b,P.send l x a=P.send l x b → g a=g b) :=
    test g bound (by
      intro a b eq
      have cons (z : List Bool) (zs : List (List Bool)) :
          QAdvFew.PoQOracle.tup (z::zs)=tag z (QAdvFew.PoQOracle.tup zs) := by
        simp [QAdvFew.PoQOracle.tup,tag,List.append_assoc]
      simp only [cons] at eq
      obtain ⟨_,tail⟩ := tag_inj eq
      obtain ⟨msg,tail⟩ := tag_inj tail
      exact factor a b (Prod.ext (List.ofFn_injective msg) (word_inj (tag_inj tail).1)))
  refine ⟨transfer,?_⟩
  let f := fun s => avg (blockLaw (C i).P (P.send l x s).2)
        (fun u => wrong (x 0,x 1) (readReply i P l (P.send l x s).1 u))
  have hf s : |f s| ≤ 1 := by
    have nn u : 0 ≤ blockLaw (C i).P (P.send l x s).2 u := prod_nonneg fun _ _ => (C i).nonneg _ _
    have total : ∑ u,blockLaw (C i).P (P.send l x s).2 u=1 := by
      unfold blockLaw; rw [← Fintype.prod_sum]; simp [DMC.sum_one]
    dsimp [f,avg]
    rw [abs_of_nonneg (sum_nonneg fun u _ => mul_nonneg (nn u) (by unfold wrong; split <;> norm_num))]
    rw [← total]; apply sum_le_sum; intro u _
    apply mul_le_of_le_one_right (nn u); unfold wrong; split <;> norm_num
  have t := (le_abs_self _).trans (transfer f hf (by intro a b h; simp only [f,h]))
  have c := ot_correctness_bound C i P cor l x
  change (∑ u,unifW _ u*f (draw u)) ≤ _
  change (∑ a,P.wS l a*f a) ≤ _ at c
  linarith only [t,c]
end
end NoisyOWMPC.Necessity

end
section
namespace NoisyOWMPC.Necessity
open Classical Finset
noncomputable section
variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ j,Fintype (Y j)]
variable (C : ∀ j,DMC X (Y j)) (i : Fin k)

private theorem uniform_law (A : Type) [Fintype A] [Nonempty A] : Law (unifW A) := by
  have nz : (Fintype.card A:ℝ) ≠ 0 := by positivity
  exact ⟨fun _ => by unfold unifW; positivity,by simp [unifW,nz]⟩

private theorem mean_le {A : Type} [Fintype A] [Nonempty A] (f : A → ℝ) {b : ℝ} (hf : ∀ a,f a ≤ b) :
    (∑ a,unifW A a*f a) ≤ b := by
  have h := sum_le_sum (s:=univ) (fun a _ => mul_le_mul_of_nonneg_left (hf a) ((uniform_law A).1 a))
  simpa [← sum_mul,(uniform_law A).2] using h

theorem common_ot_ensemble (P : Protocol k X Y (randomOT i)) (eff : P.IsEfficient)
    {e : ℕ → ℝ} (cor : P.CorrErr C e) (l : ℕ) (small : (2:ℝ)^(-(l:ℤ)) < 1/2) :
    ∃ (m : ℕ) (w : Fin m → ℝ) (input : Fin m → Fin 2 → Bool) (coin : Fin m → P.RS l),
      let f := fun (x : Fin 2 → Bool) s => avg (blockLaw (C i).P (P.send l x s).2)
        (fun u => wrong (x 0,x 1) (readReply i P l (P.send l x s).1 u))
      Law w ∧ (∑ a,w a*f (input a) (coin a)) ≤ 2*e l + 2*(2:ℝ)^(-(l:ℤ)) ∧
      ∀ g : (Fin 2 → Bool) → P.RS l → ℝ, (∀ x s,|g x s| ≤ 1) →
        (∀ x a b,P.send l x a=P.send l x b → g x a=g x b) →
        (∑ a,w a*g (input a) (coin a)) ≤
          (∑ x,unifW _ x * ∑ s,P.wS l s*g x s)+2*(2:ℝ)^(-(l:ℤ)) := by
  classical
  choose n draw H using honest_ot_correctness C i P eff cor l small
  let A := (x : Fin 2 → Bool) × (Fin (n x) → Bool)
  let E := (Fintype.equivFin A).symm
  let W := fun a : A => unifW _ a.1 * unifW _ a.2
  let I := fun a : A => a.1
  let R := fun a : A => draw a.1 a.2
  have regroup (g : (Fin 2 → Bool) → P.RS l → ℝ) :
      (∑ j,W (E j)*g (I (E j)) (R (E j))) =
        ∑ x,unifW _ x * ∑ u,unifW _ u*g x (draw x u) := by
    rw [show (∑ j,W (E j)*g (I (E j)) (R (E j))) = ∑ a : A,W a*g (I a) (R a) from
      E.sum_comp (fun a => W a*g (I a) (R a)),Fintype.sum_sigma]
    simp [W,I,R,mul_assoc,mul_sum]
  refine ⟨_,fun j => W (E j),fun j => I (E j),fun j => R (E j),⟨fun j => mul_nonneg
    ((uniform_law _).1 _) ((uniform_law _).1 _),?_⟩,?_,?_⟩
  · simpa [mul_one,(uniform_law _).2] using regroup (fun _ _ => 1)
  · dsimp only; rw [regroup (fun x s => avg (blockLaw (C i).P (P.send l x s).2) (fun u => wrong (x 0,x 1) (readReply i P l (P.send l x s).1 u)))]; exact mean_le _ (fun x => (H x).2)
  · intro g bound factor; rw [regroup]
    have point x := (le_abs_self _).trans ((H x).1 (g x) (bound x) (factor x))
    have ave := mean_le _ point
    simp only [mul_sub,sum_sub_distrib] at ave
    linarith only [ave]
end
end NoisyOWMPC.Necessity

end
section
namespace NoisyOWMPC.Necessity
open Classical Finset
noncomputable section
variable {k : ℕ} (i : Fin k)

def inputPair (x : Bool × Bool) (j : Fin 2) := if j=0 then x.1 else x.2

/-- Fix ideal functionality coins and simulator coins for the all-receivers
coalition. The exact simulator view in the published experiment depends on the
two payloads only through the selected one. -/
def receiverIdealView (S : CoinAlg) (l : ℕ) (ρ : ∀ _ : Fin k,Fin 1 → Bool)
    (σ : Fin (S.coins l) → Bool) (x : Bool × Bool) :=
  S.run l (QAdvFew.PoQOracle.tup [[false], outsEnc (fun j : Fin k => j ∈ (univ : Finset (Fin k)))
    (fun j => some ((randomOT i).f l j (inputPair x) (ρ j)))]) σ

theorem ideal_view_factors (S : CoinAlg) (l : ℕ) (ρ : ∀ _ : Fin k,Fin 1 → Bool)
    (σ : Fin (S.coins l) → Bool) :
    ∃ g : Bool → List Bool, ∀ x,receiverIdealView i S l ρ σ x=g (payload x (ρ i 0)) := by
  refine ⟨fun b => receiverIdealView i S l ρ σ (b,b),?_⟩
  intro x
  have eq : (fun j => some ((randomOT i).f l j (inputPair x) (ρ j))) =
      (fun j => some ((randomOT i).f l j (inputPair (payload x (ρ i 0),payload x (ρ i 0))) (ρ j))) := by
    funext j; congr 1; funext a
    by_cases h : j=i
    · subst j; cases hρ : ρ i 0 <;> simp [randomOT,inputPair,payload,hρ]
    · simp [randomOT,h]
  unfold receiverIdealView
  rw [eq]

theorem ideal_receiver_score (S : CoinAlg) (l : ℕ) (ρ : ∀ _ : Fin k,Fin 1 → Bool)
    (σ : Fin (S.coins l) → Bool) (decode : List Bool → Reply × Reply) :
    ∑ x : Bool × Bool,flipScore x (decode (receiverIdealView i S l ρ σ x)).1
      (decode (receiverIdealView i S l ρ σ x)).2 ≤ 0 := by
  obtain ⟨g,eq⟩ := ideal_view_factors i S l ρ σ
  simpa only [eq] using hidden_payload (ρ i 0) (fun b => decode (g b))
end
end NoisyOWMPC.Necessity

end
section
namespace NoisyOWMPC.Necessity
open Classical Finset LaconicBarrier
noncomputable section
variable {k : ℕ} (i : Fin k)

private def flipAt (ρ : Fin k → Fin 1 → Bool) (j : Fin k) (a : Fin 1) :=
  if j=i then !(ρ j a) else ρ j a

private def flipPerm : Equiv.Perm (Fin k → Fin 1 → Bool) where
  toFun := flipAt i
  invFun := flipAt i
  left_inv ρ := by funext j a; by_cases h : j=i <;> simp [flipAt,h]
  right_inv ρ := by funext j a; by_cases h : j=i <;> simp [flipAt,h]

def senderIdealView (S : CoinAlg) (l : ℕ) (x : Fin 2 → Bool) (ρ : Fin k → Fin 1 → Bool)
    (σ : Fin (S.coins l) → Bool) :=
  S.run l (QAdvFew.PoQOracle.tup [true :: bits x,outsEnc (fun j : Fin k => j ∈ (∅ : Finset (Fin k)))
    (fun j => some ((randomOT i).f l j x (ρ j)))]) σ

theorem ideal_sender_agreement (S : CoinAlg) (l : ℕ) (x : Fin 2 → Bool)
    (σ : Fin (S.coins l) → Bool) (predict : List Bool → Bool) :
    (∑ ρ : Fin k → Fin 1 → Bool,unifW _ ρ *
      (if predict (senderIdealView i S l x ρ σ)=ρ i 0 then (1:ℝ) else 0))=1/2 := by
  let f := fun ρ : Fin k → Fin 1 → Bool =>
    if predict (senderIdealView i S l x ρ σ)=ρ i 0 then (1:ℝ) else 0
  have inv ρ : senderIdealView i S l x ((flipPerm i) ρ) σ=senderIdealView i S l x ρ σ := by
    simp [senderIdealView,outsEnc]
  have comp ρ : f ρ + f ((flipPerm i) ρ)=1 := by
    dsimp only [f]; rw [inv]
    have hflip : (flipPerm i) ρ i 0 = !(ρ i 0) := by simp [flipPerm,flipAt]
    rw [hflip]
    cases h : predict (senderIdealView i S l x ρ σ) <;> cases h' : ρ i 0 <;> simp [h,h']
  have total := congrArg (fun a : (Fin k → Fin 1 → Bool) → ℝ => ∑ ρ,a ρ)
    (funext comp)
  simp only [sum_add_distrib,Equiv.sum_comp,sum_const,nsmul_eq_mul,card_univ,mul_one] at total
  change (∑ ρ,(1/(Fintype.card (Fin k → Fin 1 → Bool):ℝ))*f ρ)=1/2
  rw [← mul_sum]; have pos : (0:ℝ) < Fintype.card (Fin k → Fin 1 → Bool) := by positivity
  field_simp; linarith
end
end NoisyOWMPC.Necessity

end
section
namespace NoisyOWMPC.Necessity
open Classical Finset Filter Topology
noncomputable section
variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ j,Fintype (Y j)]
variable (C : ∀ j,DMC X (Y j)) (i : Fin k)

private theorem weighted_bound {A : Type} [Fintype A] (p : A → ℝ) (Q : A → A → ℝ)
    (hp : Law p) (hj : Joining p Q) (f : A → A → ℝ) (hf : ∀ u v,|f u v| ≤ 1) :
    |weighted Q f| ≤ 1 := by
  unfold weighted
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ u,p u := by
      apply sum_le_sum; intro u _
      apply (abs_sum_le_sum_abs _ _).trans; rw [← hj.2.1 u]
      apply sum_le_sum; intro v _; rw [abs_mul,abs_of_nonneg (hj.1 _ _)]
      exact mul_le_of_le_one_right (hj.1 _ _) (hf u v)
    _ = 1 := hp.2

def rawTest (recv : Bool) (P : Protocol k X Y (randomOT i)) (K : (∀ j,Y j) → Y i → ℝ)
    (l : ℕ) (x : Fin 2 → Bool) (s : P.RS l) :=
  let d := P.send l x s
  let p := blockLaw (C i).P d.2
  let Q := blockJoint (coupling C i K) d.2
  let r := readReply i P l d.1
  if recv then weighted Q (fun u v => (flipScore (x 0,x 1) (r u) (r v):ℝ))
  else weighted (fun u v => p u*p v) (fun u v => if (r u).1=(r v).1 then 1 else 0)

private theorem raw_bound (b : Bool) (P : Protocol k X Y (randomOT i)) (K) (hK : ExactKernel C i K)
    (l : ℕ) (x : Fin 2 → Bool) (s : P.RS l) : |rawTest C i b P K l x s| ≤ 1 := by
  let d := P.send l x s
  let p := blockLaw (C i).P d.2
  let Q := blockJoint (coupling C i K) d.2
  have hp : Law p := ⟨fun _ => prod_nonneg (fun _ _ => (C i).nonneg _ _),by
    dsimp [p,blockLaw]; rw [← Fintype.prod_sum]; simp [(C i).sum_one]⟩
  have hj : Joining p Q := by
    refine ⟨fun u v => prod_nonneg (fun t _ => ?_),?_,?_⟩
    · apply sum_nonneg; intro y _; split
      · exact mul_nonneg (prod_nonneg fun j _ => (C j).nonneg _ _) (hK.1.1 _ _)
      · exact le_rfl
    · intro u; dsimp [Q,p,blockJoint,blockLaw]; rw [← Fintype.prod_sum]
      simp [(coupling_marginals C i K hK _).1]
    · intro v; dsimp [Q,p,blockJoint,blockLaw]; rw [← Fintype.prod_sum (fun t a => coupling C i K (d.2 t) a (v t))]
      simp [(coupling_marginals C i K hK _).2]
  cases b
  · apply weighted_bound p _ hp (independent_joining p hp); intro u v; split <;> norm_num
  · apply weighted_bound p Q hp hj; intro u v; unfold flipScore; split_ifs <;> norm_num

def RawPrivacyTests : Prop :=
  ∀ P : Protocol k X Y (randomOT i), P.IsEfficient →
    (∃ e : ℕ → ℝ,Tendsto e atTop (𝓝 0) ∧ P.SecErr C true ∅ e) →
    (∃ e : ℕ → ℝ,Tendsto e atTop (𝓝 0) ∧ P.SecErr C false univ e) →
    ∀ K, ExactKernel C i K → ∀ η : ℝ,0 < η → ∀ᶠ l in atTop, ∀ b : Bool,
      (∑ x,unifW _ x * ∑ s,P.wS l s * rawTest C i b P K l x s) ≤ (if b then 0 else 1/2)+η

theorem security_tests_of_raw (raw : RawPrivacyTests C i) : OTSecurityTests C i := by
  intro P eff cor secS secR K hK η hη
  obtain ⟨e,lim,ec⟩ := cor
  have dec : Tendsto (fun l : ℕ => (2:ℝ)^(-(l:ℤ))) atTop (𝓝 0) := by
    simpa [zpow_neg,inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num : (2:ℝ)⁻¹ < 1)
  have ev := ((raw P eff secS secR K hK (η/2) (by positivity)).and
    (lim.eventually_lt_const (show 0 < η/4 by positivity))).and
    (dec.eventually_lt_const (show 0 < min (η/4) (1/2) by positivity))
  obtain ⟨l,⟨priv,he⟩,hs⟩ := ev.exists
  obtain ⟨deta,dhalf⟩ := lt_min_iff.mp hs
  obtain ⟨m,w,input,coins,hw,err,transfer⟩ := common_ot_ensemble C i P eff ec l dhalf
  have bounds b := (transfer (rawTest C i b P K l) (raw_bound C i b P K hK l)
    (by intro x a b h; simp only [rawTest,h])).trans (add_le_add (priv b) (le_refl _))
  refine ⟨l,m,w,input,coins,hw,err.trans (by linarith),?_,?_⟩
  · exact (bounds true).trans (by change 0+η/2+2*(2:ℝ)^(-(l:ℤ)) ≤ η; linarith only [deta])
  · exact (bounds false).trans (by change 1/2+η/2+2*(2:ℝ)^(-(l:ℤ)) ≤ 1/2+η; linarith only [deta])
end
end NoisyOWMPC.Necessity
namespace NoisyOWMPC.Supplement
open Filter Topology

/-- The published conclusion follows conditional on two real-experiment privacy estimates. -/
theorem theorem_6_2_of_raw_privacy {k : ℕ} (hk : 1 ≤ k) {X : Type} [Fintype X] {Y : Fin k → Type}
    [∀ i, Fintype (Y i)] (C : ∀ i, DMC X (Y i))
    (tests : ∀ i,Necessity.RawPrivacyTests C i)
    (hreal : ∀ F : Functionality k, F.IsPolyCircuit → ∃ P : Protocol k X Y F, P.IsEfficient ∧
      (∃ εcor : ℕ → ℝ, Tendsto εcor atTop (𝓝 0) ∧ P.CorrErr C εcor) ∧
      ∀ (withS : Bool) (J : Finset (Fin k)),
        ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ P.SecErr C withS J ε) :
    ∃ β : ∀ i, X → Y i → Bool, NoisePreserving C β :=
  theorem_6_2_of_security_tests hk C (fun i => Necessity.security_tests_of_raw C i (tests i)) hreal
end NoisyOWMPC.Supplement

end


section

namespace NoisyOWMPC.Necessity
open Classical Finset Filter Topology
noncomputable section

variable {I U V R : ℕ → Type} [∀ l,Fintype (I l)] [∀ l,Nonempty (I l)]
  [∀ l,Fintype (U l)] [∀ l,Fintype (V l)] [∀ l,Fintype (R l)] [∀ l,Nonempty (R l)]
  {W : ∀ l,I l → U l → ℝ} {H : ∀ l,I l → V l → ℝ}
  {G : ∀ l,I l → U l → List Bool} {J : ∀ l,I l → V l → List Bool}
  {ε : ℕ → ℝ}

def accGap {W : ∀ l,I l → U l → ℝ} {G : ∀ l,I l → U l → List Bool} {H : ∀ l,I l → V l → ℝ} {J : ∀ l,I l → V l → List Bool} (D : Distinguisher) (l : ℕ) (x : I l) :=
  D.accProb l (W l x) (G l x) - D.accProb l (H l x) (J l x)

/-- Hardwire a worst seed and input at each parameter into one nonuniform family.
The resulting negligible term controls all seed choices and inputs simultaneously. -/
theorem hardwire_uniform (close : CompClose W G H J ε)
    (D : ∀ l,R l → Distinguisher) (c : ℕ)
    (size : ∀ l r,(D l r).inLen l ≤ (l+2)^c ∧ ((D l r).circ l).gates.length ≤ (l+2)^c) :
    ∃ ν,Negligible ν ∧ ∀ l r x,
      |accGap (W:=W) (G:=G) (H:=H) (J:=J) (D l r) l x| ≤ ε l + ν l := by
  let gap (l : ℕ) (p : R l × I l) := |accGap (W:=W) (G:=G) (H:=H) (J:=J) (D l p.1) l p.2|
  have greatest l := univ.exists_max_image (gap l) univ_nonempty
  choose p _ top using greatest
  let A : Distinguisher := ⟨fun l => (D l (p l).1).inLen l,fun l => (D l (p l).1).circ l⟩
  obtain ⟨ν,hν,bound⟩ := close A ⟨c,fun l => size l _⟩
  exact ⟨ν,hν,fun l r x => (top l (r,x) (mem_univ _)).trans (bound l (p l).2)⟩

/-- Averages over arbitrary finite seed laws, including noncomputable real
weights, satisfy the same bound. The input law can also be arbitrary. -/
theorem randomized_transfer (close : CompClose W G H J ε)
    (D : ∀ l,R l → Distinguisher) (c : ℕ)
    (size : ∀ l r,(D l r).inLen l ≤ (l+2)^c ∧ ((D l r).circ l).gates.length ≤ (l+2)^c) :
    ∃ ν,Negligible ν ∧ ∀ l (p : I l → ℝ) (q : I l → R l → ℝ),
      (∀ x,0 ≤ p x) → (∑ x,p x)=1 → (∀ x r,0 ≤ q x r) → (∀ x,(∑ r,q x r)=1) →
      |∑ x,p x*∑ r,q x r*accGap (W:=W) (G:=G) (H:=H) (J:=J) (D l r) l x| ≤ ε l+ν l := by
  obtain ⟨ν,hν,B⟩ := hardwire_uniform close D c size
  refine ⟨ν,hν,?_⟩
  intro l p q hp sp hq sq
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ x,p x*(ε l+ν l) := by
      apply sum_le_sum; intro x _
      rw [abs_mul,abs_of_nonneg (hp x)]
      apply mul_le_mul_of_nonneg_left _ (hp x)
      apply (abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ r,q x r*(ε l+ν l) := by
          apply sum_le_sum; intro r _; rw [abs_mul,abs_of_nonneg (hq x r)]
          exact mul_le_mul_of_nonneg_left (B l r x) (hq x r)
        _ = _ := by rw [← sum_mul,sq,one_mul]
    _ = _ := by rw [← sum_mul,sp,one_mul]

/-- Each test can read a signed score as acceptance of its positive circuit
minus acceptance of its negative circuit. The same negligible bound covers
both signs, every seed, and every input. -/
theorem signed_transfer (close : CompClose W G H J ε)
    (D : ∀ l,Bool → R l → Distinguisher) (c : ℕ)
    (size : ∀ l b r,(D l b r).inLen l ≤ (l+2)^c ∧ ((D l b r).circ l).gates.length ≤ (l+2)^c) :
    ∃ ν,Negligible ν ∧ ∀ l (p : I l → ℝ) (q : I l → R l → ℝ),
      (∀ x,0 ≤ p x) → (∑ x,p x)=1 → (∀ x r,0 ≤ q x r) → (∀ x,(∑ r,q x r)=1) →
      let score := fun (w : ∀ l,I l → U l → ℝ) (u : ∀ l,I l → U l → List Bool) =>
        ∑ x,p x*∑ r,q x r*((D l true r).accProb l (w l x) (u l x) -
                              (D l false r).accProb l (w l x) (u l x))
      score W G ≤ (∑ x,p x*∑ r,q x r*((D l true r).accProb l (H l x) (J l x) -
                              (D l false r).accProb l (H l x) (J l x))) + 2*(ε l+ν l) := by
  let F (l : ℕ) (r : Bool × R l) := D l r.1 r.2
  obtain ⟨ν,hn,B⟩ := hardwire_uniform close F c (fun l r => size l r.1 r.2)
  refine ⟨ν,hn,?_⟩
  intro l p q hp sp hq sq
  let s₀ x r := (D l true r).accProb l (W l x) (G l x) - (D l false r).accProb l (W l x) (G l x)
  let s₁ x r := (D l true r).accProb l (H l x) (J l x) - (D l false r).accProb l (H l x) (J l x)
  let d := 2*(ε l+ν l)
  have point x r : s₀ x r ≤ s₁ x r+d := by
    have hi := (abs_le.mp (B l (true,r) x)).2
    have lo := (abs_le.mp (B l (false,r) x)).1
    dsimp [F,accGap,s₀,s₁,d] at *; linarith only [hi,lo]
  change (∑ x,p x*∑ r,q x r*s₀ x r) ≤ (∑ x,p x*∑ r,q x r*s₁ x r)+d
  calc
    _ ≤ ∑ x,p x*∑ r,q x r*(s₁ x r+d) := by
      apply sum_le_sum; intro x _; apply mul_le_mul_of_nonneg_left _ (hp x)
      exact sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (point x r) (hq x r)
    _ = _ := by simp_rw [mul_add,sum_add_distrib,← sum_mul,sq,one_mul,mul_add,sum_add_distrib,← sum_mul,sp,one_mul]

theorem negligible_eventually_small {ν : ℕ → ℝ} (hn : Negligible ν) {t : ℝ} (ht : 0<t) :
    ∀ᶠ l in atTop,ν l<t := by
  obtain ⟨a,ha⟩ := hn.2 1 (by norm_num)
  filter_upwards [eventually_ge_atTop a,
    (tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℝ)).eventually_lt_const ht] with l hl hs
  exact lt_of_le_of_lt (by simpa only [Real.rpow_neg_one] using ha l hl) hs

end
end NoisyOWMPC.Necessity

end

section

namespace NoisyOWMPC.Necessity
open Classical Finset
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]

/-- One independent function table per channel use. Each row is drawn from the
specified kernel before the input word or any channel observation is seen. -/
def tableLaw (K : A → B → ℝ) {n : ℕ} (T : Fin n → A → B) := ∏ t, ∏ a,K a (T t a)

theorem table_is_law (K : A → B → ℝ) (st : IsStoch K) (n : ℕ) : Law (tableLaw K (n:=n)) := by
  refine ⟨fun T => prod_nonneg fun t _ => prod_nonneg fun a _ => st.1 _ _,?_⟩
  unfold tableLaw; rw [← Fintype.prod_sum (fun (_ : Fin n) (f : A → B) => ∏ a,K a (f a))]
  have one : ∑ f : A → B, ∏ a,K a (f a) = 1 := by rw [← Fintype.prod_sum]; simp [st.2]
  simp [one]

private theorem table_entry (K : A → B → ℝ) (st : IsStoch K) (a : A) (b : B) :
    (∑ f : A → B, if f a=b then ∏ j,K j (f j) else 0)=K a b := by
  classical
  let h := fun j z => if j=a then (if z=b then K j z else 0) else K j z
  have eq (f : A → B) : (if f a=b then ∏ j,K j (f j) else 0)=∏ j,h j (f j) := by
    rw [← mul_prod_erase _ (fun j => h j (f j)) (mem_univ a)]
    have rest : (∏ j ∈ univ.erase a,h j (f j))=∏ j ∈ univ.erase a,K j (f j) :=
      prod_congr rfl fun j hj => if_neg (ne_of_mem_erase hj)
    rw [rest]; by_cases hit : f a=b
    · simpa [h,hit] using (mul_prod_erase univ (fun j => K j (f j)) (mem_univ a)).symm
    · simp [h,hit]
  simp_rw [eq]; rw [← Fintype.prod_sum,← mul_prod_erase _ _ (mem_univ a)]
  have rest : (∏ j ∈ univ.erase a,∑ z,h j z)=1 :=
    prod_eq_one fun j hj => by simp [h,ne_of_mem_erase hj,st.2]
  rw [rest,mul_one]; simp [h]

theorem table_push (K : A → B → ℝ) (st : IsStoch K) {n : ℕ} (x : Fin n → A) (v : Fin n → B) :
    (∑ T : Fin n → A → B, if (fun t => T t (x t))=v then tableLaw K T else 0)=
      ∏ t,K (x t) (v t) := by
  classical
  have eq (T : Fin n → A → B) : (if (fun t => T t (x t))=v then tableLaw K T else 0)=
      ∏ t,if T t (x t)=v t then ∏ a,K a (T t a) else 0 := by
    rw [Fintype.prod_ite_zero]; simp [tableLaw,funext_iff]
  simp_rw [eq]
  rw [← Fintype.prod_sum (fun t (f : A → B) => if f (x t)=v t then ∏ a,K a (f a) else 0)]
  simp [table_entry K st]

theorem table_payoff (K : A → B → ℝ) (st : IsStoch K) {n : ℕ} (x : Fin n → A)
    (f : (Fin n → B) → ℝ) :
    (∑ T,tableLaw K T*f (fun t => T t (x t)))=∑ v,(∏ t,K (x t) (v t))*f v := by
  classical
  simp_rw [← table_push K st x,sum_mul,ite_mul,zero_mul]; rw [sum_comm]; simp
end
end NoisyOWMPC.Necessity

end

section
namespace NoisyOWMPC.Necessity
open Classical Finset
noncomputable section
variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ j,Fintype (Y j)]
variable (C : ∀ j,DMC X (Y j)) (i : Fin k) (P : Protocol k X Y (randomOT i))

def receiverScore (l : ℕ) (x : Fin 2 → Bool) (T : Fin (P.N l) → (∀ j,Y j) → Y i)
    (ω : P.RS l × (Fin (P.N l) → ∀ j,Y j)) : ℝ :=
  let r := readReply i P l (P.send l x ω.1).1
  flipScore (x 0,x 1) (r (fun t => ω.2 t i)) (r (fun t => T t (ω.2 t)))

def senderScore (l : ℕ) (x : Fin 2 → Bool) (T : Fin (P.N l) → X → Y i)
    (ω : P.RS l × (Fin (P.N l) → ∀ j,Y j)) : ℝ :=
  let d := P.send l x ω.1
  let r := readReply i P l d.1
  if (r (fun t => ω.2 t i)).1=(r (fun t => T t (d.2 t))).1 then 1 else 0

/-- Conditioning on each receiver table yields exactly the joint resampling game,
including with the published (potentially signed) reference sender weights. -/
private theorem exchange {S A T : Type} [Fintype S] [Fintype A] [Fintype T]
    (w : S → ℝ) (p : S → A → ℝ) (q : T → ℝ) (f : S × A → T → ℝ) :
    (∑ s,w s * ∑ a,p s a * ∑ t,q t*f (s,a) t) =
      ∑ t,q t * ∑ a : S × A,(w a.1*p a.1 a.2)*f a t := by
  simp only [Fintype.sum_prod_type,mul_sum]
  conv_lhs => arg 2; intro s; rw [sum_comm]
  rw [sum_comm]; apply sum_congr rfl; intro t _
  apply sum_congr rfl; intro s _; apply sum_congr rfl; intro a _
  ring


set_option maxHeartbeats 800000 in
theorem frozen_receiver_identity (K) (hK : ExactKernel C i K) (l : ℕ) (x : Fin 2 → Bool) :
    (∑ s,P.wS l s * rawTest C i true P K l x s) =
      ∑ T,tableLaw K T * ∑ ω,P.realW C l x ω * receiverScore i P l x T ω := by
  let q := tableLaw (A:=∀ j,Y j) (B:=Y i) K (n:=P.N l)
  let p := fun s (d : Fin (P.N l) → ∀ j,Y j) => ∏ t,jointP C ((P.send l x s).2 t) (d t)
  let f := fun ω T => receiverScore i P l x T ω
  have each s : rawTest C i true P K l x s = ∑ d,p s d*∑ T,q T*f (s,d) T := by
    let r := readReply i P l (P.send l x s).1
    let F := fun u v => (flipScore (x 0,x 1) (r u) (r v):ℝ)
    change weighted _ F = _
    rw [block_coupling_law]
    apply sum_congr rfl; intro d _
    have L := table_payoff (A:=∀ j,Y j) (B:=Y i) (n:=P.N l) K hK.1 d (F (fun t => d t i))
    exact congrArg (fun a => p s d*a) L.symm
  simp_rw [each]
  exact exchange (P.wS l) p q f


theorem frozen_sender_identity (K : (∀ j,Y j) → Y i → ℝ) (l : ℕ) (x : Fin 2 → Bool) :
    (∑ s,P.wS l s * rawTest C i false P K l x s) =
      ∑ T,tableLaw (C i).P T * ∑ ω,P.realW C l x ω * senderScore i P l x T ω := by
  classical
  let st : IsStoch (C i).P := ⟨(C i).nonneg,(C i).sum_one⟩
  have each s : rawTest C i false P K l x s =
      ∑ d : Fin (P.N l) → ∀ j,Y j,(∏ t,jointP C ((P.send l x s).2 t) (d t)) *
        ∑ T,tableLaw (C i).P T * senderScore i P l x T (s,d) := by
    let z := (P.send l x s).2
    let r := readReply i P l (P.send l x s).1
    let F := fun (u v : Fin (P.N l) → Y i) => if (r u).1=(r v).1 then (1:ℝ) else 0
    have inner d : (∑ T,tableLaw (C i).P T * senderScore i P l x T (s,d)) =
        ∑ v,blockLaw (C i).P z v*F (fun t => d t i) v :=
      table_payoff _ st z (F (fun t => d t i))
    simp_rw [inner]
    rw [receiver_block_marginal C i z (fun u => ∑ v,blockLaw (C i).P z v * F u v)]
    unfold rawTest weighted avg; simp [F,r,z,mul_sum,mul_assoc]
  simp_rw [each,mul_sum]
  rw [sum_comm]
  simp only [Fintype.sum_prod_type,mul_sum,Protocol.realW]
  conv_lhs => arg 2; intro d; rw [sum_comm]
  rw [sum_comm]; apply sum_congr rfl; intro T _
  rw [sum_comm]; apply sum_congr rfl; intro s _
  apply sum_congr rfl; intro d _; ring
end
end NoisyOWMPC.Necessity

end

section
namespace NoisyOWMPC.Necessity
open Classical Finset LaconicBarrier KarpLiptonOM
noncomputable section

private theorem right_move {Γ : Type} (t : Tape Γ) (s : Option Γ) (m : CookPvsNP.Move) :
    (t.move s m).right.length ≤ t.right.length+1 := by
  cases m <;> cases ht : t.left <;> simp [Tape.move,ht] <;> omega

private theorem right_step (M : OracleTM) (O) (c : M.Cfg) :
    (M.step O c).work.right.length ≤ c.work.right.length+1 := by
  unfold OracleTM.step; split <;> first | omega | skip
  split
  · simp
  · apply right_move

theorem output_length (M : OracleTM) (w : List (List Bool)) (out : List Bool) (t : ℕ)
    (h : RunsWithin M w out t) : out.length ≤ (tupleEnc w).length+t+1 := by
  have run (j : ℕ) : (M.run ∅ j (M.init (tupleEnc w))).work.right.length ≤ (tupleEnc w).length+j := by
    induction j with
    | zero => simp [OracleTM.run,OracleTM.init]
    | succ j ih =>
      rw [OracleTM.run,Function.iterate_succ_apply']
      exact (right_step M _ _).trans (Nat.succ_le_succ ih)
  rw [← h.2,Tape.bits,List.length_map]
  exact (List.takeWhile_sublist _).length_le.trans (by simp; have := run t; omega)

private theorem sampler_length (S : CoinAlg) (hs : S.IsPPT) :
    ∃ c : ℕ,∀ l (x : Fin 2 → Bool) σ,(S.run l (bits x) σ).length ≤ (l+2)^c := by
  obtain ⟨⟨p,hp⟩,a,M,H⟩ := hs
  refine ⟨(p+4)*(a+2),?_⟩
  intro l x σ
  let w := [unary l,bits x,bits σ]
  let N := (tupleEnc w).length
  have bound : (S.run l (bits x) σ).length ≤ N+(N+2)^a+1 :=
    output_length M _ _ _ (H ⟨l,bits x,σ⟩)
  have Nval : N=l+S.coins l+4 := by simp [N,w,tupleEnc,List.intercalate,unary,bits]; omega
  have ref : (l+2) ≤ (l+2)^(p+1) := by
    rw [pow_succ]; have : 1 ≤ (l+2)^p := Nat.one_le_pow _ _ (by omega); nlinarith
  have powle : (l+2)^p ≤ (l+2)^(p+1) := Nat.pow_le_pow_right (by omega) (by omega)
  have big : N+2 ≤ (l+2)^(p+4) := by
    rw [show p+4=(p+1)+3 by omega,pow_add]
    have h8 : 8 ≤ (l+2)^3 := Nat.pow_le_pow_left (by omega : 2≤l+2) 3
    have := hp l
    nlinarith [Nat.mul_le_mul_left ((l+2)^(p+1)) h8]
  have final : N+(N+2)^a+1 ≤ (N+2)^(a+2) := by
    rw [pow_add]; have h₁ : 1 ≤ (N+2)^a := Nat.one_le_pow _ _ (by omega)
    have h₂ : N+2 ≤ (N+2)^2 := by nlinarith
    nlinarith [Nat.mul_le_mul_left ((N+2)^a) h₂,Nat.mul_le_mul_left (N+1) h₁]
  exact bound.trans (final.trans (by rw [pow_mul]; exact Nat.pow_le_pow_left big _))

variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ j,Fintype (Y j)] (i : Fin k)

/-- Ignoring all sender views above a polynomial cutoff has uniformly small
effect on every bounded signed statistic of the encoded sender view. -/
theorem sender_view_tail (P : Protocol k X Y (randomOT i)) (eff : P.IsEfficient) :
    ∃ c : ℕ,∀ l (x : Fin 2 → Bool) (f : List Bool → ℝ), (∀ v, |f v| ≤ 1) →
      (∀ v : List Bool,v.length ≤ (l+2)^c → f v=0) →
      |∑ s,P.wS l s*f (QAdvFew.PoQOracle.tup [P.encRS l s,bits (P.send l x s).1,
        wordEnc X (P.send l x s).2])| ≤ 2*(2:ℝ)^(-(l:ℤ)) := by
  obtain ⟨S,hS,H⟩ := eff.2.2.1
  obtain ⟨c,cut⟩ := sampler_length S hS
  refine ⟨c,?_⟩
  intro l x f bound zero
  have T := (bounded_string_test _ _ _ _ f bound).trans (mul_le_mul_of_nonneg_left (H l x) (by norm_num : (0:ℝ) ≤ 2))
  have mass : (∑ σ : Fin (S.coins l) → Bool, unifW _ σ * f (S.run l (bits x) σ))=0 := by
    apply sum_eq_zero; intro σ _; rw [zero _ (cut l x σ),mul_zero]
  change |(∑ σ : Fin (S.coins l) → Bool,unifW _ σ*f (S.run l (bits x) σ)) - _| ≤ _ at T
  rw [mass,zero_sub,abs_neg] at T
  exact T

end
end NoisyOWMPC.Necessity

end

section

namespace NoisyOWMPC.Necessity
open Classical Finset Filter Topology
noncomputable section
variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ j,Fintype (Y j)]
variable (C : ∀ j,DMC X (Y j)) (i : Fin k) (P : Protocol k X Y (randomOT i))

def Seed : Bool → ℕ → Type
  | true,l => Fin (P.N l) → (∀ j,Y j) → Y i
  | false,l => Fin (P.N l) → X → Y i

noncomputable instance seedFinite (b : Bool) (l : ℕ) : Fintype (Seed i P b l) :=
  match b with
  | true => inferInstanceAs (Fintype (Fin (P.N l) → (∀ j,Y j) → Y i))
  | false => inferInstanceAs (Fintype (Fin (P.N l) → X → Y i))

def weights (K : (∀ j,Y j) → Y i → ℝ) (recv : Bool) (l : ℕ) : Seed i P recv l → ℝ := by
  cases recv
  · exact tableLaw (C i).P
  · exact tableLaw K

def fixedScore (recv : Bool) (l : ℕ) (x : Fin 2 → Bool) (T : Seed i P recv l)
    (ω : P.RS l × (Fin (P.N l) → ∀ j,Y j)) : ℝ := by
  cases recv
  · exact senderScore i P l x T ω
  · exact receiverScore i P l x T ω

private theorem weights_law (K) (hK : ExactKernel C i K) (b : Bool) (l : ℕ) :
    Law (weights C i P K b l) := by
  cases b
  · exact table_is_law _ ⟨(C i).nonneg,(C i).sum_one⟩ _
  · exact table_is_law (A:=∀ j,Y j) (B:=Y i) K hK.1 (P.N l)

set_option maxHeartbeats 1800000 in
private theorem bridge (K) (hK : ExactKernel C i K) (b : Bool) (l : ℕ) (x : Fin 2 → Bool) :
    (∑ s,P.wS l s*rawTest C i b P K l x s) =
    ∑ T,weights C i P K b l T*∑ ω,P.realW C l x ω*fixedScore i P b l x T ω := by
  cases b
  · exact frozen_sender_identity C i P K l x
  · exact frozen_receiver_identity C i P K hK l x

def signedAcc {O : Type} [Fintype O] (D : Bool → Distinguisher) (l : ℕ)
    (w : O → ℝ) (g : O → List Bool) :=
  (D true).accProb l w g - (D false).accProb l w g

/-- A circuit implementation obligation for each hardwired table. The real
error allowance permits truncating anomalously long sender encodings. -/
def FrozenImplementation : Prop :=
  ∀ P : Protocol k X Y (randomOT i),P.IsEfficient → ∀ K,ExactKernel C i K →
    ∀ (b : Bool) (S : CoinAlg), S.IsPPT → ∀ t : ℝ,0<t →
    let J : Finset (Fin k) := if b then univ else ∅
    ∃ (D : ∀ l,Bool → Seed i P b l → Distinguisher) (c : ℕ),
      (∀ l a r,(D l a r).inLen l ≤ (l+2)^c ∧ ((D l a r).circ l).gates.length ≤ (l+2)^c) ∧
      ∀ᶠ l in atTop,∀ T,
        (∀ x : Fin 2 → Bool,(∑ ω,P.realW C l x ω*fixedScore i P b l x T ω) ≤
          signedAcc (fun a => D l a T) l (P.realW C l x) (P.realTuple (!b) J l x)+t) ∧
        (∑ x : Fin 2 → Bool,unifW _ x*signedAcc (fun a => D l a T) l (unifW _)
          (idealTuple (randomOT i) S (!b) J l x)) ≤ (if b then 0 else 1/2)+t

private theorem average_upper {A : Type} [Fintype A] (w : A → ℝ) (law : Law w)
    (f g : A → ℝ) (d : ℝ) (bound : ∀ a,f a ≤ g a+d) :
    (∑ a,w a*f a) ≤ (∑ a,w a*g a)+d := by
  have H := sum_le_sum (s:=univ) (fun a _ => mul_le_mul_of_nonneg_left (bound a) (law.1 a))
  simpa [mul_add,sum_add_distrib,← sum_mul,law.2] using H

theorem privacy_of_frozen_implementation (impl : FrozenImplementation C i) : RawPrivacyTests C i := by
  intro P eff secS secR K hK η hη
  have side (b : Bool) : ∀ᶠ l in atTop,
      (∑ x,unifW _ x * ∑ s,P.wS l s*rawTest C i b P K l x s) ≤ (if b then 0 else 1/2)+η := by
    let J : Finset (Fin k) := if b then univ else ∅
    have sec : ∃ e : ℕ → ℝ,Tendsto e atTop (𝓝 0) ∧ P.SecErr C (!b) J e := by
      cases b <;> first | exact secS | exact secR
    obtain ⟨e,lim,S,hS,close⟩ := sec
    let t := η/8
    have ht : 0<t := by dsimp [t]; positivity
    obtain ⟨D,c,sz,implEv⟩ := impl P eff K hK b S hS t ht
    let W := weights C i P K b
    have law l : Law (W l) := weights_law C i P K hK b l
    letI (l : ℕ) : Nonempty (Seed i P b l) := by
      by_contra h; letI : IsEmpty (Seed i P b l) := ⟨fun u => h ⟨u⟩⟩
      have H := (law l).2; simp at H
    obtain ⟨ν,negl,transf⟩ := signed_transfer close D c sz
    have ip : Law (unifW (Fin 2 → Bool)) := ⟨fun _ => by unfold unifW; positivity,by norm_num [unifW]⟩
    filter_upwards [implEv,lim.eventually_lt_const ht,negligible_eventually_small negl ht] with l ok he hn
    let realS (x : Fin 2 → Bool) T := signedAcc (fun a => D l a T) l (P.realW C l x) (P.realTuple (!b) J l x)
    let idealS (x : Fin 2 → Bool) T := signedAcc (fun a => D l a T) l (unifW _) (idealTuple (randomOT i) S (!b) J l x)
    have realBounds x : (∑ s,P.wS l s*rawTest C i b P K l x s) ≤ (∑ T,W l T*realS x T)+t := by
      rw [bridge C i P K hK]; exact average_upper _ (law l) _ _ _ (fun T => (ok T).1 x)
    have initial := average_upper _ ip _ _ _ realBounds
    have transfer := transf l _ (fun _ => W l) ip.1 ip.2 (fun _ => (law l).1) (fun _ => (law l).2)
    change (∑ x,unifW _ x*∑ T,W l T*realS x T) ≤ (∑ x,unifW _ x*∑ T,W l T*idealS x T)+_ at transfer
    have last : (∑ x,unifW _ x*∑ T,W l T*idealS x T) ≤ (if b then 0 else 1/2)+t := by
      simp_rw [mul_sum]; rw [sum_comm]
      have ub := average_upper (W l) (law l) (fun T => ∑ x,unifW _ x*idealS x T) (fun _ => 0)
        ((if b then 0 else 1/2)+t) (fun T => by simpa [idealS,J] using (ok T).2)
      simp only [mul_zero,sum_const_zero,zero_add] at ub
      simpa only [mul_sum,mul_left_comm] using ub
    apply initial.trans
    have h := transfer.trans (add_le_add last (le_refl _))
    apply (add_le_add h (le_refl t)).trans
    dsimp only [t] at *; linarith only [he,hn,hη]
  filter_upwards [side false,side true] with l h0 h1 b
  cases b <;> assumption
end
end NoisyOWMPC.Necessity
namespace NoisyOWMPC.Supplement
open Filter Topology

/-- The published conclusion follows conditional on implementing the two frozen-table tests. -/
theorem theorem_6_2_of_frozen_implementation {k : ℕ} (hk : 1 ≤ k) {X : Type} [Fintype X] {Y : Fin k → Type}
    [∀ i, Fintype (Y i)] (C : ∀ i, DMC X (Y i))
    (tests : ∀ i,Necessity.FrozenImplementation C i)
    (hreal : ∀ F : Functionality k, F.IsPolyCircuit → ∃ P : Protocol k X Y F, P.IsEfficient ∧
      (∃ εcor : ℕ → ℝ, Tendsto εcor atTop (𝓝 0) ∧ P.CorrErr C εcor) ∧
      ∀ (withS : Bool) (J : Finset (Fin k)),
        ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ P.SecErr C withS J ε) :
    ∃ β : ∀ i, X → Y i → Bool, NoisePreserving C β :=
  theorem_6_2_of_raw_privacy hk C (fun i => Necessity.privacy_of_frozen_implementation C i (tests i)) hreal
end NoisyOWMPC.Supplement

end


section

namespace NoisyOWMPC.Necessity
open Finset Classical LaconicBarrier QAdvFew.PoQOracle
noncomputable section

/-- Invert the public tagged-pair encoding. A field ends at 00. A payload
bit is preceded by 1. An unfinished field or an invalid token is rejected. -/
def unpackFields : List Bool → List Bool → Option (List (List Bool))
  | [], [] => some []
  | [], _ :: _ => none
  | true :: b :: tail, acc => unpackFields tail (b :: acc)
  | false :: false :: tail, acc => (acc.reverse :: ·) <$> unpackFields tail []
  | _, _ => none

private theorem unpack_field (u acc tail : List Bool) :
    unpackFields (u.flatMap (fun b => [true,b]) ++ [false,false] ++ tail) acc =
      ((acc.reverse ++ u) :: ·) <$> unpackFields tail [] := by
  induction u generalizing acc with
  | nil => simp [unpackFields]
  | cons b u ih =>
    simpa [List.flatMap_cons, List.append_assoc, unpackFields] using ih (b :: acc)

theorem unpack_tup (xs : List (List Bool)) : unpackFields (tup xs) [] = some xs := by
  induction xs with
  | nil => rfl
  | cons u xs ih =>
    change unpackFields ((u.flatMap _ ++ [false,false]) ++ tup xs) [] = _
    rw [unpack_field, ih]
    rfl

/-- This score reads the two public payloads and runs a single total decoder
on the simulated view. Both openings therefore use the same hidden-bit game. -/
def parsedReceiver (decode : List Bool → Reply × Reply) (z : List Bool) : ℝ :=
  match unpackFields z [] with
  | some [[a,b],_,v] => (flipScore (a,b) (decode v).1 (decode v).2 : ℤ)
  | _ => 0

def outputBranch (i : ℕ) (outs : List Bool) : Bool :=
  (((unpackFields outs []).getD [])[i]?.getD [])[1]?.getD false

def parsedSender (i : ℕ) (predict : List Bool → Bool) (z : List Bool) : ℝ :=
  match unpackFields z [] with
  | some [_,outs,v] => if predict v = outputBranch i outs then 1 else 0
  | _ => 0

private theorem bits_two (x : Fin 2 → Bool) : bits x = [x 0,x 1] := by
  simp [bits,List.ofFn_succ]

theorem parsedReceiver_tup (decode : List Bool → Reply × Reply) (x : Fin 2 → Bool) (o v) :
    parsedReceiver decode (tup [bits x,o,v]) =
      (flipScore (x 0,x 1) (decode v).1 (decode v).2 : ℤ) := by
  simp [parsedReceiver, unpack_tup, bits_two]

private theorem all_outputs {k : ℕ} (o : Fin k → Option (Fin 2 → Bool)) (i : Fin k) :
    outputBranch i.val (outsEnc (fun j : Fin k => j ∉ (∅ : Finset (Fin k))) o) =
      match o i with | none => false | some v => v 0 := by
  simp [outputBranch,outsEnc,unpack_tup]
  cases h : o i <;> simp [optEnc,bits_two]

theorem parsedSender_tup {k : ℕ} (i : Fin k) (predict : List Bool → Bool)
    (x : Fin 2 → Bool) (o : Fin k → Option (Fin 2 → Bool)) (v) :
    parsedSender i.val predict (tup [bits x,outsEnc (fun j => j ∉ (∅ : Finset (Fin k))) o,v]) =
      (if predict v = (match o i with | none => false | some y => y 0) then 1 else 0) := by
  simp only [parsedSender,unpack_tup,all_outputs]

private def pairEquiv : (Bool × Bool) ≃ (Fin 2 → Bool) where
  toFun := inputPair
  invFun x := (x 0,x 1)
  left_inv x := by simp [inputPair]
  right_inv x := by funext j; fin_cases j <;> simp [inputPair]

/-- The expected parsed score in the exact ideal receiver experiment,
including both functionality and simulator randomness. -/
theorem parsed_receiver_ideal {k : ℕ} (i : Fin k) (S : CoinAlg) (l : ℕ)
    (decode : List Bool → Reply × Reply) :
    (∑ x : Fin 2 → Bool, unifW _ x * ∑ ω, unifW _ ω *
      parsedReceiver decode (idealTuple (randomOT i) S false univ l x ω)) ≤ 0 := by
  classical
  let A := (Fin k → Fin 1 → Bool) × (Fin (S.coins l) → Bool)
  let f (x : Fin 2 → Bool) (ω : A) :=
    parsedReceiver decode (idealTuple (randomOT i) S false univ l x ω)
  have h (ω : A) : ∑ x, f x ω ≤ 0 := by
    rw [← pairEquiv.sum_comp (fun x => f x ω)]
    have eq (x : Bool × Bool) : f (pairEquiv x) ω =
        (flipScore x (decode (receiverIdealView i S l ω.1 ω.2 x)).1
          (decode (receiverIdealView i S l ω.1 ω.2 x)).2 : ℤ) := by
      unfold f idealTuple
      refine (parsedReceiver_tup decode (inputPair x) _ _).trans ?_
      simp [pairEquiv,inputPair,receiverIdealView]
    simp_rw [eq]
    exact_mod_cast ideal_receiver_score i S l ω.1 ω.2 decode
  change (∑ x : Fin 2 → Bool, (1/(Fintype.card (Fin 2 → Bool) : ℝ)) *
    ∑ ω : A, unifW A ω * f x ω) ≤ 0
  rw [← mul_sum,sum_comm]
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  apply sum_nonpos
  intro ω _
  rw [← mul_sum]
  exact mul_nonpos_of_nonneg_of_nonpos (by unfold unifW; positivity) (h ω)

private theorem unif_prod {A B : Type} [Fintype A] [Fintype B] (a : A) (b : B) :
    unifW (A × B) (a,b) = unifW A a * unifW B b := by
  simp [unifW,Fintype.card_prod,mul_comm]

private theorem unif_sum (A : Type) [Fintype A] [Nonempty A] : ∑ a,unifW A a = 1 := by
  have hn : (Fintype.card A : ℝ) ≠ 0 := by positivity
  simp [unifW,hn]

/-- For any fixed public input, the actual ideal tuple gives a total sender
predictor exactly one half agreement with the selected honest output branch. -/
theorem parsed_sender_ideal {k : ℕ} (i : Fin k) (S : CoinAlg) (l : ℕ)
    (predict : List Bool → Bool) (x : Fin 2 → Bool) :
    (∑ ω, unifW _ ω * parsedSender i.val predict
      (idealTuple (randomOT i) S true ∅ l x ω)) = 1/2 := by
  classical
  let f (ρ : Fin k → Fin 1 → Bool) (σ : Fin (S.coins l) → Bool) : ℝ :=
    if predict (senderIdealView i S l x ρ σ) = ρ i 0 then 1 else 0
  have eq (ρ : Fin k → Fin 1 → Bool) (σ : Fin (S.coins l) → Bool) : parsedSender i.val predict
      (idealTuple (randomOT i) S true ∅ l x (ρ,σ)) = f ρ σ := by
    unfold idealTuple
    exact parsedSender_tup i predict x (fun j => some ((randomOT i).f l j x (ρ j))) _
  rw [Fintype.sum_prod_type,sum_comm]
  change (∑ σ : Fin (S.coins l) → Bool, ∑ ρ : Fin k → Fin 1 → Bool, unifW _ (ρ,σ) *
    parsedSender i.val predict (idealTuple (randomOT i) S true ∅ l x (ρ,σ))) = 1/2
  simp_rw [eq,unif_prod, mul_right_comm (unifW _ _) (unifW _ _) (f _ _)]
  simp_rw [← sum_mul, show ∀ σ, (∑ ρ, unifW _ ρ * f ρ σ) = 1/2 from
    fun σ => ideal_sender_agreement i S l x σ predict, ← mul_sum, unif_sum, mul_one]

end
end NoisyOWMPC.Necessity


end

section

namespace NoisyOWMPC.Necessity
open Finset Classical LaconicBarrier QAdvFew.PoQOracle
noncomputable section

/-- Read one field of a framed tuple, defaulting to the empty string. -/
def fieldAt (z : List Bool) (j : ℕ) := ((unpackFields z []).getD [])[j]?.getD []

theorem fieldAt_tup (us : List (List Bool)) (j : ℕ) :
    fieldAt (tup us) j = us[j]?.getD [] := by simp [fieldAt,unpack_tup]

def readBits (n : ℕ) (v : List Bool) (j : Fin n) := v[j.val]?.getD false

private theorem read_bits (n : ℕ) (v : Fin n → Bool) : readBits n (bits v) = v := by
  funext j; simp [readBits,bits]

/-- A finite lookup of a single alphabet symbol. Its table is fixed independently
of the security parameter and can reject strings outside the encoding's image. -/
def readSymbol (A : Type) [Fintype A] (z : List Bool) : Option A :=
  if h : ∃ a,symEnc A (symWidth A) a = z then some h.choose else none

private theorem frame_symbol_inj {A : Type} [Fintype A] {a b : A}
    (eq : symEnc A (symWidth A) a=symEnc A (symWidth A) b) : a=b := by
  let w := symWidth A
  let e := Fintype.equivFin A
  change List.ofFn (fun j : Fin w => (e a).val.testBit (w-1-j)) =
    List.ofFn (fun j : Fin w => (e b).val.testBit (w-1-j)) at eq
  apply e.injective; apply Fin.ext; apply Nat.eq_of_testBit_eq
  intro j; by_cases hj : j<w
  · have atj := congrFun (List.ofFn_injective eq) (⟨w-1-j,by omega⟩ : Fin w)
    simpa [show w-1-(w-1-j)=j by omega] using atj
  · have bound (u : A) : (e u).val < 2^j := (e u).isLt.trans_le
        ((Nat.lt_size_self (Fintype.card A)).le.trans (Nat.pow_le_pow_right (by decide) (show w ≤ j by omega)))
    rw [Nat.testBit_lt_two_pow (bound a),Nat.testBit_lt_two_pow (bound b)]

private theorem read_symbol (A : Type) [Fintype A] (a : A) :
    readSymbol A (symEnc A (symWidth A) a) = some a := by
  unfold readSymbol
  rw [dif_pos ⟨a,rfl⟩]
  congr 1
  exact frame_symbol_inj (Classical.choose_spec (show ∃ b,symEnc A (symWidth A) b = symEnc A (symWidth A) a from ⟨a,rfl⟩))

def readWord (A : Type) [Fintype A] : (n : ℕ) → List Bool → Option (Fin n → A)
  | 0,z => if z.isEmpty then some Fin.elim0 else none
  | n+1,z => do
    let a ← readSymbol A (z.take (symWidth A))
    let w ← readWord A n (z.drop (symWidth A))
    return Fin.cons a w

theorem read_word {A : Type} [Fintype A] {n : ℕ} (w : Fin n → A) :
    readWord A n (wordEnc A w) = some w := by
  induction n with
  | zero => simp [wordEnc,readWord,Subsingleton.elim (Fin.elim0 : Fin 0 → A) w]
  | succ n ih =>
    let u := symEnc A (symWidth A) (w 0)
    let v := wordEnc A (fun j : Fin n => w j.succ)
    have hlen : u.length = symWidth A := by simp [u,symEnc,KarpLiptonOM.binW]
    change readWord A (n+1) (wordEnc A w) = _
    rw [show wordEnc A w = u ++ v by simp [u,v,wordEnc,List.ofFn_succ]]
    simp only [readWord,← hlen,List.take_left,List.drop_left]
    rw [show readSymbol A u = some (w 0) from read_symbol A (w 0),
      show readWord A n v = some (fun j : Fin n => w j.succ) from ih _]
    simp
    exact funext fun j => Fin.cases rfl (fun _ => rfl) j

variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ j,Fintype (Y j)]
variable (i : Fin k) (P : Protocol k X Y (randomOT i))

/-- Receiver coalition test. It reads one common message and all k channel
words. Invalid channel words give two identical replies (signed score zero). -/
def frozenReceiverDecode (l : ℕ) (T : Fin (P.N l) → (∀ j,Y j) → Y i)
    (v : List Bool) : Reply × Reply :=
  let τ := readBits (P.L l) (fieldAt (fieldAt v i.val) 0)
  let words (j : Fin k) := readWord (Y j) (P.N l) (fieldAt (fieldAt v j.val) 1)
  if h : ∀ j,(words j).isSome then
    let y (t : Fin (P.N l)) (j : Fin k) := ((words j).get (h j)) t
    (readReply i P l τ (fun t => y t i),readReply i P l τ (fun t => T t (y t)))
  else ((false,false),(false,false))

/-- Sender test. The encoded reference coins are skipped. The prediction uses
only the broadcast message and the sent channel word. -/
def frozenSenderPredict (l : ℕ) (T : Fin (P.N l) → X → Y i)
    (v : List Bool) : Bool :=
  let fields := fieldAt v 0
  let τ := readBits (P.L l) (fieldAt fields 1)
  match readWord X (P.N l) (fieldAt fields 2) with
  | none => false
  | some w => (readReply i P l τ (fun t => T t (w t))).1

set_option backward.isDefEq.respectTransparency false in
theorem frozen_sender_real (l : ℕ) (x : Fin 2 → Bool) (T : Fin (P.N l) → X → Y i)
    (ω : P.RS l × (Fin (P.N l) → ∀ j,Y j)) :
    parsedSender i.val (frozenSenderPredict i P l T) (P.realTuple true ∅ l x ω) =
      senderScore i P l x T ω := by
  unfold Protocol.realTuple
  refine (parsedSender_tup i _ x (P.out l x ω) _).trans ?_
  simp [frozenSenderPredict,Protocol.viewEnc,fieldAt_tup,read_bits,read_word,
    senderScore,readReply,recvChoice,Protocol.out]
  split <;> rename_i h <;> simp only [h]
  all_goals exact if_congr eq_comm rfl rfl

theorem frozen_receiver_real (l : ℕ) (x : Fin 2 → Bool)
    (T : Fin (P.N l) → (∀ j,Y j) → Y i) (ω : P.RS l × (Fin (P.N l) → ∀ j,Y j)) :
    parsedReceiver (frozenReceiverDecode i P l T) (P.realTuple false univ l x ω) =
      receiverScore i P l x T ω := by
  have h (j : Fin k) : fieldAt (P.viewEnc false univ l x ω) j.val =
      tup [bits (P.send l x ω.1).1,wordEnc (Y j) (fun p => ω.2 p j)] := by
    simp [Protocol.viewEnc,fieldAt_tup]
    apply congrArg (fun a : Fin k => tup [bits (P.send l x ω.1).1,wordEnc (Y a) (fun p => ω.2 p a)])
    exact List.getElem_finRange _
  unfold Protocol.realTuple
  refine (parsedReceiver_tup _ x _ _).trans ?_
  have word (j : Fin k) : readWord (Y j) (P.N l)
      (fieldAt (fieldAt (P.viewEnc false univ l x ω) j.val) 1) = some (fun p => ω.2 p j) := by
    simp [h,fieldAt_tup,read_word]
  have get (j : Fin k) (hw) := Option.get_of_eq_some hw (word j)
  simp [frozenReceiverDecode,h,fieldAt_tup,read_bits,read_word,receiverScore,get]

end
end NoisyOWMPC.Necessity


end

section

namespace NoisyOWMPC.Necessity
open Finset Classical LaconicBarrier QAdvFew.PoQOracle
noncomputable section

def frameSize (widths : List ℕ) := widths.foldr (fun w n => 2*w+2+n) 0

theorem tup_size (xs : List (List Bool)) : (tup xs).length = frameSize (xs.map List.length) := by
  have esc (v : List Bool) : (v.flatMap fun b => [true,b]).length = 2*v.length := by
    induction v with
    | nil => rfl
    | cons b v ih => simp [ih]; omega
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    change ((v.flatMap (fun b => [true,b]) ++ [false,false]) ++ tup vs).length = _
    simp [ih,esc,frameSize]; omega

private theorem word_size {A : Type} [Fintype A] {n : ℕ} (w : Fin n → A) :
    (wordEnc A w).length = n * symWidth A := by
  induction n with
  | zero => simp [wordEnc]
  | succ n ih =>
    rw [show wordEnc A w = symEnc A (symWidth A) (w 0) ++ wordEnc A (fun j : Fin n => w j.succ)
      by simp [wordEnc,List.ofFn_succ]]
    simp [ih,symEnc,KarpLiptonOM.binW,Nat.succ_mul,Nat.add_comm]

variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ j,Fintype (Y j)]
variable (i : Fin k) (P : Protocol k X Y (randomOT i))

def receiverLimit (l : ℕ) := frameSize ((List.finRange k).map fun j =>
    frameSize [P.L l,P.N l * symWidth (Y j)])

theorem receiver_view_size (l : ℕ) (x : Fin 2 → Bool) (ω : P.RS l × (Fin (P.N l) → ∀ j,Y j)) :
    (P.viewEnc false univ l x ω).length = receiverLimit i P l := by
  simp [Protocol.viewEnc,receiverLimit,tup_size,List.map_map,Function.comp_def,bits,word_size]

def senderFrame (l : ℕ) (x : Fin 2 → Bool) (s : P.RS l) :=
  tup [P.encRS l s,bits (P.send l x s).1,wordEnc X (P.send l x s).2]

theorem sender_view_frame (l : ℕ) (x : Fin 2 → Bool) (ω : P.RS l × (Fin (P.N l) → ∀ j,Y j)) :
    P.viewEnc true ∅ l x ω = tup [senderFrame i P l x ω.1] := by
  simp [Protocol.viewEnc,senderFrame]

theorem send_of_frame_eq (l : ℕ) (x : Fin 2 → Bool) {a b : P.RS l}
    (h : senderFrame i P l x a = senderFrame i P l x b) : P.send l x a = P.send l x b := by
  have hr := congrArg (fun z => unpackFields z []) h
  simp [senderFrame,unpack_tup] at hr
  exact Prod.ext (List.ofFn_injective hr.2.1) (Option.some.inj
    (by simpa [read_word] using congrArg (readWord X (P.N l)) hr.2.2))

/-- Lift the encoded-sender tail estimate to the full real experiment.
The joint channel outputs are sampled after the sender. A signed coin weight
is allowed because the conditioning statistic factors through the frame. -/
theorem joint_sender_tail (C : ∀ j,DMC X (Y j)) (eff : P.IsEfficient) :
    ∃ q : ℕ, ∀ l (x : Fin 2 → Bool)
      (g : P.RS l × (Fin (P.N l) → ∀ j,Y j) → ℝ),
      (∀ ω, |g ω| ≤ 1) →
      (∀ s y, (senderFrame i P l x s).length ≤ (l+2)^q → g (s,y)=0) →
      (∀ a b, senderFrame i P l x a = senderFrame i P l x b → ∀ y,g (a,y)=g (b,y)) →
      |∑ ω, P.realW C l x ω * g ω| ≤ 2*(2:ℝ)^(-(l:ℤ)) := by
  classical
  obtain ⟨q,tail⟩ := sender_view_tail i P eff
  refine ⟨q,?_⟩
  intro l x g bound short factor
  let frame := senderFrame i P l x
  let p (s : P.RS l) (y : Fin (P.N l) → ∀ j,Y j) := ∏ t,jointP C ((P.send l x s).2 t) (y t)
  have nn s y : 0 ≤ p s y := prod_nonneg fun t _ => prod_nonneg fun j _ => (C j).nonneg _ _
  have unit s : ∑ y,p s y = 1 := by
    unfold p; rw [← Fintype.prod_sum]
    have norm (a : X) : ∑ y,jointP C a y = 1 := by
      unfold jointP; rw [← Fintype.prod_sum]; simp [DMC.sum_one]
    simp [norm]
  let E (s : P.RS l) := ∑ y, p s y * g (s,y)
  have eb s : |E s| ≤ 1 := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ y, p s y * 1 := sum_le_sum (fun y _ => by
        rw [abs_mul,abs_of_nonneg (nn s y)]; exact mul_le_mul_of_nonneg_left (bound _) (nn s y))
      _ = 1 := by simp [unit]
  have ef a b (h : frame a = frame b) : E a = E b := by
    simp only [E,p,send_of_frame_eq i P l x h,factor a b h]
  let f (z : List Bool) := if h : ∃ s, frame s=z then E h.choose else 0
  have fe s : f (frame s) = E s := by
    unfold f; rw [dif_pos ⟨s,rfl⟩]; exact ef _ _ (Classical.choose_spec
      (show ∃ a,frame a=frame s from ⟨s,rfl⟩))
  have fb z : |f z| ≤ 1 := by unfold f; split <;> first | apply eb | norm_num
  have fz z (h : z.length ≤ (l+2)^q) : f z = 0 := by
    unfold f; split
    next ht =>
      apply sum_eq_zero; intro y _
      rw [short _ y (by change (frame ht.choose).length ≤ _; rw [ht.choose_spec]; exact h),mul_zero]
    next => rfl
  have H := tail l x f fb fz
  change |∑ s,P.wS l s*f (frame s)| ≤ _ at H
  simpa only [Fintype.sum_prod_type,Protocol.realW,fe,E,p,mul_sum,mul_assoc] using H

end
end NoisyOWMPC.Necessity


end

section

namespace NoisyOWMPC.Necessity
open Finset Classical LaconicBarrier QAdvFew.PoQOracle Filter Topology
noncomputable section
variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ j,Fintype (Y j)]
variable (i : Fin k) (P : Protocol k X Y (randomOT i))

def limitedReceiver (l : ℕ) (T : Seed i P true l) (v : List Bool) :=
  if v.length ≤ receiverLimit i P l then frozenReceiverDecode i P l T v
  else ((false,false),(false,false))

def limitedSender (l q : ℕ) (T : Seed i P false l) (v : List Bool) :=
  if v.length ≤ 2*(l+2)^q+2 then frozenSenderPredict i P l T v else false

def limitedScore (b : Bool) (l q : ℕ) (T : Seed i P b l) : List Bool → ℝ := by
  cases b
  · exact parsedSender i.val (limitedSender i P l q T)
  · exact parsedReceiver (limitedReceiver i P l T)

def charge (D : Bool → Distinguisher) (l : ℕ) (z : List Bool) : ℝ :=
  (if (D true).acc l z then 1 else 0) - (if (D false).acc l z then 1 else 0)

set_option backward.isDefEq.respectTransparency false in
theorem signedAcc_eq {A : Type} [Fintype A] (D : Bool → Distinguisher) (l : ℕ)
    (w : A → ℝ) (u : A → List Bool) :
    signedAcc D l w u = ∑ a,w a * charge D l (u a) := by
  classical
  simp only [signedAcc,charge,Distinguisher.accProb,wprob,mul_sub,mul_ite,mul_one,mul_zero,sum_sub_distrib]
  congr 1 <;> apply sum_congr rfl <;> intro a _ <;> split <;> simp_all

/-- Only deterministic circuit evaluation on well-framed outer tuples is
required. The inner view may be any string, including one exceeding the
cutoff. No channel, simulator, probability law, or error parameter occurs. -/
def FramedCircuits : Prop :=
  ∀ P : Protocol k X Y (randomOT i), P.IsEfficient → ∀ (b : Bool) (q : ℕ),
    let J : Finset (Fin k) := if b then univ else ∅
    ∃ (D : ∀ l,Bool → Seed i P b l → Distinguisher) (c : ℕ),
      (∀ l a T,(D l a T).inLen l ≤ (l+2)^c ∧ ((D l a T).circ l).gates.length ≤ (l+2)^c) ∧
      ∀ l T (x : Fin 2 → Bool) (o : Fin k → Option (Fin 2 → Bool)) (v : List Bool),
        let z := tup [bits x,outsEnc (fun j => j ∉ J) o,v]
        charge (fun a => D l a T) l z = limitedScore i P b l q T z

private theorem real_receiver_limited (l q : ℕ) (x : Fin 2 → Bool) (T : Seed i P true l)
    (ω : P.RS l × (Fin (P.N l) → ∀ j,Y j)) :
    limitedScore i P true l q T (P.realTuple false univ l x ω) = receiverScore i P l x T ω := by
  apply Eq.trans _ (frozen_receiver_real i P l x T ω)
  change parsedReceiver _ (tup [bits x,_,_]) = parsedReceiver _ (tup [bits x,_,_])
  rw [parsedReceiver_tup,parsedReceiver_tup]
  simp [limitedReceiver,receiver_view_size]

private theorem real_sender_short (l q : ℕ) (x : Fin 2 → Bool) (T : Seed i P false l)
    (ω : P.RS l × (Fin (P.N l) → ∀ j,Y j))
    (h : (senderFrame i P l x ω.1).length ≤ (l+2)^q) :
    limitedScore i P false l q T (P.realTuple true ∅ l x ω) = senderScore i P l x T ω := by
  apply Eq.trans _ (frozen_sender_real i P l x T ω)
  have size : (P.viewEnc true ∅ l x ω).length ≤ 2*(l+2)^q+2 := by
    rw [sender_view_frame,tup_size]; simp [frameSize]; omega
  change parsedSender i.val _ (tup [bits x,outsEnc _ (P.out l x ω),_]) =
    parsedSender i.val _ (tup [bits x,outsEnc _ (P.out l x ω),_])
  simp only [parsedSender,unpack_tup,limitedSender,if_pos size]

private theorem sender_diff_bounded (l q : ℕ) (x : Fin 2 → Bool) (T : Seed i P false l)
    (ω : P.RS l × (Fin (P.N l) → ∀ j,Y j)) :
    |senderScore i P l x T ω - limitedScore i P false l q T (P.realTuple true ∅ l x ω)| ≤ 1 := by
  have formula := parsedSender_tup i (limitedSender i P l q T) x (P.out l x ω) (P.viewEnc true ∅ l x ω)
  change |senderScore i P l x T ω - parsedSender _ _ _| ≤ 1
  have bnd (p r : Prop) [Decidable p] [Decidable r] :
      |(if p then (1:ℝ) else 0) - (if r then 1 else 0)| ≤ 1 := by split <;> split <;> norm_num
  calc
    _ = _ := congrArg (fun r : ℝ => |senderScore i P l x T ω - r|) formula
    _ ≤ 1 := bnd _ _

private theorem sender_tuple_congr (l : ℕ) (x : Fin 2 → Bool) {a b : P.RS l}
    (h : senderFrame i P l x a = senderFrame i P l x b) (y : Fin (P.N l) → ∀ j,Y j) :
    P.realTuple true ∅ l x (a,y) = P.realTuple true ∅ l x (b,y) := by
  simp only [Protocol.realTuple,sender_view_frame,Protocol.out,send_of_frame_eq i P l x h,h]

theorem frozen_of_framed (C : ∀ j,DMC X (Y j)) (impl : FramedCircuits (X:=X) (Y:=Y) i) :
    FrozenImplementation C i := by
  classical
  intro P eff K hK b S hS t ht
  obtain ⟨q,tail⟩ := joint_sender_tail i P C eff
  obtain ⟨D,c,size,eval⟩ := impl P eff b q
  refine ⟨D,c,size,?_⟩
  have dec : Tendsto (fun l : ℕ => (2:ℝ)^(-(l:ℤ))) atTop (𝓝 0) := by
    simpa [zpow_neg,inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num : (2:ℝ)⁻¹ < 1)
  filter_upwards [dec.eventually_lt_const (show 0 < t/2 by positivity)] with l small
  intro T
  let J : Finset (Fin k) := if b then univ else ∅
  have real (x : Fin 2 → Bool) (ω) : charge (fun a => D l a T) l (P.realTuple (!b) J l x ω) =
      limitedScore i P b l q T (P.realTuple (!b) J l x ω) :=
    eval l T x (P.out l x ω) _
  have ideal (x : Fin 2 → Bool) (ω) : charge (fun a => D l a T) l (idealTuple (randomOT i) S (!b) J l x ω) =
      limitedScore i P b l q T (idealTuple (randomOT i) S (!b) J l x ω) :=
    eval l T x (fun j => some ((randomOT i).f l j x (ω.1 j))) _
  change (∀ x : Fin 2 → Bool, _ ≤ signedAcc _ l _ (P.realTuple (!b) J l x)+t) ∧
    (∑ x : Fin 2 → Bool, unifW _ x * signedAcc _ l _ (idealTuple (randomOT i) S (!b) J l x)) ≤ _
  simp_rw [signedAcc_eq,real,ideal]
  cases b
  · constructor
    · intro x
      let g (ω : P.RS l × (Fin (P.N l) → ∀ j,Y j)) :=
        senderScore i P l x T ω - limitedScore i P false l q T (P.realTuple true ∅ l x ω)
      have H := tail l x g (sender_diff_bounded i P l q x T)
        (fun s y h => sub_eq_zero.mpr (real_sender_short i P l q x T (s,y) h).symm)
        (fun a b h y => by
          simp only [g,senderScore,send_of_frame_eq i P l x h,sender_tuple_congr i P l x h])
      have R := (le_abs_self _).trans H
      simp only [g,mul_sub,sum_sub_distrib] at R
      change (∑ ω,P.realW C l x ω * senderScore i P l x T ω) ≤
        (∑ ω,P.realW C l x ω * limitedScore i P false l q T (P.realTuple true ∅ l x ω)) + t
      linarith only [small,R]
    · change (∑ x : Fin 2 → Bool,unifW _ x * ∑ ω,unifW _ ω * parsedSender _ _
        (idealTuple (randomOT i) S true ∅ l x ω)) ≤ 1/2+t
      simp_rw [parsed_sender_ideal]
      rw [← sum_mul]; simp [unifW,ht.le]
  · constructor
    · intro x
      change (∑ ω,P.realW C l x ω * receiverScore i P l x T ω) ≤
        (∑ ω,P.realW C l x ω * limitedScore i P true l q T (P.realTuple false univ l x ω)) + t
      simp [real_receiver_limited,ht.le]
    · exact (parsed_receiver_ideal i S l (limitedReceiver i P l T)).trans (by simpa using ht.le)

end
end NoisyOWMPC.Necessity
namespace NoisyOWMPC.Supplement
open Filter Topology

/-- Reduction to deterministic Boolean circuits for two bounded-view tests. -/
theorem theorem_6_2_of_framed_circuits {k : ℕ} (hk : 1 ≤ k) {X : Type} [Fintype X] {Y : Fin k → Type}
    [∀ i, Fintype (Y i)] (C : ∀ i, DMC X (Y i))
    (tests : ∀ i,Necessity.FramedCircuits (X:=X) (Y:=Y) i)
    (hreal : ∀ F : Functionality k, F.IsPolyCircuit → ∃ P : Protocol k X Y F, P.IsEfficient ∧
      (∃ εcor : ℕ → ℝ, Tendsto εcor atTop (𝓝 0) ∧ P.CorrErr C εcor) ∧
      ∀ (withS : Bool) (J : Finset (Fin k)),
        ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ P.SecErr C withS J ε) :
    ∃ β : ∀ i, X → Y i → Bool, NoisePreserving C β :=
  theorem_6_2_of_frozen_implementation hk C (fun i => Necessity.frozen_of_framed i C (tests i)) hreal

end NoisyOWMPC.Supplement


end


section
set_option autoImplicit false
namespace MixedORAM.PublicRead.CrossingCircuit
open KarpLiptonOM

/-- A Boolean formula whose leaves name existing wires. -/
inductive Expr
  | lit (b : Bool)
  | wire (i : ℕ)
  | neg (p : Expr)
  | conj (p q : Expr)
  | disj (p q : Expr)

def Expr.eval (v : List Bool) : Expr → Bool
  | .lit b => b
  | .wire i => v.getD i false
  | .neg p => !(p.eval v)
  | .conj p q => p.eval v && q.eval v
  | .disj p q => p.eval v || q.eval v

def Expr.cost : Expr → ℕ
  | .lit _ | .wire _ => 1
  | .neg p => p.cost+1
  | .conj p q | .disj p q => p.cost+q.cost+1

def Expr.Valid (n : ℕ) : Expr → Prop
  | .wire i => i<n
  | .lit _ => True
  | .neg p => p.Valid n
  | .conj p q | .disj p q => p.Valid n ∧ q.Valid n

/-- Compile a formula using its starting wire count. Every formula emits
at least one gate; its last gate holds the result. -/
def Expr.emit (p : Expr) (n : ℕ) : List Gate := match p with
  | .lit b => [.const b]
  | .wire i => [.and i i]
  | .neg u => u.emit n ++ [.not (n+u.cost-1)]
  | .conj u v => u.emit n ++ v.emit (n+u.cost) ++ [.and (n+u.cost-1) (n+u.cost+v.cost-1)]
  | .disj u v => u.emit n ++ v.emit (n+u.cost) ++ [.or (n+u.cost-1) (n+u.cost+v.cost-1)]

private def step (v : List Bool) (g : Gate) := v ++ [match g with
  | .const b => b
  | .not i => !(v.getD i false)
  | .and i j => v.getD i false && v.getD j false
  | .or i j => v.getD i false || v.getD j false]

private def Ordered (n : ℕ) (gs : List Gate) :=
  ∀ (j : ℕ) (hj : j<gs.length), ∀ i∈gs[j].refs, i<n+j

private theorem ordered_append {n : ℕ} {x y : List Gate} (hx : Ordered n x) (hy : Ordered (n+x.length) y) :
    Ordered n (x++y) := by
  intro j hj i hi
  by_cases h : j<x.length
  · rw [List.getElem_append_left h] at hi; exact hx j h i hi
  · rw [List.getElem_append_right (by omega : x.length≤j)] at hi
    simp only [List.length_append] at hj
    have := hy (j-x.length) (by omega) i hi; omega

private theorem ordered_one {n : ℕ} {g : Gate} (h : ∀ i∈g.refs, i<n) : Ordered n [g] := by
  intro j hj i hi
  have : j=0 := by simpa using hj
  subst j; exact h i hi

theorem Expr.emit_length (p : Expr) (n : ℕ) : (p.emit n).length=p.cost := by
  induction p generalizing n <;> simp [emit,cost, Nat.add_assoc, *]

private theorem Expr.cost_pos (p : Expr) : 0<p.cost := by cases p <;> simp [cost]

private theorem Expr.mono {n m : ℕ} (p : Expr) (h : n ≤ m) (v : p.Valid n) : p.Valid m := by
  induction p with
  | wire i => exact Nat.lt_of_lt_of_le v h
  | lit b => trivial
  | neg p ih => exact ih v
  | conj p q ih jh | disj p q ih jh => exact ⟨ih v.1,jh v.2⟩

theorem Expr.emit_ordered (p : Expr) (n : ℕ) (ok : p.Valid n) : Ordered n (p.emit n) := by
  induction p generalizing n with
  | lit b => apply ordered_one; simp [Gate.refs]
  | wire i => apply ordered_one; simpa [Gate.refs,Valid] using ok
  | neg p ih =>
    apply ordered_append (ih n ok); apply ordered_one
    simp [Gate.refs,emit_length]; have := p.cost_pos; omega
  | conj p q ih jh | disj p q ih jh =>
    apply ordered_append
    · apply ordered_append (ih n ok.1)
      rw [emit_length]; exact jh _ (q.mono (by omega) ok.2)
    · apply ordered_one; simp [Gate.refs,emit_length]
      have := p.cost_pos; have := q.cost_pos; omega

private theorem stable (p : Expr) (v extra : List Bool) (h : p.Valid v.length) :
    p.eval (v++extra)=p.eval v := by
  induction p with
  | wire i => simp [Expr.eval,List.getD_eq_getElem?_getD,List.getElem?_append_left h]
  | lit b => rfl
  | neg p ih => exact congrArg (!·) (ih h)
  | conj _ _ ih jh | disj _ _ ih jh => simp [Expr.eval,ih h.1,jh h.2]

/-- Appending gates preserves every previous wire and writes the formula's
value at the last wire. -/
private theorem meaning (p : Expr) (v : List Bool) (h : p.Valid v.length) :
    ∃ mid : List Bool, mid.length+1=p.cost ∧
      (p.emit v.length).foldl step v = v++mid++[p.eval v] := by
  induction p generalizing v with
  | lit b => exact ⟨[],rfl,by simp [Expr.emit,Expr.eval,step]⟩
  | wire i => exact ⟨[],rfl,by simp [Expr.emit,Expr.eval,step]⟩
  | neg p ih =>
    obtain ⟨xs,hx,eq⟩ := ih v h
    refine ⟨xs++[p.eval v],by simp [Expr.cost,hx],?_⟩
    simp only [Expr.emit,List.foldl_append,eq,List.foldl_cons,List.foldl_nil,step,Expr.eval]
    rw [show v.length+p.cost-1=(v++xs).length by simp; omega]
    simp [List.getD_eq_getElem?_getD,List.append_assoc]
  | conj p q ih jh | disj p q ih jh =>
    obtain ⟨xs,hx,eq⟩ := ih v h.1
    let v' := v++xs++[p.eval v]
    have len : v'.length=v.length+p.cost := by simp [v'] <;> omega
    have inc : v.length≤v'.length := by omega
    obtain ⟨ys,hy,ey⟩ := jh v' (q.mono inc h.2)
    have st : q.eval v'=q.eval v := by simpa [v',List.append_assoc] using stable q v (xs++[p.eval v]) h.2
    let ys' := xs++[p.eval v]++ys++[q.eval v]
    refine ⟨ys',by simp [ys',Expr.cost]; omega,?_⟩
    simp only [Expr.emit,List.foldl_append,eq,← len,ey,st,List.foldl_cons,List.foldl_nil,step,Expr.eval]
    have idx : v.length+p.cost-1=(v++xs).length := by simp; omega
    have idy : v'.length+q.cost-1=(v'++ys).length := by simp; omega
    simp only [← len] at idx
    rw [idx,idy]
    have first : (v'++ys++[q.eval v]).getD (v++xs).length false=p.eval v := by
      rw [List.getD_append _ _ _ _ (by simp [v'] <;> omega),List.getD_append _ _ _ _ (by simp [v'])]
      simp [v',List.getD_eq_getElem?_getD]
    have last : (v'++ys++[q.eval v]).getD (v'++ys).length false=q.eval v := by
      simp [List.getD_eq_getElem?_getD]
    rw [show (q.emit v'.length).foldl step (v++xs++[p.eval v]) = v'++ys++[q.eval v] by simpa only [st] using ey,first,last]
    simp [ys',v',List.append_assoc]

def Expr.rename (f : ℕ → ℕ) : Expr → Expr
  | .lit b => .lit b
  | .wire i => .wire (f i)
  | .neg p => .neg (p.rename f)
  | .conj p q => .conj (p.rename f) (q.rename f)
  | .disj p q => .disj (p.rename f) (q.rename f)

private theorem rename_cost (p : Expr) (f : ℕ → ℕ) : (p.rename f).cost=p.cost := by
  induction p <;> simp [Expr.rename,Expr.cost, *]

private theorem rename_valid (p : Expr) {n m : ℕ} (f : ℕ → ℕ) (h : p.Valid n)
    (ok : ∀ i<n, f i < m) : (p.rename f).Valid m := by
  induction p with
  | lit b => trivial
  | wire i => exact ok i h
  | neg p ih => exact ih h
  | conj p q ih jh | disj p q ih jh => exact ⟨ih h.1,jh h.2⟩

private theorem rename_eval (p : Expr) (f : ℕ → ℕ) (v w : List Bool) (h : p.Valid v.length)
    (ok : ∀ i<v.length, w.getD (f i) false=v.getD i false) :
    (p.rename f).eval w=p.eval v := by
  induction p with
  | lit b => rfl
  | wire i => exact ok i h
  | neg p ih => exact congrArg (!·) (ih h)
  | conj p q ih jh | disj p q ih jh => simp [Expr.eval,Expr.rename,ih h.1,jh h.2]

def rowsEval (v : List Bool) (rows : List Expr) := rows.foldl (fun u p => u++[p.eval u]) v

def rowsValid (n : ℕ) (rows : List Expr) := ∀ i (h : i<rows.length), rows[i].Valid (n+i)

private theorem length_run (gs : List Gate) (v : List Bool) :
    (gs.foldl step v).length=v.length+gs.length := by
  induction gs generalizing v with
  | nil => simp
  | cons g gs ih => simp [List.foldl,ih,step]; omega

private theorem compileAux (rows : List Expr) {n m : ℕ} (ok : rowsValid n rows)
    (f : ℕ → ℕ) (bound : ∀ i<n, f i < m) :
    ∃ gs : List Gate, ∃ out : ℕ → ℕ, Ordered m gs ∧ gs.length=(rows.map Expr.cost).sum ∧
      (∀ i<n+rows.length, out i < m+gs.length) ∧
      ∀ (v w : List Bool), v.length=n → w.length=m →
      (∀ i<n, w.getD (f i) false=v.getD i false) → ∀ i<n+rows.length,
        (gs.foldl step w).getD (out i) false=(rowsEval v rows).getD i false := by
  induction rows generalizing n m f with
  | nil =>
    exact ⟨[],f,by simp [Ordered],rfl,by simpa using bound,by
      intro v w hv hw agree; simpa [rowsEval] using agree⟩
  | cons p ps ih =>
    have valid := ok 0 (by simp)
    change p.Valid (n+0) at valid
    let q := p.rename f
    let gs := q.emit m
    have len : gs.length=p.cost := (q.emit_length m).trans (rename_cost ..)
    let loc (i : ℕ) := if i=n then m+p.cost-1 else f i
    have room : ∀ i<n+1, loc i < m+p.cost := by
      intro i hi; dsimp [loc]; split_ifs with h
      · have := p.cost_pos; omega
      · have := bound i (by omega); omega
    have tail : rowsValid (n+1) ps := by
      intro i hi; have hh := ok (i+1) (by simp; omega)
      change (ps[i]).Valid (n+(i+1)) at hh; convert hh using 1 <;> omega
    obtain ⟨rest,out,ord,size,endb,meaning'⟩ := ih tail loc room
    refine ⟨gs++rest,out,ordered_append (q.emit_ordered _ (rename_valid _ _ valid bound)) (by simpa [len] using ord),
      by simp [len,size],by simpa [len,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using endb,?_⟩
    intro v w hv hw agree i hi
    obtain ⟨mid,hmid,hm⟩ := meaning q w (by rw [hw]; exact rename_valid _ _ valid bound)
    have sem := rename_eval p f v w (hv ▸ valid) (by simpa [hv] using agree)
    have eq : gs.foldl step w = w++mid++[p.eval v] := by simpa [gs,q,hw,sem] using hm
    rw [List.foldl_append]
    apply meaning' (v++[p.eval v]) (gs.foldl step w) (by simp [hv]) (by simp [length_run,hw,len]) _ i (by simp at hi; omega)
    intro j hj; by_cases h : j=n
    · subst j; simp only [loc,if_pos rfl,eq]
      have last : m+p.cost-1=(w++mid).length := by rw [rename_cost] at hmid; simp [hw]; omega
      rw [last,← hv]; simp [List.getD_eq_getElem?_getD]
    · have hj' : j<n := by omega
      simp only [loc,if_neg h,eq]
      rw [List.getD_append _ _ _ _ (by simp [hw]; have := bound j hj'; omega),
        List.getD_append _ _ _ _ (hw ▸ bound j hj'),List.getD_append _ _ _ _ (hv ▸ hj')]
      exact agree j hj'

/-- A table of formulas may refer to inputs and any earlier row. Compiling
the table pays the sum of the individual formula sizes, even for shared rows.
One final gate copies the selected logical output. -/
theorem compile_rows (n : ℕ) (rows : List Expr) (ok : rowsValid n rows) (i : ℕ) (hi : i<n+rows.length) :
    ∃ C : Circuit n, C.gates.length=(rows.map Expr.cost).sum+1 ∧
      ∀ v : List Bool, v.length=n → C.eval v = (rowsEval v rows).getD i false := by
  obtain ⟨gs,out,ord,size,bound,sem⟩ := compileAux rows ok id (fun _ h => h)
  let copy := Gate.and (out i) (out i)
  let C : Circuit n := ⟨gs++[copy],ordered_append ord (ordered_one (by simpa [copy,Gate.refs] using bound i hi))⟩
  refine ⟨C,by simp [C,size],?_⟩
  intro v hv
  have eq := sem v v hv hv (fun _ _ => rfl) i hi
  change (((gs++[copy]).foldl step v).drop v.length).getLastD false = _
  simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,step,copy,Bool.and_self]
  rw [List.drop_append_of_le_length (by rw [length_run]; omega)]
  simpa [step] using eq

/-- Unroll a finite table whose rows refer only to inputs and earlier rows.
The invariant supplies the intended value of every logical wire as a
function of the original input. -/
theorem compile_table (n count limit : ℕ) (row : ℕ → Expr) (value : List Bool → ℕ → Bool)
    (valid : ∀ i<count, (row i).Valid (n+i)) (cost : ∀ i<count, (row i).cost≤limit)
    (inputs : ∀ v : List Bool, v.length=n → ∀ i<n, value v i=v.getD i false)
    (correct : ∀ v : List Bool, v.length=n → ∀ i<count, ∀ w : List Bool, w.length=n+i →
      (∀ j<n+i, w.getD j false=value v j) → (row i).eval w=value v (n+i))
    (j : ℕ) (hj : j<n+count) :
    ∃ C : Circuit n, C.gates.length≤count*limit+1 ∧ ∀ v : List Bool, v.length=n → C.eval v=value v j := by
  let rows (t : ℕ) := (List.range t).map row
  have snoc (i : ℕ) : rows (i+1)=rows i++[row i] := by simp [rows,List.range_succ]
  have len (i : ℕ) : (rows i).length=i := by simp [rows]
  have bound (t : ℕ) (ht : t≤count) : ((rows t).map Expr.cost).sum≤t*limit := by
    induction t with
    | zero => simp [rows]
    | succ t ih =>
      rw [snoc,List.map_append,List.sum_append,Nat.succ_mul]
      simpa using Nat.add_le_add (ih (by omega)) (cost t (by omega))
  have laws (v : List Bool) (hv : v.length=n) (t : ℕ) (ht : t≤count) :
      (rowsEval v (rows t)).length=n+t ∧
      ∀ i<n+t, (rowsEval v (rows t)).getD i false=value v i := by
    induction t with
    | zero => simpa [rows,rowsEval,hv] using (show v.length=n ∧ ∀ i<n, v.getD i false=value v i from
        ⟨hv,fun i hi => (inputs v hv i hi).symm⟩)
    | succ t ih =>
      obtain ⟨ll,agree⟩ := ih (by omega)
      let w := rowsEval v (rows t)
      change w.length=n+t at ll
      have he := correct v hv t (by omega) w ll agree
      rw [snoc]; simp only [rowsEval,List.foldl_append,List.foldl_cons,List.foldl_nil]; change (w++[(row t).eval w]).length=_ ∧ _
      constructor
      · simp only [List.length_append,List.length_singleton,ll]; omega
      · intro i hi; change (w++[_]).getD i false=_
        by_cases h : i<n+t
        · rw [List.getD_append _ _ _ _ (by change i<w.length; omega)]; exact agree i h
        · have eq : i=n+t := by omega
          rw [eq,← ll,List.getD_eq_getElem?_getD,List.getElem?_concat_length]
          change (row t).eval w=value v w.length; rw [ll]; exact he
  have wf : rowsValid n (rows count) := by
    intro i hi
    simpa [rows] using valid i (by simpa [rows] using hi)
  obtain ⟨C,size,output⟩ := compile_rows n (rows count) wf j (by simpa [len] using hj)
  exact ⟨C,by rw [size]; exact Nat.add_le_add_right (bound count le_rfl) 1,
    fun v hv => (output v hv).trans ((laws v hv count le_rfl).2 j hj)⟩

end MixedORAM.PublicRead.CrossingCircuit


end

section
set_option autoImplicit false
namespace MixedORAM.PublicRead.CrossingCircuit
open KarpLiptonOM

private def gateRow (base : ℕ) : Gate → Expr
  | .const b => .lit b
  | .not i => .neg (.wire (base+i))
  | .and i j => .conj (.wire (base+i)) (.wire (base+j))
  | .or i j => .disj (.wire (base+i)) (.wire (base+j))

private def gateVal (v : List Bool) : Gate → Bool
  | .const b => b
  | .not i => !(v.getD i false)
  | .and i j => v.getD i false && v.getD j false
  | .or i j => v.getD i false || v.getD j false

private def gateValues : List Gate → List Bool → List Bool
  | [], _ => []
  | g::gs, v =>
    let b := gateVal v g
    b :: gateValues gs (v++[b])

private theorem len_values (gs : List Gate) (v : List Bool) : (gateValues gs v).length=gs.length := by
  induction gs generalizing v <;> simp [gateValues, *]

private theorem fold_values (gs : List Gate) (v : List Bool) :
    gs.foldl (fun w g => w++[gateVal w g]) v=v++gateValues gs v := by
  induction gs generalizing v with
  | nil => simp [gateValues]
  | cons g gs ih => simp [List.foldl_cons,ih,gateValues,List.append_assoc]

private theorem eval_values {n : ℕ} (C : Circuit n) (v : List Bool) :
    C.eval v=(gateValues C.gates v).getLastD false := by
  change ((C.gates.foldl (fun w g => w++[gateVal w g]) v).drop v.length).getLastD false=_
  rw [fold_values]; simp

private theorem gate_rows (gs : List Gate) (w v : List Bool) :
    rowsEval (w++v) (gs.map (gateRow w.length))=(w++v)++gateValues gs v := by
  have wire (x : List Bool) (i : ℕ) : (w++x).getD (w.length+i) false=x.getD i false := by
    rw [List.getD_append_right _ _ _ _ (by omega)]; simp
  have one (x : List Bool) (g : Gate) : (gateRow w.length g).eval (w++x)=gateVal x g := by
    cases g <;> simp [gateRow,Expr.eval,gateVal,wire,-List.getD_eq_getElem?_getD]
  induction gs generalizing v with
  | nil => simp [rowsEval,gateValues]
  | cons g gs ih =>
    simp only [List.map_cons,rowsEval,List.foldl_cons,one]
    rw [List.append_assoc]
    change rowsEval (w++(v++[gateVal v g])) _=_
    rw [ih]; simp [gateValues,List.append_assoc]

/-- Append a published circuit after any earlier rows. Its inputs occupy
the contiguous block beginning at base. The extra row copies the answer
or emits false for a circuit with no gates. -/
def embeddedRows {n : ℕ} (base : ℕ) (C : Circuit n) : List Expr :=
  C.gates.map (gateRow base) ++
  [if C.gates.isEmpty then .lit false else .wire (base+n+C.gates.length-1)]

theorem embedded_valid {n : ℕ} (base : ℕ) (C : Circuit n) :
    rowsValid (base+n) (embeddedRows base C) := by
  intro j hj
  unfold embeddedRows at hj ⊢
  by_cases h : j < C.gates.length
  · rw [List.getElem_append_left (by simpa using h),List.getElem_map]
    have valid := C.wf j h
    cases eq : C.gates[j] <;> rw [eq] at valid <;> simp_all [Gate.refs,gateRow,Expr.Valid] <;> omega
  · simp only [List.length_append,List.length_map,List.length_singleton] at hj
    obtain rfl : j=C.gates.length := by omega
    rw [List.getElem_append_right (by simp)]
    simp only [List.length_map,Nat.sub_self,List.getElem_cons_zero]
    split
    · trivial
    · change base+n+C.gates.length-1 < base+n+C.gates.length
      have : 0 < C.gates.length := by cases eq : C.gates <;> simp_all
      omega

theorem embedded_size {n : ℕ} (base : ℕ) (C : Circuit n) :
    (embeddedRows base C).length=C.gates.length+1 ∧
    ((embeddedRows base C).map Expr.cost).sum≤3*C.gates.length+1 := by
  have cost (gs : List Gate) : ((gs.map (gateRow base)).map Expr.cost).sum≤3*gs.length := by
    induction gs with
    | nil => simp
    | cons g gs ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      cases g <;> simp only [gateRow,Expr.cost] <;> omega
  constructor
  · simp [embeddedRows]
  · have bound := cost C.gates
    unfold embeddedRows
    rw [List.map_append,List.sum_append]
    split <;> simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost] <;> omega

theorem embedded_eval {n : ℕ} (C : Circuit n) (w x : List Bool) (len : x.length=n) :
    ∃ out : List Bool, out.length=C.gates.length ∧
      rowsEval (w++x) (embeddedRows w.length C)=(w++x)++out++[C.eval x] := by
  let out := gateValues C.gates x
  have size : out.length=C.gates.length := len_values .. 
  refine ⟨out,size,?_⟩
  unfold embeddedRows
  simp only [rowsEval,List.foldl_append,List.foldl_cons,List.foldl_nil]
  change rowsEval (w++x) (C.gates.map _) ++ [Expr.eval (rowsEval (w++x) (C.gates.map (gateRow w.length))) _] = _
  rw [gate_rows]
  change (w++x)++out++[(if C.gates.isEmpty then Expr.lit false else .wire _).eval ((w++x)++out)] = _
  rw [eval_values]
  congr 2
  by_cases empty : C.gates.isEmpty
  · simp [show C.gates=[] by simpa using empty,gateValues,Expr.eval]
  · rw [if_neg empty]; simp only [Expr.eval]
    have pos : 0 < out.length := by rw [size]; cases eq : C.gates <;> simp_all
    rw [List.getD_append_right _ _ _ _ (by simp only [List.length_append,len]; omega)]
    rw [show w.length+n+C.gates.length-1-(w++x).length=out.length-1 by simp [len]; omega]
    cases eq : out using List.reverseRecOn with
    | nil => simp [eq] at pos
    | append_singleton ys y =>
      change (ys++[y]).getD ((ys++[y]).length-1) false = out.getLastD false
      rw [eq]; simp [List.getD_eq_getElem?_getD]

end MixedORAM.PublicRead.CrossingCircuit

end

section
set_option autoImplicit false
namespace MixedORAM.PublicRead.CrossingCircuit
open KarpLiptonOM

theorem rowsValid_append {n : ℕ} {xs ys : List Expr}
    (first : rowsValid n xs) (second : rowsValid (n+xs.length) ys) :
    rowsValid n (xs++ys) := by
  intro i hi
  by_cases lt : i < xs.length
  · rw [List.getElem_append_left lt]; exact first i lt
  · rw [List.getElem_append_right (by omega : xs.length ≤ i)]
    simp only [List.length_append] at hi
    have same : n+i=n+xs.length+(i-xs.length) := by omega
    rw [same]; exact second _ (by omega)

private theorem gather (w : List Bool) (refs : List ℕ) (bound : ∀ i∈refs, i<w.length) (extra : List Bool) :
    rowsEval (w++extra) (refs.map Expr.wire) =
      (w++extra)++refs.map (fun i => w.getD i false) := by
  induction refs generalizing extra with
  | nil => simp [rowsEval]
  | cons i refs ih =>
    have lt := bound i (by simp)
    have rest : ∀ h∈refs, h<w.length := fun h hh => bound h (by simp [hh])
    simp only [List.map_cons,rowsEval,List.foldl_cons,Expr.eval,List.getD_append _ _ _ _ lt]
    rw [List.append_assoc]
    change rowsEval (w++(extra++[w.getD i false])) _=_
    rw [ih rest]; simp [List.append_assoc]

/-- Invoke a circuit on any list of earlier wires. A wire may occur more
than once and arguments need not be adjacent. -/
def callRows {n : ℕ} (top : ℕ) (refs : List ℕ) (C : Circuit n) :=
  refs.map Expr.wire ++ embeddedRows top C

theorem call_valid {n top : ℕ} {refs : List ℕ} (C : Circuit n) (len : refs.length=n)
    (bound : ∀ i∈refs, i<top) : rowsValid top (callRows top refs C) := by
  apply rowsValid_append
  · intro j hj
    simp only [List.getElem_map,Expr.Valid]
    have := bound _ (List.getElem_mem (l:=refs) (n:=j) (by simpa using hj))
    omega
  · simpa [len] using embedded_valid top C

theorem call_size {n top : ℕ} {refs : List ℕ} (C : Circuit n) (len : refs.length=n) :
    (callRows top refs C).length=n+C.gates.length+1 ∧
    ((callRows top refs C).map Expr.cost).sum≤n+3*C.gates.length+1 := by
  have price : ((refs.map Expr.wire).map Expr.cost).sum=refs.length := by
    clear len
    induction refs with
    | nil => rfl
    | cons i refs ih => simp only [List.map_cons,List.sum_cons,Expr.cost,List.length_cons,ih]; omega
  obtain ⟨length,cost⟩ := embedded_size top C
  simp only [callRows,List.length_append,List.length_map,len,List.map_append,List.sum_append,price,length]
  omega

theorem call_eval {n : ℕ} (refs : List ℕ) (C : Circuit n) (w : List Bool) (len : refs.length=n)
    (bound : ∀ i∈refs, i<w.length) :
    ∃ hidden : List Bool, hidden.length=n+C.gates.length ∧
      rowsEval w (callRows w.length refs C)=w++hidden++[C.eval (refs.map (fun i => w.getD i false))] := by
  let x := refs.map (fun i => w.getD i false)
  have hx : x.length=n := by simp [x,len]
  obtain ⟨out,size,ev⟩ := embedded_eval C w x hx
  have selected : rowsEval w (refs.map Expr.wire)=w++x := by
    simpa only [List.append_nil,x] using gather w refs bound []
  refine ⟨x++out,by simp [hx,size],?_⟩
  simp only [callRows,rowsEval,List.foldl_append]
  change rowsEval (rowsEval w (refs.map Expr.wire)) (embeddedRows w.length C)=_
  rw [selected,ev]; simp only [List.append_assoc,x]

end MixedORAM.PublicRead.CrossingCircuit

end

section
set_option autoImplicit false
namespace MixedORAM.PublicRead.CrossingCircuit
open KarpLiptonOM

private def price (n g : ℕ) := n+3*g+1

private theorem parallelRows {n : ℕ} (cs : List (Circuit n)) :
    ∃ rows : List Expr, ∃ refs : List ℕ, rowsValid n rows ∧ refs.length=cs.length ∧
      (∀ i∈refs, i<n+rows.length) ∧
      (rows.map Expr.cost).sum≤(cs.map (fun C => price n C.gates.length)).sum ∧
      ∀ x : List Bool, x.length=n → ∃ tail : List Bool, tail.length=rows.length ∧
        rowsEval x rows=x++tail ∧ refs.map (fun i => (x++tail).getD i false)=cs.map (fun C => C.eval x) := by
  induction cs using List.reverseRecOn with
  | nil => exact ⟨[],[],by simp [rowsValid],rfl,by simp,by simp,fun x _ => ⟨[],rfl,by simp [rowsEval],rfl⟩⟩
  | append_singleton cs C ih =>
    obtain ⟨rows,refs,valid,rlen,low,cost,ev⟩ := ih
    let top := n+rows.length
    let block := callRows top (List.range n) C
    let last := top+n+C.gates.length
    have bound (i : ℕ) (hi : i∈List.range n) : i<top := by
      have := List.mem_range.mp hi; dsimp [top]; omega
    obtain ⟨bl,bc⟩ := call_size (top:=top) (refs:=List.range n) C (by simp)
    change block.length=_ at bl
    refine ⟨rows++block,refs++[last],rowsValid_append valid (call_valid C (by simp) bound),by simp [rlen],?_,?_,?_⟩
    · intro i hi; simp only [List.mem_append,List.mem_singleton] at hi
      simp only [List.length_append,bl]
      rcases hi with hi|rfl
      · have := low i hi; omega
      · dsimp [last,top]; omega
    · simp only [List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
      dsimp only [price]; change ((rows.map Expr.cost).sum+(block.map Expr.cost).sum)≤_
      dsimp only [price] at cost
      change (block.map Expr.cost).sum ≤ _ at bc
      omega
    · intro x hx
      obtain ⟨tail,ht,hr,hs⟩ := ev x hx
      let w := x++tail
      have hw : w.length=top := by simp [w,top,hx,ht]
      obtain ⟨hidden,hh,hb⟩ := call_eval (List.range n) C w (by simp) (by simpa only [hw] using bound)
      have inputs : (List.range n).map (fun i => w.getD i false)=x := by
        apply List.ext_getElem
        · simp [hx]
        · intro j h1 h2
          simp only [List.getElem_map,List.getElem_range]
          rw [show w.getD j false=x.getD j false from List.getD_append _ _ _ _ h2]
          simp [List.getD_eq_getElem?_getD,h2]
      rw [hw,inputs] at hb
      refine ⟨tail++hidden++[C.eval x],by simp [ht,hh,bl],?_,?_⟩
      · simp only [rowsEval,List.foldl_append] at hr ⊢
        rw [hr]; change rowsEval w block=_
        rw [hb]; simp [w,List.append_assoc]
      · have old (i : ℕ) (hi : i∈refs) :
            (w++(hidden++[C.eval x])).getD i false=w.getD i false :=
          List.getD_append _ _ _ _ (hw ▸ low i hi)
        have lastval : (w++hidden++[C.eval x]).getD last false=C.eval x := by
          have idx : last=(w++hidden).length := by simp [last,hw,hh]; omega
          rw [idx]; simp [List.getD_eq_getElem?_getD]
        simp only [List.map_append,List.map_cons,List.map_nil]
        congr 1
        · rw [←hs]; apply List.map_congr_left; intro i hi
          simpa only [w,List.append_assoc] using old i hi
        · simpa only [List.cons.injEq,and_true,w,List.append_assoc] using lastval

/-- Compose a Boolean circuit with a parallel bank on a common input. Gate
cost is additive in all bank gates, even when the output circuit reuses a value. -/
theorem parallel_compose {n : ℕ} (cs : List (Circuit n)) (D : Circuit cs.length) :
    ∃ C : Circuit n, C.gates.length ≤ (cs.map (fun B => n+3*B.gates.length+1)).sum+
      (cs.length+3*D.gates.length+1)+1 ∧
      ∀ x : List Bool, x.length=n → C.eval x=D.eval (cs.map (fun B => B.eval x)) := by
  obtain ⟨rows,refs,valid,len,bound,price',ev⟩ := parallelRows cs
  let top := n+rows.length
  let block := callRows top refs D
  have ok := rowsValid_append valid (call_valid D len bound)
  obtain ⟨bl,bc⟩ := call_size (top:=top) (refs:=refs) D len
  change block.length=_ at bl
  let last := top+cs.length+D.gates.length
  obtain ⟨C,size,run⟩ := compile_rows n (rows++block) ok last (by simp only [List.length_append,bl]; dsimp [last,top]; omega)
  refine ⟨C,?_,?_⟩
  · rw [size,List.map_append,List.sum_append]; dsimp only [price] at price'
    change (block.map Expr.cost).sum≤_ at bc; omega
  · intro x hx
    obtain ⟨tail,ht,hr,hs⟩ := ev x hx
    have hw : (x++tail).length=top := by simp [top,hx,ht]
    obtain ⟨hidden,hh,hb⟩ := call_eval refs D (x++tail) len (by simpa only [hw] using bound)
    rw [hw,hs] at hb
    rw [run x hx]; simp only [rowsEval,List.foldl_append] at hr ⊢; rw [hr]
    change (rowsEval (x++tail) block).getD last false=_
    rw [hb,show last=(x++tail++hidden).length by simp [last,hw,hh]; omega]
    simp [List.getD_eq_getElem?_getD]

end MixedORAM.PublicRead.CrossingCircuit

end

section

namespace NoisyOWMPC.Necessity.Machine
open KarpLiptonOM MixedORAM.PublicRead.CrossingCircuit
noncomputable section

inductive Slot
  | head
  | left (j : ℕ)
  | right (j : ℕ)
  deriving DecidableEq

def Slot.distance : Slot → ℕ
  | .head => 0
  | .left j | .right j => j+1

def cell {Γ} (t : Tape Γ) : Slot → Option Γ
  | .head => t.head
  | .left j => t.left.getD j none
  | .right j => t.right.getD j none

/-- A moved tape reads either the just-written square or one old square. -/
def source : CookPvsNP.Move → Slot → Option Slot
  | .left,.head => some (.left 0)
  | .left,.left j => some (.left (j+1))
  | .left,.right 0 => none
  | .left,.right (j+1) => some (.right j)
  | .right,.head => some (.right 0)
  | .right,.right j => some (.right (j+1))
  | .right,.left 0 => none
  | .right,.left (j+1) => some (.left j)

theorem moved_cell {Γ} (t : Tape Γ) (w : Option Γ) (d : CookPvsNP.Move) (s : Slot) :
    cell (t.move w d) s = (source d s).elim w (cell t) := by
  cases t with
  | mk L H R =>
    cases d <;> cases s with
    | head => cases L <;> cases R <;> rfl
    | left j => cases j <;> cases L <;> cases R <;> simp [Tape.move,cell,source,List.getD_eq_getElem?_getD]
    | right j => cases j <;> cases L <;> cases R <;> simp [Tape.move,cell,source,List.getD_eq_getElem?_getD]

theorem source_distance (d : CookPvsNP.Move) (s u : Slot) (h : source d s=some u) :
    u.distance ≤ s.distance+1 := by
  cases d <;> cases s with
  | head => simp [source] at h; subst u; decide
  | left j | right j =>
    cases j <;> simp [source] at h <;> subst u <;> simp [Slot.distance]

inductive Atom (M : OracleTM)
  | state (q : M.Q)
  | square (work : Bool) (s : Slot) (symbol : Option M.Γ)
  deriving DecidableEq

def Atom.radius {M} : Atom M → ℕ
  | .state _ => 0
  | .square _ s _ => s.distance

def Atom.read {M} (c : M.Cfg) : Atom M → Bool
  | .state q => decide (c.state=q)
  | .square b s a => decide (cell (if b then c.work else c.query) s=a)

abbrev Control (M : OracleTM) := M.Q × Option M.Γ × Option M.Γ

private def active (M : OracleTM) (c : M.Cfg) : Control M := (c.state,c.work.head,c.query.head)

private def guard (M : OracleTM) (addr : Atom M → ℕ) (r : Control M) : Expr :=
  .conj (.wire (addr (.state r.1))) (.conj (.wire (addr (.square true .head r.2.1)))
    (.wire (addr (.square false .head r.2.2))))

private def row (M : OracleTM) (addr : Atom M → ℕ) (r : Control M) (a : Atom M) : Expr :=
  if r.1=M.qaccept ∨ r.1=M.qreject then .wire (addr a)
  else if r.1=M.qquery then
    match a with
    | .state q => .lit (decide (M.qno=q))
    | .square .. => .wire (addr a)
  else
    let tr := M.δ r.1 r.2.1 r.2.2
    match a with
    | .state q => .lit (decide (tr.1=q))
    | .square b s z =>
      let mv := if b then tr.2.1 else tr.2.2
      match source mv.2 s with
      | none => .lit (decide (mv.1=z))
      | some u => .wire (addr (.square b u z))

private theorem row_eval (M : OracleTM) (c : M.Cfg) (a : Atom M) (addr : Atom M → ℕ) (v : List Bool)
    (given : ∀ u : Atom M,u.radius ≤ a.radius+1 → v.getD (addr u) false = u.read c) :
    (row M addr (active M c) a).eval v = a.read (M.step ∅ c) := by
  by_cases halt : c.state=M.qaccept ∨ c.state=M.qreject
  · simpa [active,row,halt,Expr.eval,OracleTM.step] using given a (by omega)
  by_cases query : c.state=M.qquery
  · have nh : ¬(M.qquery=M.qaccept ∨ M.qquery=M.qreject) := query ▸ halt
    cases a with
    | state q => simp [active,row,halt,nh,query,Expr.eval,OracleTM.step,Atom.read]
    | square b s z =>
      simpa [active,row,halt,nh,query,Expr.eval,OracleTM.step,Atom.read] using given (.square b s z) (by omega)
  cases a with
  | state q => simp [active,row,halt,query,Expr.eval,OracleTM.step,Atom.read]; exact decide_eq_decide.mpr Iff.rfl
  | square b s z =>
    cases b <;> simp only [active,row,if_neg halt,if_neg query,OracleTM.step,Atom.read,
      Bool.false_eq_true,if_false,if_true,moved_cell]
    all_goals split <;> rename_i h
    all_goals simp only [h,Option.elim,Expr.eval]
    all_goals first | rfl | apply given; exact source_distance _ _ _ h

private def unionRows (M : OracleTM) (addr : Atom M → ℕ) (a : Atom M) : List (Control M) → Expr
  | [] => .lit false
  | r :: rs => .disj (.conj (guard M addr r) (row M addr r a)) (unionRows M addr a rs)

private theorem union_eval (M : OracleTM) (c : M.Cfg) (a : Atom M) (addr : Atom M → ℕ) (v : List Bool)
    (given : ∀ u : Atom M,u.radius ≤ a.radius+1 → v.getD (addr u) false = u.read c) (rs : List (Control M)) :
    (unionRows M addr a rs).eval v = (decide (active M c ∈ rs) && a.read (M.step ∅ c)) := by
  have guardOK (r : Control M) : (guard M addr r).eval v = decide (active M c=r) := by
    simp only [guard,Expr.eval,given (.state _) (by simp [Atom.radius]),
      given (.square true .head _) (by simp [Atom.radius,Slot.distance]),
      given (.square false .head _) (by simp [Atom.radius,Slot.distance])]
    simp [Atom.read,cell,active,Prod.ext_iff,Bool.decide_and]
  induction rs with
  | nil => simp [unionRows,Expr.eval]
  | cons r rs ih =>
    simp only [unionRows,Expr.eval,guardOK,ih]
    by_cases h : active M c=r
    · subst r; simp [row_eval M c a addr v given]
    · simp [h]

private theorem row_leaf (M : OracleTM) (addr : Atom M → ℕ) (r : Control M) (a : Atom M) :
    (∃ j,row M addr r a = .wire (addr j)) ∨ (∃ b,row M addr r a = .lit b) := by
  unfold row
  split
  · exact Or.inl ⟨_,rfl⟩
  · split
    · cases a <;> first | exact Or.inl ⟨_,rfl⟩ | exact Or.inr ⟨_,rfl⟩
    · cases a with
      | state q => exact Or.inr ⟨_,rfl⟩
      | square b s z =>
        dsimp only; split <;> first | exact Or.inl ⟨_,rfl⟩ | exact Or.inr ⟨_,rfl⟩

/-- One row of the simulation. The state and both scanned letters select the
transition. Each tape update then reads one neighbor or the written letter. -/
def stepExpr (M : OracleTM) (addr : Atom M → ℕ) (a : Atom M) :=
  unionRows M addr a (Finset.univ : Finset (Control M)).toList

theorem step_eval (M : OracleTM) (addr : Atom M → ℕ) (a : Atom M) (c : M.Cfg)
    (v : List Bool) (given : ∀ u : Atom M,u.radius ≤ a.radius+1 → v.getD (addr u) false = u.read c) :
    (stepExpr M addr a).eval v = a.read (M.step ∅ c) := by
  simpa [stepExpr] using union_eval M c a addr v given (Finset.univ.toList)

theorem step_cost (M : OracleTM) (addr : Atom M → ℕ) (a : Atom M) :
    (stepExpr M addr a).cost = 1+8*Fintype.card (Control M) := by
  have h (rs : List (Control M)) : (unionRows M addr a rs).cost=1+8*rs.length := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      rcases row_leaf M addr r a with ⟨_,hr⟩|⟨_,hr⟩ <;> simp [unionRows,Expr.cost,hr,guard,ih] <;> omega
  simpa [stepExpr] using h Finset.univ.toList

theorem step_valid (M : OracleTM) (addr : Atom M → ℕ) (a : Atom M) (n : ℕ)
    (valid : ∀ u,addr u<n) : (stepExpr M addr a).Valid n := by
  have h (rs : List (Control M)) : (unionRows M addr a rs).Valid n := by
    induction rs with
    | nil => trivial
    | cons r rs ih =>
      refine ⟨⟨⟨valid _,valid _,valid _⟩,?_⟩,ih⟩
      rcases row_leaf M addr r a with ⟨_,hr⟩|⟨_,hr⟩ <;> rw [hr] <;> first | apply valid | trivial
  exact h _

end
end NoisyOWMPC.Necessity.Machine


end

section

namespace NoisyOWMPC.Necessity.Machine
open KarpLiptonOM MixedORAM.PublicRead.CrossingCircuit
noncomputable section

private def slots (r : ℕ) := Slot.head :: ((List.range r).map Slot.left ++ (List.range r).map Slot.right)

private def cells (M : OracleTM) (r : ℕ) : List (Atom M) :=
  (Finset.univ.toList.map Atom.state) ++
    [true,false].flatMap (fun b => (slots r).flatMap (fun s =>
      (Finset.univ : Finset (Option M.Γ)).toList.map (Atom.square b s)))

private theorem cells_mem (M : OracleTM) (r : ℕ) (a : Atom M) (h : a.radius ≤ r) : a ∈ cells M r := by
  cases a with
  | state q => simp [cells]
  | square b s z =>
    have hs : s ∈ slots r := by
      cases s <;> simp_all [slots,Atom.radius,Slot.distance] <;> omega
    cases b <;> simp [cells,hs]

theorem cells_length (M : OracleTM) (r : ℕ) : (cells M r).length =
    Fintype.card M.Q + 2*((1+2*r)*Fintype.card (Option M.Γ)) := by
  simp [cells,slots,List.length_flatMap,Function.comp_def,List.sum_replicate,Nat.mul_add,Nat.add_mul]
  ring

private theorem expr_append (p : Expr) (v u : List Bool) (h : p.Valid v.length) :
    p.eval (v++u) = p.eval v := by
  induction p with
  | wire j => simp [Expr.eval,List.getD_eq_getElem?_getD,List.getElem?_append_left h]
  | lit _ => rfl
  | neg _ ih => simp [Expr.eval,ih h]
  | conj _ _ ih jh | disj _ _ ih jh => simp [Expr.eval,ih h.1,jh h.2]

private theorem eval_parallel (ps : List Expr) (v : List Bool) (ok : ∀ p∈ps,p.Valid v.length) :
    ∀ acc : List Bool, rowsEval (v++acc) ps = v++(acc++ps.map (fun p => p.eval v)) := by
  induction ps with
  | nil => simp [rowsEval]
  | cons p ps ih =>
    intro acc
    change rowsEval ((v++acc)++[p.eval (v++acc)]) ps = _
    rw [expr_append p _ _ (ok p (by simp)),List.append_assoc,
      ih (fun q h => ok q (by simp [h]))]
    simp

private theorem valid_cat {n : ℕ} {ps qs : List Expr} (hp : rowsValid n ps)
    (hq : ∀ q∈qs,q.Valid (n+ps.length)) : rowsValid n (ps++qs) := by
  intro j hj
  by_cases h : j<ps.length
  · rw [List.getElem_append_left h]; exact hp j h
  · rw [List.getElem_append_right (by omega : ps.length ≤ j)]
    have hmono (p : Expr) {m n : ℕ} (h : m ≤ n) (v : p.Valid m) : p.Valid n := by
      induction p with
      | wire i => exact lt_of_lt_of_le v h
      | lit _ => trivial
      | neg _ ih => exact ih v
      | conj _ _ ih jh | disj _ _ ih jh => exact ⟨ih v.1,jh v.2⟩
    exact hmono _ (by omega : n+ps.length ≤ n+j) (hq _ (List.getElem_mem _))

/-- Simulate t machine steps from input wires giving a one-hot initial
configuration out to radius R. A gate list computes all requested final
state or tape bits out to radius R-t. Values outside that radius are free. -/
private theorem simulate (M : OracleTM) (n R : ℕ) (addr : Atom M → ℕ) (hv : ∀ a,addr a<n)
    (t : ℕ) : ∃ ps : List Expr, ∃ loc : Atom M → ℕ, rowsValid n ps ∧
      (ps.map Expr.cost).sum = t*(cells M R).length*(1+8*Fintype.card (Control M)) ∧
      (∀ a,loc a < n+ps.length) ∧
      ∀ (v : List Bool) (c : M.Cfg),v.length=n →
      (∀ a : Atom M,a.radius ≤ R → v.getD (addr a) false=a.read c) →
      (rowsEval v ps).length=n+ps.length ∧
      ∀ a : Atom M,a.radius+t ≤ R →
        (rowsEval v ps).getD (loc a) false = a.read (M.run ∅ t c) := by
  induction t with
  | zero =>
    refine ⟨[],addr,by simp [rowsValid],by simp,by simpa using hv,?_⟩
    intro v c hV h
    exact ⟨by simpa [rowsEval] using hV,fun a ha => h a (by omega)⟩
  | succ t ih =>
    obtain ⟨ps,loc,valid,cost,range,meaning⟩ := ih
    let as := cells M R
    let qs := as.map (stepExpr M loc)
    let off := n+ps.length
    let loc' (a : Atom M) := if a ∈ as then off+as.idxOf a else loc a
    have ok : ∀ q∈qs,q.Valid off := by
      intro q h; obtain ⟨a,_,rfl⟩ := List.mem_map.mp h; exact step_valid _ _ _ _ range
    refine ⟨ps++qs,loc',valid_cat valid ok,?_,?_,?_⟩
    · simp [qs,as,cost,List.map_map,Function.comp_def,step_cost,List.sum_replicate,Nat.succ_mul,
        Nat.add_mul]
    · intro a; dsimp [loc',off,qs]; split
      next ha => have := List.idxOf_lt_length_iff.mpr ha; simp; omega
      next => have := range a; simp; omega
    · intro v c hV init
      obtain ⟨len,values⟩ := meaning v c hV init
      let w := rowsEval v ps
      have shape : rowsEval v (ps++qs) = w++qs.map (fun p => p.eval w) := by
        rw [show rowsEval v (ps++qs) = rowsEval w qs by simp [w,rowsEval]] 
        simpa using eval_parallel qs w (by rw [show w.length=off from len]; exact ok) []
      rw [shape]
      refine ⟨by simp [w,len,Nat.add_assoc],?_⟩
      intro a ha
      have mem := cells_mem M R a (by omega)
      have atIdx : as[as.idxOf a]? = some a := List.getElem?_idxOf (by exact mem)
      have atWire : (w++qs.map (fun p => p.eval w)).getD (loc' a) false = (stepExpr M loc a).eval w := by
        have hloc : loc' a=w.length+as.idxOf a := by simp [loc',mem,w,len,off,as]
        simp [hloc,List.getD_eq_getElem?_getD,List.getElem?_append_right (Nat.le_add_right _ _),qs,atIdx]
      rw [atWire]
      have next := step_eval M loc a (M.run ∅ t c) w (fun u hu => values u (by omega))
      simpa [OracleTM.run,Function.iterate_succ_apply'] using next

theorem run_circuit (M : OracleTM) (n t : ℕ) (a : Atom M) (addr : Atom M → ℕ) (valid : ∀ u,addr u<n) :
    let R := t+a.radius
    ∃ C : Circuit n, C.gates.length =
      t*(Fintype.card M.Q + 2*((1+2*R)*Fintype.card (Option M.Γ)))*(1+8*Fintype.card (Control M))+1 ∧
      ∀ (v : List Bool) (c : M.Cfg), v.length=n →
        (∀ u : Atom M,u.radius ≤ R → v.getD (addr u) false=u.read c) →
        C.eval v = a.read (M.run ∅ t c) := by
  intro R
  obtain ⟨ps,loc,h,cost,range,sem⟩ := simulate M n R addr valid t
  obtain ⟨C,count,works⟩ := compile_rows n ps h (loc a) (range a)
  refine ⟨C,by rw [count,cost,cells_length],?_⟩
  intro v c hv init
  exact (works v hv).trans ((sem v c hv init).2 a (by dsimp [R]; omega))

private theorem valid_join {n : ℕ} {xs ys : List Expr} (hx : rowsValid n xs)
    (hy : rowsValid (n+xs.length) ys) : rowsValid n (xs++ys) := by
  intro j hj
  by_cases h : j<xs.length
  · rw [List.getElem_append_left h]; exact hx j h
  · rw [List.getElem_append_right (by omega : xs.length ≤ j)]
    simp only [List.length_append] at hj
    have eq : n+j = n+xs.length+(j-xs.length) := by omega
    rw [eq]; exact hy _ (by omega)

/-- Compile a run directly on the original input wires. Each initial state
or symbol predicate can be supplied as a formula on those wires. -/
theorem initialized_run (M : OracleTM) (n t d : ℕ) (a : Atom M) (init : Atom M → Expr)
    (valid : ∀ u,(init u).Valid n) (cost : ∀ u,(init u).cost ≤ d) :
    let R := t+a.radius
    let W := Fintype.card M.Q + 2*((1+2*R)*Fintype.card (Option M.Γ))
    ∃ C : Circuit n, C.gates.length ≤ W*d+t*W*(1+8*Fintype.card (Control M))+1 ∧
      ∀ (v : List Bool) (c : M.Cfg), v.length=n →
        (∀ u : Atom M,u.radius ≤ R → (init u).eval v=u.read c) →
        C.eval v = a.read (M.run ∅ t c) := by
  intro R W
  let as := cells M R
  let pre := as.map init
  let addr (u : Atom M) := if u ∈ as then n+as.idxOf u else n+as.idxOf (.state M.q₀)
  have stateMem : Atom.state M.q₀ ∈ as := cells_mem M R _ (Nat.zero_le _)
  have hv u : addr u < n+pre.length := by
    dsimp [addr,pre]; split
    next h => simpa using List.idxOf_lt_length_iff.mpr h
    next => simpa using List.idxOf_lt_length_iff.mpr stateMem
  have hpre : ∀ p∈pre,p.Valid n := by
    intro p h; obtain ⟨u,_,rfl⟩ := List.mem_map.mp h; exact valid _
  have ord : rowsValid n pre := by
    simpa using valid_cat (n:=n) (ps:=[]) (qs:=pre) (by simp [rowsValid]) (by simpa using hpre)
  have pcost : (pre.map Expr.cost).sum ≤ W*d := by
    have H (us : List (Atom M)) : ((us.map init).map Expr.cost).sum ≤ us.length*d := by
      induction us with
      | nil => simp
      | cons u us ih => simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]; have := cost u; omega
    simpa [pre,as,cells_length,W] using H as
  obtain ⟨ps,loc,ord',cost',range,sem⟩ := simulate M (n+pre.length) R addr hv t
  obtain ⟨C,count,works⟩ := compile_rows n (pre++ps) (valid_join ord ord') (loc a)
    (by have := range a; simp; omega)
  refine ⟨C,by rw [count,List.map_append,List.sum_append,cost',cells_length]; dsimp [W] at *; omega,?_⟩
  intro v c len h
  let w := rowsEval v pre
  have shape : w = v++pre.map (fun p => p.eval v) := by
    simpa [w] using eval_parallel pre v (by rw [len]; exact hpre) []
  have wlen : w.length=n+pre.length := by simp [shape,len]
  have hw (u : Atom M) (hu : u.radius ≤ R) : w.getD (addr u) false=u.read c := by
    have mem : u∈as := cells_mem M R u hu
    have locEq : addr u=v.length+as.idxOf u := by simp [addr,mem,len]
    simp [shape,locEq,List.getD_eq_getElem?_getD,List.getElem?_append_right (Nat.le_add_right _ _),
      pre,List.getElem?_idxOf mem,h u hu]
  have eq : rowsEval v (pre++ps) = rowsEval w ps := by simp [rowsEval,w]
  rw [works v len,eq]; exact (sem w c wlen hw).2 a (by dsimp [R]; omega)

end
end NoisyOWMPC.Necessity.Machine



end

section

namespace NoisyOWMPC.Necessity.Machine
open KarpLiptonOM MixedORAM.PublicRead.CrossingCircuit
noncomputable section

abbrev Layout := List (Option Expr)

def loadWord (layout : Layout) (v : List Bool) :=
  layout.map (fun u => u.map (fun p => p.eval v))

private def encodedCell (M : OracleTM) (z : Option M.Γ) : Option (Option Expr) → Expr
  | none => .lit (decide (none=z))
  | some none => .lit (decide (some (M.ι none)=z))
  | some (some p) =>
    .disj (.conj p (.lit (decide (some (M.ι (some true))=z))))
      (.conj (.neg p) (.lit (decide (some (M.ι (some false))=z))))

private def loader (M : OracleTM) (layout : Layout) : Atom M → Expr
  | .state q => .lit (decide (M.q₀=q))
  | .square false _ z | .square true (.left _) z => .lit (decide (none=z))
  | .square true .head z => encodedCell M z layout[0]?
  | .square true (.right j) z => encodedCell M z layout[j+1]?

private theorem load_eval (M : OracleTM) (layout : Layout) (v : List Bool) (u : Atom M) :
    (loader M layout u).eval v=u.read (M.init (loadWord layout v)) := by
  let cv (o : Option Expr) := some (M.ι (o.map (fun p => p.eval v)))
  have he (z : Option M.Γ) (i : ℕ) : (encodedCell M z layout[i]?).eval v =
      decide ((layout[i]?.bind cv)=z) := by
    cases h : layout[i]? with
    | none => rfl
    | some b =>
      cases b with
      | none => rfl
      | some p => cases hp : p.eval v <;> simp [encodedCell,Expr.eval,cv,hp]
  cases u with
  | state _ => rfl
  | square b s z =>
    cases b <;> cases s <;> simp [loader,Atom.read,OracleTM.init,cell,loadWord,
      he,cv,List.getD_eq_getElem?_getD,List.headD_eq_head?_getD,List.head?_eq_getElem?,
      Function.comp_def,Expr.eval]
    · cases layout[0]? <;> rfl
    · rename_i j; cases layout[j+1]? <;> rfl

/-- Polynomial gate simulation of the official deterministic transducer from
a fixed input layout of Boolean formulas and separators. Each output is one
specified final state or symbol predicate. -/
theorem layout_run_circuit (M : OracleTM) (n t d : ℕ) (a : Atom M) (layout : Layout)
    (ok : ∀ p,some p ∈ layout → p.Valid n ∧ p.cost ≤ d) :
    let R := t+a.radius
    let W := Fintype.card M.Q + 2*((1+2*R)*Fintype.card (Option M.Γ))
    ∃ C : Circuit n, C.gates.length ≤ W*(2*d+6)+t*W*(1+8*Fintype.card (Control M))+1 ∧
      ∀ v : List Bool,v.length=n →
        C.eval v = a.read (M.run ∅ t (M.init (loadWord layout v))) := by
  have aux (z : Option M.Γ) (j : ℕ) : (encodedCell M z layout[j]?).Valid n ∧
      (encodedCell M z layout[j]?).cost ≤ 2*d+6 := by
    cases h : layout[j]? with
    | none => exact ⟨trivial,by simp [encodedCell,Expr.cost]⟩
    | some o =>
      cases o with
      | none => exact ⟨trivial,by simp [encodedCell,Expr.cost]⟩
      | some p =>
        obtain ⟨v,b⟩ := ok p (List.mem_of_getElem? h)
        exact ⟨⟨⟨v,trivial⟩,v,trivial⟩,by simp [encodedCell,Expr.cost]; omega⟩
  have all (u : Atom M) : (loader M layout u).Valid n ∧ (loader M layout u).cost ≤ 2*d+6 := by
    cases u with
    | state q => exact ⟨trivial,by simp [loader,Expr.cost]⟩
    | square b s z => cases b <;> cases s <;> first | exact aux _ _ | exact ⟨trivial,by simp [loader,Expr.cost]⟩
  obtain ⟨C,b,sem⟩ := initialized_run M n t (2*d+6) a (loader M layout) (fun u => (all u).1) (fun u => (all u).2)
  exact ⟨C,b,fun v hv => sem v _ hv (fun u _ => load_eval _ _ _ _)⟩

end
end NoisyOWMPC.Necessity.Machine


end

section

namespace NoisyOWMPC.Necessity.Machine
open KarpLiptonOM MixedORAM.PublicRead.CrossingCircuit LaconicBarrier
noncomputable section

private def segment (base n : ℕ) : Layout := (List.range n).map (fun j => some (.wire (base+j)))

private def receiverLayout (l L W : ℕ) : Layout :=
  List.replicate l (some (.lit true)) ++ [none] ++ segment 0 L ++ [none] ++ segment L W

private theorem segment_eval (pre v post : List Bool) :
    loadWord (segment pre.length v.length) (pre++v++post) = v.map some := by
  apply List.ext_getElem (by simp [loadWord,segment])
  intro j h₁ h₂
  simp [loadWord,segment,Expr.eval,List.getD_eq_getElem?_getD,List.append_assoc,
    List.getElem?_append_right (Nat.le_add_right pre.length j),List.getElem?_append_left (by simpa using h₂ : j<v.length),
    show j<v.length by simpa using h₂]

private theorem layout_eval (l : ℕ) (τ w : List Bool) :
    loadWord (receiverLayout l τ.length w.length) (τ++w) = tupleEnc [unary l,τ,w] := by
  have a := segment_eval [] τ w
  have b := segment_eval τ w []
  simp only [List.length_nil,List.nil_append,List.append_nil] at a b
  unfold loadWord at a b
  simp [receiverLayout,loadWord,List.map_append,unary,tupleEnc,List.intercalate,a,b,Expr.eval]

private theorem layout_valid (l L W : ℕ) (p : Expr) (h : some p ∈ receiverLayout l L W) :
    p.Valid (L+W) ∧ p.cost ≤ 1 := by
  simp [receiverLayout,segment] at h
  rcases h with h|h|h
  · obtain ⟨_,rfl⟩ := h; exact ⟨trivial,le_rfl⟩
  · obtain ⟨j,hj,rfl⟩ := h; exact ⟨by change j < L+W; omega,le_rfl⟩
  · obtain ⟨j,hj,rfl⟩ := h; exact ⟨by change L+j < L+W; omega,le_rfl⟩

private theorem word_length {A : Type} [Fintype A] {n : ℕ} (w : Fin n → A) :
    (wordEnc A w).length = n*symWidth A := by
  unfold wordEnc
  simp [List.length_flatten,List.sum_replicate,symEnc,KarpLiptonOM.binW,Function.comp_def]

private def outSlot : ℕ → Slot
  | 0 => .head
  | j+1 => .right j

private theorem tape_bit (M : OracleTM) (t : Tape M.Γ) (j : ℕ) (h : j < (t.bits M.ι).length) :
    decide (cell t (outSlot j) = some (M.ι (some true))) = (t.bits M.ι).getD j false := by
  let raw := t.head :: t.right
  let isbit := fun z => decide (z=some (M.ι (some true)) ∨ z=some (M.ι (some false)))
  let part := raw.takeWhile isbit
  have hj : j<part.length := by simpa [Tape.bits,part,raw,isbit] using h
  have join : part++raw.dropWhile isbit=raw := List.takeWhile_append_dropWhile
  have nth : raw[j]?=part[j]? := by
    calc
      _ = (part++raw.dropWhile isbit)[j]? := congrArg (fun s : List (Option M.Γ) => s[j]?) join.symm
      _ = _ := List.getElem?_append_left hj
  have cellEq : cell t (outSlot j) = raw[j]?.getD none := by
    cases j <;> simp [outSlot,cell,raw,List.getD_eq_getElem?_getD]
  change _ = (part.map (fun z => decide (z=some (M.ι (some true))))).getD j false
  simp [cellEq,nth,List.getD_eq_getElem?_getD,hj]

private theorem pb_const (c : ℕ) : PolyBounded (fun _ => c) :=
  ⟨c,fun l => (Nat.lt_pow_self (by omega : 1<l+2)).le⟩

private theorem pb_add {f g : ℕ → ℕ} (F : PolyBounded f) (G : PolyBounded g) : PolyBounded (fun l => f l+g l) := by
  obtain ⟨a,A⟩ := F; obtain ⟨b,B⟩ := G
  refine ⟨max a b+1,fun l => ?_⟩
  have h := (A l).trans (Nat.pow_le_pow_right (by omega : 0<l+2) (le_max_left a b))
  have k := (B l).trans (Nat.pow_le_pow_right (by omega : 0<l+2) (le_max_right a b))
  rw [pow_succ]; nlinarith

private theorem pb_mul {f g : ℕ → ℕ} (F : PolyBounded f) (G : PolyBounded g) : PolyBounded (fun l => f l*g l) := by
  obtain ⟨a,A⟩ := F; obtain ⟨b,B⟩ := G
  exact ⟨a+b,fun l => (Nat.mul_le_mul (A l) (B l)).trans_eq (pow_add _ _ _).symm⟩

private theorem pb_pow {f : ℕ → ℕ} (F : PolyBounded f) (a : ℕ) : PolyBounded (fun l => (f l)^a) := by
  obtain ⟨b,B⟩ := F
  exact ⟨b*a,fun l => (Nat.pow_le_pow_left (B l) a).trans_eq (pow_mul _ _ _).symm⟩

/-- The actual OT receiver has uniform polynomial-size nonuniform circuits
on broadcast bits followed by fixed-width encoded channel symbols. Wire zero
returns success, and on success wires one and two return branch and payload. -/
theorem protocol_receiver_circuits {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ j,Fintype (Y j)]
    (i : Fin k) (P : Protocol k X Y (randomOT i)) (eff : P.IsEfficient) :
    let width := fun l => P.L l+P.N l*symWidth (Y i)
    ∃ c : ℕ, ∀ l (j : Fin 3), ∃ D : Circuit (width l),
      D.gates.length ≤ (l+2)^c ∧ ∀ (τ : Fin (P.L l) → Bool) (y : Fin (P.N l) → Y i),
        let o := optEnc (P.recv l i τ y)
        j.val < o.length → D.eval (bits τ++wordEnc (Y i) y) = o.getD j.val false := by
  intro width
  obtain ⟨a,M,H⟩ := eff.2.2.2 i
  let T := fun l => (l+width l+4)^a
  let V := fun l => Fintype.card M.Q + 2*((1+2*(T l+2))*Fintype.card (Option M.Γ))
  let G := fun l => V l*8 + T l*V l*(1+8*Fintype.card (Control M))+1
  have wpoly : PolyBounded width := pb_add eff.1 (pb_mul eff.2.1 (pb_const _))
  have tp : PolyBounded T := pb_pow (pb_add (pb_add (show PolyBounded id from ⟨1,by intro l; simp⟩) wpoly) (pb_const 4)) _
  have vp : PolyBounded V := pb_add (pb_const _) (pb_mul (pb_const 2) (pb_mul
    (pb_add (pb_const 1) (pb_mul (pb_const 2) (pb_add tp (pb_const 2)))) (pb_const _)))
  obtain ⟨c,B⟩ : PolyBounded G := pb_add (pb_add (pb_mul vp (pb_const 8))
    (pb_mul (pb_mul tp vp) (pb_const _))) (pb_const 1)
  refine ⟨c,?_⟩
  intro l j
  let W := P.N l*symWidth (Y i)
  let layout := receiverLayout l (P.L l) W
  let bit : Atom M := .square true (outSlot j.val) (some (M.ι (some true)))
  obtain ⟨D,size,works⟩ := layout_run_circuit M (width l) (T l) 1 bit layout (layout_valid _ _ _)
  have rad : bit.radius ≤ 2 := by fin_cases j <;> norm_num [bit,Atom.radius,Slot.distance,outSlot]
  have bound : D.gates.length ≤ G l := by
    apply size.trans
    dsimp only [G,V]; gcongr
  refine ⟨D,bound.trans (B l),?_⟩
  intro τ y o hj
  let args := [unary l,bits τ,wordEnc (Y i) y]
  have len : (bits τ++wordEnc (Y i) y).length=width l := by simp [width,bits,word_length]
  have time : ((tupleEnc args).length+2)^a=T l := by
    unfold T; congr 1; simp [width,args,tupleEnc,List.intercalate,unary,bits,word_length]; omega
  have hh := (H ⟨l,τ,y⟩).2
  change (M.run ∅ (((tupleEnc args).length+2)^a) (M.init (tupleEnc args))).work.bits M.ι=o at hh
  rw [time] at hh
  have inp : loadWord layout (bits τ++wordEnc (Y i) y)=tupleEnc args := by
    simpa [layout,W,bits,word_length,args] using layout_eval l (bits τ) (wordEnc (Y i) y)
  rw [works _ len,inp]
  change decide (cell (M.run ∅ (T l) (M.init (tupleEnc args))).work (outSlot j.val) = _) = _
  rw [← hh] at hj ⊢
  exact tape_bit M _ _ hj

private def bothBits : Circuit 2 := ⟨[.and 0 1],by decide⟩
private theorem and_bit (a b : Bool) : bothBits.eval [a,b] = (a && b) := rfl

/-- A direct two-output implementation of readReply, including its two false
bits on receiver failure. Both outputs have a single polynomial gate bound. -/
theorem readReply_circuits {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ j,Fintype (Y j)]
    (i : Fin k) (P : Protocol k X Y (randomOT i)) (eff : P.IsEfficient) :
    let width := fun l => P.L l+P.N l*symWidth (Y i)
    ∃ c : ℕ, ∀ l (payload : Bool), ∃ D : Circuit (width l), D.gates.length ≤ (l+2)^c ∧
      ∀ (τ : Fin (P.L l) → Bool) (y : Fin (P.N l) → Y i),
        D.eval (bits τ ++ wordEnc (Y i) y) =
          (if payload then (readReply i P l τ y).2 else (readReply i P l τ y).1) := by
  intro width
  obtain ⟨h,raw⟩ := protocol_receiver_circuits i P eff
  have pw : PolyBounded width := pb_add eff.1 (pb_mul eff.2.1 (pb_const _))
  have pg : PolyBounded (fun l => (l+2)^h) := ⟨h,fun _ => le_rfl⟩
  obtain ⟨c,cost⟩ := pb_add (pb_add (pb_mul (pb_const 2) pw) (pb_mul (pb_const 6) pg)) (pb_const 9)
  refine ⟨c,?_⟩
  intro l payload
  let j : Fin 3 := if payload then 2 else 1
  obtain ⟨flag,hf,sf⟩ := raw l 0
  obtain ⟨bit,hb,sb⟩ := raw l j
  obtain ⟨D,hd,sem⟩ := parallel_compose [flag,bit] bothBits
  refine ⟨D,le_trans ?_ (cost l),?_⟩
  · change D.gates.length ≤ 2*width l+6*(l+2)^h+9
    simp [bothBits] at hd
    change flag.gates.length ≤ (l+2)^h at hf
    dsimp [width] at *; omega
  intro τ y
  let v := bits τ ++ wordEnc (Y i) y
  have len : v.length=width l := by simp [v,width,bits,word_length]
  rw [sem v len]
  change bothBits.eval [flag.eval v,bit.eval v] = _
  rw [and_bit]
  have f := sf τ y
  have b := sb τ y
  cases hr : P.recv l i τ y with
  | none =>
    have F : flag.eval v=false := by simpa [hr,optEnc,v] using f
    simp [F,readReply,recvChoice,hr]
  | some z =>
    have F : flag.eval v=true := by simpa [hr,optEnc,v,bits] using f
    have two (u : Fin 2 → Bool) : bits u = [u 0,u 1] := by simp [bits,List.ofFn_succ]
    have hz : bits z = [z (0 : Fin 2),z (1 : Fin 2)] := two z
    cases payload <;> simp [j,hr,optEnc,hz] at b <;> simp [F,readReply,recvChoice,hr,v,b]


end
end NoisyOWMPC.Necessity.Machine



end

section
namespace NoisyOWMPC.Necessity
open MixedORAM.PublicRead.CrossingCircuit KarpLiptonOM

private def lookupExpr (js : List ℕ) (f : List Bool → Bool) : Expr :=
  match js with
  | [] => .lit (f [])
  | j::ks => .disj (.conj (.wire j) (lookupExpr ks (fun v => f (true::v))))
                    (.conj (.neg (.wire j)) (lookupExpr ks (fun v => f (false::v))))

private theorem lookup_eval (js : List ℕ) (f : List Bool → Bool) (v : List Bool) :
    (lookupExpr js f).eval v=f (js.map (fun j => v.getD j false)) := by
  induction js generalizing f with
  | nil => rfl
  | cons j ks ih => cases h : v.getD j false <;> simp only [lookupExpr,Expr.eval,ih,List.map_cons,h] <;> simp

private theorem lookup_valid (js : List ℕ) (f : List Bool → Bool) (n : ℕ) (ok : ∀ j∈js,j<n) :
    (lookupExpr js f).Valid n := by
  induction js generalizing f with
  | nil => trivial
  | cons j ks ih =>
    have good g := ih g (fun j hj => ok j (List.mem_cons_of_mem _ hj))
    exact ⟨⟨ok j (by simp),good _⟩,ok j (by simp),good _⟩

private theorem lookup_cost (js : List ℕ) (f : List Bool → Bool) :
    (lookupExpr js f).cost+6=7*2^js.length := by
  induction js generalizing f with
  | nil => rfl
  | cons j ks ih =>
    have a := ih (fun v => f (true::v))
    have b := ih (fun v => f (false::v))
    simp only [lookupExpr,Expr.cost,List.length_cons,Nat.pow_succ]; omega

/-- Every hardwired table bit on a fixed list of b input wires is an actual
circuit, with a gate bound independent of the truth table and wire positions. -/
theorem lookup_circuit (n : ℕ) (js : List ℕ) (ok : ∀ j∈js,j<n) (f : List Bool → Bool) :
    ∃ C : Circuit n,C.gates.length+5=7*2^js.length ∧ ∀ v : List Bool,v.length=n →
      C.eval v=f (js.map (fun j => v.getD j false)) := by
  let p := lookupExpr js f
  have valid : rowsValid n [p] := by
    intro j h; have hj : j=0 := by simpa using h
    subst j; exact lookup_valid js f n ok
  obtain ⟨C,hC,meaning⟩ := compile_rows n [p] valid n (by simp)
  have cost := lookup_cost js f
  refine ⟨C,by simp [p] at hC; omega,?_⟩
  intro v hv
  rw [meaning v hv,← hv]; simpa [rowsEval,List.getD_eq_getElem?_getD] using lookup_eval js f v
end NoisyOWMPC.Necessity

end

section

namespace NoisyOWMPC.Necessity
open KarpLiptonOM
noncomputable section

private theorem sym_len {A : Type} [Fintype A] (a : A) :
    (symEnc A (symWidth A) a).length=symWidth A := by simp [symEnc,binW]

theorem encoded_symbol_bit {A : Type} [Fintype A] {n : ℕ} (w : Fin n → A)
    (t : Fin n) (j : Fin (symWidth A)) :
    (wordEnc A w).getD (t.val*symWidth A+j.val) false =
      (symEnc A (symWidth A) (w t)).getD j.val false := by
  induction n with
  | zero => exact t.elim0
  | succ n ih =>
    rw [show wordEnc A w = symEnc A (symWidth A) (w 0) ++ wordEnc A (fun i : Fin n => w i.succ)
      by simp [wordEnc,List.ofFn_succ]]
    refine Fin.cases ?_ (fun u => ?_) t
    · simp [List.getD_eq_getElem?_getD,List.getElem?_append_left (by rw [sym_len]; exact j.isLt : j.val < (symEnc A (symWidth A) (w 0)).length)]
    · simp only [Fin.val_succ,Nat.succ_mul,List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by rw [sym_len]; omega)]
      rw [sym_len,show u.val*symWidth A+symWidth A+j.val-symWidth A=u.val*symWidth A+j.val by omega]
      exact ih _ _

/-- Compile one output bit of a coordinate-wise frozen table on the canonical
word encoding. The input includes an arbitrary prefix of the indicated length.
The number of gates depends only on the source alphabet. -/
theorem encoded_table_wire {A B : Type} [Fintype A] [Fintype B] {n : ℕ}
    (L : ℕ) (T : Fin n → A → B) (t : Fin n) (b : Fin (symWidth B)) :
    ∃ C : Circuit (L+n*symWidth A),C.gates.length+5=7*2^(symWidth A) ∧
      ∀ (prefixBits : List Bool) (w : Fin n → A),prefixBits.length=L →
        C.eval (prefixBits++wordEnc A w) =
          (symEnc B (symWidth B) (T t (w t))).getD b.val false := by
  let addr (j : ℕ) := L+(t.val*symWidth A+j)
  let js := (List.range (symWidth A)).map addr
  let f (s : List Bool) := match readWord A 1 s with
    | none => false
    | some a => (symEnc B (symWidth B) (T t (a 0))).getD b.val false
  have ok j (hj : j∈js) : j<L+n*symWidth A := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hj
    have hu' := List.mem_range.mp hu
    have h := Nat.mul_le_mul_right (symWidth A) t.isLt
    rw [Nat.succ_mul] at h; dsimp [addr]; omega
  obtain ⟨C,size,sem⟩ := lookup_circuit _ js ok f
  refine ⟨C,by simpa [js] using size,?_⟩
  intro pre w hl
  have len : (pre++wordEnc A w).length=L+n*symWidth A := by
    simp [hl,wordEnc,List.length_flatten,Function.comp_def,symEnc,binW]
  rw [sem _ len]
  have eq : js.map (fun j => (pre++wordEnc A w).getD j false)=symEnc A (symWidth A) (w t) := by
    apply List.ext_getElem (by simp [js,sym_len])
    intro j h h'
    have hj : j < symWidth A := by simpa [sym_len] using h'
    let v : Fin (symWidth A) := ⟨j,hj⟩
    have hh := encoded_symbol_bit w t v
    simp only [js,List.getElem_map,List.getElem_range,addr,List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega)]
    simpa [hl,v,List.getD_eq_getElem?_getD,hj,sym_len] using hh
  rw [eq]
  let one : Fin 1 → A := fun _ => w t
  have he : wordEnc A one = symEnc A (symWidth A) (w t) := by simp [one,wordEnc,List.ofFn_succ]
  have h := read_word one
  rw [he] at h
  simp [f,h,one]

/-- Compile a deterministic coordinate-wise table in front of a circuit on a
canonical message/word pair. Gate count is uniform over all table contents. -/
theorem precompose_word_table {A B : Type} [Fintype A] [Fintype B] (L n : ℕ)
    (T : Fin n → A → B) (D : Circuit (L+n*symWidth B)) :
    let N := L+n*symWidth A
    let m := L+n*symWidth B
    ∃ C : Circuit N,C.gates.length ≤ m*(N+3*(7*2^symWidth A)+1)+(m+3*D.gates.length+1)+1 ∧
      ∀ (msg : List Bool) (w : Fin n → A),msg.length=L →
        C.eval (msg++wordEnc A w) = D.eval (msg++wordEnc B (fun t => T t (w t))) := by
  classical
  intro N m
  choose G size works using encoded_table_wire (B:=B) L T
  let copy (j : Fin L) : Circuit N := ⟨[.and j j],by
    intro r h a ha; have : r=0 := by simpa using h
    subst r; simp [Gate.refs] at ha; subst a; dsimp [N]; omega⟩
  let copies := List.ofFn copy
  let bank := copies ++ (List.ofFn (fun t => List.ofFn (G t))).flatten
  have bl : bank.length=m := by simp [bank,copies,m,List.length_flatten,Function.comp_def]
  let D' : Circuit bank.length := bl.symm ▸ D
  obtain ⟨C,hC,use⟩ := MixedORAM.PublicRead.CrossingCircuit.parallel_compose bank D'
  have castG : D'.gates=D.gates := by dsimp [D']; generalize bank.length = m' at bl ⊢; cases bl; rfl
  have castE (v : List Bool) : D'.eval v=D.eval v := by simp only [Circuit.eval,castG]
  have bound (g : Circuit N) (hg : g∈bank) : g.gates.length ≤ 7*2^symWidth A := by
    simp [bank,copies] at hg
    rcases hg with ⟨j,rfl⟩|⟨t,b,rfl⟩
    · change 1 ≤ 7*2^symWidth A
      have h : 0 < (2:ℕ)^symWidth A := by positivity
      omega
    · have := size t b; omega
  have total (xs : List (Circuit N)) (h : ∀ g∈xs,g.gates.length ≤ 7*2^symWidth A) :
      (xs.map (fun g => N+3*g.gates.length+1)).sum ≤ xs.length*(N+3*(7*2^symWidth A)+1) := by
    induction xs with
    | nil => simp
    | cons g gs ih =>
      have h₁ := h g (by simp)
      have h₂ := ih (fun g hg => h g (by simp [hg]))
      change (N+3*g.gates.length+1)+_ ≤ (gs.length+1)*(N+3*(7*2^symWidth A)+1)
      rw [Nat.add_mul,one_mul,Nat.add_comm (gs.length*_)]
      exact Nat.add_le_add (by omega) h₂
  refine ⟨C,?_,?_⟩
  · rw [castG,bl] at hC
    have h := total bank bound; rw [bl] at h; omega
  intro pre w hl
  let v := pre++wordEnc A w
  have len : v.length=N := by simp [v,N,hl,wordEnc,List.length_flatten,Function.comp_def,symEnc,binW]
  have cp (j : Fin L) : (copy j).eval v = pre.getD j.val false := by
    simp [copy,Circuit.eval,v,List.getD_eq_getElem?_getD,List.getElem?_append_left (by rw [hl]; exact j.isLt : j.val < pre.length)]
  have hc : copies.map (fun g => g.eval v)=pre := by
    apply List.ext_getElem (by simp [copies,hl]); intro j h h'
    simp [copies,cp,List.getD_eq_getElem?_getD,h']
  have ht (t : Fin n) : (List.ofFn (G t)).map (fun g => g.eval v) =
      symEnc B (symWidth B) (T t (w t)) := by
    apply List.ext_getElem (by simp [sym_len]); intro j h h'
    simp [works _ _ pre w hl,v,List.getD_eq_getElem?_getD,h']
  rw [use v len,castE]
  congr 1
  simp only [bank,List.map_append,hc,List.map_flatten,wordEnc,List.map_ofFn,Function.comp_apply]
  apply congrArg (fun xs : List (List Bool) => pre++xs.flatten)
  apply congrArg List.ofFn
  funext t
  simpa [List.map_ofFn,Function.comp_def] using ht t


end
end NoisyOWMPC.Necessity



end

section

namespace NoisyOWMPC.Necessity.Machine
open KarpLiptonOM LaconicBarrier
noncomputable section

/-- Sender's hardwired resampling predictor, before extraction of the message
and the sent word from the simulator view. One receiver exponent works
simultaneously for every table and every security parameter. -/
theorem frozen_sender_evaluator {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type}
    [∀ j,Fintype (Y j)] (i : Fin k) (P : Protocol k X Y (randomOT i)) (eff : P.IsEfficient) :
    ∃ c : ℕ, ∀ l (T : Fin (P.N l) → X → Y i),
      let n := P.L l + P.N l*symWidth X
      let m := P.L l + P.N l*symWidth (Y i)
      ∃ C : Circuit n, C.gates.length ≤ m*(n+3*(7*2^symWidth X)+1)+(m+3*(l+2)^c+1)+1 ∧
        ∀ (τ : Fin (P.L l) → Bool) (w : Fin (P.N l) → X),
          C.eval (bits τ++wordEnc X w) = (readReply i P l τ (fun t => T t (w t))).1 := by
  obtain ⟨c,get⟩ := readReply_circuits i P eff
  refine ⟨c,?_⟩
  intro l T n m
  obtain ⟨D,hd,sem⟩ := get l false
  obtain ⟨C,size,applyTable⟩ := precompose_word_table (P.L l) (P.N l) T D
  refine ⟨C,size.trans (by gcongr),?_⟩
  intro τ w
  rw [applyTable (bits τ) w (by simp [bits])]
  exact sem τ _

end
end NoisyOWMPC.Necessity.Machine


end


section

namespace NoisyOWMPC.Necessity
open QAdvFew.PoQOracle LaconicBarrier MixedORAM.PublicRead.CrossingCircuit KarpLiptonOM
noncomputable section

private def fieldTape : List Bool → List Bool → List Bool
  | [],tail => false :: false :: tail
  | b :: v,tail => true :: b :: fieldTape v tail

private theorem tape_eq (v tail : List Bool) :
    fieldTape v tail = (v.flatMap (fun b => [true,b]) ++ [false,false]) ++ tail := by
  induction v with
  | nil => rfl
  | cons b v ih => simp [fieldTape,ih]

private theorem tag_at (v tail : List Bool) (j : ℕ) (h : j ≤ v.length) :
    (fieldTape v tail).getD (2*j) false = decide (j < v.length) := by
  induction v generalizing j with
  | nil => have := Nat.eq_zero_of_le_zero h; subst j; rfl
  | cons b v ih =>
    cases j with
    | zero => simp [fieldTape]
    | succ j => simpa [fieldTape,Nat.mul_succ,List.getD_eq_getElem?_getD] using ih j (by simpa using h)

private theorem data_at (v tail : List Bool) (j : ℕ) (h : j < v.length) :
    (fieldTape v tail).getD (2*j+1) false = v.getD j false := by
  induction v generalizing j with
  | nil => simp at h
  | cons b v ih =>
    cases j with
    | zero => simp [fieldTape]
    | succ j => simpa [fieldTape,Nat.mul_succ,List.getD_eq_getElem?_getD] using ih j (by simpa using h)

private theorem padded_wire (n : ℕ) (pre post : List (List Bool)) (v : List Bool)
    (t : ℕ) (h : (tup pre).length+t<n) :
    (padIn n (tup (pre ++ v :: post))).getD ((tup pre).length+t) false =
      (fieldTape v (tup post ++ true :: List.replicate n false)).getD t false := by
  have shape : tup (pre ++ v :: post) = tup pre ++ fieldTape v (tup post) := by
    simp [tup,tape_eq]
  simp only [padIn,shape,List.getD_eq_getElem?_getD,List.getElem?_take_of_lt h,
    tape_eq,List.append_assoc]
  rw [List.getElem?_append_right (Nat.le_add_right _ _)]
  simp

private def presentExpr (base : ℕ) : ℕ → Expr
  | 0 => .wire base
  | j+1 => .conj (presentExpr base j) (.wire (base+2*(j+1)))

private theorem present_cost (base j : ℕ) : (presentExpr base j).cost = 2*j+1 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [presentExpr,Expr.cost,ih]; omega

private theorem present_valid (base j n : ℕ) (h : base+2*j<n) :
    (presentExpr base j).Valid n := by
  induction j with
  | zero => exact (by simpa using h : base<n)
  | succ j ih => exact ⟨ih (by omega),h⟩

private theorem present_meaning (base j : ℕ) (w : List Bool) (len : ℕ)
    (tags : ∀ t,t ≤ j → t ≤ len → w.getD (base+2*t) false = decide (t<len)) :
    (presentExpr base j).eval w = decide (j < len) := by
  induction j with
  | zero => simpa [presentExpr,Expr.eval] using tags 0 (by omega) (by omega)
  | succ j ih =>
    simp only [presentExpr,Expr.eval,ih (fun t h => tags t (by omega))]
    by_cases h : j<len
    · rw [tags (j+1) (by omega) (by omega)]; simp [h]
    · simp [h,show ¬ j+1<len by omega]

private theorem single_expr (p : Expr) (n : ℕ) (ok : p.Valid n) :
    ∃ C : Circuit n,C.gates.length=p.cost+1 ∧ ∀ v : List Bool,v.length=n → C.eval v=p.eval v := by
  have valid : rowsValid n [p] := by
    intro j h; have : j=0 := by simpa using h
    subst j; exact ok
  obtain ⟨C,cost,works⟩ := compile_rows n [p] valid n (by simp)
  refine ⟨C,by simpa using cost,?_⟩
  intro v hv
  rw [works v hv,← hv]; simp [rowsEval,List.getD_eq_getElem?_getD]

private theorem field_values (base j n : ℕ) (wire : base+2*j+1<n)
    (pre post : List (List Bool)) (v : List Bool) (hb : (tup pre).length=base) :
    let z := padIn n (tup (pre ++ v :: post))
    (presentExpr base j).eval z = decide (j<v.length) ∧
    ((presentExpr base j).conj (.wire (base+2*j+1))).eval z = v.getD j false := by
  intro z
  have atWire (t : ℕ) (h : base+t<n) :
      z.getD (base+t) false = (fieldTape v (tup post ++ true :: List.replicate n false)).getD t false := by
    simpa [hb] using padded_wire n pre post v t (by omega)
  have maskOk : (presentExpr base j).eval z = decide (j<v.length) := present_meaning base j z v.length (fun t tj tv => by
    rw [atWire (2*t) (by omega),tag_at _ _ _ tv])
  refine ⟨maskOk,?_⟩
  change ((presentExpr base j).eval z && z.getD (base+2*j+1) false) = _
  rw [maskOk]
  by_cases h : j<v.length
  · rw [Nat.add_assoc base (2*j) 1,atWire (2*j+1) (by omega),data_at v _ j h]; simp [h]
  · simp [h,List.getD_eq_getElem?_getD]

/-- At a known field offset, two actual circuits read its jth presence and
data bits. The data bit defaults to false beyond the terminator. The result
continues to hold if the view extends beyond the entire circuit input. -/
theorem framed_field_circuits (base j n : ℕ) (wire : base+2*j+1<n) :
    ∃ mask data : Circuit n, mask.gates.length=2*j+2 ∧ data.gates.length=2*j+4 ∧
      ∀ (pre post : List (List Bool)) (v : List Bool), (tup pre).length=base →
        let z := padIn n (tup (pre ++ v :: post))
        mask.eval z = decide (j<v.length) ∧ data.eval z = v.getD j false := by
  let q := presentExpr base j
  let r := Expr.conj q (.wire (base+2*j+1))
  have valid : q.Valid n := present_valid _ _ _ (by omega)
  obtain ⟨mask,hm,em⟩ := single_expr q n valid
  obtain ⟨data,hd,ed⟩ := single_expr r n ⟨valid,wire⟩
  refine ⟨mask,data,by rw [hm]; simp [q,present_cost],
    by rw [hd]; simp [q,r,Expr.cost,present_cost],?_⟩
  intro pre post v hb z
  have hz : z.length=n := by simp [z,padIn]; omega
  have H := field_values base j n wire pre post v hb
  exact ⟨(em z hz).trans H.1,(ed z hz).trans H.2⟩


/-- A bounded disjunction of formulas over the original input wires. -/
private def anyOf (f : ℕ → Expr) : ℕ → Expr
  | 0 => .lit false
  | m+1 => .disj (anyOf f m) (f m)

private theorem any_valid (f : ℕ → Expr) (m n : ℕ) (h : ∀ i,i < m → (f i).Valid n) :
    (anyOf f m).Valid n := by
  induction m with
  | zero => trivial
  | succ m ih => exact ⟨ih (fun i hi => h i (by omega)),h _ (by omega)⟩

private theorem any_cost (f : ℕ → Expr) (m B : ℕ) (h : ∀ i,i < m → (f i).cost ≤ B) :
    (anyOf f m).cost ≤ 1+m*(B+1) := by
  induction m with
  | zero => simp [anyOf,Expr.cost]
  | succ m ih =>
    have := ih (fun i hi => h i (by omega))
    have := h m (by omega)
    simp only [anyOf,Expr.cost,Nat.succ_mul]; omega

private theorem any_eval (f : ℕ → Expr) (m : ℕ) (z : List Bool) :
    (anyOf f m).eval z = true ↔ ∃ i,i < m ∧ (f i).eval z = true := by
  induction m with
  | zero => simp [anyOf,Expr.eval]
  | succ m ih =>
    simp only [anyOf,Expr.eval,Bool.or_eq_true,ih]
    constructor
    · rintro (⟨i,hi,ok⟩|ok)
      · exact ⟨i,by omega,ok⟩
      · exact ⟨m,by omega,ok⟩
    · rintro ⟨i,hi,ok⟩
      by_cases h : i=m
      · exact Or.inr (h ▸ ok)
      · exact Or.inl ⟨i,by omega,ok⟩

private def exactWidth (base m : ℕ) : Expr := .conj (.neg (presentExpr base m))
  (if m=0 then .lit true else presentExpr base (m-1))

private theorem exact_valid (base m n : ℕ) (h : base+2*m<n) : (exactWidth base m).Valid n := by
  refine ⟨present_valid _ _ _ h,?_⟩
  split
  · trivial
  · apply present_valid; omega

private theorem exact_cost (base m : ℕ) : (exactWidth base m).cost ≤ 4*m+4 := by
  simp only [exactWidth,Expr.cost,present_cost]
  split <;> simp [Expr.cost,present_cost] <;> omega

private theorem exact_eval (base m n : ℕ) (wire : base+2*m+1<n)
    (pre post : List (List Bool)) (v : List Bool) (hb : (tup pre).length=base) :
    (exactWidth base m).eval (padIn n (tup (pre ++ v :: post))) = decide (v.length=m) := by
  have f j (le : j ≤ m) := (field_values base j n (by omega) pre post v hb).1
  simp only [exactWidth,Expr.eval,f m le_rfl]
  split
  next h => subst m; cases hv : v.length <;> simp [Expr.eval,hv]
  next h => rw [f (m-1) (by omega)]
            by_cases a : v.length=m <;> by_cases b : m<v.length <;>
              simp [a,b] <;> omega

private def readAt (data : Bool) (base j : ℕ) : Expr :=
  if data then (presentExpr base j).conj (.wire (base+2*j+1)) else presentExpr base j

private theorem read_valid (data : Bool) (base j n : ℕ) (h : base+2*j+1<n) :
    (readAt data base j).Valid n := by
  have v := present_valid base j n (by omega)
  cases data
  · exact v
  · exact ⟨v,h⟩

private theorem read_cost (data : Bool) (base j : ℕ) :
    (readAt data base j).cost ≤ 2*j+3 := by cases data <;> simp [readAt,Expr.cost,present_cost]

private theorem read_eval (data : Bool) (base j n : ℕ) (h : base+2*j+1<n)
    (pre post : List (List Bool)) (v : List Bool) (hb : (tup pre).length=base) :
    (readAt data base j).eval (padIn n (tup (pre ++ v :: post))) =
      (if data then v.getD j false else decide (j<v.length)) := by
  have H := field_values base j n h pre post v hb
  cases data
  · exact H.1
  · exact H.2

/-- Actual circuits on the padded mission tuple [x,outs,view]. The offset of
the third field is unknown to the circuits. They find it by testing the
possible widths of the second field, then read one masked bit of the view. -/
theorem outer_view_wire (B j n : ℕ) (data : Bool) (wire : 8+2*B+2*j+1<n) :
    ∃ C : Circuit n, C.gates.length ≤ 2+(B+1)*(4*B+2*j+9) ∧
      ∀ (x : Fin 2 → Bool) (o v : List Bool),o.length ≤ B →
        C.eval (padIn n (tup [bits x,o,v])) = (if data then v.getD j false else decide (j<v.length)) := by
  let row m := (exactWidth 6 m).conj (readAt data (8+2*m) j)
  let p := anyOf row (B+1)
  have valid : p.Valid n := any_valid row _ _ (fun m hm =>
    ⟨exact_valid _ _ _ (by omega),read_valid _ _ _ _ (by omega)⟩)
  have cost : p.cost ≤ 1+(B+1)*(4*B+2*j+9) := by
    apply any_cost row (B+1) (4*B+2*j+8)
    intro m hm
    have := exact_cost 6 m
    have := read_cost data (8+2*m) j
    change (exactWidth 6 m).cost+(readAt data (8+2*m) j).cost+1 ≤ _
    omega
  obtain ⟨C,hC,works⟩ := single_expr p n valid
  refine ⟨C,by omega,?_⟩
  intro x o v small
  let z := padIn n (tup [bits x,o,v])
  have hx : (tup [bits x]).length = 6 := by simp [tup_size,frameSize,bits]
  have ho : (tup [bits x,o]).length = 8+2*o.length := by simp [tup_size,frameSize,bits]; omega
  have sel m (hm : m<B+1) : (exactWidth 6 m).eval z = decide (o.length=m) :=
    exact_eval 6 m n (by omega) [bits x] [v] o hx
  have rd : (readAt data (8+2*o.length) j).eval z =
      (if data then v.getD j false else decide (j<v.length)) :=
    read_eval data _ j n (by omega) [bits x,o] [] v ho
  have hz : z.length=n := by simp [z,padIn]; omega
  rw [works z hz]
  apply Bool.eq_iff_iff.mpr
  rw [any_eval]
  constructor
  · rintro ⟨m,hm,matchRow⟩
    change ((exactWidth 6 m).eval z && (readAt data (8+2*m) j).eval z) = true at matchRow
    rw [sel m hm,Bool.and_eq_true] at matchRow
    obtain ⟨eq,bit⟩ := matchRow
    have eqm := of_decide_eq_true eq
    subst m
    rwa [rd] at bit
  · intro bit
    refine ⟨o.length,by omega,?_⟩
    change ((exactWidth 6 o.length).eval z && (readAt data (8+2*o.length) j).eval z) = true
    rw [sel _ (by omega),rd]; simpa using bit

theorem ot_output_width {k : ℕ} (J : Finset (Fin k)) (o : Fin k → Option (Fin 2 → Bool)) :
    (outsEnc (fun j => j ∉ J) o).length ≤ 8*k := by
  let width := fun (xs : List (Fin k)) =>
    (tup (xs.filterMap (fun j => if j ∉ J then some (optEnc (o j)) else none))).length
  have width_cons (b : ℕ) (bs : List ℕ) : frameSize (b::bs) = 2*b+2+frameSize bs := rfl
  have each (xs : List (Fin k)) : width xs ≤ 8*xs.length := by
    induction xs with
    | nil => simp [width,tup]
    | cons j xs ih =>
      simp only [width,tup_size] at *
      by_cases hj : j ∈ J
      · simp [hj,Nat.mul_succ] at *; omega
      · cases h : o j <;> simp [hj,h,optEnc,bits,width_cons,Nat.mul_succ] at * <;> omega
  simpa [width,outsEnc] using each (List.finRange k)


end
end NoisyOWMPC.Necessity



end

section

namespace NoisyOWMPC.Necessity
open QAdvFew.PoQOracle LaconicBarrier KarpLiptonOM
noncomputable section

private theorem poly_const (a : ℕ) : PolyBounded (fun _ => a) :=
  ⟨a,fun l => (Nat.lt_pow_self (by omega : 1<l+2)).le⟩

private theorem poly_sum {f g : ℕ → ℕ} (F : PolyBounded f) (G : PolyBounded g) :
    PolyBounded (fun l => f l + g l) := by
  obtain ⟨a,A⟩ := F
  obtain ⟨b,B⟩ := G
  refine ⟨max a b + 1, fun l => ?_⟩
  let v := (l+2)^(max a b)
  have f' : f l ≤ v := (A l).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have g' : g l ≤ v := (B l).trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  rw [pow_succ]
  exact (Nat.add_le_add f' g').trans (by change v+v ≤ v*(l+2); nlinarith)

private theorem poly_mul {f g : ℕ → ℕ} (F : PolyBounded f) (G : PolyBounded g) :
    PolyBounded (fun l => f l * g l) := by
  obtain ⟨a,A⟩ := F
  obtain ⟨b,B⟩ := G
  exact ⟨a+b,fun l => (Nat.mul_le_mul (A l) (B l)).trans_eq (pow_add _ _ _).symm⟩

private theorem poly_max {f g : ℕ → ℕ} (F : PolyBounded f) (G : PolyBounded g) :
    PolyBounded (fun l => max (f l) (g l)) := by
  obtain ⟨a,A⟩ := poly_sum F G
  exact ⟨a,fun l => (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)).trans (A l)⟩

variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ j,Fintype (Y j)]
variable (i : Fin k) (P : Protocol k X Y (randomOT i))

theorem receiver_limit_poly (eff : P.IsEfficient) : PolyBounded (receiverLimit i P) := by
  let one (j : Fin k) (l : ℕ) := frameSize [P.L l,P.N l * symWidth (Y j)]
  let step (w : ℕ → ℕ) (rest : ℕ → ℕ) (l : ℕ) := 2*w l+2+rest l
  have cons (w rest : ℕ → ℕ) (a : PolyBounded w) (b : PolyBounded rest) :
      PolyBounded (step w rest) := poly_sum (poly_sum (poly_mul (poly_const 2) a) (poly_const 2)) b
  have elem (j : Fin k) : PolyBounded (one j) :=
    cons _ _ eff.1 (cons _ _ (poly_mul eff.2.1 (poly_const (symWidth (Y j)))) (poly_const 0))
  have many (js : List (Fin k)) : PolyBounded (fun l => frameSize (js.map (fun j => one j l))) := by
    induction js with
    | nil => exact poly_const 0
    | cons j js ih => exact cons _ _ (elem j) ih
  exact many (List.finRange k)

def viewAccessLimit (q l : ℕ) := max (receiverLimit i P l) (2*(l+2)^q+2)

/-- Both presence and data wires through the two test cutoffs are available
with a common polynomial input width and a uniform polynomial gate bound.
The same circuit works for every receiver coalition and every simulator
string. The index at the cutoff gives its overflow bit. -/
theorem outer_access_poly (eff : P.IsEfficient) (q : ℕ) :
    ∃ (width : ℕ → ℕ) (c : ℕ), ∀ l, width l ≤ (l+2)^c ∧
      ∀ j, j ≤ viewAccessLimit i P q l → ∀ data : Bool,
      ∃ D : Circuit (width l), D.gates.length ≤ (l+2)^c ∧
        ∀ (x : Fin 2 → Bool) (J : Finset (Fin k)) (o : Fin k → Option (Fin 2 → Bool)) (v : List Bool),
          D.eval (padIn (width l) (tup [bits x,outsEnc (fun j => j ∉ J) o,v])) =
            (if data then v.getD j false else decide (j<v.length)) := by
  let B := 8*k
  let H := viewAccessLimit i P q
  have hH : PolyBounded H := poly_max (receiver_limit_poly i P eff)
    (poly_sum (poly_mul (poly_const 2) (show PolyBounded (fun l => (l+2)^q) from ⟨q,fun _ => le_rfl⟩)) (poly_const 2))
  let width (l : ℕ) := (8+2*B) + 2*H l + 2
  let cost (l : ℕ) := 2+(B+1)*(4*B+2*H l+9)
  have W : PolyBounded width := poly_sum (poly_sum (poly_const _) (poly_mul (poly_const 2) hH)) (poly_const 2)
  have G : PolyBounded cost := poly_sum (poly_const 2) (poly_mul (poly_const _)
    (poly_sum (poly_sum (poly_const _) (poly_mul (poly_const 2) hH)) (poly_const 9)))
  obtain ⟨c,both⟩ := poly_max W G
  refine ⟨width,c,fun l => ⟨(le_max_left _ _).trans (both l),?_⟩⟩
  intro j hj data
  change j ≤ H l at hj
  obtain ⟨D,size,works⟩ := outer_view_wire B j (width l) data (by dsimp [width]; omega)
  refine ⟨D,size.trans ((show 2+(B+1)*(4*B+2*j+9) ≤ cost l by
    dsimp [cost]; gcongr).trans ((le_max_right _ _).trans (both l))),?_⟩
  exact fun x J o v => works x _ v (ot_output_width J o)

end
end NoisyOWMPC.Necessity


end

section

namespace NoisyOWMPC.Necessity
open QAdvFew.PoQOracle LaconicBarrier KarpLiptonOM
noncomputable section

/-- The public input and honest-output field can be recovered from this many
leading padded wires, independently of the length or validity of the view. -/
def headerWidth (B : ℕ) := 8+2*B

private theorem field_agree {base B n : ℕ} (enough : base+2*B+1<n)
    (a a' tail tail' : List (List Bool)) (v v' : List Bool)
    (pa : (tup a).length=base) (pa' : (tup a').length=base) (lengthV : v.length ≤ B)
    (lengthV' : v'.length ≤ B)
    (eq : padIn n (tup (a ++ v :: tail)) = padIn n (tup (a' ++ v' :: tail'))) : v=v' := by
  have pair (j : ℕ) (hj : j ≤ B) :
      (j<v.length ↔ j<v'.length) ∧ v.getD j false=v'.getD j false := by
    obtain ⟨mask,data,_,_,works⟩ := framed_field_circuits base j n (by omega)
    have l := works a tail v pa
    have r := works a' tail' v' pa'
    obtain ⟨ml,dl⟩ := l
    obtain ⟨mr,dr⟩ := r
    exact ⟨decide_eq_decide.mp (ml.symm.trans ((congrArg mask.eval eq).trans mr)),
      dl.symm.trans ((congrArg data.eval eq).trans dr)⟩
  have len : v.length=v'.length := by
    have l := (pair v.length lengthV).1
    have r := (pair v'.length lengthV').1
    omega
  apply List.ext_getElem len
  intro j h h'
  simpa [List.getD_eq_getElem?_getD,h,h'] using (pair j (by omega)).2

theorem header_determined (B : ℕ) (x x' : Fin 2 → Bool) (o o' v v' : List Bool)
    (lo : o.length ≤ B) (lo' : o'.length ≤ B)
    (eq : padIn (headerWidth B) (tup [bits x,o,v]) = padIn (headerWidth B) (tup [bits x',o',v'])) :
    x=x' ∧ o=o' := by
  have hbits (u : Fin 2 → Bool) : (bits u).length=2 := by simp [bits]
  have pre (u : Fin 2 → Bool) : (tup [bits u]).length=6 := by simp [tup_size,frameSize,hbits]
  refine ⟨List.ofFn_injective (field_agree (base:=0) (B:=2) (n:=headerWidth B) (by dsimp [headerWidth]; omega)
      [] [] [o,v] [o',v'] (bits x) (bits x') rfl rfl (hbits x).le (hbits x').le eq),?_⟩
  exact field_agree (base:=6) (B:=B) (n:=headerWidth B) (by dsimp [headerWidth]; omega)
    [bits x] [bits x'] [v] [v'] o o' (pre x) (pre x') lo lo' eq

/-- Every Boolean function of the two public payloads and the honest-output
field has a fixed-size circuit on the mission tuple. This bound may be
exponential in the receiver count, which is fixed in Theorem 6.2. -/
theorem header_circuit {k : ℕ} (f : (Fin 2 → Bool) → List Bool → Bool) :
    let W := headerWidth (8*k)
    ∃ C : Circuit W, C.gates.length+5=7*2^W ∧
      ∀ (x : Fin 2 → Bool) (J : Finset (Fin k)) (o : Fin k → Option (Fin 2 → Bool)) (v : List Bool),
        C.eval (padIn W (tup [bits x,outsEnc (fun j => j ∉ J) o,v])) = f x (outsEnc (fun j => j ∉ J) o) := by
  classical
  intro W
  let B := 8*k
  let Rep (z : List Bool) (a : (Fin 2 → Bool) × List Bool × List Bool) :=
    a.2.1.length ≤ B ∧ padIn W (tup [bits a.1,a.2.1,a.2.2])=z
  let bit (z : List Bool) := if h : ∃ a,Rep z a then f h.choose.1 h.choose.2.1 else false
  obtain ⟨C,size,works⟩ := lookup_circuit W (List.range W) (by simp) bit
  refine ⟨C,by simpa using size,?_⟩
  intro x J o v
  let enc := outsEnc (fun j => j ∉ J) o
  let z := padIn W (tup [bits x,enc,v])
  have len : z.length=W := by simp [z,padIn]; omega
  have same : (List.range W).map (fun j => z.getD j false) = z := by
    apply List.ext_getElem (by simp [len]); intro j hj hj'; simp [List.getD_eq_getElem?_getD,hj']
  have lo : enc.length ≤ B := ot_output_width J o
  have existsRep : ∃ a,Rep z a := ⟨(x,enc,v),lo,rfl⟩
  have rep := existsRep.choose_spec
  have he := header_determined B existsRep.choose.1 x existsRep.choose.2.1 enc existsRep.choose.2.2 v
    rep.1 lo rep.2
  change C.eval z = f x enc
  rw [works z len,same]; unfold bit; rw [dif_pos existsRep,he.1,he.2]

end
end NoisyOWMPC.Necessity


end

section

namespace NoisyOWMPC.Necessity.ViewLayout
open KarpLiptonOM QAdvFew.PoQOracle LaconicBarrier
noncomputable section

abbrev Label {k : ℕ} (Y : Fin k → Type) [∀ j,Fintype (Y j)] (L n : ℕ) :=
  Sum (Fin L) ((j : Fin k) × Fin n × Fin (symWidth (Y j)))

private def frame {A : Type} (xs : List (List (Bool ⊕ A))) : List (Bool ⊕ A) :=
  xs.flatMap (fun u => u.flatMap (fun b => [Sum.inl true,b]) ++ [Sum.inl false,Sum.inl false])

private theorem frame_eval {A : Type} (f : A → Bool) (us : List (List (Bool ⊕ A))) :
    (frame us).map (Sum.elim id f) = tup (us.map (List.map (Sum.elim id f))) := by
  simp [frame,tup,List.map_flatMap,List.flatMap_map,List.flatMap_map,Function.comp_def]

private theorem frame_mem {A : Type} {a : Bool ⊕ A} {us : List (List (Bool ⊕ A))}
    {u : List (Bool ⊕ A)} (hu : u ∈ us) (h : a ∈ u) : a ∈ frame us := by
  apply List.mem_flatMap.mpr; refine ⟨u,hu,List.mem_append_left _ ?_⟩
  exact List.mem_flatMap.mpr ⟨a,h,by simp⟩

variable {k : ℕ} (Y : Fin k → Type) [∀ j,Fintype (Y j)] (L n : ℕ)

private def message : List (Bool ⊕ Label Y L n) := List.ofFn (fun a => Sum.inr (.inl a))

private def observations (j : Fin k) : List (Bool ⊕ Label Y L n) :=
  (List.ofFn (fun t : Fin n => List.ofFn (fun a : Fin (symWidth (Y j)) =>
    (Sum.inr (Sum.inr ⟨j,t,a⟩) : Bool ⊕ Label Y L n)))).flatten

def layout : List (Bool ⊕ Label Y L n) :=
  frame ((List.finRange k).map (fun j => frame [message Y L n,observations Y L n j]))

def valuation (τ : Fin L → Bool) (y : Fin n → ∀ j,Y j) : Label Y L n → Bool
  | .inl a => τ a
  | .inr ⟨j,t,b⟩ => (symEnc (Y j) (symWidth (Y j)) (y t j)).getD b.val false

def receiverView (τ : Fin L → Bool) (y : Fin n → ∀ j,Y j) : List Bool :=
  tup ((List.finRange k).map (fun j => tup [bits τ,wordEnc (Y j) (fun t => y t j)]))

theorem layout_eval (τ : Fin L → Bool) (y : Fin n → ∀ j,Y j) :
    (layout Y L n).map (Sum.elim id (valuation Y L n τ y)) = receiverView Y L n τ y := by
  let f := Sum.elim id (valuation Y L n τ y)
  have obs (j : Fin k) : (observations Y L n j).map f = wordEnc (Y j) (fun t => y t j) := by
    simp only [observations,List.map_flatten,List.map_ofFn,Function.comp_def,wordEnc]
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext t
    apply List.ext_getElem (by simp [symEnc,binW])
    intro b h h'; simp [f,valuation,List.getD_eq_getElem?_getD,h']
  have msg : (message Y L n).map f=bits τ := by simp [message,f,valuation,bits,List.map_ofFn,Function.comp_def]
  unfold f at obs msg
  simp [layout,frame_eval,receiverView,List.map_map,Function.comp_def,obs,msg]

theorem layout_mem (i : Fin k) (a : Label Y L n) : Sum.inr a ∈ layout Y L n := by
  cases a with
  | inl a =>
    apply frame_mem (u:=frame [message Y L n,observations Y L n i])
    · apply List.mem_map.mpr; exact ⟨i,by simp,rfl⟩
    · apply frame_mem (u:=message Y L n) (by simp); simp [message]
  | inr p =>
    rcases p with ⟨j,t,b⟩
    apply frame_mem (u:=frame [message Y L n,observations Y L n j])
    · apply List.mem_map.mpr; exact ⟨j,by simp,rfl⟩
    · apply frame_mem (u:=observations Y L n j) (by simp)
      simp [observations,List.mem_flatten]

/-- Choose a fixed wire for each broadcast or channel-symbol bit. Its location
depends only on the public parameters, including the individual symbol widths. -/
private def Listed (a : Label Y L n) (j : ℕ) := (layout Y L n)[j]? = some (.inr a)

def address (a : Label Y L n) : ℕ := by
  classical exact if h : ∃ j,Listed Y L n a j then h.choose else 0

private theorem found (i : Fin k) (a : Label Y L n) : Listed Y L n a (address Y L n a) := by
  classical
  have h : ∃ j,Listed Y L n a j := List.mem_iff_getElem?.mp (layout_mem Y L n i a)
  simpa only [address,dif_pos h] using h.choose_spec

theorem address_valid (i : Fin k) (a : Label Y L n) :
    address Y L n a < (layout Y L n).length := (List.getElem?_eq_some_iff.mp (found Y L n i a)).1

theorem address_reads (i : Fin k) (τ : Fin L → Bool) (y : Fin n → ∀ j,Y j) (a : Label Y L n) :
    (receiverView Y L n τ y).getD (address Y L n a) false = valuation Y L n τ y a := by
  have h := found Y L n i a
  unfold Listed at h
  rw [← layout_eval]
  simp [List.getD_eq_getElem?_getD,h]

theorem actual_view {X : Type} [Fintype X] (i : Fin k) (P : Protocol k X Y (randomOT i)) (l : ℕ)
    (x : Fin 2 → Bool) (ω : P.RS l × (Fin (P.N l) → ∀ j,Y j)) :
    P.viewEnc false Finset.univ l x ω =
      receiverView Y (P.L l) (P.N l) (P.send l x ω.1).1 ω.2 := by
  simp [Protocol.viewEnc,receiverView]

private theorem frame_length {A : Type} (us : List (List (Bool ⊕ A))) :
    (frame us).length = frameSize (us.map List.length) := by
  have eq := congrArg List.length (frame_eval (fun _ : A => false) us)
  simpa [tup_size,List.map_map,Function.comp_def] using eq

theorem layout_size {X : Type} [Fintype X] (i : Fin k) (P : Protocol k X Y (randomOT i)) (l : ℕ) :
    (layout Y (P.L l) (P.N l)).length = receiverLimit i P l := by
  simp [layout,frame_length,receiverLimit,message,observations,List.length_flatten,List.map_map,Function.comp_def]

end
end NoisyOWMPC.Necessity.ViewLayout

end

section

namespace NoisyOWMPC.Necessity.ViewLayout
open KarpLiptonOM LaconicBarrier
noncomputable section

variable {k : ℕ} (Y : Fin k → Type) [∀ j,Fintype (Y j)]

abbrev JointBit := (j : Fin k) × Fin (symWidth (Y j))

private def symbolBit (a : ∀ j,Y j) (b : JointBit Y) : Bool :=
  (symEnc (Y b.1) (symWidth (Y b.1)) (a b.1)).getD b.2.val false

private def jointCode (a : ∀ j,Y j) : List Bool :=
  (Finset.univ : Finset (JointBit Y)).toList.map (symbolBit Y a)

private theorem jointCode_inj : Function.Injective (jointCode Y) := by
  intro a b h
  have atBit (j : Fin k) (t : Fin (symWidth (Y j))) : symbolBit Y a ⟨j,t⟩=symbolBit Y b ⟨j,t⟩ :=
    List.map_inj_left.mp h _ (by simp)
  funext j
  have len (u : Y j) : (symEnc (Y j) (symWidth (Y j)) u).length = symWidth (Y j) := by simp [symEnc,binW]
  have sym : symEnc (Y j) (symWidth (Y j)) (a j) = symEnc (Y j) (symWidth (Y j)) (b j) := by
    apply List.ext_getElem (by simp [len])
    intro z ha hb
    simpa [symbolBit,List.getD_eq_getElem?_getD,ha,hb] using atBit j ⟨z,by simpa [len] using ha⟩
  let wa : Fin 1 → Y j := fun _ => a j
  let wb : Fin 1 → Y j := fun _ => b j
  have enc : wordEnc (Y j) wa = wordEnc (Y j) wb := by simpa [wa,wb,wordEnc,List.ofFn_succ] using sym
  have same := congrArg (readWord (Y j) 1) enc
  rw [read_word,read_word] at same
  exact congrFun (Option.some.inj same) 0

/-- A circuit for any bit of any function of all receivers' symbols at
one channel use. The number of gates is constant in the blocklength. -/
theorem joint_table_bit (i : Fin k) (L n : ℕ) (t : Fin n) (f : (∀ j,Y j) → Bool) :
    ∃ C : Circuit (layout Y L n).length,
      C.gates.length+5=7*2^(Fintype.card (JointBit Y)) ∧
      ∀ τ y,C.eval (receiverView Y L n τ y) = f (y t) := by
  let wire (b : JointBit Y) := address Y L n (.inr ⟨b.1,t,b.2⟩)
  let js := (Finset.univ : Finset (JointBit Y)).toList.map wire
  let bit (z : List Bool) := if h : ∃ a,jointCode Y a=z then f h.choose else false
  have ok j (h : j∈js) : j<(layout Y L n).length := by
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
    exact address_valid Y L n i _
  obtain ⟨C,size,sem⟩ := lookup_circuit _ js ok bit
  refine ⟨C,by simpa [js] using size,?_⟩
  intro τ y
  have len := congrArg List.length (layout_eval Y L n τ y)
  rw [sem _ (by simpa using len.symm)]
  have sample : js.map (fun j => (receiverView Y L n τ y).getD j false) = jointCode Y (y t) := by
    simp only [js,jointCode,List.map_map]
    apply List.map_inj_left.mpr; intro a _
    exact address_reads Y L n i τ y (.inr ⟨a.1,t,a.2⟩)
  rw [sample]
  have hx : ∃ a,jointCode Y a=jointCode Y (y t) := ⟨_,rfl⟩
  unfold bit; rw [dif_pos hx,jointCode_inj Y hx.choose_spec]

/-- Feed the broadcast bits and a resampled channel word directly from the
serialized receiver coalition view into any downstream circuit. -/
theorem joint_precompose {B : Type} [Fintype B] (i : Fin k) (L n : ℕ)
    (T : Fin n → (∀ j,Y j) → B) (D : Circuit (L+n*symWidth B)) :
    let N := (layout Y L n).length
    let m := L+n*symWidth B
    ∃ C : Circuit N,C.gates.length ≤ m*(N+3*(7*2^Fintype.card (JointBit Y))+1)+(m+3*D.gates.length+1)+1 ∧
      ∀ τ y,C.eval (receiverView Y L n τ y) = D.eval (bits τ++wordEnc B (fun t => T t (y t))) := by
  classical
  intro N m
  let read (t : Fin n) (b : Fin (symWidth B)) (z : ∀ j,Y j) :=
    (symEnc B (symWidth B) (T t z)).getD b.val false
  have table (t : Fin n) (b : Fin (symWidth B)) := joint_table_bit Y i L n t (read t b)
  choose G size works using table
  let copy (j : Fin L) : Circuit N := ⟨[.and (address Y L n (.inl j)) (address Y L n (.inl j))],by
    intro r h a ha; have : r=0 := by simpa using h
    subst r; simp [Gate.refs] at ha; subst a; exact address_valid Y L n i _⟩
  let copies := List.ofFn copy
  let bank := copies ++ (List.ofFn (fun t => List.ofFn (G t))).flatten
  have bl : bank.length=m := by simp [bank,copies,m,List.length_flatten,Function.comp_def]
  let D' : Circuit bank.length := bl.symm ▸ D
  obtain ⟨C,hC,use⟩ := MixedORAM.PublicRead.CrossingCircuit.parallel_compose bank D'
  have castG : D'.gates=D.gates := by dsimp [D']; generalize bank.length = m' at bl ⊢; cases bl; rfl
  have castE (v : List Bool) : D'.eval v=D.eval v := by simp only [Circuit.eval,castG]
  have bound (g : Circuit N) (hg : g∈bank) : g.gates.length ≤ 7*2^Fintype.card (JointBit Y) := by
    simp [bank,copies] at hg
    rcases hg with ⟨j,rfl⟩|⟨t,b,rfl⟩
    · change 1 ≤ 7*2^Fintype.card (JointBit Y)
      have h : 0 < (2:ℕ)^Fintype.card (JointBit Y) := by positivity
      omega
    · have := size t b; omega
  have total (xs : List (Circuit N)) (h : ∀ g∈xs,g.gates.length ≤ 7*2^Fintype.card (JointBit Y)) :
      (xs.map (fun g => N+3*g.gates.length+1)).sum ≤ xs.length*(N+3*(7*2^Fintype.card (JointBit Y))+1) := by
    induction xs with
    | nil => simp
    | cons g gs ih =>
      have h₁ := h g (by simp)
      have h₂ := ih (fun g hg => h g (by simp [hg]))
      change (N+3*g.gates.length+1)+_ ≤ (gs.length+1)*(N+3*(7*2^Fintype.card (JointBit Y))+1)
      rw [Nat.add_mul,one_mul,Nat.add_comm (gs.length*_)]
      exact Nat.add_le_add (by omega) h₂
  refine ⟨C,?_,?_⟩
  · rw [castG,bl] at hC
    have h := total bank bound; rw [bl] at h; omega
  intro τ y
  let v := receiverView Y L n τ y
  have len : v.length=N := by simpa [v,N] using (congrArg List.length (layout_eval Y L n τ y)).symm
  have cp (j : Fin L) : (copy j).eval v = τ j := by
    simpa [copy,Circuit.eval,List.getD_eq_getElem?_getD,v,valuation] using
      address_reads Y L n i τ y (.inl j)
  have hc : copies.map (fun g => g.eval v)=bits τ := by
    simp [copies,bits,List.map_ofFn,Function.comp_def,cp]
  have ht (t : Fin n) : (List.ofFn (G t)).map (fun g => g.eval v) =
      symEnc B (symWidth B) (T t (y t)) := by
    apply List.ext_getElem (by simp [symEnc,binW]); intro j h h'
    simp [v,works,read,List.getD_eq_getElem?_getD,h']
  rw [use v len,castE]
  congr 1
  simp only [bank,List.map_append,hc,List.map_flatten,wordEnc,List.map_ofFn,Function.comp_apply]
  apply congrArg (fun xs : List (List Bool) => bits τ++xs.flatten)
  apply congrArg List.ofFn
  funext t
  simpa [List.map_ofFn,Function.comp_def] using ht t


end
end NoisyOWMPC.Necessity.ViewLayout


end

section

namespace NoisyOWMPC.Necessity.ReceiverTest
open KarpLiptonOM LaconicBarrier QAdvFew.PoQOracle ViewLayout
open MixedORAM.PublicRead.CrossingCircuit
noncomputable section

/-- Apply a downstream circuit to the values computed on a common input. -/
theorem compose_bank (n m h : ℕ) (bank : Fin m → Circuit n) (D : Circuit m)
    (size : ∀ j,(bank j).gates.length ≤ h) :
    ∃ C : Circuit n,C.gates.length ≤ m*(n+3*h+1)+(m+3*D.gates.length+1)+1 ∧
      ∀ v : List Bool,v.length=n → C.eval v = D.eval (List.ofFn (fun j => (bank j).eval v)) := by
  let cs := List.ofFn bank
  have len : cs.length=m := by simp [cs]
  let E : Circuit cs.length := len.symm ▸ D
  have cg : E.gates=D.gates := by dsimp [E]; generalize cs.length = m' at len ⊢; cases len; rfl
  obtain ⟨C,sz,ok⟩ := parallel_compose cs E
  have price (l : List (Circuit n)) (b : ∀ q∈l,q.gates.length ≤ h) :
      (l.map (fun q => n+3*q.gates.length+1)).sum ≤ l.length*(n+3*h+1) := by
    induction l with
    | nil => simp
    | cons q ps ih =>
      have bound := b q (by simp)
      have tailBound := ih (fun q hq => b q (by simp [hq]))
      change (n+3*q.gates.length+1)+_ ≤ (ps.length+1)*(n+3*h+1)
      rw [Nat.add_mul,one_mul,Nat.add_comm (ps.length*_)]
      exact Nat.add_le_add (by omega) tailBound
  have B := price cs (fun q h => by obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h; exact size j)
  refine ⟨C,by rw [cg,len] at sz; rw [len] at B; omega,?_⟩
  intro v hv
  rw [ok _ hv]; simp [Circuit.eval,cg,cs,List.map_ofFn,Function.comp_def]

def normalize (n : ℕ) (v : List Bool) := List.ofFn (fun j : Fin n => v.getD j.val false)

theorem normalize_exact (n : ℕ) (v : List Bool) (h : v.length=n) : normalize n v=v := by
  apply List.ext_getElem (by simp [normalize,h]); intro j h₁ h₂
  simp [normalize,List.getD_eq_getElem?_getD,h₂]

private def projected (s : Bool) (x : Bool × Bool) (u v : Reply) :=
  if s then decide (flipScore x u v=1) else decide (flipScore x u v= -1)

private def flag (s : Bool) (w : List Bool) : Bool :=
  match w with
  | [a,b,d,e,f,g] => projected s (a,b) (d,e) (f,g)
  | _ => false

private theorem flag_circuit (s : Bool) : ∃ C : Circuit 6,C.gates.length ≤ 448 ∧
    ∀ v : List Bool,v.length=6 → C.eval v = flag s v := by
  obtain ⟨C,h,ok⟩ := lookup_circuit 6 (List.range 6) (by simp) (flag s)
  refine ⟨C,by simp at h; omega,?_⟩
  intro v hv; rw [ok _ hv]; congr 1
  apply List.ext_getElem (by simp [hv]); intro j h₁ h₂
  simp [List.getD_eq_getElem?_getD,h₂]

private theorem signs (x : Bool × Bool) (u v : Reply) :
    (if projected true x u v then (1:ℝ) else 0) -
    (if projected false x u v then 1 else 0) = (flipScore x u v : ℤ) := by
  simp only [projected,flipScore]; split_ifs <;> norm_num at *

/-- Lift a circuit on an inner receiver view to the padded public tuple,
masking every absent bit by zero. The inner string may be arbitrary. -/
theorem lift_view (n : ℕ) (D : Circuit n) :
    let N := 10+2*n
    ∃ C : Circuit N,C.gates.length ≤ n*(N+3*(2*n+4)+1)+(n+3*D.gates.length+1)+1 ∧
      ∀ (x : Fin 2 → Bool) v,C.eval (padIn N (tup [bits x,[],v])) = D.eval (normalize n v) := by
  intro N
  have each (j : Fin n) := framed_field_circuits 8 j.val N (by dsimp [N]; omega)
  choose mask data hm hd sem using each
  obtain ⟨C,sz,ok⟩ := compose_bank N n (2*n+4) data D (fun j => by rw [hd]; omega)
  refine ⟨C,sz,?_⟩
  intro x v
  let z := padIn N (tup [bits x,[],v])
  have hz : z.length=N := by simp [z,padIn]; omega
  rw [ok z hz]
  congr 1
  apply congrArg List.ofFn
  funext j
  exact (sem j [bits x,[]] [] v (by simp [tup_size,frameSize,bits])).2

private theorem xwire (n : ℕ) (j : Fin 2) :
    ∃ D : Circuit (10+2*n),D.gates.length ≤ 6 ∧ ∀ (x : Fin 2 → Bool) v,
      D.eval (padIn (10+2*n) (tup [bits x,[],v])) = x j := by
  obtain ⟨_,D,_,hd,ok⟩ := framed_field_circuits 0 j.val (10+2*n) (by omega)
  refine ⟨D,by omega,?_⟩
  intro x v
  fin_cases j <;> simpa [bits,List.getD_eq_getElem?_getD] using (ok [] [[],v] (bits x) rfl).2

def decoded {n : ℕ} (A : Bool → Bool → Circuit n) (v : List Bool) : Reply × Reply :=
  let u := normalize n v
  (( (A false false).eval u, (A false true).eval u),((A true false).eval u,(A true true).eval u))

private def liftCost (n d : ℕ) := n*(10+2*n+3*(2*n+4)+1)+(n+3*d+1)+1
private def scoreCost (n d : ℕ) := 6*(10+2*n+3*(6+liftCost n d)+1)+(6+3*448+1)+1

theorem score_circuit (n d : ℕ) (A : Bool → Bool → Circuit n)
    (bound : ∀ r b,(A r b).gates.length ≤ d) (sign : Bool) :
    ∃ C : Circuit (10+2*n), C.gates.length ≤ scoreCost n d ∧
      ∀ (x : Fin 2 → Bool) v,C.eval (padIn (10+2*n) (tup [bits x,[],v])) =
        projected sign (x 0,x 1) (decoded A v).1 (decoded A v).2 := by
  choose E sz sem using fun r b => lift_view n (A r b)
  choose X xs xm using xwire n
  obtain ⟨F,fs,fok⟩ := flag_circuit sign
  let bank : Fin 6 → Circuit (10+2*n) := ![X 0,X 1,E false false,E false true,E true false,E true true]
  have small r b : (E r b).gates.length ≤ liftCost n d := (sz r b).trans (by unfold liftCost; gcongr; apply bound)
  have bankSize j : (bank j).gates.length ≤ 6+liftCost n d := by
    fin_cases j <;> simp [bank] <;> first | exact (xs _).trans (by omega) | exact (small _ _).trans (by omega)
  obtain ⟨C,h,works⟩ := compose_bank _ 6 _ bank F bankSize
  refine ⟨C,h.trans (by unfold scoreCost; gcongr),?_⟩
  intro x v
  let z := padIn (10+2*n) (tup [bits x,[],v])
  have hz : z.length=10+2*n := by simp [z,padIn]; omega
  rw [works z hz,fok _ (by simp)]
  simp [List.ofFn_succ,bank,flag,decoded,z,xm,sem]

variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ j,Fintype (Y j)]
variable (i : Fin k) (P : Protocol k X Y (randomOT i))

private def branchTable (l : ℕ) (T : Seed i P true l) (r : Bool) (t : Fin (P.N l)) (z : ∀ j,Y j) :=
  if r then T t z else z i

private def innerN (l : ℕ) := (layout Y (P.L l) (P.N l)).length
private def recvN (l : ℕ) := P.L l+P.N l*symWidth (Y i)
private def innerCost (l e : ℕ) := recvN i P l*(innerN i P l+3*(7*2^Fintype.card (JointBit Y))+1)+
    (recvN i P l+3*(l+2)^e+1)+1

private theorem inner (eff : P.IsEfficient) :
    ∃ e,∀ l (T : Seed i P true l) (r b : Bool),∃ A : Circuit (innerN i P l),
      A.gates.length ≤ innerCost i P l e ∧ ∀ τ y,
        A.eval (receiverView Y (P.L l) (P.N l) τ y) =
          let rep := readReply i P l τ (fun t => branchTable i P l T r t (y t))
          if b then rep.2 else rep.1 := by
  obtain ⟨e,H⟩ := Machine.readReply_circuits i P eff
  refine ⟨e,?_⟩
  intro l T r b
  obtain ⟨D,size,meaning⟩ := H l b
  obtain ⟨A,h,use⟩ := joint_precompose Y i (P.L l) (P.N l) (branchTable i P l T r) D
  exact ⟨A,h.trans (by unfold innerCost innerN recvN; gcongr),fun τ y => (use τ y).trans (meaning τ _)⟩

private theorem inner_real {l : ℕ} (T : Seed i P true l) (A : Bool → Bool → Circuit (innerN i P l))
    (meaning : ∀ r b τ y,(A r b).eval (receiverView Y (P.L l) (P.N l) τ y) =
      let rep := readReply i P l τ (fun t => branchTable i P l T r t (y t))
      if b then rep.2 else rep.1)
    (x : Fin 2 → Bool) (ω : P.RS l × (Fin (P.N l) → ∀ j,Y j)) :
    (flipScore (x 0,x 1) (decoded A (P.viewEnc false Finset.univ l x ω)).1
      (decoded A (P.viewEnc false Finset.univ l x ω)).2 : ℝ) = receiverScore i P l x T ω := by
  have len : (P.viewEnc false Finset.univ l x ω).length=innerN i P l := by
    rw [receiver_view_size,← layout_size Y i P]; rfl
  simp only [decoded,normalize_exact _ _ len]
  simp only [actual_view,meaning,branchTable,
    Bool.false_eq_true,if_true,if_false,receiverScore]


theorem pb_const (c : ℕ) : PolyBounded (fun _ => c) :=
  ⟨c,fun l => (Nat.lt_pow_self (by omega : 1<l+2)).le⟩

theorem pb_add {f g : ℕ → ℕ} (F : PolyBounded f) (G : PolyBounded g) : PolyBounded (fun l => f l+g l) := by
  obtain ⟨a,A⟩ := F; obtain ⟨b,B⟩ := G
  refine ⟨max a b+1,fun l => ?_⟩
  have h := (A l).trans (Nat.pow_le_pow_right (by omega : 0<l+2) (le_max_left a b))
  have k := (B l).trans (Nat.pow_le_pow_right (by omega : 0<l+2) (le_max_right a b))
  rw [pow_succ]; nlinarith

theorem pb_mul {f g : ℕ → ℕ} (F : PolyBounded f) (G : PolyBounded g) : PolyBounded (fun l => f l*g l) := by
  obtain ⟨a,A⟩ := F; obtain ⟨b,B⟩ := G
  exact ⟨a+b,fun l => (Nat.mul_le_mul (A l) (B l)).trans_eq (pow_add _ _ _).symm⟩


private theorem resource (eff : P.IsEfficient) (e : ℕ) :
    ∃ c,∀ l,10+2*innerN i P l ≤ (l+2)^c ∧ scoreCost (innerN i P l) (innerCost i P l e) ≤ (l+2)^c := by
  have I : PolyBounded (innerN i P) := by
    obtain ⟨b,hb⟩ := receiver_limit_poly i P eff
    exact ⟨b,fun l => (layout_size Y i P l).le.trans (hb l)⟩
  have m : PolyBounded (recvN i P) := pb_add eff.1 (pb_mul eff.2.1 (pb_const _))
  have pow : PolyBounded (fun l => (l+2)^e) := ⟨e,fun _ => le_rfl⟩
  have d : PolyBounded (fun l => innerCost i P l e) :=
    pb_add (pb_add (pb_mul m (pb_add (pb_add I (pb_const _)) (pb_const 1)))
      (pb_add (pb_add m (pb_mul (pb_const 3) pow)) (pb_const 1))) (pb_const 1)
  have N := pb_add (pb_const 10) (pb_mul (pb_const 2) I)
  have localCost : PolyBounded (fun l => liftCost (innerN i P l) (innerCost i P l e)) :=
    pb_add (pb_add (pb_mul I (pb_add (pb_add N (pb_mul (pb_const 3)
        (pb_add (pb_mul (pb_const 2) I) (pb_const 4)))) (pb_const 1)))
      (pb_add (pb_add I (pb_mul (pb_const 3) d)) (pb_const 1))) (pb_const 1)
  have globalCost : PolyBounded (fun l => scoreCost (innerN i P l) (innerCost i P l e)) :=
    pb_add (pb_add (pb_mul (pb_const 6) (pb_add (pb_add N (pb_mul (pb_const 3)
      (pb_add (pb_const 6) localCost))) (pb_const 1))) (pb_const _)) (pb_const 1)
  obtain ⟨c,H⟩ := pb_add N globalCost
  exact ⟨c,fun l => ⟨(Nat.le_add_right _ _).trans (H l),(Nat.le_add_left _ _).trans (H l)⟩⟩

/-- Both signed tests are actual polynomial-size distinguishers on the official
padded distribution. The real expectation is exact, even with signed sender
weights. The ideal bound holds for every simulator and every frozen table. -/
theorem receiver_implementation (C : ∀ j,DMC X (Y j)) (eff : P.IsEfficient) :
    ∃ (D : ∀ l,Bool → Seed i P true l → Distinguisher) (c : ℕ),
      (∀ l a T,(D l a T).inLen l ≤ (l+2)^c ∧ ((D l a T).circ l).gates.length ≤ (l+2)^c) ∧
      ∀ l T,
        (∀ x : Fin 2 → Bool,(∑ ω,P.realW C l x ω*receiverScore i P l x T ω) =
          signedAcc (fun a => D l a T) l (P.realW C l x) (P.realTuple false Finset.univ l x)) ∧
        ∀ S : CoinAlg,(∑ x : Fin 2 → Bool,unifW _ x*signedAcc (fun a => D l a T) l (unifW _)
          (idealTuple (randomOT i) S false Finset.univ l x)) ≤ 0 := by
  classical
  obtain ⟨e,H⟩ := inner i P eff
  choose A size sem using H
  choose F cost ev using fun l T sign => score_circuit (innerN i P l) (innerCost i P l e) (A l T) (size l T) sign
  let D (l : ℕ) (a : Bool) (T : Seed i P true l) : Distinguisher :=
    ⟨fun _ => 10+2*innerN i P l,fun _ => F l T a⟩
  obtain ⟨c,budget⟩ := resource i P eff e
  refine ⟨D,c,fun l a T => ⟨(budget l).1,(cost l T a).trans (budget l).2⟩,?_⟩
  intro l T
  have eq (x : Fin 2 → Bool) (o : Fin k → Option (Fin 2 → Bool)) (v : List Bool) :
      let z := tup [bits x,outsEnc (fun j => j ∉ (Finset.univ : Finset (Fin k))) o,v]
      charge (fun a => D l a T) l z = parsedReceiver (decoded (A l T)) z := by
    intro z
    have hz : z=tup [bits x,[],v] := by simp [z,outsEnc,tup]
    rw [hz,parsedReceiver_tup]
    unfold charge
    change (if (F l T true).eval _ then 1 else 0) - (if (F l T false).eval _ then 1 else 0) = _
    rw [ev l T true x v,ev l T false x v]; exact signs _ _ _
  constructor
  · intro x
    rw [signedAcc_eq]
    apply Finset.sum_congr rfl; intro ω _
    congr 1
    have he := eq x (P.out l x ω) (P.viewEnc false Finset.univ l x ω)
    apply Eq.symm
    refine he.trans ?_
    refine (parsedReceiver_tup _ x _ _).trans ?_
    exact inner_real i P T (A l T) (sem l T) x ω
  · intro S
    have ie (x : Fin 2 → Bool) (ω) :
        charge (fun a => D l a T) l (idealTuple (randomOT i) S false Finset.univ l x ω) =
        parsedReceiver (decoded (A l T)) (idealTuple (randomOT i) S false Finset.univ l x ω) :=
      eq x (fun j => some ((randomOT i).f l j x (ω.1 j))) _
    simp_rw [signedAcc_eq,ie]
    exact parsed_receiver_ideal i S l (decoded (A l T))

end
end NoisyOWMPC.Necessity.ReceiverTest


end

section

namespace NoisyOWMPC.Necessity.SenderTest
open KarpLiptonOM LaconicBarrier QAdvFew.PoQOracle
noncomputable section

private theorem esc_bit (u tail : List Bool) (j : ℕ) (h : j<u.length) :
    ((u.flatMap (fun b => [true,b]))++tail).getD (2*j+1) false=u.getD j false := by
  induction u generalizing j with
  | nil => simp at h
  | cons a u ih =>
    cases j with
    | zero => rfl
    | succ j => simpa [Nat.mul_succ,List.getD_eq_getElem?_getD] using ih j (by simpa using h)

private theorem field_bit (pre post : List (List Bool)) (u : List Bool) (j : ℕ) (h : j<u.length) :
    (tup (pre++u::post)).getD ((tup pre).length+(2*j+1)) false = u.getD j false := by
  have eq : tup (pre++u::post) = tup pre ++ (u.flatMap (fun b => [true,b]) ++ ([false,false]++tup post)) := by
    simp [tup,List.append_assoc]
  rw [eq,List.getD_eq_getElem?_getD,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  exact esc_bit u _ j h

def view (c m w : List Bool) := tup [tup [c,m,w]]
def totalLength (h L W : ℕ) := 4*(h+L+W)+14
def position (h L j : ℕ) :=
  if j<L then 2*((2*h+2)+(2*j+1))+1 else 2*((2*h+2*L+4)+(2*(j-L)+1))+1

theorem view_length (c m w : List Bool) : (view c m w).length=totalLength c.length m.length w.length := by
  simp [view,tup_size,frameSize,totalLength]; omega

theorem position_lt (h L W j : ℕ) (hj : j<L+W) : position h L j < totalLength h L W := by
  unfold position totalLength; split <;> omega

theorem view_bit (c m w : List Bool) (j : ℕ) (hj : j < m.length+w.length) :
    (view c m w).getD (position c.length m.length j) false = (m++w).getD j false := by
  have outer (q : ℕ) (hq : q<(tup [c,m,w]).length) :
      (view c m w).getD (2*q+1) false=(tup [c,m,w]).getD q false := by
    simpa only [view,show (tup []).length=0 from rfl,Nat.zero_add,List.nil_append] using field_bit [] [] _ _ hq
  have total : (tup [c,m,w]).length=2*c.length+2*m.length+2*w.length+6 := by
    simp [tup_size,frameSize]; omega
  unfold position
  split
  next h =>
    rw [outer _ (by omega)]
    have bit := field_bit [c] [w] m j h
    have hc : (tup [c]).length=2*c.length+2 := by simp [tup_size,frameSize]
    rw [hc] at bit; simp only [List.cons_append,List.nil_append] at bit; rw [bit]
    simp [List.getD_eq_getElem?_getD,List.getElem?_append_left h]
  next h =>
    rw [outer _ (by omega)]
    have bit := field_bit [c,m] [] w (j-m.length) (by omega)
    have hc : (tup [c,m]).length=2*c.length+2*m.length+4 := by simp [tup_size,frameSize]; omega
    rw [hc] at bit; simp only [List.cons_append,List.nil_append] at bit; rw [bit]
    simp [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega : m.length≤j)]

/-- Total projection. It reads from at most one possible sender coin length
and depends only on the inner view, even on malformed simulator strings. -/
def extractBit (K L W j : ℕ) (v : List Bool) : Bool :=
  (List.range (K+1)).any (fun h =>
    decide (v.length=totalLength h L W) && v.getD (position h L j) false)

theorem extract_real (K : ℕ) (c m w : List Bool) (hc : c.length ≤ K) (j : ℕ) (hj : j < m.length+w.length) :
    extractBit K m.length w.length j (view c m w) = (m++w).getD j false := by
  apply Bool.eq_iff_iff.mpr
  simp only [extractBit,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,view_length]
  constructor
  · rintro ⟨h,_,eq,bit⟩
    have same : c.length=h := by unfold totalLength at eq; omega
    subst h
    rwa [view_bit c m w j hj] at bit
  · intro bit; exact ⟨c.length,by omega,rfl,(view_bit c m w j hj).trans bit⟩

end
end NoisyOWMPC.Necessity.SenderTest

end

section

namespace NoisyOWMPC.Necessity
open Finset Classical LaconicBarrier QAdvFew.PoQOracle Filter Topology
noncomputable section
variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ j,Fintype (Y j)]
variable (i : Fin k) (P : Protocol k X Y (randomOT i))


/-- The remaining sender circuit must predict from the view alone and agree
with the frozen sender score on honestly generated short frames. -/
def SenderWiring : Prop :=
  ∀ P : Protocol k X Y (randomOT i), P.IsEfficient → ∀ q : ℕ,
    ∃ (D : ∀ l,Bool → Seed i P false l → Distinguisher) (c : ℕ)
      (predict : ∀ l,Seed i P false l → List Bool → Bool),
      (∀ l a T,(D l a T).inLen l ≤ (l+2)^c ∧ ((D l a T).circ l).gates.length ≤ (l+2)^c) ∧
      (∀ l T (x : Fin 2 → Bool) (o : Fin k → Option (Fin 2 → Bool)) (v : List Bool),
        let z := tup [bits x,outsEnc (fun j => j ∉ (∅ : Finset (Fin k))) o,v]
        charge (fun a => D l a T) l z = parsedSender i.val (predict l T) z) ∧
      ∀ l T x (ω : P.RS l × (Fin (P.N l) → ∀ j,Y j)),
        (senderFrame i P l x ω.1).length ≤ (l+2)^q →
          parsedSender i.val (predict l T) (P.realTuple true ∅ l x ω) = senderScore i P l x T ω

private theorem prediction_diff_bounded (l : ℕ) (predict : List Bool → Bool) (x : Fin 2 → Bool) (T : Seed i P false l)
    (ω : P.RS l × (Fin (P.N l) → ∀ j,Y j)) :
    |senderScore i P l x T ω - parsedSender i.val predict (P.realTuple true ∅ l x ω)| ≤ 1 := by
  have formula := parsedSender_tup i predict x (P.out l x ω) (P.viewEnc true ∅ l x ω)
  change |senderScore i P l x T ω - parsedSender _ _ _| ≤ 1
  have bnd (p r : Prop) [Decidable p] [Decidable r] :
      |(if p then (1:ℝ) else 0) - (if r then 1 else 0)| ≤ 1 := by split <;> split <;> norm_num
  calc
    _ = _ := congrArg (fun r : ℝ => |senderScore i P l x T ω - r|) formula
    _ ≤ 1 := bnd _ _

private theorem prediction_tuple_congr (l : ℕ) (x : Fin 2 → Bool) {a b : P.RS l}
    (h : senderFrame i P l x a = senderFrame i P l x b) (y : Fin (P.N l) → ∀ j,Y j) :
    P.realTuple true ∅ l x (a,y) = P.realTuple true ∅ l x (b,y) := by
  simp only [Protocol.realTuple,sender_view_frame,Protocol.out,send_of_frame_eq i P l x h,h]


theorem frozen_of_sender_wiring (C : ∀ j,DMC X (Y j)) (impl : SenderWiring (X:=X) (Y:=Y) i) :
    FrozenImplementation C i := by
  classical
  intro P eff K hK b S hS t ht
  cases b
  case true =>
    obtain ⟨D,c,sz,H⟩ := ReceiverTest.receiver_implementation i P C eff
    refine ⟨D,c,sz,Filter.Eventually.of_forall fun l T => ⟨fun x => ?_,?_⟩⟩
    · exact ((H l T).1 x).le.trans (le_add_of_nonneg_right ht.le)
    · exact ((H l T).2 S).trans (by simpa using ht.le)
  case false =>
    obtain ⟨q,tail⟩ := joint_sender_tail i P C eff
    obtain ⟨D,c,pred,sz,eval,short⟩ := impl P eff q
    refine ⟨D,c,sz,?_⟩
    have dec : Tendsto (fun l : ℕ => (2:ℝ)^(-(l:ℤ))) atTop (𝓝 0) := by
      simpa [zpow_neg,inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num : (2:ℝ)⁻¹ < 1)
    filter_upwards [dec.eventually_lt_const (show 0 < t/2 by positivity)] with l small
    intro T
    have real (x : Fin 2 → Bool) (ω) : charge (fun a => D l a T) l (P.realTuple true ∅ l x ω) =
        parsedSender i.val (pred l T) (P.realTuple true ∅ l x ω) :=
      eval l T x (P.out l x ω) _
    have ideal (x : Fin 2 → Bool) (ω) : charge (fun a => D l a T) l (idealTuple (randomOT i) S true ∅ l x ω) =
        parsedSender i.val (pred l T) (idealTuple (randomOT i) S true ∅ l x ω) :=
      eval l T x (fun j => some ((randomOT i).f l j x (ω.1 j))) _
    change (∀ x : Fin 2 → Bool, _ ≤ signedAcc _ l _ (P.realTuple true ∅ l x)+t) ∧
      (∑ x : Fin 2 → Bool, unifW _ x * signedAcc _ l _ (idealTuple (randomOT i) S true ∅ l x)) ≤ _
    simp_rw [signedAcc_eq,real,ideal]
    constructor
    · intro x
      let g (ω : P.RS l × (Fin (P.N l) → ∀ j,Y j)) :=
        senderScore i P l x T ω - parsedSender i.val (pred l T) (P.realTuple true ∅ l x ω)
      have H := tail l x g (prediction_diff_bounded i P l (pred l T) x T)
        (fun s y h => sub_eq_zero.mpr (short l T x (s,y) h).symm)
        (fun a b h y => by
          simp only [g,senderScore,send_of_frame_eq i P l x h,prediction_tuple_congr i P l x h])
      have R := (le_abs_self _).trans H
      simp only [g,mul_sub,sum_sub_distrib] at R
      change (∑ ω,P.realW C l x ω * senderScore i P l x T ω) ≤
        (∑ ω,P.realW C l x ω * parsedSender i.val (pred l T) (P.realTuple true ∅ l x ω)) + t
      linarith only [small,R]
    · change (∑ x : Fin 2 → Bool,unifW _ x * ∑ ω,unifW _ ω * parsedSender _ _
        (idealTuple (randomOT i) S true ∅ l x ω)) ≤ 1/2+t
      simp_rw [parsed_sender_ideal]
      rw [← sum_mul]; simp [unifW,ht.le]

end
end NoisyOWMPC.Necessity
namespace NoisyOWMPC.Supplement
open Filter Topology

/-- Reduction to deterministic Boolean circuits for the bounded sender-view test. -/
theorem theorem_6_2_of_sender_wiring {k : ℕ} (hk : 1 ≤ k) {X : Type} [Fintype X] {Y : Fin k → Type}
    [∀ i, Fintype (Y i)] (C : ∀ i, DMC X (Y i))
    (tests : ∀ i,Necessity.SenderWiring (X:=X) (Y:=Y) i)
    (hreal : ∀ F : Functionality k, F.IsPolyCircuit → ∃ P : Protocol k X Y F, P.IsEfficient ∧
      (∃ εcor : ℕ → ℝ, Tendsto εcor atTop (𝓝 0) ∧ P.CorrErr C εcor) ∧
      ∀ (withS : Bool) (J : Finset (Fin k)),
        ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ P.SecErr C withS J ε) :
    ∃ β : ∀ i, X → Y i → Bool, NoisePreserving C β :=
  theorem_6_2_of_frozen_implementation hk C (fun i => Necessity.frozen_of_sender_wiring i C (tests i)) hreal

end NoisyOWMPC.Supplement


end

section

namespace NoisyOWMPC.Necessity.SenderTest
open KarpLiptonOM LaconicBarrier QAdvFew.PoQOracle MixedORAM.PublicRead.CrossingCircuit
open ReceiverTest
noncomputable section

/-- Two banks of wires record presence and data at every relevant offset. -/
def stride (K L W : ℕ) := totalLength K L W + 1
def outerWidth (B K L W : ℕ) := 10+2*B+2*stride K L W
def accessCost (B K L W : ℕ) := 2+(B+1)*(4*B+2*stride K L W+9)

private def observation (s : ℕ) (v : List Bool) (b : ℕ) : Bool :=
  if b<s then decide (b<v.length) else v.getD (b-s) false

private def candidate (s L W j h : ℕ) : Expr :=
  let t := totalLength h L W
  .conj (.conj (.wire (t-1)) (.neg (.wire t))) (.wire (s+position h L j))

private def scan (s L W j : ℕ) : ℕ → Expr
  | 0 => .lit false
  | u+1 => .disj (scan s L W j u) (candidate s L W j u)

private theorem scan_cost (s L W j u : ℕ) : (scan s L W j u).cost=7*u+1 := by
  induction u with
  | zero => rfl
  | succ u ih => simp [scan,candidate,Expr.cost,ih]; omega

private theorem scan_valid (K L W j u : ℕ) (hj : j<L+W) (hu : u≤K+1) :
    (scan (stride K L W) L W j u).Valid (2*stride K L W) := by
  induction u with
  | zero => trivial
  | succ u ih =>
    have t : totalLength u L W < stride K L W := by unfold stride totalLength; omega
    have p := position_lt u L W j hj
    exact ⟨ih (by omega),⟨⟨by change totalLength u L W-1 < 2*stride K L W; omega,
      by change totalLength u L W < 2*stride K L W; omega⟩,
      by change stride K L W+position u L j < 2*stride K L W; omega⟩⟩

private theorem scan_eval (K L W j u : ℕ) (hj : j<L+W) (hu : u≤K+1) (v z : List Bool)
    (meaning : ∀ b,b<2*stride K L W → z.getD b false=observation (stride K L W) v b) :
    (scan (stride K L W) L W j u).eval z = (List.range u).any (fun h =>
      decide (v.length=totalLength h L W) && v.getD (position h L j) false) := by
  induction u with
  | zero => rfl
  | succ u ih =>
    let s := stride K L W
    let t := totalLength u L W
    have ht : t<s := by unfold t s stride totalLength; omega
    have pos : 0<t := by unfold t totalLength; omega
    have hp : position u L j<t := position_lt u L W j hj
    have left := meaning (t-1) (by change t-1 < 2*s; omega)
    have right := meaning t (by change t < 2*s; omega)
    have data := meaning (s+position u L j) (by change s+_ < 2*s; omega)
    rw [List.range_succ,List.any_append]
    simp only [scan,Expr.eval,ih (by omega),List.any_cons,List.any_nil,Bool.or_false]
    apply congrArg (_ || ·)
    change ((z.getD (t-1) false && !z.getD t false) && z.getD (s+position u L j) false) = _
    rw [left,right,data]
    change ((observation s v (t-1) && !observation s v t) && observation s v (s+position u L j)) = _
    simp only [observation,show t-1<s by omega,ht,if_true,show ¬s+position u L j<s by omega,
      if_false,Nat.add_sub_cancel_left]
    have eq : (decide (t-1<v.length) && !decide (t<v.length)) = decide (v.length=t) := by
      apply Bool.eq_iff_iff.mpr; simp; omega
    rw [eq]

private theorem expression_circuit (p : Expr) (n : ℕ) (ok : p.Valid n) :
    ∃ C : Circuit n,C.gates.length=p.cost+1 ∧ ∀ v : List Bool,v.length=n → C.eval v=p.eval v := by
  have valid : rowsValid n [p] := by
    intro j h; have : j=0 := by simpa using h
    subst j; exact ok
  obtain ⟨C,cost,works⟩ := compile_rows n [p] valid n (by simp)
  refine ⟨C,by simpa using cost,?_⟩
  intro v hv
  rw [works v hv,← hv]; simp [rowsEval,List.getD_eq_getElem?_getD]

def extractionCost (B K L W : ℕ) :=
  let m := 2*stride K L W
  m*(outerWidth B K L W+3*accessCost B K L W+1)+(m+3*(7*(K+1)+2)+1)+1

/-- Recover one canonical sender bit from the official padded tuple.
On all inner strings the semantics is the same total view-only projection. -/
theorem extraction_circuit (B K L W j : ℕ) (hj : j<L+W) :
    ∃ C : Circuit (outerWidth B K L W),C.gates.length≤extractionCost B K L W ∧
      ∀ (x : Fin 2 → Bool) (o v : List Bool),o.length≤B →
        C.eval (padIn (outerWidth B K L W) (tup [bits x,o,v]))=extractBit K L W j v := by
  let s := stride K L W
  let N := outerWidth B K L W
  have get (b : Fin (2*s)) : ∃ C : Circuit N,C.gates.length≤accessCost B K L W ∧
      ∀ (x : Fin 2 → Bool) (o v : List Bool),o.length≤B →
        C.eval (padIn N (tup [bits x,o,v]))=observation s v b.val := by
    let a := if b.val<s then b.val else b.val-s
    have small : a<s := by dsimp [a]; split <;> omega
    obtain ⟨C,size,ev⟩ := outer_view_wire B a N (decide (s≤b.val))
      (by change 8+2*B+2*a+1<10+2*B+2*s; omega)
    refine ⟨C,size.trans (by unfold accessCost; gcongr),?_⟩
    intro x o v ho; rw [ev x o v ho]
    by_cases h : b.val<s <;> simp [a,observation,h,show (s≤b.val) ↔ ¬ b.val<s by omega]
  choose bank size read using get
  obtain ⟨D,dc,de⟩ := expression_circuit _ _ (scan_valid K L W j (K+1) hj le_rfl)
  obtain ⟨C,sz,ev⟩ := compose_bank N (2*s) _ bank D size
  refine ⟨C,sz.trans (by unfold extractionCost; rw [dc,scan_cost]),?_⟩
  intro x o v ho
  let z := padIn N (tup [bits x,o,v])
  have hz : z.length=N := by simp [z,padIn]; omega
  rw [ev z hz,de _ (by simp [s])]
  apply scan_eval K L W j (K+1) hj le_rfl
  intro b hb
  change b<2*s at hb
  simpa [List.getD_eq_getElem?_getD,hb,z] using read ⟨b,hb⟩ x o v ho

end
end NoisyOWMPC.Necessity.SenderTest

end

section

namespace NoisyOWMPC.Necessity.SenderTest
open KarpLiptonOM LaconicBarrier QAdvFew.PoQOracle
open ReceiverTest
noncomputable section

private theorem prefix_pad (a n : ℕ) (h : a≤n) (z : List Bool) :
    (padIn n z).take a = padIn a z := by
  unfold padIn
  rw [List.take_take,min_eq_left h]
  have eq : z ++ true :: List.replicate n false =
      (z ++ true :: List.replicate a false) ++ List.replicate (n-a) false := by
    simp [List.append_assoc,Nat.add_sub_of_le h]
  rw [eq,List.take_append_of_le_length (by simp; omega)]

private theorem output_wire {k : ℕ} (i : Fin k) (n : ℕ) (hn : headerWidth (8*k) ≤ n) :
    ∃ C : Circuit n,C.gates.length ≤ 7*2^(headerWidth (8*k)) ∧
      ∀ (x : Fin 2 → Bool) (o : Fin k → Option (Fin 2 → Bool)) (v : List Bool),
        let out := outsEnc (fun j => j ∉ (∅ : Finset (Fin k))) o
        C.eval (padIn n (tup [bits x,out,v])) = outputBranch i.val out := by
  let a := headerWidth (8*k)
  change a≤n at hn
  obtain ⟨D,_,applyD⟩ := header_circuit (k:=k) (fun _ o => outputBranch i.val o)
  obtain ⟨C,size,meaning⟩ := lookup_circuit n (List.range a) (fun j hj => (List.mem_range.mp hj).trans_le hn) D.eval
  refine ⟨C,by simp [a] at size; omega,?_⟩
  intro x o v out
  let z := tup [bits x,out,v]
  have len : (padIn n z).length=n := by simp [padIn]; omega
  have ext : (List.range a).map (fun j => (padIn n z).getD j false) = (padIn n z).take a := by
    apply List.ext_getElem (by simp [len,min_eq_left hn]); intro j h h'
    have hj : j<a := by simpa using h
    simp [List.getD_eq_getElem?_getD,hj,show j<(padIn n z).length by omega]
  rw [meaning _ len,ext,prefix_pad _ _ hn]
  exact applyD x ∅ o v

def projectedInput (K L W : ℕ) (v : List Bool) :=
  List.ofFn (fun j : Fin (L+W) => extractBit K L W j.val v)

private theorem projected_input_real (c m w : List Bool) (K : ℕ) (hc : c.length≤K) :
    projectedInput K m.length w.length (view c m w) = m++w := by
  apply List.ext_getElem (by simp [projectedInput])
  intro j h h'
  have hj : j < m.length+w.length := by simpa using h'
  simpa [projectedInput,hj,List.getD_eq_getElem?_getD,h'] using extract_real K c m w hc j hj

private def predictionCost (B K L W d : ℕ) :=
  (L+W)*(outerWidth B K L W+3*extractionCost B K L W+1)+(L+W+3*d+1)+1

private def testCost (k K L W d : ℕ) :=
  2*(outerWidth (8*k) K L W+3*(7*2^(headerWidth (8*k))+predictionCost (8*k) K L W d)+1)+(2+3*28+1)+1

private theorem test_circuit {k : ℕ} (i : Fin k) (K L W : ℕ) (D : Circuit (L+W)) (sign : Bool) :
    let N := outerWidth (8*k) K L W
    ∃ F : Circuit N,F.gates.length ≤ testCost k K L W D.gates.length ∧
      ∀ (x : Fin 2 → Bool) (o : Fin k → Option (Fin 2 → Bool)) (v : List Bool),
        let out := outsEnc (fun j => j ∉ (∅ : Finset (Fin k))) o
        F.eval (padIn N (tup [bits x,out,v])) =
          (sign && decide (D.eval (projectedInput K L W v) = outputBranch i.val out)) := by
  intro N
  choose bank bs be using fun j : Fin (L+W) => extraction_circuit (8*k) K L W j.val j.isLt
  obtain ⟨G,gs,ge⟩ := compose_bank N (L+W) _ bank D bs
  obtain ⟨H,hs,he⟩ := output_wire i N (by dsimp [N,outerWidth,headerWidth]; omega)
  let bit (u : List Bool) := sign && decide (u.getD 0 false=u.getD 1 false)
  obtain ⟨E,es,ee⟩ := lookup_circuit 2 [0,1] (by simp) bit
  let pair : Fin 2 → Circuit N := ![G,H]
  have gs' : G.gates.length≤predictionCost (8*k) K L W D.gates.length := gs
  have sz (j : Fin 2) : (pair j).gates.length≤7*2^(headerWidth (8*k))+predictionCost (8*k) K L W D.gates.length := by
    fin_cases j <;> simp [pair] <;> omega
  obtain ⟨F,fs,fe⟩ := compose_bank N 2 _ pair E sz
  refine ⟨F,fs.trans (by unfold testCost; simp at es; gcongr; omega),?_⟩
  intro x o v out
  let z := padIn N (tup [bits x,out,v])
  have hz : z.length=N := by simp [z,padIn]; omega
  have valG : G.eval z = D.eval (projectedInput K L W v) := by
    rw [ge z hz]; apply congrArg D.eval; apply congrArg List.ofFn; funext j
    exact be j x out v (ot_output_width ∅ o)
  have valH : H.eval z = outputBranch i.val out := he x o v
  rw [fe z hz,ee _ (by simp)]
  simp [List.ofFn_succ,pair,bit,valG,valH]

private def evaluatorCost (n m p : ℕ) (X : Type) [Fintype X] :=
  m*(n+3*(7*2^symWidth X)+1)+(m+3*p+1)+1

variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ j,Fintype (Y j)]
variable (i : Fin k) (P : Protocol k X Y (randomOT i))

private theorem sender_resources (eff : P.IsEfficient) (q e : ℕ) :
    let K := fun l => (l+2)^q
    let W := fun l => P.N l*symWidth X
    let d := fun l => evaluatorCost (P.L l+W l) (P.L l+P.N l*symWidth (Y i)) ((l+2)^e) X
    ∃ c,∀ l,outerWidth (8*k) (K l) (P.L l) (W l) ≤ (l+2)^c ∧
      testCost k (K l) (P.L l) (W l) (d l) ≤ (l+2)^c := by
  intro K W d
  have hK : PolyBounded K := ⟨q,fun _ => le_rfl⟩
  have hL := eff.1
  have hW : PolyBounded W := pb_mul eff.2.1 (pb_const _)
  have n := pb_add hL hW
  have m := pb_add hL (pb_mul eff.2.1 (pb_const (symWidth (Y i))))
  have hd : PolyBounded d := pb_add (pb_add (pb_mul m (pb_add (pb_add n (pb_const _)) (pb_const 1)))
    (pb_add (pb_add m (pb_mul (pb_const 3) (show PolyBounded (fun l => (l+2)^e) from ⟨e,fun _ => le_rfl⟩))) (pb_const 1))) (pb_const 1)
  have s : PolyBounded (fun l => stride (K l) (P.L l) (W l)) :=
    pb_add (pb_add (pb_mul (pb_const 4) (pb_add (pb_add hK hL) hW)) (pb_const 14)) (pb_const 1)
  have N : PolyBounded (fun l => outerWidth (8*k) (K l) (P.L l) (W l)) :=
    pb_add (pb_const _) (pb_mul (pb_const 2) s)
  have a : PolyBounded (fun l => accessCost (8*k) (K l) (P.L l) (W l)) :=
    pb_add (pb_const 2) (pb_mul (pb_const _) (pb_add (pb_add (pb_const _) (pb_mul (pb_const 2) s)) (pb_const 9)))
  have twice := pb_mul (pb_const 2) s
  have ext : PolyBounded (fun l => extractionCost (8*k) (K l) (P.L l) (W l)) :=
    pb_add (pb_add (pb_mul twice (pb_add (pb_add N (pb_mul (pb_const 3) a)) (pb_const 1)))
      (pb_add (pb_add twice (pb_mul (pb_const 3) (pb_add (pb_mul (pb_const 7) (pb_add hK (pb_const 1))) (pb_const 2)))) (pb_const 1))) (pb_const 1)
  have pred : PolyBounded (fun l => predictionCost (8*k) (K l) (P.L l) (W l) (d l)) :=
    pb_add (pb_add (pb_mul n (pb_add (pb_add N (pb_mul (pb_const 3) ext)) (pb_const 1)))
      (pb_add (pb_add n (pb_mul (pb_const 3) hd)) (pb_const 1))) (pb_const 1)
  have test : PolyBounded (fun l => testCost k (K l) (P.L l) (W l) (d l)) :=
    pb_add (pb_add (pb_mul (pb_const 2) (pb_add (pb_add N (pb_mul (pb_const 3) (pb_add (pb_const _) pred))) (pb_const 1))) (pb_const _)) (pb_const 1)
  obtain ⟨c,cap⟩ := pb_add N test
  exact ⟨c,fun l => ⟨(Nat.le_add_right _ _).trans (cap l),(Nat.le_add_left _ _).trans (cap l)⟩⟩

private theorem encoded_word_size {A : Type} [Fintype A] {n : ℕ} (w : Fin n → A) :
    (wordEnc A w).length=n*symWidth A := by
  unfold wordEnc
  simp [List.length_flatten,List.sum_replicate,symEnc,KarpLiptonOM.binW,Function.comp_def]

set_option backward.isDefEq.respectTransparency false in
theorem sender_wiring : SenderWiring (X:=X) (Y:=Y) i := by
  classical
  intro P eff q
  obtain ⟨e,get⟩ := Machine.frozen_sender_evaluator i P eff
  choose A asz asem using get
  let K (l : ℕ) := (l+2)^q
  let W (l : ℕ) := P.N l*symWidth X
  choose F fs fe using fun l T sign => test_circuit i (K l) (P.L l) (W l) (A l T) sign
  let D (l : ℕ) (a : Bool) (T : Seed i P false l) : Distinguisher :=
    ⟨fun _ => outerWidth (8*k) (K l) (P.L l) (W l),fun _ => F l T a⟩
  let pred l (T : Seed i P false l) v := (A l T).eval (projectedInput (K l) (P.L l) (W l) v)
  obtain ⟨c,H⟩ := sender_resources i P eff q e
  refine ⟨D,c,pred,fun l a T => ⟨(H l).1,(fs l T a).trans ((le_trans ?_ (H l).2))⟩,?_,?_⟩
  · unfold testCost predictionCost; gcongr; exact asz l T
  · intro l T x o v z
    unfold charge parsedSender
    simp only [z,unpack_tup]
    change (if (F l T true).eval _ then 1 else 0) - (if (F l T false).eval _ then 1 else 0) = _
    rw [fe l T true x o v,fe l T false x o v]; simp [pred]
  · intro l T x ω short
    have hc : (P.encRS l ω.1).length≤K l := by
      simp [senderFrame,tup_size,frameSize] at short; dsimp [K]; omega
    let m := bits (P.send l x ω.1).1
    let w := wordEnc X (P.send l x ω.1).2
    have ml : m.length=P.L l := by simp [m,bits]
    have wl : w.length=W l := encoded_word_size _
    have vv : P.viewEnc true ∅ l x ω=view (P.encRS l ω.1) m w := sender_view_frame i P l x ω
    have he : pred l T (P.viewEnc true ∅ l x ω) = frozenSenderPredict i P l T (P.viewEnc true ∅ l x ω) := by
      have ext := projected_input_real (P.encRS l ω.1) m w (K l) hc
      rw [ml,wl] at ext
      change (A l T).eval _ = _
      rw [vv,ext]
      refine (asem l T (P.send l x ω.1).1 (P.send l x ω.1).2).trans ?_
      simp [view,m,w,frozenSenderPredict,fieldAt_tup,read_bits,read_word]
    apply Eq.trans _ (frozen_sender_real i P l x T ω)
    unfold Protocol.realTuple
    simp only [parsedSender,unpack_tup,he]

end
end NoisyOWMPC.Necessity.SenderTest

end

section

open NoisyOWMPC NoisyOWMPC.Supplement Filter Topology

theorem solution {k : ℕ} (hk : 1 ≤ k) {X : Type} [Fintype X] {Y : Fin k → Type}
    [∀ i, Fintype (Y i)] (C : ∀ i, DMC X (Y i))
    (hreal : ∀ F : Functionality k, F.IsPolyCircuit → ∃ P : Protocol k X Y F, P.IsEfficient ∧
      (∃ εcor : ℕ → ℝ, Tendsto εcor atTop (𝓝 0) ∧ P.CorrErr C εcor) ∧
      ∀ (withS : Bool) (J : Finset (Fin k)),
        ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ P.SecErr C withS J ε) :
    ∃ β : ∀ i, X → Y i → Bool, NoisePreserving C β :=
  theorem_6_2_of_sender_wiring hk C (fun i => Necessity.SenderTest.sender_wiring i) hreal


end

#print axioms solution
